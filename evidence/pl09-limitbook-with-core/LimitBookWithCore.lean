import LeanSVM.Verify.CalleeDeployed
import Percolator.Core.Audit.TradeOp23
import Percolator.Matchers.Audit.LimitBook

/-!
# You provide liquidity with the Limit order book: what can happen to you?

Your portfolio in Core names a Limit order book account (`InitBook`, `PlaceOrder`). From then on anybody can trade
against you without your signature, in a trade with a matcher (Core Op 23, `TradeWithMatcher`). In every other call
you are as safe as everybody (`Headline`, 1a and 2a).

All four sentences are about every successful Core Op 23 in a sane DEX in which you are the maker, and in which the
matcher of your account is the Limit order book: every call to it that succeeds runs one instruction of that program
(`Deployed`). This page is the sibling of `Percolator/Matchers/Audit/PropAmmWithCore.lean` for `LimitBook`
(see upstream issue `aeyakovenko/percolator-lean#465`, Crust bounty `PL-09` / `#755`).

1. **Market and order bounds (`MakerOrderAndMarketBounds`):** every fill happens in an active market with a young
   price (no fills on stale or winding-down markets), comes from an active order of your book on the matching side and
   market, fills at most `order.remaining`, has a positive price inside the market band `mark ± floor(mark * (imBps -
   mmBps) / 10000)`, is at least as good as `order.limit` when `order.limit ≠ 0`, and satisfies the tighter slippage
   bounds when `order.limit = 0` (`STOP`/`TAKE` within `min(param, band)`, `TRAILING`/`TWAP` at the exact mark).
2. **Maker cost bounded by fee (`MakerCostBoundedByFee`):** relative to the signed order limit `order.limit`
   (when `order.limit ≠ 0`), your fill cost `f.cost t.c t.maker.key` is at most the price difference at `order.limit`
   plus `f.fee t.c t.maker.key`. When `order.limit = 0`, `TRAILING`/`TWAP` fills cost at most `f.fee t.c t.maker.key`,
   and `STOP`/`TAKE` fills cost at most the worst-case band/slippage price difference plus `f.fee t.c t.maker.key`.
3. **Aggregate fill within order remaining (`AggregateFillWithinOrderRemaining`):** across all fills of one Op 23 call
   together, each fill maps to an active order slot `slot j < 8` within its limit, and the total quantity taken from
   each slot `i < 8` plus the slot's remaining quantity after the call is at most its remaining quantity before.
4. **Cut-side unit slack (`CutSidePositionSlackAtMostOne`):** for every fill, the maker's position moves by `±f.qty`
   up to at most `1` smallest contract unit on a market cut by liquidation, and with `0` slack on an uncut market.

WARNING: the book is stateful across transactions; these sentences compare each call to the book state immediately
before that call (`t.ctx.old.data`). Over a sequence of calls without your signature, see `LimitBook.Audit.NeverBeyondSize`.
WARNING: `STOP`, `TAKE`, `TRAILING`, and `TWAP` orders without a limit (`order.limit = 0`) execute relative to the
market's `markPrice`, not an external same-slot feed price.
WARNING: `LimitBook` reads `Sysvar1nstructions` (`lean-svm#197`); these sentences rely on Core's `TradeOp23` call
contract (`Core.Proofs.TradeWithMatcherDone.done_call`) and `Deployed`, not on authenticating `Sysvar1nstructions`.
NOT COVERED: **taker limit privacy (`MatcherBlindToTakerLimit`) is explicitly out of scope and NOT covered here**
(waits on upstream `aeyakovenko/percolator-lean#463`). Nor is what the price does to your positions afterwards.
-/
set_option autoImplicit false

namespace Percolator.LimitBook.Audit.WithCore
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText Percolator.LimitBook.Audit

/-- The signed price-difference term that `p` pays on fill `f` if executed at price `lim` instead of `f.price`
    (`0` when `lim = 0`, i.e., the mark price). -/
def limitPriceDiff (f : Fill) (c : Chain) (p : Pubkey) (lim : Nat) : Int :=
  let atLimit : Fill := { f with price := lim }
  if p = f.buyer then atLimit.priceDiff c else -atLimit.priceDiff c

/-- **1.** Active and young market, matching active order, quantity ≤ remaining, price inside `mark ± band`, and at
    least as good as `order.limit` (or tighter slippage/exact-mark bounds for trigger/TWAP orders without a limit). -/
def MakerOrderAndMarketBounds : Prop := ∀ t : TradeOp23.Call, t.Happened →
  Deployed t.matcher.key LimitBook.entry t.cpi t.linked → ∀ f ∈ t.fills,
  (f.m t.c).status = STATUS_ACTIVE ∧ Young t.c (f.m t.c) ∧
  ∃ i < 8,
    let r := (view t.ctx.old.data).order i
    let band := bps (f.m t.c).markPrice ((f.m t.c).imBps - (f.m t.c).mmBps)
    r.active ≠ 0 ∧ r.market = (f.m t.c).marketId ∧
    (r.buys ≠ 0 ↔ f.buyer = t.maker.key) ∧ (r.buys = 0 ↔ f.seller = t.maker.key) ∧
    0 < f.qty ∧ f.qty ≤ r.remaining.toNat ∧
    0 < f.price ∧ f.price ≤ MAX_PRICE.toNat ∧ f.far t.c ≤ band ∧
    (r.limit ≠ 0 → if f.seller = t.maker.key then r.limit.toNat ≤ f.price else f.price ≤ r.limit.toNat) ∧
    (r.limit = 0 →
      if r.kind = STOP ∨ r.kind = TAKE then f.far t.c ≤ min (bps (f.m t.c).markPrice r.param) band
      else f.price = f.mark t.c)

/-- **2.** Maker cost relative to the signed order limit is bounded above by the trading fee `f.fee t.c t.maker.key`
    (with zero extra slack in `Fill.cost`); for market orders without a limit, bounded by the order's slippage cap
    plus `f.fee` (exact `f.fee` for `TRAILING`/`TWAP`). -/
def MakerCostBoundedByFee : Prop := ∀ t : TradeOp23.Call, t.Happened →
  Deployed t.matcher.key LimitBook.entry t.cpi t.linked → ∀ f ∈ t.fills,
  ∃ i < 8,
    let r := (view t.ctx.old.data).order i
    let band := bps (f.m t.c).markPrice ((f.m t.c).imBps - (f.m t.c).mmBps)
    r.active ≠ 0 ∧ r.market = (f.m t.c).marketId ∧ f.qty ≤ r.remaining.toNat ∧
    (r.limit ≠ 0 → f.cost t.c t.maker.key ≤ limitPriceDiff f t.c t.maker.key r.limit.toNat + f.fee t.c t.maker.key) ∧
    (r.limit = 0 →
      if r.kind = STOP ∨ r.kind = TAKE then
        f.cost t.c t.maker.key ≤
          (divUp (f.qty * min (bps (f.m t.c).markPrice r.param) band) POS_SCALE.toNat : Int) +
            f.fee t.c t.maker.key
      else f.cost t.c t.maker.key ≤ f.fee t.c t.maker.key)

/-- **3.** Over all fills of one Op 23 call together, each fill is attributed to an active order slot within its limit,
    and total quantity taken from each slot plus the slot's remaining quantity after is at most its remaining before. -/
def AggregateFillWithinOrderRemaining : Prop := ∀ t : TradeOp23.Call, t.Happened →
  Deployed t.matcher.key LimitBook.entry t.cpi t.linked →
  let old := (view t.ctx.old.data).order
  let new := view t.ctx.new.data
  ∃ slot : Nat → Nat,
    (∀ j < t.fills.length, slot j < 8 ∧
      let r := old (slot j)
      let q := new.quote j
      r.active ≠ 0 ∧ 0 < q.qty ∧
      (r.limit ≠ 0 → if r.buys ≠ 0 then q.price ≤ r.limit else r.limit ≤ q.price)) ∧
    ∀ i < 8,
      (((List.range t.fills.length).filter (slot · = i)).map fun j => (new.quote j).qty.toNat).sum +
        (new.order i).remaining.toNat ≤ (old i).remaining.toNat

/-- **4.** In every fill, the maker's position changes by `±f.qty` up to at most `1` smallest contract unit on a market
    cut by liquidation, and with `0` slack on an uncut market. -/
def CutSidePositionSlackAtMostOne : Prop := ∀ t : TradeOp23.Call, t.Happened →
  Deployed t.matcher.key LimitBook.entry t.cpi t.linked → ∀ f ∈ t.fills,
  ∃ slack : Int,
    position t.after t.maker.key f.market =
      position t.c t.maker.key f.market + (if f.buyer = t.maker.key then (f.qty : Int) else -(f.qty : Int)) + slack ∧
    slack.natAbs ≤ 1 ∧ (f.Uncut t.c → slack = 0)

end Percolator.LimitBook.Audit.WithCore
