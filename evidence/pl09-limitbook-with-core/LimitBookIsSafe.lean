import Percolator.Matchers.Audit.LimitBookWithCore
import Percolator.Core.Proofs.MakerIsSafe
import Percolator.Matchers.Proofs.LimitForCore
import Percolator.Matchers.Proofs.LimitSentences

/-! # The sentences of `Matchers/Audit/LimitBookWithCore`

From a fill of a Core Op 23 call to the Limit order book's quote (`call_to_answers`, `match_fill`), then arithmetic
and `TradeOp23.WhatItDoes`. Companion to `Percolator/Core/Proofs/MakerIsSafe.lean`; see
`aeyakovenko/percolator-lean#465` and Crust bounty `PL-09` (`#755`). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.LimitBookIsSafe
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 (Call)
open Percolator.LimitBook Percolator.LimitBook.Audit
open Percolator.LimitBook.Audit.WithCore
open Percolator.Core.Proofs.MakerIsSafe (core_call deployed_ran)

/-! ## Bridging Core Op 23 to a `LimitBook.Audit.Quoting` attempt -/

private theorem data_of {a b : ChainAcct} (same : CpiAccountSnapshot.of a = CpiAccountSnapshot.of b) :
    a.data = b.data := by
  have list := congrArg (·.data) same
  simp only [CpiAccountSnapshot.of] at list
  exact ByteArray.ext (Array.toList_inj.mp list)

/-- Build a `LimitBook.Audit.Quoting` attempt from `CalleeRan LimitBook.entry`. -/
private theorem quoting_attempt {program ctx maker instructions : Pubkey} {r : MatcherRequest} {c₀ after : Chain}
    (ran : CalleeRan program LimitBook.entry r.bytes (TradeOp23.given ctx maker instructions) c₀ after) :
    ∃ d : LimitBook.Audit.Quoting, d.ok ∧ d.c = c₀ ∧ d.pid = program ∧ d.ix = ⟨r.bytes.toArray⟩ ∧
      d.book.key = ctx ∧ d.committed = after := by
  obtain ⟨inner, linked, returns, signers, ix, post, policy, unlinked, sent, -, bounds, run, accepted, done⟩ := ran
  have bytes : ix = ⟨r.bytes.toArray⟩ := ByteArray.ext (Array.toList_inj.mp sent)
  have opcode : 0 < ix.size ∧ byteArrayRead ix 0 = 2 := by
    subst bytes
    exact ⟨Nat.succ_pos _, rfl⟩
  let d : LimitBook.Audit.Quoting :=
    ⟨c₀, program, signers, ix, metasOf (TradeOp23.given ctx maker instructions), inner, linked, returns,
      Nat.le_refl _, bounds, opcode, policy, unlinked⟩
  have ran' : LimitBook.entry ACC_MEM_LO d.start = .ok () post := run
  refine ⟨d, ⟨post, ran', accepted⟩, rfl, rfl, bytes, rfl, ?_⟩
  unfold Attempt.committed
  rw [d.result_of_run ran' accepted]
  exact done.symm

/-- A successful quote changes only the book's data bytes, keeping its 896-byte length. -/
private theorem quote_book_data (d : LimitBook.Audit.Quoting) (ok : d.ok) :
    (d.committed.acctOrEmpty d.book.key).data = d.book.new.data ∧
      d.book.new.data.size = d.book.old.data.size := by
  obtain ⟨-, -, ⟨live, same, size⟩, -⟩ := LimitBook.Proofs.quote_both d ok
  refine ⟨?_, size⟩
  have stays : d.book.new.lamports ≠ 0 := by
    rw [same]
    exact live
  change (d.after.acctOrEmpty d.book.key).lamports ≠ 0 at stays
  change _ = (d.after.acctOrEmpty d.book.key).data
  rw [d.after_eq ok] at stays ⊢
  revert stays
  unfold Chain.acctOrEmpty removeEmptied
  dsimp only
  cases d.committed.accts d.book.key with
  | none => exact fun _ => rfl
  | some a =>
    dsimp only
    intro stays
    split at stays <;> rename_i found
    · split at found
      · cases found
      · cases found
        rfl
    · exact absurd rfl stays

set_option maxHeartbeats 800000 in
/-- Connect a successful Op 23 call with deployed `LimitBook` directly to the quote's `Answers`, `LimitAndSize`
    witness, and book bytes matching `t.ctx.old.data` and `t.ctx.new.data`. -/
private theorem call_to_answers (t : Call) (happened : t.Happened)
    (deployed : Deployed t.matcher.key LimitBook.entry t.cpi t.linked) :
    t.taker.key ≠ t.maker.key ∧ t.orders.length ≤ 8 ∧
      (∃ quotes s',
        Answers t.c.slot (view t.ctx.old.data).order
          ((TradeOp23.request t.c t.maker.key t.ctx.key t.orders).asks.map (·.asRow)) quotes s' ∧
        ∀ j < t.orders.length, quotes[j]? = some ((view t.ctx.new.data).quote j)) ∧
      ∃ slot : Nat → Nat,
        (∀ j < t.orders.length, slot j < 8 ∧
          let r := (view t.ctx.old.data).order (slot j)
          let q := (view t.ctx.new.data).quote j
          r.active ≠ 0 ∧ 0 < q.qty ∧
          (r.limit ≠ 0 → if r.buys ≠ 0 then q.price ≤ r.limit else r.limit ≤ q.price)) ∧
        ∀ i < 8,
          (((List.range t.orders.length).filter (slot · = i)).map fun j =>
            ((view t.ctx.new.data).quote j).qty.toNat).sum +
            ((view t.ctx.new.data).order i).remaining.toNat ≤
            ((view t.ctx.old.data).order i).remaining.toNat := by
  obtain ⟨ok, sane⟩ := happened
  obtain ⟨accounts, few, -⟩ := Percolator.Core.Proofs.TradeWithMatcherPage.onlyIf t ⟨ok, sane⟩
  have two : t.taker.key ≠ t.maker.key := accounts.1
  have owner : (t.c.acctOrEmpty t.ctx.key).owner = t.matcher.key := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, owner, -⟩ := accounts
    exact owner
  obtain ⟨c₂, called, kept⟩ := core_call t ok sane
  obtain ⟨c₀, after, contents, clock, ran, held⟩ := deployed_ran deployed called
  obtain ⟨d, dok, dc, -, dix, dkey, dafter⟩ := quoting_attempt ran
  have listed : (t.ctx.key, true, false) ∈ TradeOp23.given t.ctx.key t.maker.key t.instructions.key :=
    List.mem_cons_self
  have before : (c₀.acctOrEmpty t.ctx.key).data = t.ctx.old.data := data_of (contents _ listed)
  have old : d.book.old.data = t.ctx.old.data := by
    change (d.c.acctOrEmpty d.book.key).data = _
    rw [dc, dkey, before]
  have qb := LimitBook.Proofs.quote_both d dok
  have isBook : IsBook d.book.old d.pid := qb.1.2.2.2.2.2.2.1
  have size : (t.c.acctOrEmpty t.ctx.key).data.size = 896 := by
    have recorded : d.book.old.data.size = 896 := isBook.2.2.1
    rw [old] at recorded
    exact recorded
  obtain ⟨new, same_size⟩ := quote_book_data d dok
  rw [dafter, dkey] at new
  have left : (after.acctOrEmpty t.ctx.key).data.size = (t.c.acctOrEmpty t.ctx.key).data.size := by
    rw [new, same_size, old, size]
    exact size
  have sizeMax : (t.c.acctOrEmpty t.ctx.key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
    rw [size]; exact show 896 ≤ 10485760 by omega
  have answer : d.book.new.data = t.ctx.new.data := by
    rw [← kept, data_of (held _ false listed owner left sizeMax), new]
  have count : d.count = t.orders.length := by
    unfold LimitBook.Audit.Quoting.count
    rw [dix, (TradeOp23.request t.c t.maker.key t.ctx.key t.orders).count_bytes]
    have len : (TradeOp23.request t.c t.maker.key t.ctx.key t.orders).asks.length = t.orders.length :=
      List.length_map ..
    rw [len, UInt8.toNat_ofNat_of_lt' (show t.orders.length < UInt8.size by change _ < 256; omega)]
  have slotEq : d.c.slot = t.c.slot := by
    rw [dc]; exact congrArg (·.1) clock
  have rowsEq : d.rows = (TradeOp23.request t.c t.maker.key t.ctx.key t.orders).asks.map (·.asRow) := by
    unfold LimitBook.Audit.Quoting.rows
    have len : (TradeOp23.request t.c t.maker.key t.ctx.key t.orders).asks.length = t.orders.length :=
      List.length_map ..
    rw [count, dix, ← len]
    exact (TradeOp23.request t.c t.maker.key t.ctx.key t.orders).rows_bytes
  refine ⟨two, few, ?_, ?_⟩
  · obtain ⟨quotes, s', promised, -, -, -, told, -⟩ := qb.2.1
    rw [slotEq, old, rowsEq] at promised
    refine ⟨quotes, s', promised, fun j hj => ?_⟩
    rw [← answer]
    exact told j (count ▸ hj)
  · obtain ⟨slot, hAttr, hSum⟩ := LimitBook.Proofs.limitAndSize d dok
    refine ⟨slot, fun j hj => ?_, fun i hi => ?_⟩
    · have h := hAttr j (count ▸ hj)
      rw [old, answer] at h
      exact h
    · have h := hSum i hi
      unfold LimitBook.Audit.taken at h
      rw [count, old, answer] at h
      exact h

/-! ## Arithmetic helpers for `MakerCostBoundedByFee` -/

private theorem divUp_mono {a b d : Nat} (le : a ≤ b) : divUp a d ≤ divUp b d := by
  unfold divUp
  split
  · split
    · exact Nat.le_refl 0
    · exact Nat.zero_le _
  · split
    · omega
    · exact Nat.div_le_div_right (by omega)

/-- If `a` buys at `P ≤ L` (both nonzero), the buyer's price difference at `P` is at most at `L`. -/
private theorem priceDiff_mono_buy (f : Fill) (c : Chain) (L : Nat)
    (pPos : 0 < f.price) (lPos : 0 < L) (le : f.price ≤ L) :
    f.priceDiff c ≤ ({ f with price := L } : Fill).priceDiff c := by
  have hmk : ({ f with price := L } : Fill).mark c = f.mark c := rfl
  unfold Fill.priceDiff
  dsimp only [Fill.far]
  simp only [hmk]
  have hp : f.price ≠ 0 := Nat.ne_of_gt pPos
  have hl : L ≠ 0 := Nat.ne_of_gt lPos
  rw [ite_eq_right hp, ite_eq_right hl]
  by_cases hmP : f.mark c ≤ f.price
  · have hmL : f.mark c ≤ L := Nat.le_trans hmP le
    rw [ite_eq_left hmP, ite_eq_left hmL]
    have farLe : (f.price - f.mark c) + (f.mark c - f.price) ≤ (L - f.mark c) + (f.mark c - L) := by omega
    exact Int.ofNat_le.mpr (divUp_mono (Nat.mul_le_mul_left f.qty farLe))
  · by_cases hmL : f.mark c ≤ L
    · rw [ite_eq_right hmP, ite_eq_left hmL]
      omega
    · rw [ite_eq_right hmP, ite_eq_right hmL]
      have farGe : (L - f.mark c) + (f.mark c - L) ≤ (f.price - f.mark c) + (f.mark c - f.price) := by omega
      have dLe : divUp (f.qty * ((L - f.mark c) + (f.mark c - L))) POS_SCALE.toNat ≤
          divUp (f.qty * ((f.price - f.mark c) + (f.mark c - f.price))) POS_SCALE.toNat :=
        divUp_mono (Nat.mul_le_mul_left f.qty farGe)
      omega

/-- Relative to a nonzero limit price `L` that is at least as good as `f.price` for maker `p`,
    `f.cost c p ≤ limitPriceDiff f c p L + f.fee c p`. -/
private theorem cost_le_limitDiff_add_fee (f : Fill) (c : Chain) (p : Pubkey) (L : Nat)
    (pPos : 0 < f.price) (lPos : 0 < L)
    (good : if p = f.buyer then f.price ≤ L else L ≤ f.price) :
    f.cost c p ≤ limitPriceDiff f c p L + f.fee c p := by
  unfold Fill.cost limitPriceDiff
  dsimp only
  by_cases isBuyer : p = f.buyer
  · simp only [isBuyer, ↓reduceIte] at good ⊢
    have := priceDiff_mono_buy f c L pPos lPos good
    omega
  · simp only [isBuyer, ↓reduceIte] at good ⊢
    have := priceDiff_mono_buy { f with price := L } c f.price lPos pPos good
    change ({ f with price := L } : Fill).priceDiff c ≤ f.priceDiff c at this
    omega

/-- When `|f.price - mark| ≤ cap`, the price-difference magnitude is at most `divUp (f.qty * cap) POS_SCALE`. -/
private theorem cost_le_cap_add_fee (f : Fill) (c : Chain) (p : Pubkey) (cap : Nat)
    (pPos : 0 < f.price) (within : f.far c ≤ cap) :
    f.cost c p ≤ (divUp (f.qty * cap) POS_SCALE.toNat : Int) + f.fee c p := by
  have mono : divUp (f.qty * f.far c) POS_SCALE.toNat ≤ divUp (f.qty * cap) POS_SCALE.toNat :=
    divUp_mono (Nat.mul_le_mul_left f.qty within)
  unfold Fill.cost Fill.priceDiff
  rw [ite_eq_right (Nat.ne_of_gt pPos)]
  dsimp only
  by_cases isB : p = f.buyer <;> by_cases hm : f.mark c ≤ f.price <;> simp only [isB, hm, ↓reduceIte] <;> omega

/-- When `f.price = f.mark c`, `f.cost c p ≤ f.fee c p`. -/
private theorem cost_le_fee_at_mark (f : Fill) (c : Chain) (p : Pubkey) (atMark : f.price = f.mark c) :
    f.cost c p ≤ f.fee c p := by
  have zeroFar : f.far c = 0 := by unfold Fill.far; omega
  have zeroDiv : divUp (f.qty * 0) POS_SCALE.toNat = 0 := by simp [divUp]
  unfold Fill.cost Fill.priceDiff
  simp only [zeroFar, zeroDiv, Int.natCast_zero]
  by_cases hp : f.price = 0 <;> by_cases isB : p = f.buyer <;> by_cases hm : f.mark c ≤ f.price <;>
    simp only [hp, isB, hm, ↓reduceIte] <;> omega

/-- Exact `mostFor r a ≤ r.remaining`. -/
private theorem mostFor_le_remaining (r : Order) (a : MatcherRow) : mostFor r a ≤ r.remaining := by
  have cap_le : LimitBook.Audit.cap r ≤ r.remaining := by
    unfold LimitBook.Audit.cap
    split
    · show (if r.trigger ≤ r.remaining then r.trigger else r.remaining) ≤ r.remaining
      split
      · assumption
      · exact UInt64.le_refl _
    · exact UInt64.le_refl _
  unfold mostFor
  split
  · refine UInt64.le_trans ?_ cap_le
    show (if LimitBook.Audit.cap r ≤ a.makerContracts then LimitBook.Audit.cap r else a.makerContracts) ≤
      LimitBook.Audit.cap r
    split
    · exact UInt64.le_refl _
    · exact UInt64.le_of_lt (UInt64.not_le.mp ‹_›)
  · exact cap_le

/-- Quote word offset helper matching `LimitSentences.quoteGoodAnswer`. -/
private theorem quote_offsets {data : ByteArray} (j : Nat) (lt : j < 8) :
    ((view data).quote j).price = byteArrayReadU64 data (MatcherAnswerAt.price j) ∧
      ((view data).quote j).qty = byteArrayReadU64 data (MatcherAnswerAt.qty j) := by
  have at_ : ∀ j < 8, (16 + 16 * UInt64.ofNat j : UInt64).toNat = 16 + 16 * j ∧
      (16 + 16 * UInt64.ofNat j + 8 : UInt64).toNat = 24 + 16 * j := by decide
  exact ⟨congrArg (byteArrayReadU64 data) (at_ j lt).1, congrArg (byteArrayReadU64 data) (at_ j lt).2⟩

/-! ## Extracting the matched order slot for one fill -/

private structure MatchedFill (t : Call) (f : Fill) (i : Nat) : Prop where
  slotLt : i < 8
  active : (f.m t.c).status = STATUS_ACTIVE
  young : Young t.c (f.m t.c)
  orderActive : ((view t.ctx.old.data).order i).active ≠ 0
  orderMarket : ((view t.ctx.old.data).order i).market = (f.m t.c).marketId
  makerBuys : (((view t.ctx.old.data).order i).buys ≠ 0) ↔ f.buyer = t.maker.key
  makerSells : ((view t.ctx.old.data).order i).buys = 0 ↔ f.seller = t.maker.key
  qtyPos : 0 < f.qty
  qtyLe : f.qty ≤ ((view t.ctx.old.data).order i).remaining.toNat
  pricePos : 0 < f.price
  priceLe : f.price ≤ MAX_PRICE.toNat
  inBand : f.far t.c ≤ bps (f.m t.c).markPrice ((f.m t.c).imBps - (f.m t.c).mmBps)
  limitBound : ((view t.ctx.old.data).order i).limit ≠ 0 →
    if f.seller = t.maker.key then ((view t.ctx.old.data).order i).limit.toNat ≤ f.price
    else f.price ≤ ((view t.ctx.old.data).order i).limit.toNat
  marketBound : ((view t.ctx.old.data).order i).limit = 0 →
    if ((view t.ctx.old.data).order i).kind = STOP ∨ ((view t.ctx.old.data).order i).kind = TAKE then
      f.far t.c ≤ min (bps (f.m t.c).markPrice ((view t.ctx.old.data).order i).param)
        (bps (f.m t.c).markPrice ((f.m t.c).imBps - (f.m t.c).mmBps))
    else f.price = f.mark t.c

private theorem match_fill (t : Call) (happened : t.Happened)
    (deployed : Deployed t.matcher.key LimitBook.entry t.cpi t.linked) (f : Fill) (mem : f ∈ t.fills) :
    ∃ i, MatchedFill t f i := by
  obtain ⟨two, few, ⟨quotes, s', promised, told⟩, -⟩ := call_to_answers t happened deployed
  change f ∈ TradeOp23.fillsAt t.taker.key t.maker.key t.orders t.ctx.new.data at mem
  obtain ⟨⟨o, j⟩, ho, rfl⟩ := List.mem_map.mp mem
  obtain ⟨small, is⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ho)
  have jLt8 : j < 8 := Nat.lt_of_lt_of_le small few
  have reqLen : (TradeOp23.request t.c t.maker.key t.ctx.key t.orders).asks.length = t.orders.length :=
    List.length_map ..
  have jAsks : j < (TradeOp23.request t.c t.maker.key t.ctx.key t.orders).asks.length := reqLen ▸ small
  have rowAt : ((TradeOp23.request t.c t.maker.key t.ctx.key t.orders).asks.map (·.asRow))[j]? =
      some (TradeOp23.row t.c t.maker.key o).asRow := by
    rw [List.getElem?_map, List.getElem?_eq_getElem jAsks]
    simp only [Option.map_some, TradeOp23.request, List.getElem_map, is]
  have quotedAt : quotes[j]? = some ((view t.ctx.new.data).quote j) := told j small
  -- Extract the exact slot `i < 8` and the step state `s_k` (with `Shrinks s₀ s_k`) from `Answers` at index `j`
  have extractSlot : ∀ (now : UInt64) (rows : List MatcherRow) (qs : List LimitBook.Quote) (s₀ s₁ : Orders),
      Answers now s₀ rows qs s₁ → ∀ (k : Nat) (a : MatcherRow) (q : LimitBook.Quote),
        rows[k]? = some a → qs[k]? = some q →
        ∃ (i : Nat) (s_k : Orders), i < 8 ∧ LimitBook.Proofs.Shrinks s₀ s_k ∧
          0 < a.mark ∧ CanAnswer now (s_k i) a q.price.toNat ∧
          q.qty = min a.qty (mostFor (s_k i) a) ∧ q.qty ≠ 0 := by
    intro now rows
    induction rows with
    | nil =>
      intro qs s₀ s₁ _ k _ _ hrow _
      nomatch hrow
    | cons r0 rs ih =>
      intro qs s₀ s₁ hans k a q hrow hq
      cases qs with
      | nil => exact hans.elim
      | cons q0 qs' =>
        obtain ⟨mid, hone, hmore⟩ := hans
        cases k with
        | zero =>
          cases Option.some.inj hrow
          cases Option.some.inj hq
          obtain ⟨-, -, markPos, i, iLt, can, -, qty, nz, -⟩ := hone
          exact ⟨i, s₀, iLt, LimitBook.Proofs.Shrinks.refl s₀, markPos, can, qty, nz⟩
        | succ k' =>
          obtain ⟨i, s_k, iLt, shTail, markPos, can, qty, nz⟩ := ih qs' mid s₁ hmore k' a q hrow hq
          obtain ⟨-, -, -, shStep, -⟩ := LimitBook.Proofs.answer_takes now s₀ mid r0 q0 hone
          exact ⟨i, s_k, iLt, shStep.trans shTail, markPos, can, qty, nz⟩
  obtain ⟨i, s_k, iLt, sh, markPos, can, qtyEq, qtyNz⟩ :=
    extractSlot t.c.slot _ quotes (view t.ctx.old.data).order s' promised j _ _ rowAt quotedAt
  -- Unpack `Shrinks` fields at slot `i`
  obtain ⟨hKind, hBuys, hMarket, hLimit, -, hParam, -, hRem, hActive, -, -⟩ := sh i
  -- Unpack `CanAnswer`
  have hcan := can
  obtain ⟨skActive, skMarket, -, -, hOppSide, -, hOldPrice, -, hPrice, hPricePos, hPriceMax, hInBand, -, -⟩ := can
  -- Connect quote fields at index `j` to `f.qty` and `f.price`
  have ⟨qPriceOff, qQtyOff⟩ := quote_offsets (data := t.ctx.new.data) j jLt8
  let f : Fill :=
    { market := o.market, buyer := if o.flag2 then t.taker.key else t.maker.key,
      seller := if o.flag2 then t.maker.key else t.taker.key,
      qty := (byteArrayReadU64 t.ctx.new.data (MatcherAnswerAt.qty j)).toNat,
      price := (byteArrayReadU64 t.ctx.new.data (MatcherAnswerAt.price j)).toNat,
      buyerOnlyReduces := o.flag2 && o.flag1, sellerOnlyReduces := !o.flag2 && o.flag1 }
  have fPriceEq : f.price = ((view t.ctx.new.data).quote j).price.toNat := by
    change (byteArrayReadU64 t.ctx.new.data (MatcherAnswerAt.price j)).toNat = _
    rw [qPriceOff]
  have fQtyEq : f.qty = ((view t.ctx.new.data).quote j).qty.toNat := by
    change (byteArrayReadU64 t.ctx.new.data (MatcherAnswerAt.qty j)).toNat = _
    rw [qQtyOff]
  have fMarkEq : f.mark t.c = (marketAt t.c o.market).markPrice.toNat := rfl
  have aMarkEq : (TradeOp23.row t.c t.maker.key o).asRow.mark = (marketAt t.c o.market).markPrice := rfl
  have aMarketEq : (TradeOp23.row t.c t.maker.key o).asRow.marketId = (marketAt t.c o.market).marketId := rfl
  -- Active & young market from `oldPrice = 0`
  have oldFalse : (TradeOp23.row t.c t.maker.key o).oldPrice = false := by
    cases ho' : (TradeOp23.row t.c t.maker.key o).oldPrice
    · rfl
    · simp [MatcherAsk.asRow, ho'] at hOldPrice
  have liveMkt : (marketAt t.c o.market).status = STATUS_ACTIVE ∧ Young t.c (marketAt t.c o.market) :=
    Decidable.not_not.mp (of_decide_eq_false oldFalse)
  -- Side alignment
  have takerBuysEq : ((TradeOp23.row t.c t.maker.key o).asRow.takerBuys ≠ 0) ↔ o.flag2 = true := by
    cases flag : o.flag2 <;> simp [MatcherAsk.asRow, TradeOp23.row, flag]
  have rBuysBuyer : ((view t.ctx.old.data).order i).buys ≠ 0 ↔ f.buyer = t.maker.key := by
    rw [← hBuys]
    cases flag : o.flag2
    · have : ¬ ((TradeOp23.row t.c t.maker.key o).asRow.takerBuys ≠ 0) := by
        simp [takerBuysEq, flag]
      constructor
      · intro _; simp [f, flag]
      · intro _; exact Classical.byContradiction fun hc => hOppSide (propext (iff_of_false hc this))
    · have : (TradeOp23.row t.c t.maker.key o).asRow.takerBuys ≠ 0 := by
        simp [takerBuysEq, flag]
      constructor
      · intro hb; exact absurd (propext (iff_of_true hb this)) hOppSide
      · intro hbm; simp [f, flag] at hbm; exact absurd hbm two
  have rSellsSeller : ((view t.ctx.old.data).order i).buys = 0 ↔ f.seller = t.maker.key := by
    cases flag : o.flag2
    · have : f.seller ≠ t.maker.key := by simp [f, flag]; exact two
      have : f.buyer = t.maker.key := by simp [f, flag]
      have hb : ((view t.ctx.old.data).order i).buys ≠ 0 := rBuysBuyer.mpr ‹_›
      exact iff_of_false hb ‹_›
    · have hS : f.seller = t.maker.key := by simp [f, flag]
      have hNotB : f.buyer ≠ t.maker.key := by simp [f, flag]; exact two
      have hNotBuys : ¬ (((view t.ctx.old.data).order i).buys ≠ 0) := fun h => hNotB (rBuysBuyer.mp h)
      exact iff_of_true (Classical.not_not.mp hNotBuys) hS
  -- Quantity bound
  have qtyLeSk : ((view t.ctx.new.data).quote j).qty ≤ (s_k i).remaining := by
    rw [qtyEq]
    refine UInt64.le_trans (b := mostFor (s_k i) (TradeOp23.row t.c t.maker.key o).asRow) ?_
      (mostFor_le_remaining (s_k i) _)
    show (if _ ≤ _ then _ else _) ≤ _
    split
    · assumption
    · exact UInt64.le_refl _
  have qtyLeOld : f.qty ≤ ((view t.ctx.old.data).order i).remaining.toNat := by
    rw [fQtyEq]
    exact UInt64.le_iff_toNat_le.mp (UInt64.le_trans qtyLeSk hRem)
  -- Price bounds
  have fFarEq : f.far t.c = (((view t.ctx.new.data).quote j).price.toNat - (marketAt t.c o.market).markPrice.toNat) +
      ((marketAt t.c o.market).markPrice.toNat - ((view t.ctx.new.data).quote j).price.toNat) := by
    unfold Fill.far; rw [fPriceEq, fMarkEq]
  refine ⟨i, {
    slotLt := iLt
    active := liveMkt.1
    young := liveMkt.2
    orderActive := hActive skActive
    orderMarket := by rw [← hMarket]; exact skMarket.trans aMarketEq
    makerBuys := rBuysBuyer
    makerSells := rSellsSeller
    qtyPos := by rw [fQtyEq]; exact UInt64.pos_iff_ne_zero.mpr qtyNz
    qtyLe := qtyLeOld
    pricePos := by rw [fPriceEq]; exact hPricePos
    priceLe := by rw [fPriceEq]; exact hPriceMax
    inBand := by rw [fFarEq]; exact hInBand
    limitBound := fun limited => by
      dsimp only
      have limSk : (s_k i).limit ≠ 0 := by rwa [← hLimit] at limited
      have pw := LimitBook.Proofs.price_within t.c.slot (s_k i) _ _ _ hPricePos hPrice limSk
      rw [← hLimit]
      change if f.seller = t.maker.key then (s_k i).limit.toNat ≤ f.price else f.price ≤ (s_k i).limit.toNat
      rw [fPriceEq]
      by_cases isS : f.seller = t.maker.key
      · rw [ite_eq_left isS]
        have skNotBuy : ¬ (s_k i).buys ≠ 0 := by
          rw [hBuys, rSellsSeller.mpr isS]; decide
        rwa [ite_eq_right skNotBuy] at pw
      · rw [ite_eq_right isS]
        have skBuy : (s_k i).buys ≠ 0 := by
          rw [hBuys]
          exact fun z => isS (rSellsSeller.mp z)
        rwa [ite_eq_left skBuy] at pw
    marketBound := fun noLimit => by
      dsimp only
      have limSk : (s_k i).limit = 0 := by rwa [← hLimit] at noLimit
      have mp := LimitBook.Proofs.marketOrderPrice t.c.slot (s_k i) _ _ markPos hcan limSk
      rw [← hKind, ← hParam]
      change if (s_k i).kind = STOP ∨ (s_k i).kind = TAKE then
          f.far t.c ≤ min (bps (marketAt t.c o.market).markPrice (s_k i).param)
            (bps (marketAt t.c o.market).markPrice ((marketAt t.c o.market).imBps - (marketAt t.c o.market).mmBps))
        else f.price = f.mark t.c
      have fFarMp : f.far t.c =
          (((view t.ctx.new.data).quote j).price.toNat - (TradeOp23.row t.c t.maker.key o).asRow.mark.toNat) +
          ((TradeOp23.row t.c t.maker.key o).asRow.mark.toNat - ((view t.ctx.new.data).quote j).price.toNat) := by
        unfold Fill.far; rw [fPriceEq, fMarkEq, aMarkEq]
      by_cases isST : (s_k i).kind = STOP ∨ (s_k i).kind = TAKE
      · simp only [isST, ↓reduceIte]
        have hBand : f.far t.c ≤ bps (marketAt t.c o.market).markPrice
            ((marketAt t.c o.market).imBps - (marketAt t.c o.market).mmBps) := by
          rw [fFarEq]; exact mp.1
        have hSlip : f.far t.c ≤ bps (marketAt t.c o.market).markPrice (s_k i).param := by
          rw [fFarMp, ← aMarkEq]; simpa [isST] using mp.2
        exact Nat.le_min.mpr ⟨hSlip, hBand⟩
      · simp only [isST, ↓reduceIte]
        have hZero : f.far t.c = 0 := by
          rw [fFarMp]; simpa [isST] using mp.2
        unfold Fill.far at hZero
        omega
  }⟩

theorem makerOrderAndMarketBounds : MakerOrderAndMarketBounds := by
  intro t happened deployed f mem
  obtain ⟨i, m⟩ := match_fill t happened deployed f mem
  exact ⟨m.active, m.young, i, m.slotLt, m.orderActive, m.orderMarket, m.makerBuys, m.makerSells,
    m.qtyPos, m.qtyLe, m.pricePos, m.priceLe, m.inBand, m.limitBound, m.marketBound⟩

theorem makerCostBoundedByFee : MakerCostBoundedByFee := by
  intro t happened deployed f mem
  obtain ⟨i, m⟩ := match_fill t happened deployed f mem
  refine ⟨i, m.slotLt, m.orderActive, m.orderMarket, m.qtyLe, fun limited => ?_, fun noLimit => ?_⟩
  · have lPos : 0 < ((view t.ctx.old.data).order i).limit.toNat :=
      Nat.pos_of_ne_zero fun z => limited (UInt64.toNat_inj.mp z)
    have limB := m.limitBound limited
    have good : if t.maker.key = f.buyer then f.price ≤ ((view t.ctx.old.data).order i).limit.toNat
        else ((view t.ctx.old.data).order i).limit.toNat ≤ f.price := by
      by_cases isB : t.maker.key = f.buyer
      · rw [ite_eq_left isB]
        have notS : f.seller ≠ t.maker.key := fun hs => by
          have := m.makerSells.mpr hs
          have := m.makerBuys.mpr isB.symm
          contradiction
        rwa [ite_eq_right notS] at limB
      · rw [ite_eq_right isB]
        have isS : f.seller = t.maker.key := by
          by_cases h : f.seller = t.maker.key
          · exact h
          · have hb : ¬ (((view t.ctx.old.data).order i).buys ≠ 0) := fun h' => isB (m.makerBuys.mp h').symm
            have hs : ((view t.ctx.old.data).order i).buys ≠ 0 := fun h' => h (m.makerSells.mp h')
            exact absurd hs hb
        rwa [ite_eq_left isS] at limB
    exact cost_le_limitDiff_add_fee f t.c t.maker.key _ m.pricePos lPos good
  · have mb := m.marketBound noLimit
    by_cases hST : ((view t.ctx.old.data).order i).kind = STOP ∨ ((view t.ctx.old.data).order i).kind = TAKE
    · simp only [hST, ↓reduceIte] at mb ⊢
      exact cost_le_cap_add_fee f t.c t.maker.key _ m.pricePos mb
    · simp only [hST, ↓reduceIte] at mb ⊢
      exact cost_le_fee_at_mark f t.c t.maker.key mb

theorem aggregateFillWithinOrderRemaining : AggregateFillWithinOrderRemaining := by
  intro t happened deployed
  obtain ⟨-, -, -, slot, hAttr, hSum⟩ := call_to_answers t happened deployed
  have flen : t.fills.length = t.orders.length := by
    change (TradeOp23.fillsAt t.taker.key t.maker.key t.orders t.ctx.new.data).length = t.orders.length
    unfold TradeOp23.fillsAt
    rw [List.length_map, List.length_zipIdx]
  exact ⟨slot, fun j hj => hAttr j (flen ▸ hj), fun i hi => by rw [flen]; exact hSum i hi⟩

theorem cutSidePositionSlackAtMostOne : CutSidePositionSlackAtMostOne := by
  intro t happened _deployed f mem
  obtain ⟨ok, sane⟩ := happened
  obtain ⟨accounts, -, -⟩ := Percolator.Core.Proofs.TradeWithMatcherPage.onlyIf t ⟨ok, sane⟩
  have two : t.taker.key ≠ t.maker.key := accounts.1
  obtain ⟨sentences, -, -⟩ := Percolator.Core.Proofs.TradeWithMatcherPage.whatItDoes t ⟨ok, sane⟩
  have posMove := sentences.2.1 f mem
  obtain ⟨slackB, slackS, hB, hS, absB, absS, hUncut⟩ := posMove
  change f ∈ TradeOp23.fillsAt t.taker.key t.maker.key t.orders t.ctx.new.data at mem
  obtain ⟨⟨o, j⟩, -, rfl⟩ := List.mem_map.mp mem
  by_cases buys : o.flag2 = true
  · have isS : (if o.flag2 then t.maker.key else t.taker.key) = t.maker.key := ite_eq_left buys
    have notB : (if o.flag2 then t.taker.key else t.maker.key) ≠ t.maker.key := by rw [ite_eq_left buys]; exact two
    refine ⟨slackS, ?_, absS, fun u => (hUncut u).2⟩
    dsimp only at hS ⊢
    rw [isS] at hS
    rw [ite_eq_right notB]
    exact hS
  · have isB : (if o.flag2 then t.taker.key else t.maker.key) = t.maker.key := ite_eq_right buys
    refine ⟨slackB, ?_, absB, fun u => (hUncut u).1⟩
    dsimp only at hB ⊢
    rw [isB] at hB
    rw [ite_eq_left isB]
    exact hB

end Percolator.Core.Proofs.LimitBookIsSafe
