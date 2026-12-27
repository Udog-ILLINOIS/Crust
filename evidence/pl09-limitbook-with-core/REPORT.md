# PL-09 — Core + LimitBook `LimitBookWithCore` maker bounds

**Slot:** PL-09 (`Solizardking/Crust#755`, 0.25 SOL, deadline 2027-01-06)
**Status note:** Activation requested in [#755#issuecomment-8108360264](https://github.com/Solizardking/Crust/issues/755#issuecomment-8108360264). Prepared offline on fork `Udog-ILLINOIS/Crust`; **PR to be opened only upon explicit maintainer activation** (no reward claimed for unactivated work).
**Contributor:** Ewan McPhilliamy (`@Udog-ILLINOIS`)
**License:** Apache-2.0 (matching both `Solizardking/Crust` and `aeyakovenko/percolator-lean`)
**Evidence class:** Proof-only Lean 4 theorems verified against pinned upstream source (`lean_theorem`). No runtime replay, no live market, no wallet/keys/signing/transactions, no deployment.

## 4-Stage Status

| Stage | Status | Notes |
| :--- | :--- | :--- |
| Build (`lake build --wfail Percolator`) | **passed** | `Build completed successfully (2697 jobs).` (exit 0, 0 errors, 0 warnings) |
| Runtime replay (LiteSVM/Agave) | **not run** | Out of scope (proof-only bounty) |
| Scoped proof (`scripts/AxiomAudit.lean`) | **passed** | `67981 declarations rest on [Quot.sound, Classical.choice, propext] only`; `0 of 503 sentences on the Audit pages have no proof`; `0 of 0 sentences with parameters have no proof` (exit 0) |
| Deployment | **not run** | Out of scope (offline proof-only work) |

## Pinned Revisions & Environment

- **Crust base commit:** `7dad677f1cb1413347626eeffc96ec9c0990ec11` (`Solizardking/Crust` `main`)
- **Upstream `aeyakovenko/percolator-lean` pin:** `8504f03c9fceba94c1f2bf6dcb0d2b74b3236329` (read-only; no issues, PRs, or comments opened upstream)
- **`lean-svm` dependency pin (from `lake-manifest.json`):** `f2dc7945dbd2af8a30c18a4a1fa6e33911d49995`
- **Upstream `programs.json` SHA-256 (unchanged):** `d67de59879312d88669f039859200fbfdea3c43514dccfc99293c259076dd456`
- **Lean toolchain (`lean-toolchain`):** `leanprover/lean4:v4.36.0` (`arm64-apple-darwin24.6.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release)
- **Host OS:** `Darwin 27.0.0 RELEASE_ARM64_T8142 arm64`
- **Python:** `3.14.6`

## Scope & Deliverables

Companion sibling of `Percolator/Matchers/Audit/PropAmmWithCore.lean` for `LimitBook`, addressing the maker-bounds half of `aeyakovenko/percolator-lean#465`.

Files touched in `pl09-limitbook-with-core.patch` (3 files total; zero edits to `programs.json` or any Core/matcher implementation):

1. `Percolator/Matchers/Audit/LimitBookWithCore.lean` — audit promise page (parameterless `Prop` sentences in `namespace Percolator.LimitBook.Audit.WithCore`, plus `limitPriceDiff` helper).
2. `Percolator/Core/Proofs/LimitBookIsSafe.lean` — unconditional proofs reusing `MakerIsSafe.core_call`, `MakerIsSafe.deployed_ran`, `LimitBook.Proofs.quote_both`, `LimitBook.Proofs.answer_takes`, `LimitBook.Proofs.price_within`, `LimitBook.Proofs.marketOrderPrice`, `LimitBook.Proofs.limitAndSize`, and `TradeWithMatcherPage.whatItDoes`.
3. `Percolator.lean` — adds 2 import lines (`+2 / -0`):
   - `import Percolator.Matchers.Audit.LimitBookWithCore`
   - `import Percolator.Core.Proofs.LimitBookIsSafe`

### Proved Theorems (all unconditional, zero `sorry`/`admit`, standard axioms only)

1. **`makerOrderAndMarketBounds : MakerOrderAndMarketBounds`**
   Over every successful Core Op 23 (`TradeOp23.Call`) with `Deployed t.matcher.key LimitBook.entry t.cpi t.linked`, for every fill `f ∈ t.fills`:
   - `(f.m t.c).status = STATUS_ACTIVE ∧ Young t.c (f.m t.c)` (no fills on stale or winding-down markets);
   - there exists an active order slot `i < 8` in `t.ctx.old.data` matching the fill's market and maker side;
   - `0 < f.qty ∧ f.qty ≤ r.remaining.toNat` (using `Shrinks` monotonicity across earlier rows in the same call);
   - `0 < f.price ∧ f.price ≤ MAX_PRICE.toNat ∧ f.far t.c ≤ bps (f.m t.c).markPrice ((f.m t.c).imBps - (f.m t.c).mmBps)`;
   - if `r.limit ≠ 0`, `f.price` is at least as good as `r.limit` (`r.limit.toNat ≤ f.price` when maker sells; `f.price ≤ r.limit.toNat` when maker buys);
   - if `r.limit = 0`, `STOP`/`TAKE` fills stay within `min (bps mark r.param) band`, and `TRAILING`/`TWAP` fills execute at the exact `mark`.
2. **`makerCostBoundedByFee : MakerCostBoundedByFee`**
   Relative to `r.limit` (via `limitPriceDiff`, using the exact `Fill.priceDiff` formula), `f.cost t.c t.maker.key ≤ limitPriceDiff f t.c t.maker.key r.limit.toNat + f.fee t.c t.maker.key` when `r.limit ≠ 0` (zero extra slack in `Fill.cost`). When `r.limit = 0`, `STOP`/`TAKE` fills satisfy `f.cost ≤ divUp (f.qty * min (bps mark r.param) band) POS_SCALE + f.fee`, and `TRAILING`/`TWAP` fills satisfy `f.cost ≤ f.fee`.
3. **`aggregateFillWithinOrderRemaining : AggregateFillWithinOrderRemaining`**
   Lifts `LimitBook.Audit.LimitAndSize` through Core Op 23: across all fills of one call together, each fill maps to an active order slot `slot j < 8` respecting its limit, and the summed fill quantities taken from each slot plus its remaining quantity after the call is at most its remaining quantity before.
4. **`cutSidePositionSlackAtMostOne : CutSidePositionSlackAtMostOne`**
   Lifts `Trade.PositionsMove` through Core Op 23: for every fill, the maker's position changes by `±f.qty + slack` with `slack.natAbs ≤ 1`, and `slack = 0` whenever `f.Uncut t.c` (no liquidation has cut the market).

## Explicitly NOT COVERED

- **Taker limit privacy (`MatcherBlindToTakerLimit`) is explicitly out of scope and NOT covered.** That half waits on upstream `aeyakovenko/percolator-lean#463` (authenticating Core to `LimitBook` without forwarding `Sysvar1nstructions`).
- `Sysvar1nstructions` authenticity (`lean-svm#197`): these theorems rely on Core's `TradeOp23` call contract (`TradeWithMatcherDone.done_call`) and `Deployed`.
- Multi-transaction state evolution across calls without the maker's signature (see `LimitBook.Audit.NeverBeyondSize`).
- External same-slot oracle price deviation for limit-less `STOP`/`TAKE`/`TRAILING`/`TWAP` orders (they execute relative to `markPrice`).
- Runtime replay in LiteSVM/Agave, economic assumptions, and live market behavior.

## Reproduction Commands & Exact Outputs

```sh
git clone https://github.com/aeyakovenko/percolator-lean.git
cd percolator-lean
git checkout 8504f03c9fceba94c1f2bf6dcb0d2b74b3236329
git apply /path/to/pl09-limitbook-with-core.patch

lake build --wfail Percolator
# -> Build completed successfully (2697 jobs). (exit 0)

lake env lean -DwarningAsError=true scripts/AxiomAudit.lean
# -> 67981 declarations rest on [Quot.sound, Classical.choice, propext] only
# -> 0 of 503 sentences on the Audit pages have no proof
# -> 0 of 0 sentences with parameters have no proof
# (exit 0)
```

Explicit `#print axioms` output:

```text
'Percolator.Core.Proofs.LimitBookIsSafe.makerOrderAndMarketBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Percolator.Core.Proofs.LimitBookIsSafe.makerCostBoundedByFee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Percolator.Core.Proofs.LimitBookIsSafe.aggregateFillWithinOrderRemaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Percolator.Core.Proofs.LimitBookIsSafe.cutSidePositionSlackAtMostOne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Evidence checker & negative controls (`python3 check_pl09.py --percolator-dir <dir> --check-sums`):
- 12/12 checks passed (`lean_no_sorry_admit_axiom`, `audit_sentences_present`, `proof_theorems_present`, `not_covered_privacy_disclosed`, `patch_scope_exact`, `patch_matches_standalone_audit`, `patch_matches_standalone_proof`, `percolator_lean_imports_only`, `negctl_rejects_sorry`, `negctl_rejects_axiom`, `negctl_rejects_programs_json`, `programs_json_sha256_unchanged`), plus `sha256sums_ok`.
- Clean detached `git worktree` check at `8504f03c`: `git apply --check pl09-limitbook-with-core.patch` succeeded cleanly.

## AI-Assistance Disclosure

Prepared with AI coding assistance (Gemini / Antigravity). All Lean builds (`lake build --wfail Percolator`), axiom audits (`scripts/AxiomAudit.lean` and `#print axioms`), clean-worktree `git apply --check`, `programs.json` SHA-256 verification, `check_pl09.py` negative controls, and `SHA256SUMS` checks were executed locally on `leanprover/lean4:v4.36.0` (Apple Silicon arm64) in this session. No independent external human review has occurred yet; independent maintainer review is expected before acceptance.

Signed-off-by: Ewan McPhilliamy <187222119+Udog-ILLINOIS@users.noreply.github.com>
