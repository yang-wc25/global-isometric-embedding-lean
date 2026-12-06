# TB10.N02.J6c: the actual original leaf product — phase one

Claim: [Issue #1, comment 7462140899](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462140899).

This extends the existing N02 local graph with **one anonymous integration check**, adding no public declaration or definition. The only new planned Lean path is `CriticalEmbedding/ThirdBatch10/IntegerCarrierTreeCheck.lean`. The original N02 producer, its frozen 899-byte signature, and the first two anonymous consumers remain unchanged. No new common ledger, dependency pin, branch, team, descendant or scheduled task is introduced.

## Exact anonymous interface

The no-body specification in `interfaces/N02Tree.lean.txt` is 992 bytes, Git blob `0335237ba0641a6d9164b1c9d8e3bb618598a8a4`, SHA-256 `647f1cc25db2d0f53fccba8b021ad090d531e4d102f57387a2ef26329c69ac5a`.

```lean
import CriticalEmbedding.ThirdBatch10.IntegerCarrierJets

open scoped BigOperators

namespace CriticalEmbedding.ThirdBatch10

example {Occ : Type*} {Label : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Occ →₀ ℤ) (label : Occ → Label) (φ : Label → E → ℝ) (wavelength : Label → ℝ)
    {w H : ℝ} (hw : 0 < w) (hH : 0 ≤ H) (k : ℕ) (x : E)
    (hp : (∑ i ∈ p.support, |(p i : ℝ)|) ≤ 4) :
    let m : Label →₀ ℤ := p.mapDomain label
    (∀ l ∈ m.support, w ≤ wavelength l) →
    (∀ l ∈ m.support, ContDiffAt ℝ (k + 1 : ℕ) (φ l) x) →
    (∀ l ∈ m.support, ‖iteratedFDeriv ℝ (k + 1) (φ l) x‖ ≤ H) →
    let a : E → ℂ := fun y => ∏ i ∈ p.support,
      Complex.exp (Complex.I * ((φ (label i) y / wavelength (label i) : ℝ) : ℂ)) ^ (p i)
    ‖iteratedFDeriv ℝ k
      (fun y => (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y) x‖ ≤ 4 * H

end CriticalEmbedding.ThirdBatch10
```

The left-hand side differentiates the **original occurrence-indexed product**. The net integer label is computed as the exact `p.mapDomain label`, not accepted as an unidentified input. The source budget is over the original occurrences. All three phase/wavelength/jet assumptions are restricted to the net support. Labels may repeat, and fully canceled labels need not be smooth or have wavelengths bounded below by w.

## Fine dependency graph

| Node | Obligation | Direct reuse |
| --- | --- | --- |
| T1 | Identify the original product and the net product as complete functions | Finsupp.prod_mapDomain_index, zpow_zero, zpow_add₀, Complex.exp_ne_zero |
| T2 | Identify that same net product with N02's literal summed exponential | T1; Complex.exp_int_mul, Complex.exp_sum, real-to-complex ring operations |
| T3 | Prove the computed net integer ℓ¹ budget does not exceed the original occurrence budget | Finsupp.sum_mapDomain_index for a genuinely additive signed functional; finite-sum order |
| T4 | Apply N02 to that same function, then derive 4H from the true surviving phase jets | T2, T3, N02's weighted bound, positive surviving wavelength ratios, H≥0 |
| T5 | Compile the anonymous proof, replay its actual body under a private query name, and query transitive axioms | T4 and actual native success of the unchanged N02 producer |

T1 and T3 are independent; T2 depends on T1; T4 depends on T2, T3 and N02. For T3 fix `σ l = if 0 ≤ (m l : ℝ) then 1 else -1`. The functional `n ↦ σ l * (n : ℝ)` preserves zero and addition for each fixed label. The existing mapDomain sum theorem therefore rewrites the net sum of absolute values as the original sum of signed values, each at most the corresponding original absolute value. It does not incorrectly treat absolute value itself as additive.

The source-level plan is preserved in `reviews/carrier-tree-plan.md`; the proof role's separate API analysis is `reviews/carrier-tree-proof-review.md`. The independent review is `reviews/carrier-tree-independent.md`. All three roles reviewed the exact header and graph before any new proof body.

## Why this is an actual integration check

The earlier two anonymous N02 consumers begin with a supplied net Finsupp m. This check begins with the original occurrences and computes m. Multiplicative cancellation is established globally as a function before taking any derivative, so no regularity of canceled factors is introduced. It would be invalid to differentiate all original factors separately under the weaker, surviving-label-only hypotheses here.

An empty occurrence support and a nonempty product that cancels completely both give the constant carrier 1. H≥0 remains necessary for the uniform 4H conclusion in those cases. The three type universes are independent; E is an arbitrary real normed space, with no completeness, finite-dimensionality, or nonzero-dimension premise. The integer coefficients retain their signs and multiplicities. Lean's total real division covers an irrelevant zero wavelength at a canceled label; the manuscript's actual physical wavelengths are positive.

There are no new public algebra wrappers. The pinned Mathlib public-import closure of IntegerCarrierJets already provides `Data.Finsupp.Basic`, the product and sum mapDomain identities, and `zpow_add₀`. The original anonymous examples are not invoked by an invented public name. The proof consumes the unique public N02 theorem and existing library facts directly.

## Ownership and manuscript correspondence

The fixed manuscript is `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, especially lines 2801–2807, 2832–2844, 2896–2909, 2931–2934 and 3132–3136.

Original #8 still supplies the actual tree, occurrence enumeration, physical label identity, same complete scalar phase and wavelength at every occurrence of a label, actual chart pullback and chirp, chosen samples, phase jet budgets, symbols and guards. Canceling a carrier factor does not erase the ancestor envelope or its support. B03 retains finite-group neutral projection; this example uses exact integers throughout. No actual physical construction or main-theorem statement is replaced by this generic integration check.

## Phase-one and validation status

At this publication the new TreeCheck has **zero proof bodies and zero native results**. It may be implemented only after root publishes this packet and fully reads it back. It may be accepted only after the actual N02 producer and its own proof pass native checking and actual `#print axioms`, with only standard Lean axioms. Root continues to coordinate the original three roles: reuse writes this anonymous consumer, proof develops the existing producer and checks the algebraic bridge, and independent audit reviews the real source/query.

The existing N02 first native attempt remains a separate frozen operation. Its initial mathematical/API review is not a build result; a known finite-order API adaptation has been prepared without changing its frozen inputs. This stage does not assert that N02, Q03.01, Q02.04 or Theorem 1 is closed.

`verification/CARRIER_TREE_PHASE1_PREFLIGHT.json` records the exact reviewed main/claim snapshot. At final publication root again checks the then-current main and owned subtree, uses that actual parent as expected SHA with force=false, and reads every changed file fully. The eventual parent and commit identity are recorded by Git and subsequent publication receipts.

The previous `CARRIER_PHASE1_MANIFEST.json` describes the immutable 6463e385 phase-one packet; `MANIFEST.json` describes the immutable 0c08d07a first source packet. Their historical hashes are not presented as hashes of later README/BLUEPRINT/subgraph revisions. `CARRIER_TREE_PHASE1_MANIFEST.json` lists only this extension's additions and changes. This packet also preserves the completed f2a3f777 seven-file readback and its separate two-file independent review. No earlier raw receipt or Lean proof source is changed. The public DAG remains unfrozen and Theorem 1 remains OPEN.
