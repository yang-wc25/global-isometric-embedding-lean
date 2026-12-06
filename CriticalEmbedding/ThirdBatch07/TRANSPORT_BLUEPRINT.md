# C07.H7Cross.R1–R2: transported vector residual in the actual terminal map

This refines the existing C07.H7Cross claim at Issue #1 comment 7460549958, exclusively within `CriticalEmbedding/ThirdBatch07/`. The two new leaves concern the actual vector residual in TeX 2067–2070 and its main/strong interaction in 2124–2141. All three original direct agents reviewed the exact statements before implementation. At freeze, no proof body exists for these two leaves.

Root and independent review checked latest main `49a027ffa94a282ffe89fb7d72fb12d05785ea1e`, the complete 74-file all-added delta after d168aac7, the initial 601 Issue comments and all 35 comments since 2026-12-06T16:01:53Z (one boundary duplicate). The delta does not alter any previous source or dependency pin. The new claims contain no corresponding mathematical producer. ThirdBatch09 uses the short names V1/V2 for unrelated L04 velocity/sequence statements; our registered names here are **C07.H7Cross.R1** and **C07.H7Cross.R2**. No previous owner or global geometric task is transferred.

The only new proof module is `CriticalEmbedding/ThirdBatch07/TransportedResidualGram.lean`, namespace `CriticalEmbedding.ThirdBatch07.TransportedResidualGram`. Checks and validation remain within the same prefix. This file and its exact interfaces are published and read back before the proof bodies are implemented.

Let D, V be the same Euclidean tangent and ambient spaces as C07, and F = EuclideanSpace ℝ (Fin d) a fixed Euclidean model for the residual fiber of one genuine local trivialization. An arbitrary orthonormal basis `e : OrthonormalBasis (Fin d) ℝ F` permits attachment to the chosen trivialization. The common transported inclusion `T : D → F →L[ℝ] V` can come from the actual isometric injection; only its linearity is needed in the calculation. R_i is a vector profile evaluated on the actual native chart, m_i is its actual slow mask. No frame in the global residual bundle is postulated.

## Frozen public signatures

```lean
import CriticalEmbedding.ThirdBatch07.MixedGramTensor

noncomputable section
open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NormalStrain
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram CriticalEmbedding.ThirdBatch07.MixedGramTensor

namespace CriticalEmbedding.ThirdBatch07.TransportedResidualGram
variable {n N d : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "F" => EuclideanSpace ℝ (Fin d)

theorem masked_transport_packet_eq
    (s : Finset ι) (e : OrthonormalBasis (Fin d) ℝ F) (T : D → F →L[ℝ] V)
    (m : ι → D → ℝ) (R : ι → D → F) :
    (fun x => ∑ i ∈ s, m i x • T x (R i x)) =
      packetPosition (s ×ˢ (Finset.univ : Finset (Fin d)))
        (fun ik x => m ik.1 x * inner ℝ (e ik.2) (R ik.1 x))
        (fun ik x => T x (e ik.2))

theorem masked_transport_cross_divided_tensor_jets
    (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (s : Finset ι) (z : Finset κ) (e : OrthonormalBasis (Fin d) ℝ F)
    (T : D → F →L[ℝ] V) (m : ι → D → ℝ) (R : ι → D → F)
    (b : κ → D → ℝ) (W : κ → D → V) (M H : ι → ℝ) (B Q : κ → ℝ)
    (P μ C t : ℝ) (hμ : μ ≠ 0) (hC : 0 < C) (ht : 0 ≤ t)
    (hm : ∀ i ∈ s, JetBudget (J+1) nativeScale O S (m i) (M i))
    (hR : ∀ i ∈ s, JetBudget (J+1) nativeScale O S (R i) (H i))
    (hT : ContDiffOn ℝ (J+1 : ℕ) T O) (bT : WeightedJetBound J nativeScale S T P)
    (dT : positiveJets J S T (t*P))
    (hb : ∀ j ∈ z, JetBudget (J+1) nativeScale O S (b j) (B j))
    (hW : ∀ j ∈ z, ContDiffOn ℝ (J+1 : ℕ) (W j) O)
    (bW : ∀ j ∈ z, WeightedJetBound J nativeScale S (W j) (Q j))
    (dW : ∀ j ∈ z, positiveJets J S (W j) (t*Q j))
    (horth : ∀ x ∈ O, ∀ i ∈ s, ∀ j ∈ z,
      x ∈ tsupport (m i) → x ∈ tsupport (b j) →
      ∀ u : F, inner ℝ (T x u) (W j x) = 0) :
    let main := μ • (fun x => ∑ i ∈ s, m i x • T x (R i x))
    let donor := (μ / (2*C)) • packetPosition z b W
    JetBudget J nativeScale O S
      (fun x => (μ^2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ (main + donor) x) -
         nativeChartGramForm (fderiv ℝ main x) -
         nativeChartGramForm (fderiv ℝ donor x)))
      ((((2 : ℝ)^J)^3 * (d : ℝ) *
        (∑ i ∈ s, ((2 : ℝ)^(J+1) * M i * H i) * P) *
        (∑ j ∈ z, B j * Q j) * (2*t + t^2)) / C)
```

The second result only concerns the residual part of the main position. Its exact true maps include all vector harmonics inside R_i. Masters, or the complete sum with them, consume their own already-available scalar columns. No orthogonality is assumed among residual labels. Orthogonality to a true donor on the mask support is the range statement supplied by the actual normal splitting. The fixed local model has dimension d, and this basis-based application explicitly pays the factor d. A dimension-free assertion would require an operator-valued proof.

## Fine dependency refinement and overlap

* The original `OrthonormalBasis.sum_repr'` (pinned Mathlib `Analysis/InnerProductSpace/PiL2.lean:479`), linearity of T x, `Finset.sum_product` and `tsupport_mul_subset_left` (Mathlib `Topology/Algebra/Support.lean:124`) give the actual common map identity and local support transfer.
* Each projected true vector coefficient uses the norm-one functional `innerSL ℝ (e k)`, `OrthonormalBasis.norm_eq_one`, and `ContinuousLinearMap.norm_iteratedFDeriv_comp_left`. Use `JetBudget.smul` only for the real mask–coefficient product, costing one factor 2^(J+1). These are raw vector budgets, without assuming estimates for projected scalar coefficients.
* The old transported column T(x)(e k) has C^(J+1) regularity (fixed evaluation). Its order-0…J and positive order-1…J+1 estimates follow from the operator-valued input budgets at the same point and `norm_iteratedFDeriv_clm_apply_const` (Mathlib `Analysis/Calculus/ContDiff/Bounds.lean:567`). For actual width-pulled fields the small factor is available from `NativeCircleJets.previous_width_positiveJets`. Do not introduce a bound on any derivative of the final mixed Gram.
* T4 is applied once to the whole product-index packet and the original donors. `d=0`, empty finite sets and grade zero follow from the same type and finite sums. `tsupport_mul_subset_left` uses the true mask as the left scalar factor, ensuring the original open-buffer orthogonality hypothesis suffices.
* Original Installation's `ElectedHarmonics`, `FourierMeanDebit`, and `TerminalHaar` handle Fourier separation and means. The terminal tangent and donor self-Gram modules handle other interactions. The cached 601+ coordination entries and tree lacked a registered packet which rewrites an arbitrary actual transported vector residual and gives this T4 budget from unprojected vector and transport inputs. The refreshed 35-comment delta and 74 added paths at 49a027 were checked by root, reuse, and independent audit before this freeze. A global local-frame atlas and its common uniform prices, isometric normal transport and the actual election stay with their existing owners.

## Independent review and remaining obligations

The mathematical review accepts exactly the displayed local maps and full tensor bound. The common operator T need only be linear at each point for this identity and estimate; in the paper it must be supplied by the genuine chosen local residual trivialization. The range orthogonality hypothesis is a real geometric input and is not derived for arbitrary T. It is imposed only where both original masks are supported. No Gram estimate is a hypothesis. The cost pays both the one scalar mask-product factor and all d basis columns. The zero-dimensional fiber and empty row sets are retained.

Root will explicitly build this module, print complete public types and kernel axiom dependencies, and have the independent reviewer consume the full frozen signatures. These checks have not yet run. A completed local estimate does not prove the existence of the required actual elected fields, their uniform global budgets, the full H7 package, or Theorem 1. The three original agents continue under the same ownership and common build lock.
