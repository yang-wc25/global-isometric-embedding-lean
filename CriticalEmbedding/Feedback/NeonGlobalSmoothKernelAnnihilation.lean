import CriticalEmbedding.Endpoint.MeanKernelCompatibility
import CriticalEmbedding.Foundations.Phase1.KernelUniform

/-!
# Global $C^\infty$ Moving-Kernel Gram Annihilation for `NormalMeanChart`

Constructs globally smooth ($C^\infty$) signed coefficients `c : Fin N → X → ℝ` on an ENTIRE
`NormalMeanChart` domain `D.domain` — **without** choosing local moving bases of `(D.row z).ker`
and **without** chart gluing — by inverting the fixed-space Gram operator

```
kernelGramOperator A B G : S →L[ℝ] S
  := (id - projK) + ∑ a : Fin N, ((G a).comp projK).smulRight (projK (A.symm (G a)))
```

where `projK = metricKernelProjection A B : S →L[ℝ] S` is the canonical metric-orthogonal projection
onto `B.ker`.

Main proved results (all modular, zero extra axioms, lightweight imports):
1. **Pointwise algebra (`kernelGramOperator_injective`, `kernelGramOperator_isInvertible`,
   `smoothKernelPot_mem_ker`, `smoothKernelCoeff_annihilates`, `smoothKernelCoeff_zero`,
   `smoothKernelCoeff_l2_bound`)**:
   Whenever `G : Fin N → StrongDual ℝ S` separates points of `B.ker`
   (`∀ q ∈ B.ker, (∀ a, G a q = 0) → q = 0`), `kernelGramOperator A B G` is invertible on ALL
   of `S`, `smoothKernelPot A B G φ ∈ B.ker`, the shifted covector
   `φ - ∑ a, smoothKernelCoeff A B G φ a • G a` identically annihilates `B.ker`, vanishes
   whenever `φ = 0`, and satisfies the exact minimum-`ℓ²`-norm quantitative bound
   `√(∑ a, (c a) ^ 2) ≤ ‖φ‖ / μ` and `∀ a, |c a| ≤ ‖φ‖ / μ` under coercivity floor `μ > 0`.
2. **Global $C^\infty$ smoothness (`contDiffOn_kernelGramOperator`,
   `contDiffOn_kernelGramOperator_inverse`, `contDiffOn_smoothKernelCoeff`)**:
   On ANY parameter domain `s : Set X`, `z ↦ (kernelGramOperator (A z) (B z) (fun a ↦ G a z)).inverse`
   and every coefficient `z ↦ smoothKernelCoeff (A z) (B z) (fun a ↦ G a z) (φ z) a` are
   `ContDiffOn ℝ ∞` on ALL of `s`.
3. **Direct `NormalMeanChart` + global `NormalMeanReading.active` closure
   (`smoothKernelAnnihilatedChart`, `exists_smooth_annihilating_normalMeanReading`)**:
   Given ANY `D : NormalMeanChart S k F e σ`, ANY smooth covector family
   `G : Fin N → X → StrongDual ℝ S` spanning `(D.row z).ker` on `D.domain`, and ANY smooth
   forcing `φ₀ : X → StrongDual ℝ S` supported in `D.support`, builds smooth compactly-supported
   `c : Fin N → X → ℝ`, the shifted `NormalMeanChart` `D'` satisfying
   `∀ z ∈ D.domain, ∀ q ∈ (D.row z).ker, D'.forcing z q = 0`, and a global smooth normal mean
   field `P : QuarticMeanField n M` (`tsupport P.field ⊆ e.symm '' D.support`) realizing
   `NormalMeanReading F e σ P D.domain (fun u v z ↦ D'.forcing z (D.stress.symm (symmetricSquareProduct X u v)))`.
-/

noncomputable section

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.NeonGlobalKernel

open CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Convergence

section LinearAlgebraCore

variable {S W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Fixed-space moving-kernel Gram operator: acts as the identity on `(B.ker)⊥_A` and as the
symmetric positive Gram operator `∑ a, (G a ·) • projK (A⁻¹ (G a))` on `B.ker`. -/
def kernelGramOperator {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (G : Fin N → StrongDual ℝ S) : S →L[ℝ] S :=
  let projK := metricKernelProjection A B
  (ContinuousLinearMap.id ℝ S - projK) +
    ∑ a : Fin N, ((G a).comp projK).smulRight (projK (A.symm (G a)))

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ W] in
theorem kernelGramOperator_apply {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (G : Fin N → StrongDual ℝ S) (s : S) :
    let projK := metricKernelProjection A B
    kernelGramOperator A B G s =
      (s - projK s) + ∑ a : Fin N, G a (projK s) • projK (A.symm (G a)) := by
  intro projK
  simp only [kernelGramOperator, FunLike.coe_add, Pi.add_apply, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
  rfl

omit [FiniteDimensional ℝ S] in
/-- Applying `B` to `kernelGramOperator A B G s` kills EVERY projected term, leaving `B s`. -/
theorem row_apply_kernelGramOperator {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S)
    (hpos : ∀ v : S, v ≠ 0 → 0 < A v v) (B : S →L[ℝ] W) (hs : Function.Surjective B)
    (G : Fin N → StrongDual ℝ S) (s : S) :
    B (kernelGramOperator A B G s) = B s := by
  rw [kernelGramOperator_apply]
  have hmem (x : S) : B (metricKernelProjection A B x) = 0 :=
    metricKernelProjection_mem A hpos B hs x
  simp only [map_add, map_sub, map_sum, map_smul, hmem, sub_zero, smul_zero,
    Finset.sum_const_zero, add_zero]

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ W] in
/-- Metric pairing `A (projK x) q = A x q` for any `q ∈ B.ker`. -/
private theorem metric_apply_kernelProjection_of_mem (A : S ≃L[ℝ] StrongDual ℝ S)
    (B : S →L[ℝ] W) (x q : S) (hq : q ∈ B.ker) :
    A (metricKernelProjection A B x) q = A x q := by
  have horth := metricKernelProjection_orthogonal A B x q hq
  rw [map_sub] at horth
  exact (sub_eq_zero.mp horth).symm

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ W] in
/-- Pairing `kernelGramOperator A B G q` with `q ∈ B.ker` in the metric `A` equals
`∑ a, (G a q) ^ 2` — completely independent of the choice of metric `A`! -/
theorem metric_apply_kernelGramOperator_of_mem {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S)
    (B : S →L[ℝ] W) (G : Fin N → StrongDual ℝ S) {q : S} (hq : q ∈ B.ker) :
    A (kernelGramOperator A B G q) q = ∑ a : Fin N, (G a q) ^ 2 := by
  rw [kernelGramOperator_apply, metricKernelProjection_of_mem A B q hq, sub_self, zero_add]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [metric_apply_kernelProjection_of_mem A B (A.symm (G a)) q hq, A.apply_symm_apply, sq]

/-- Injectivity of `kernelGramOperator A B G` under point-separation of `B.ker` by `G`. -/
theorem kernelGramOperator_injective {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S)
    (hpos : ∀ v : S, v ≠ 0 → 0 < A v v) (B : S →L[ℝ] W) (hs : Function.Surjective B)
    (G : Fin N → StrongDual ℝ S)
    (hspan : ∀ q ∈ B.ker, (∀ a : Fin N, G a q = 0) → q = 0) :
    Function.Injective (kernelGramOperator A B G) := by
  rw [injective_iff_map_eq_zero]
  intro s hMs
  have hsKer : s ∈ B.ker := by
    change B s = 0
    rw [← row_apply_kernelGramOperator A hpos B hs G s, hMs, map_zero]
  have hsum0 : ∑ a : Fin N, (G a s) ^ 2 = 0 := by
    rw [← metric_apply_kernelGramOperator_of_mem A B G hsKer, hMs, map_zero]
    rfl
  have hzero : ∀ a : Fin N, G a s = 0 := by
    intro a
    have hsq : (G a s) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (G i s))).mp hsum0 a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp hsq
  exact hspan s hsKer hzero

/-- In finite dimensions, `kernelGramOperator A B G` is invertible as a `ContinuousLinearMap`. -/
theorem kernelGramOperator_isInvertible {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S)
    (hpos : ∀ v : S, v ≠ 0 → 0 < A v v) (B : S →L[ℝ] W) (hs : Function.Surjective B)
    (G : Fin N → StrongDual ℝ S)
    (hspan : ∀ q ∈ B.ker, (∀ a : Fin N, G a q = 0) → q = 0) :
    (kernelGramOperator A B G).IsInvertible := by
  let e := (kernelGramOperator A B G).toLinearMap.linearEquivOfInjective
    (kernelGramOperator_injective A hpos B hs G hspan) rfl
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

/-- Canonical kernel potential `q = M⁻¹ (projK (A⁻¹ φ))`. -/
def smoothKernelPot {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (G : Fin N → StrongDual ℝ S) (φ : StrongDual ℝ S) : S :=
  (kernelGramOperator A B G).inverse (metricKernelProjection A B (A.symm φ))

/-- Canonical signed mode coefficients `c a = G a (smoothKernelPot A B G φ)`. -/
def smoothKernelCoeff {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (G : Fin N → StrongDual ℝ S) (φ : StrongDual ℝ S) (a : Fin N) : ℝ :=
  G a (smoothKernelPot A B G φ)

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ W] in
theorem smoothKernelPot_zero {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (G : Fin N → StrongDual ℝ S) :
    smoothKernelPot A B G 0 = 0 := by
  simp only [smoothKernelPot, map_zero]

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ W] in
theorem smoothKernelCoeff_zero {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (G : Fin N → StrongDual ℝ S) (a : Fin N) :
    smoothKernelCoeff A B G 0 a = 0 := by
  simp only [smoothKernelCoeff, smoothKernelPot_zero, map_zero]

/-- The canonical potential `smoothKernelPot A B G φ` automatically lies in `B.ker`. -/
theorem smoothKernelPot_mem_ker {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S)
    (hpos : ∀ v : S, v ≠ 0 → 0 < A v v) (B : S →L[ℝ] W) (hs : Function.Surjective B)
    (G : Fin N → StrongDual ℝ S)
    (hspan : ∀ q ∈ B.ker, (∀ a : Fin N, G a q = 0) → q = 0)
    (φ : StrongDual ℝ S) :
    smoothKernelPot A B G φ ∈ B.ker := by
  change B (smoothKernelPot A B G φ) = 0
  rw [← row_apply_kernelGramOperator A hpos B hs G (smoothKernelPot A B G φ)]
  have hinv := (kernelGramOperator_isInvertible A hpos B hs G hspan).self_apply_inverse
    (metricKernelProjection A B (A.symm φ))
  change B (kernelGramOperator A B G ((kernelGramOperator A B G).inverse
    (metricKernelProjection A B (A.symm φ)))) = 0
  rw [hinv]
  exact metricKernelProjection_mem A hpos B hs (A.symm φ)

/-- **Exact kernel annihilation identity**:
`φ - ∑ a, smoothKernelCoeff A B G φ a • G a` identically vanishes on ALL of `B.ker`. -/
theorem smoothKernelCoeff_annihilates {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S)
    (hpos : ∀ v : S, v ≠ 0 → 0 < A v v) (B : S →L[ℝ] W) (hs : Function.Surjective B)
    (G : Fin N → StrongDual ℝ S)
    (hspan : ∀ q ∈ B.ker, (∀ a : Fin N, G a q = 0) → q = 0)
    (φ : StrongDual ℝ S) :
    ∀ s ∈ B.ker,
      (φ - ∑ a : Fin N, smoothKernelCoeff A B G φ a • G a) s = 0 := by
  let q := smoothKernelPot A B G φ
  have hqKer : q ∈ B.ker := smoothKernelPot_mem_ker A hpos B hs G hspan φ
  have hMq : kernelGramOperator A B G q = metricKernelProjection A B (A.symm φ) :=
    (kernelGramOperator_isInvertible A hpos B hs G hspan).self_apply_inverse
      (metricKernelProjection A B (A.symm φ))
  rw [kernelGramOperator_apply, metricKernelProjection_of_mem A B q hqKer, sub_self, zero_add] at hMq
  intro s hsKer
  have hpair : A (∑ a : Fin N, G a q • metricKernelProjection A B (A.symm (G a))) s =
      A (metricKernelProjection A B (A.symm φ)) s := by
    rw [hMq]
  rw [metric_apply_kernelProjection_of_mem A B (A.symm φ) s hsKer, A.apply_symm_apply] at hpair
  have hsum : A (∑ a : Fin N, G a q • metricKernelProjection A B (A.symm (G a))) s =
      ∑ a : Fin N, smoothKernelCoeff A B G φ a * G a s := by
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, smoothKernelCoeff]
    apply Finset.sum_congr rfl
    intro a _
    rw [metric_apply_kernelProjection_of_mem A B (A.symm (G a)) s hsKer, A.apply_symm_apply]
  rw [hsum] at hpair
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hpair, sub_self]

/-- **Quantitative `ℓ²` and `ℓ^∞` norm bounds**:
Under coercivity floor `μ > 0` (`∀ q ∈ B.ker, μ * ‖q‖ ≤ √(∑ a, (G a q) ^ 2)`),
the canonical smooth coefficients satisfy BOTH `√(∑ a, (c a) ^ 2) ≤ ‖φ‖ / μ` and
`∀ a, |c a| ≤ ‖φ‖ / μ`. -/
theorem smoothKernelCoeff_l2_bound {N : ℕ} (A : S ≃L[ℝ] StrongDual ℝ S)
    (hpos : ∀ v : S, v ≠ 0 → 0 < A v v) (B : S →L[ℝ] W) (hs : Function.Surjective B)
    (G : Fin N → StrongDual ℝ S) (φ : StrongDual ℝ S)
    {μ : ℝ} (hμ : 0 < μ)
    (hcoer : ∀ q ∈ B.ker, μ * ‖q‖ ≤ Real.sqrt (∑ a : Fin N, (G a q) ^ 2)) :
    let c := smoothKernelCoeff A B G φ
    Real.sqrt (∑ a : Fin N, (c a) ^ 2) ≤ ‖φ‖ / μ ∧ ∀ a : Fin N, |c a| ≤ ‖φ‖ / μ := by
  intro c
  have hspan : ∀ q ∈ B.ker, (∀ a : Fin N, G a q = 0) → q = 0 := by
    intro q hq hz
    have hle := hcoer q hq
    simp only [hz, sq, mul_zero, Finset.sum_const_zero, Real.sqrt_zero] at hle
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hμ) (norm_nonneg q))
  let q := smoothKernelPot A B G φ
  have hqKer : q ∈ B.ker := smoothKernelPot_mem_ker A hpos B hs G hspan φ
  have hann := smoothKernelCoeff_annihilates A hpos B hs G hspan φ q hqKer
  have hsum_eq : ∑ a : Fin N, (c a) ^ 2 = φ q := by
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at hann
    rw [hann]
    apply Finset.sum_congr rfl
    intro a _
    change (G a q) ^ 2 = G a q * G a q
    ring
  let R := Real.sqrt (∑ a : Fin N, (c a) ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hsum_nonneg : 0 ≤ ∑ a : Fin N, (c a) ^ 2 := Finset.sum_nonneg (fun a _ ↦ sq_nonneg (c a))
  have hRsq : R ^ 2 = φ q := by
    rw [Real.sq_sqrt hsum_nonneg, hsum_eq]
  have hRle : R ≤ ‖φ‖ / μ := by
    by_cases hR0 : R = 0
    · rw [hR0]; exact div_nonneg (norm_nonneg φ) hμ.le
    · have hRpos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      have hqR : μ * ‖q‖ ≤ R := hcoer q hqKer
      have hq_le : ‖q‖ ≤ R / μ := by
        rw [le_div_iff₀ hμ, mul_comm]; exact hqR
      have hsq_le : R * R ≤ (‖φ‖ / μ) * R := by
        calc
          R * R = R ^ 2 := (sq R).symm
          _ = φ q := hRsq
          _ ≤ ‖φ q‖ := le_abs_self _
          _ ≤ ‖φ‖ * ‖q‖ := φ.le_opNorm q
          _ ≤ ‖φ‖ * (R / μ) := mul_le_mul_of_nonneg_left hq_le (norm_nonneg φ)
          _ = (‖φ‖ / μ) * R := by ring
      exact le_of_mul_le_mul_right hsq_le hRpos
  refine ⟨hRle, fun a ↦ ?_⟩
  have hterm : (c a) ^ 2 ≤ ∑ b : Fin N, (c b) ^ 2 :=
    Finset.single_le_sum (fun b _ ↦ sq_nonneg (c b)) (Finset.mem_univ a)
  calc
    |c a| = Real.sqrt ((c a) ^ 2) := (Real.sqrt_sq_eq_abs (c a)).symm
    _ ≤ R := Real.sqrt_le_sqrt hterm
    _ ≤ ‖φ‖ / μ := hRle

end LinearAlgebraCore

section GlobalSmoothness

variable {X S W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Smoothness of `z ↦ (A z).symm.toContinuousLinearMap` on a domain `s`. -/
private theorem contDiffOn_metric_symm {k : ℕ∞ω} {s : Set X}
    (A : X → S ≃L[ℝ] StrongDual ℝ S)
    (hA : ContDiffOn ℝ k (fun z ↦ (A z).toContinuousLinearMap) s) :
    ContDiffOn ℝ k (fun z ↦ (A z).symm.toContinuousLinearMap) s := by
  intro z hz
  have hinv := (contDiffAt_map_inverse (n := k) (A z)).comp_contDiffWithinAt z (hA z hz)
  simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using hinv

/-- Smoothness of `z ↦ kernelGramOperator (A z) (B z) (fun a ↦ G a z)` on `s`. -/
theorem contDiffOn_kernelGramOperator {N : ℕ} {k : ℕ∞ω} {s : Set X}
    (A : X → S ≃L[ℝ] StrongDual ℝ S) (B : X → S →L[ℝ] W)
    (G : Fin N → X → StrongDual ℝ S)
    (hA : ContDiffOn ℝ k (fun z ↦ (A z).toContinuousLinearMap) s)
    (hB : ContDiffOn ℝ k B s)
    (hG : ∀ a : Fin N, ContDiffOn ℝ k (G a) s)
    (hp : ∀ z ∈ s, ∀ v : S, v ≠ 0 → 0 < A z v v)
    (hs : ∀ z ∈ s, Function.Surjective (B z)) :
    ContDiffOn ℝ k (fun z ↦ kernelGramOperator (A z) (B z) (fun a ↦ G a z)) s := by
  have hprojK : ContDiffOn ℝ k (fun z ↦ metricKernelProjection (A z) (B z)) s :=
    contDiffOn_metricKernelProjection A B hA hB hp hs
  have hAsymm : ContDiffOn ℝ k (fun z ↦ (A z).symm.toContinuousLinearMap) s :=
    contDiffOn_metric_symm A hA
  have hhead : ContDiffOn ℝ k (fun z ↦ ContinuousLinearMap.id ℝ S - metricKernelProjection (A z) (B z)) s :=
    contDiffOn_const.sub hprojK
  have hterm (a : Fin N) :
      ContDiffOn ℝ k (fun z ↦ ((G a z).comp (metricKernelProjection (A z) (B z))).smulRight
        (metricKernelProjection (A z) (B z) ((A z).symm (G a z)))) s := by
    have hf : ContDiffOn ℝ k (fun z ↦ (G a z).comp (metricKernelProjection (A z) (B z))) s :=
      (hG a).clm_comp hprojK
    have hv : ContDiffOn ℝ k (fun z ↦ metricKernelProjection (A z) (B z) ((A z).symm (G a z))) s :=
      hprojK.clm_apply (hAsymm.clm_apply (hG a))
    exact ((ContinuousLinearMap.smulRightL ℝ S S).contDiff.comp_contDiffOn hf).clm_apply hv
  exact hhead.add (ContDiffOn.sum (fun a _ ↦ hterm a))

/-- Smoothness of `z ↦ (kernelGramOperator (A z) (B z) (fun a ↦ G a z)).inverse` on `s`. -/
theorem contDiffOn_kernelGramOperator_inverse {N : ℕ} {k : ℕ∞ω} {s : Set X}
    (A : X → S ≃L[ℝ] StrongDual ℝ S) (B : X → S →L[ℝ] W)
    (G : Fin N → X → StrongDual ℝ S)
    (hA : ContDiffOn ℝ k (fun z ↦ (A z).toContinuousLinearMap) s)
    (hB : ContDiffOn ℝ k B s)
    (hG : ∀ a : Fin N, ContDiffOn ℝ k (G a) s)
    (hp : ∀ z ∈ s, ∀ v : S, v ≠ 0 → 0 < A z v v)
    (hs : ∀ z ∈ s, Function.Surjective (B z))
    (hspan : ∀ z ∈ s, ∀ q ∈ (B z).ker, (∀ a : Fin N, G a z q = 0) → q = 0) :
    ContDiffOn ℝ k (fun z ↦ (kernelGramOperator (A z) (B z) (fun a ↦ G a z)).inverse) s := by
  have hM := contDiffOn_kernelGramOperator A B G hA hB hG hp hs
  intro z hz
  have hinv := (kernelGramOperator_isInvertible (A z) (hp z hz) (B z) (hs z hz)
    (fun a ↦ G a z) (hspan z hz)).contDiffAt_map_inverse (n := k)
  exact hinv.comp_contDiffWithinAt z (hM z hz)

/-- Global smoothness of `smoothKernelPot` and every `smoothKernelCoeff a` on `s`. -/
theorem contDiffOn_smoothKernelCoeff {N : ℕ} {k : ℕ∞ω} {s : Set X}
    (A : X → S ≃L[ℝ] StrongDual ℝ S) (B : X → S →L[ℝ] W)
    (G : Fin N → X → StrongDual ℝ S) (φ : X → StrongDual ℝ S)
    (hA : ContDiffOn ℝ k (fun z ↦ (A z).toContinuousLinearMap) s)
    (hB : ContDiffOn ℝ k B s)
    (hG : ∀ a : Fin N, ContDiffOn ℝ k (G a) s)
    (hφ : ContDiffOn ℝ k φ s)
    (hp : ∀ z ∈ s, ∀ v : S, v ≠ 0 → 0 < A z v v)
    (hs : ∀ z ∈ s, Function.Surjective (B z))
    (hspan : ∀ z ∈ s, ∀ q ∈ (B z).ker, (∀ a : Fin N, G a z q = 0) → q = 0) :
    ContDiffOn ℝ k (fun z ↦ smoothKernelPot (A z) (B z) (fun a ↦ G a z) (φ z)) s ∧
    ∀ a : Fin N, ContDiffOn ℝ k (fun z ↦ smoothKernelCoeff (A z) (B z) (fun a' ↦ G a' z) (φ z) a) s := by
  have hprojK : ContDiffOn ℝ k (fun z ↦ metricKernelProjection (A z) (B z)) s :=
    contDiffOn_metricKernelProjection A B hA hB hp hs
  have hAsymm : ContDiffOn ℝ k (fun z ↦ (A z).symm.toContinuousLinearMap) s :=
    contDiffOn_metric_symm A hA
  have hMinv := contDiffOn_kernelGramOperator_inverse A B G hA hB hG hp hs hspan
  have hpot : ContDiffOn ℝ k (fun z ↦ smoothKernelPot (A z) (B z) (fun a ↦ G a z) (φ z)) s :=
    hMinv.clm_apply (hprojK.clm_apply (hAsymm.clm_apply hφ))
  exact ⟨hpot, fun a ↦ (hG a).clm_apply hpot⟩

end GlobalSmoothness

section NormalMeanChartClosure

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- Build the shifted `NormalMeanChart` whose forcing is
`φ₀ z - ∑ a, smoothKernelCoeff (D.metric z) (D.row z) (fun a' ↦ G a' z) (φ₀ z) a • G a z`,
preserving `domain`, `support`, `stress`, `metric`, `row`, and `frame` verbatim while
annihilating `(D.row z).ker` identically at EVERY `z ∈ D.domain`. -/
def smoothKernelAnnihilatedChart {N : ℕ} {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (D : NormalMeanChart (n := n) S k F e σ)
    (G : Fin N → X → StrongDual ℝ S) (φ₀ : X → StrongDual ℝ S)
    (hG : ∀ a : Fin N, ContDiffOn ℝ ∞ (G a) D.domain)
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ D.domain)
    (hvan : ∀ z ∈ D.domain, z ∉ D.support → φ₀ z = 0)
    (hspan : ∀ z ∈ D.domain, ∀ q ∈ (D.row z).ker, (∀ a : Fin N, G a z q = 0) → q = 0) :
    NormalMeanChart (n := n) S k F e σ where
  domain := D.domain
  openDomain := D.openDomain
  inside := D.inside
  support := D.support
  compact := D.compact
  buffered := D.buffered
  stress := D.stress
  metric := D.metric
  row := D.row
  frame := D.frame
  forcing := fun z ↦
    φ₀ z - ∑ a : Fin N, smoothKernelCoeff (D.metric z) (D.row z) (fun a' ↦ G a' z) (φ₀ z) a • G a z
  metricSmooth := D.metricSmooth
  rowSmooth := D.rowSmooth
  frameSmooth := D.frameSmooth
  forcingSmooth := by
    have hc := (contDiffOn_smoothKernelCoeff D.metric D.row G φ₀
      D.metricSmooth D.rowSmooth hG hφ₀ D.positive D.onto hspan).2
    exact hφ₀.sub (ContDiffOn.sum (fun a _ ↦ (hc a).smul (hG a)))
  positive := D.positive
  onto := D.onto
  vanishes := by
    intro z hz hout
    have h0 : φ₀ z = 0 := hvan z hz hout
    simp only [h0, smoothKernelCoeff_zero, zero_smul, Finset.sum_const_zero, sub_zero]
  normal := D.normal
  shape := D.shape

/-- **End-to-end global `NormalMeanReading.active` construction on ALL of `D.domain`**:
Produces smooth compactly-supported signed coefficients `c : Fin N → X → ℝ` AND a global
smooth `P : QuarticMeanField n M` (`tsupport P.field ⊆ e.symm '' D.support`) whose linear
strain reads the exact shifted forcing `φ₀ z - ∑ a, c a z • G a z` across ALL of `D.domain`
via `NormalMeanReading.active`. -/
theorem exists_smooth_annihilating_normalMeanReading {N : ℕ}
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (D : NormalMeanChart (n := n) S k F e σ)
    (G : Fin N → X → StrongDual ℝ S) (φ₀ : X → StrongDual ℝ S)
    (hG : ∀ a : Fin N, ContDiffOn ℝ ∞ (G a) D.domain)
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ D.domain)
    (hvan : ∀ z ∈ D.domain, z ∉ D.support → φ₀ z = 0)
    (hspan : ∀ z ∈ D.domain, ∀ q ∈ (D.row z).ker, (∀ a : Fin N, G a z q = 0) → q = 0) :
    let c : Fin N → X → ℝ :=
      fun a z ↦ smoothKernelCoeff (D.metric z) (D.row z) (fun a' ↦ G a' z) (φ₀ z) a
    let D' := smoothKernelAnnihilatedChart D G φ₀ hG hφ₀ hvan hspan
    (∀ a : Fin N, ContDiffOn ℝ ∞ (c a) D.domain) ∧
    (∀ a : Fin N, ∀ z ∈ D.domain, z ∉ D.support → c a z = 0) ∧
    (∀ z ∈ D.domain, ∀ q ∈ (D.row z).ker, D'.forcing z q = 0) ∧
    ∃ P : QuarticMeanField n M,
      tsupport P.field ⊆ e.symm '' D.support ∧
      NormalMeanReading F e σ P D.domain
        (fun u v z ↦ D'.forcing z (D.stress.symm (symmetricSquareProduct X u v))) := by
  intro c D'
  have hcSmooth := (contDiffOn_smoothKernelCoeff D.metric D.row G φ₀
    D.metricSmooth D.rowSmooth hG hφ₀ D.positive D.onto hspan).2
  have hcVan : ∀ a : Fin N, ∀ z ∈ D.domain, z ∉ D.support → c a z = 0 := by
    intro a z hz hout
    dsimp only [c]
    rw [hvan z hz hout]
    exact smoothKernelCoeff_zero _ _ _ a
  have hann : ∀ z ∈ D.domain, ∀ q ∈ (D.row z).ker, D'.forcing z q = 0 := fun z hz q hq ↦
    smoothKernelCoeff_annihilates (D.metric z) (D.positive z hz) (D.row z) (D.onto z hz)
      (fun a ↦ G a z) (hspan z hz) (φ₀ z) q hq
  obtain ⟨P, hsupp, hgerm⟩ := D'.exists_placed he
  refine ⟨hcSmooth, hcVan, hann, P, hsupp, ?_⟩
  exact NormalMeanReading.active D' Subset.rfl
    (fun z hz ↦ (hgerm z hz).self_of_nhds) hann


omit [T2Space M] in
/-- **Direct bridge from `MeanKernelCompatibility.PhysicalMeanMenu.Signed`**:
Any `PhysicalMeanMenu` satisfying `P.Signed` automatically satisfies the point-separation
hypothesis `∀ q ∈ (chartD.row z).ker, (∀ j, P.column j q = 0) → q = 0` of
`kernelGramOperator_isInvertible` and `smoothKernelCoeff_annihilates`! -/
theorem physicalMeanMenu_signed_kernel_separating
    {Ω : Type*} [MeasurableSpace Ω]
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {chartD : NormalMeanChart (n := n) S k F e σ} {z : X} {hz : z ∈ chartD.domain}
    (P : PhysicalMeanMenu (n := n) chartD z hz Ω) (hsig : P.Signed) :
    ∀ q ∈ (chartD.row z).ker, (∀ j : Fin P.count, P.column j q = 0) → q = 0 := by
  intro q hq hzero
  let y : E P.dim := P.coordinates ⟨q, hq⟩
  have hmom := P.gramCoefficient_moment hsig y
  have hlin : ∑ j : Fin P.count, P.gramCoefficient y j • chartD.projectMean z hz (P.column j) = ⟨q, hq⟩ := by
    apply P.coordinates.injective
    rw [map_sum]
    simp only [map_smul]
    exact hmom
  have hval : (∑ j : Fin P.count, P.gramCoefficient y j •
      metricKernelProjection (chartD.metric z) (chartD.row z) ((chartD.metric z).symm (P.column j))) = q := by
    have h := congrArg Subtype.val hlin
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
    exact h
  have hpair : chartD.metric z q q = 0 := by
    calc
      chartD.metric z q q
        = chartD.metric z (∑ j : Fin P.count, P.gramCoefficient y j •
            metricKernelProjection (chartD.metric z) (chartD.row z)
              ((chartD.metric z).symm (P.column j))) q := by rw [hval]
      _ = ∑ j : Fin P.count, P.gramCoefficient y j *
            chartD.metric z (metricKernelProjection (chartD.metric z) (chartD.row z)
              ((chartD.metric z).symm (P.column j))) q := by
          simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      _ = ∑ j : Fin P.count, P.gramCoefficient y j * P.column j q := by
          apply Finset.sum_congr rfl
          intro j _
          have horth := metricKernelProjection_orthogonal (chartD.metric z) (chartD.row z)
            ((chartD.metric z).symm (P.column j)) q hq
          rw [map_sub] at horth
          have heq : chartD.metric z (metricKernelProjection (chartD.metric z) (chartD.row z)
              ((chartD.metric z).symm (P.column j))) q =
              chartD.metric z ((chartD.metric z).symm (P.column j)) q :=
            (sub_eq_zero.mp horth).symm
          rw [heq, ContinuousLinearEquiv.apply_symm_apply]
      _ = 0 := by simp only [hzero, mul_zero, Finset.sum_const_zero]
  by_contra hqne
  exact (ne_of_gt (chartD.positive z hz q hqne)) hpair

end NormalMeanChartClosure

#print axioms CriticalEmbedding.Feedback.NeonGlobalKernel.kernelGramOperator_injective
#print axioms CriticalEmbedding.Feedback.NeonGlobalKernel.kernelGramOperator_isInvertible
#print axioms CriticalEmbedding.Feedback.NeonGlobalKernel.smoothKernelPot_mem_ker
#print axioms CriticalEmbedding.Feedback.NeonGlobalKernel.smoothKernelCoeff_annihilates
#print axioms CriticalEmbedding.Feedback.NeonGlobalKernel.smoothKernelCoeff_l2_bound
#print axioms CriticalEmbedding.Feedback.NeonGlobalKernel.contDiffOn_kernelGramOperator
#print axioms CriticalEmbedding.Feedback.NeonGlobalKernel.contDiffOn_kernelGramOperator_inverse
#print axioms CriticalEmbedding.Feedback.NeonGlobalKernel.contDiffOn_smoothKernelCoeff
#print axioms CriticalEmbedding.Feedback.NeonGlobalKernel.exists_smooth_annihilating_normalMeanReading
#print axioms CriticalEmbedding.Feedback.NeonGlobalKernel.physicalMeanMenu_signed_kernel_separating

end CriticalEmbedding.Feedback.NeonGlobalKernel
