import CriticalEmbedding.Endpoint.SpatialMaterialRows

/-! Bound the actual exponential balancing weights by testing the zero
moment against its own multiplier. The upper bound uses no cone margin.
A lower bound follows from a quantitative version of the signed condition. -/

noncomputable section
open Set Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
set_option quotPrecheck false

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

namespace PhysicalMeanMenu
variable {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F e σ}
  {z : E n} {hz : z ∈ «D».domain} {Ω : Type*} [MeasurableSpace Ω]
  (P : PhysicalMeanMenu «D» z hz Ω)

private theorem exp_le_tangent_payment (s : ℝ) :
    Real.exp s ≤ 1 + Real.exp s * s := by
  have paid := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at paid
  linarith only [paid]

theorem positive_weight_sum_le_count (sign : P.Signed) :
    ∑ j, P.positiveWeight j ≤ (P.count:ℝ) := by
  let u := matrixExponentialMomentInverse P.vector 0
  have zero : (∑ j, P.positiveWeight j * inner ℝ (P.vector j) u) = 0 := by
    have h := congrArg (fun v => inner ℝ v u) (P.positiveWeight_moment sign)
    simpa only [sum_inner,real_inner_smul_left,inner_zero_left] using h
  calc
    _ ≤ ∑ j, (1 + P.positiveWeight j * inner ℝ (P.vector j) u) :=
      Finset.sum_le_sum (fun j _ => exp_le_tangent_payment (inner ℝ (P.vector j) u))
    _ = (P.count:ℝ) := by
      rw [Finset.sum_add_distrib,zero,add_zero]
      simp

theorem positive_weight_le_count (sign : P.Signed) (j : Fin P.count) :
    P.positiveWeight j ≤ (P.count:ℝ) :=
  (Finset.single_le_sum (s:=Finset.univ) (f:=P.positiveWeight)
    (fun i _ => (P.positiveWeight_pos i).le) (Finset.mem_univ j)).trans
      (P.positive_weight_sum_le_count sign)

#print axioms positive_weight_sum_le_count
#print axioms positive_weight_le_count

theorem weight_bounds_of_signed_margin {K δ size : ℝ}
    (sign : P.Signed) (hd : 0 < δ) (card : (P.count:ℝ) ≤ size)
    (visible : ∀ u : E P.dim, u ≠ 0 → ∃ j, δ * ‖u‖ ≤ inner ℝ (P.vector j) u)
    (j : Fin P.count) (bounded : ‖P.vector j‖ ≤ K) :
    P.positiveWeight j ∈ Icc (Real.exp (-(K*(size/δ)))) size := by
  let u := matrixExponentialMomentInverse P.vector 0
  have bound : ‖u‖ ≤ size / δ := by
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    by_cases h : u = 0
    · rw [h,norm_zero,mul_zero]
      exact (Nat.cast_nonneg P.count).trans card
    obtain ⟨i,hi⟩ := visible u h
    have upper : Real.exp (inner ℝ (P.vector i) u) ≤ size :=
      (P.positive_weight_le_count sign i).trans card
    linarith only [hi,Real.add_one_le_exp (inner ℝ (P.vector i) u),upper]
  have limit := (abs_real_inner_le_norm (P.vector j) u).trans
    (mul_le_mul bounded bound (norm_nonneg _) ((norm_nonneg _).trans bounded))
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp limit).1,(P.positive_weight_le_count sign j).trans card⟩

#print axioms weight_bounds_of_signed_margin
end PhysicalMeanMenu

namespace SpatialGaussianFamily
variable {«ι» I P : Type*} [Fintype «ι»] [Fintype I] [T2Space M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  (G : SpatialGaussianFamily A I)

include G in
theorem menu_count (z : «D».domain) (b : Fin (A z).count) :
    ((A z).menu b).count ≤ Fintype.card I := by
  let f := fun j : Fin ((A z).menu b).count => (G.labels z).symm ⟨b,j⟩
  have hf : Function.Injective f := by
    intro j l eq
    have pair := (G.labels z).symm.injective eq
    exact eq_of_heq (Sigma.mk.inj_iff.mp pair).2
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

include G in
theorem menu_weight_upper (z : «D».domain) (b : Fin (A z).count) (j : Fin ((A z).menu b).count) :
    ((A z).menu b).positiveWeight j ≤ (Fintype.card I:ℝ) :=
  (((A z).menu b).positive_weight_le_count ((A z).signed b) j).trans
    (Nat.cast_le.mpr (G.menu_count z b))

include G in
theorem menu_weight_bounds (z : «D».domain) (b : Fin (A z).count) {K δ : ℝ}
    (hd : 0 < δ)
    (visible : ∀ u : E ((A z).menu b).dim, u ≠ 0 →
      ∃ j, δ * ‖u‖ ≤ inner ℝ (((A z).menu b).vector j) u)
    (j : Fin ((A z).menu b).count) (bounded : ‖((A z).menu b).vector j‖ ≤ K) :
    ((A z).menu b).positiveWeight j ∈
      Icc (Real.exp (-(K*((Fintype.card I:ℝ)/δ)))) (Fintype.card I:ℝ) :=
  ((A z).menu b).weight_bounds_of_signed_margin ((A z).signed b) hd
    (Nat.cast_le.mpr (G.menu_count z b)) visible j bounded

include G in
theorem menu_weight_bounds_of_unit (z : «D».domain) (b : Fin (A z).count) {K δ : ℝ}
    (hd : 0 < δ)
    (visible : ∀ u : E ((A z).menu b).dim, ‖u‖ = 1 →
      ∃ j, δ ≤ inner ℝ (((A z).menu b).vector j) u)
    (j : Fin ((A z).menu b).count) (bounded : ‖((A z).menu b).vector j‖ ≤ K) :
    ((A z).menu b).positiveWeight j ∈
      Icc (Real.exp (-(K*((Fintype.card I:ℝ)/δ)))) (Fintype.card I:ℝ) := by
  refine G.menu_weight_bounds z b hd ?_ j bounded
  intro u hu
  have pos := norm_pos_iff.mpr hu
  have unit : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  obtain ⟨l,hit⟩ := visible _ unit
  rw [real_inner_smul_right] at hit
  refine ⟨l,?_⟩
  have scaled := mul_le_mul_of_nonneg_left hit pos.le
  rw [← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul] at scaled
  exact (mul_comm ..).trans_le scaled

#print axioms menu_weight_bounds_of_unit
#print axioms menu_count
#print axioms menu_weight_upper
#print axioms menu_weight_bounds
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
