import CriticalEmbedding.Feedback.HistoryIntensity

/-! Price a signed history coefficient in the projected fibre itself.
The squared norm of the whole Gram solve equals its pairing with
the target. In particular no upper bound for an individual column
is paid a second time in this estimate. -/

noncomputable section
open Set Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators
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

theorem gram_energy (sign : P.Signed) (y : E P.dim) :
    (∑ j, (P.gramCoefficient y j)^2) =
      inner ℝ y ((matrixExponentialHessian P.vector 0).inverse y) := by
  let v := (matrixExponentialHessian P.vector 0).inverse y
  have h := congrArg (fun x => inner ℝ x v) (P.gramCoefficient_moment sign y)
  simpa only [sum_inner,real_inner_smul_left,gramCoefficient,pow_two,v] using h

#print axioms gram_energy

private theorem gram_scalar_bound {a b x t δ : ℝ} (hd : 0 < δ)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hit : δ*t ≤ b)
    (left : a^2 ≤ x*t) (right : b^2 ≤ x*t) :
    |a| ≤ x/δ := by
  have ht' : δ^2*t ≤ x := by
    rcases ht.eq_or_lt with h|h
    · rwa [← h,mul_zero]
    apply le_of_mul_le_mul_right _ h
    calc
      _ = (δ*t)^2 := by ring
      _ ≤ b^2 := pow_le_pow_left₀ (mul_nonneg hd.le ht) hit 2
      _ ≤ x*t := right
  apply (le_div_iff₀ hd).mpr
  have sq : (|a| * δ)^2 ≤ x^2 := by
    calc
      _ = a^2*δ^2 := by rw [mul_pow,sq_abs]
      _ ≤ (x*t)*δ^2 := mul_le_mul_of_nonneg_right left (sq_nonneg _)
      _ = x*(δ^2*t) := by ring
      _ ≤ x*x := mul_le_mul_of_nonneg_left ht' hx
      _ = x^2 := (pow_two _).symm
  exact le_of_sq_le_sq sq hx

theorem signed_gram_price (sign : P.Signed) {δ : ℝ} (hd : 0 < δ)
    (visible : ∀ u : E P.dim, ‖u‖ = 1 → ∃ j, δ ≤ inner ℝ (P.vector j) u)
    (y : E P.dim) (j : Fin P.count) :
    |P.gramCoefficient y j| ≤ ‖y‖/δ := by
  let v := (matrixExponentialHessian P.vector 0).inverse y
  have each (l : Fin P.count) : (P.gramCoefficient y l)^2 ≤ ‖y‖*‖v‖ := by
    have single := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => (P.gramCoefficient y i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
    rw [P.gram_energy sign] at single
    exact single.trans ((le_abs_self _).trans (abs_real_inner_le_norm y v))
  have good : ∃ l : Fin P.count, δ*‖v‖ ≤ P.gramCoefficient y l := by
    by_cases h : v = 0
    · refine ⟨j,?_⟩
      change δ*‖v‖ ≤ inner ℝ (P.vector j) v
      rw [h,norm_zero,mul_zero,inner_zero_right]
    have pos := norm_pos_iff.mpr h
    have unit : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
    obtain ⟨l,hit⟩ := visible _ unit
    rw [real_inner_smul_right] at hit
    have scaled := mul_le_mul_of_nonneg_left hit pos.le
    rw [← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul] at scaled
    exact ⟨l,(mul_comm ..).trans_le scaled⟩
  obtain ⟨l,hit⟩ := good
  exact gram_scalar_bound hd (norm_nonneg y) (norm_nonneg v) hit (each j) (each l)

#print axioms signed_gram_price
end PhysicalMeanMenu

namespace SpatialGaussianFamily
variable {«ι» I P : Type*} [Fintype «ι»] [Fintype I] [T2Space M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
  (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ)
local notation "hist" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator

/-- The weight uses the purchased source width, including at degree zero.
The signed projection is taken in the actual menu coordinates. -/
theorem signed_part_of_projected_read (z : «D».domain) (b : Fin (A z).count)
    {δ : ℝ} (hd : 0 < δ)
    (visible : ∀ u : E ((A z).menu b).dim, ‖u‖ = 1 →
      ∃ j, δ ≤ inner ℝ (((A z).menu b).vector j) u)
    (w : {s : ℝ // 0 < s}) (j : ℕ) (fee : ℝ)
    (reading : (w:ℝ)^j * ‖((A z).menu b).coordinates
      («D».projectMean z.1 z.2 ((hist j).1 z))‖ ≤ δ*fee)
    (l : Fin ((A z).menu b).count) :
    |(w:ℝ)^j * G.signedPart pol T C j z b l| ≤ fee := by
  let y := ((A z).menu b).coordinates («D».projectMean z.1 z.2 ((hist j).1 z))
  have weight : ((A z).mask b)^2 ≤ 1 :=
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun i => ((A z).mask i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ b)).trans_eq (A z).partition
  have price := ((A z).menu b).signed_gram_price ((A z).signed b) hd visible y l
  unfold signedPart
  rw [abs_mul,abs_of_nonneg (pow_nonneg w.property.le _),abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (w:ℝ)^j * (‖y‖/δ) := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) weight).trans price) (pow_nonneg w.property.le _)
    _ ≤ fee := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hd).mpr (reading.trans_eq (mul_comm ..))

#print axioms signed_part_of_projected_read
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
