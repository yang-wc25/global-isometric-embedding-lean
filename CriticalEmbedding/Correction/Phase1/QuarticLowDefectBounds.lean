import CriticalEmbedding.Correction.Phase1.NativeFiniteReturnBounds

/-! The four independent tensor errors needed before the high-weight tail.
The target metric defect enters at weight two when h = t². -/

noncomputable section
set_option autoImplicit false
open Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators

namespace CriticalEmbedding.Correction.Phase1

variable {E E' H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
local notation "Ambient" => EuclideanSpace ℝ (Fin N)

/-- Coefficients ordered from weight one to four. Each entry is the entire
tangent bilinear form. -/
def quarticDefectCoefficient (μ : ℝ) (T : SymmetricTensorSection (I := I) (M := M))
    (F A B C D : M → Ambient) : Fin 4 → TensorSection (I := I) (M := M) :=
  ![-linearStrain μ F A,
    T.val - (linearStrain μ F B + inducedMetric A),
    -(linearStrain μ F C + metricCrossTerm A B),
    -(linearStrain μ F D + metricCrossTerm A C + inducedMetric B)]

/-- Recombination of the four coordinate components as an exact function
identity, suitable for differentiating on the same material buffer. -/
theorem materialQuarticLowDefect_eq_four (t μ : ℝ) (T : SymmetricTensorSection (I := I) (M := M))
    (ψ : E → M) (F A B C D : M → Ambient) (u v : E) :
    materialQuarticLowDefect (t^2) t μ T ψ F A B C D u v =
      ∑ i : Fin 4, t^(i.val+1) •
        materialTensorComponent ψ (quarticDefectCoefficient μ T F A B C D i) u v := by
  funext x
  simp [Fin.sum_univ_four, materialQuarticLowDefect, quarticLowStrain, quarticDefectCoefficient,
    materialTensorComponent, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply]
  ring

/-- Finite scalar-weighted superposition of k-th material jets. -/
private theorem weighted_jet_sum {ι : Type*} [Fintype ι] {s : Set E} {x : E} {k : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) {δ : ℝ} (hδ : 0 ≤ δ)
    (r e : ι → ℝ) (f : ι → E → ℝ)
    (hreg : ∀ i, ContDiffWithinAt ℝ k (f i) s x)
    (hbound : ∀ i, δ^k * ‖iteratedFDerivWithin ℝ k (f i) s x‖ ≤ e i) :
    ContDiffWithinAt ℝ k (∑ i, r i • f i) s x ∧
      δ^k * ‖iteratedFDerivWithin ℝ k (∑ i, r i • f i) s x‖ ≤ ∑ i, |r i| * e i := by
  classical
  have hj (i : ι) : ContDiffWithinAt ℝ k (r i • f i) s x := (hreg i).const_smul (r i)
  constructor
  · rw [show (∑ i, r i • f i) = (fun y => ∑ i, (r i • f i) y) by
        funext y
        rw [Finset.sum_apply]]
    exact ContDiffWithinAt.sum (s := Finset.univ) (f := fun i => r i • f i) (fun i _ => hj i)
  rw [iteratedFDerivWithin_sum_apply hs hx (fun i _ => hj i)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hδ k)
    _ = _ := Finset.mul_sum ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [iteratedFDerivWithin_const_smul_apply (hreg i) hs hx, norm_smul, Real.norm_eq_abs]
      calc
        _ = |r i| * (δ^k * ‖iteratedFDerivWithin ℝ k (f i) s x‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg _)

/-- Separate finite-grade estimates on the four actual coefficient errors
give precisely the low-defect regularity and budget used in the full return. -/
theorem materialQuarticLowDefect_bound_of_four {k : ℕ} {s : Set E} (hs : IsOpen s)
    {x : E} (hx : x ∈ s) (t μ : ℝ) (T : SymmetricTensorSection (I := I) (M := M))
    (ψ : E → M) (F A B C D : M → Ambient) (u v : E) {δ : ℝ} (hδ : 0 ≤ δ) (e : Fin 4 → ℝ)
    (hreg : ∀ i, ContDiffWithinAt ℝ k
      (materialTensorComponent ψ (quarticDefectCoefficient μ T F A B C D i) u v) s x)
    (herr : ∀ i, δ^k * ‖iteratedFDerivWithin ℝ k
      (materialTensorComponent ψ (quarticDefectCoefficient μ T F A B C D i) u v) s x‖ ≤ e i) :
    ContDiffWithinAt ℝ k (materialQuarticLowDefect (t^2) t μ T ψ F A B C D u v) s x ∧
    δ^k * ‖iteratedFDerivWithin ℝ k (materialQuarticLowDefect (t^2) t μ T ψ F A B C D u v) s x‖ ≤
      ∑ i : Fin 4, |t|^(i.val+1) * e i := by
  rw [materialQuarticLowDefect_eq_four]
  simpa only [abs_pow] using weighted_jet_sum hs.uniqueDiffOn hx hδ (fun i : Fin 4 => t^(i.val+1))
    e (fun i => materialTensorComponent ψ (quarticDefectCoefficient μ T F A B C D i) u v) hreg herr

/-- At h = t², the same actual V satisfies the velocity and full comparison
bounds as soon as its four separate low coefficient errors and the four
velocity tables are available. The low and high budgets are added explicitly. -/
theorem materialQuartic_return_bound_of_four {k : ℕ} {s : Set E} (hs : IsOpen s)
    {x : E} (hx : x ∈ s) (t μ : ℝ) (T : SymmetricTensorSection (I := I) (M := M))
    (ψ : E → M) (F A B C D : M → Ambient) (u v : E) {δ a b c d : ℝ} (hδ : 0 ≤ δ)
    (hψ : ∀ y ∈ s, MDifferentiableAt 𝓘(ℝ,E) I ψ y)
    (hA : ContMDiff I 𝓘(ℝ,Ambient) ∞ A) (hB : ContMDiff I 𝓘(ℝ,Ambient) ∞ B)
    (hC : ContMDiff I 𝓘(ℝ,Ambient) ∞ C) (hD : ContMDiff I 𝓘(ℝ,Ambient) ∞ D)
    (ha : NativeVelocityTable (k+2) s x δ (A ∘ ψ) a) (hb : NativeVelocityTable (k+2) s x δ (B ∘ ψ) b)
    (hc : NativeVelocityTable (k+2) s x δ (C ∘ ψ) c) (hd : NativeVelocityTable (k+2) s x δ (D ∘ ψ) d)
    (e : Fin 4 → ℝ)
    (hreg : ∀ i, ContDiffWithinAt ℝ k
      (materialTensorComponent ψ (quarticDefectCoefficient μ T F A B C D i) u v) s x)
    (herr : ∀ i, δ^k * ‖iteratedFDerivWithin ℝ k
      (materialTensorComponent ψ (quarticDefectCoefficient μ T F A B C D i) u v) s x‖ ≤ e i) :
    let W := quarticPosition t A B C D
    δ^(k+2) * ‖iteratedFDerivWithin ℝ (k+2) (fderivWithin ℝ (W ∘ ψ) s) s x‖ ≤
      |t| * a + |t|^2*b + |t|^3*c + |t|^4*d ∧
    δ^k * ‖iteratedFDerivWithin ℝ k
      (materialTensorComponent ψ (comparisonResidual (t^2) μ T F W) u v) s x‖ ≤
      (∑ i : Fin 4, |t|^(i.val+1) * e i) + 2^k * quarticTailPrice t a b c d * (‖u‖*‖v‖) := by
  obtain ⟨hl, he⟩ := materialQuarticLowDefect_bound_of_four hs hx t μ T ψ F A B C D u v hδ e hreg herr
  exact materialQuartic_velocity_and_comparison_bound hs hx (t^2) t μ T ψ F A B C D u v hδ
    hψ hA hB hC hD ha hb hc hd hl he

#print axioms materialQuartic_return_bound_of_four
#print axioms materialQuarticLowDefect_eq_four
#print axioms materialQuarticLowDefect_bound_of_four

end CriticalEmbedding.Correction.Phase1
