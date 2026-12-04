import CriticalEmbedding.Endpoint.InstalledHeight
import CriticalEmbedding.Reference.HeightCharts
import CriticalEmbedding.Reference.HeightPathControl

/-!
# Height reserves before and after finite installation

The initial height fixes its two margins before any installation choices.
For a finite history with that initial projected height, only the operations
actually performed enter the derivative and displacement sums. The output
applies to the installed position itself, in the intrinsic distance of the
same supplied smooth metric (TeX 224–231, 2264–2267, 2303–2307, 3702–3714).
-/

noncomputable section

open Bundle Manifold
open scoped BigOperators ContDiff Manifold NNReal

namespace CriticalEmbedding.Endpoint

variable {n a : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The raw projected injective immersion supplies its margins first. Every
later finite installation satisfying the two strict budgets retains the stated
reserves for its actual endpoint. Neither the recurrence nor its estimates
are required after the final installation step. Only the initial height
is fixed; the other coordinates of the raw map may depend on later choices. -/
theorem exists_heightMargins_before_finite_installation
    (auxiliary : Reference.Draft.Metric n M) (b : M → E a)
    (hs : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 b) (hi : Function.Injective b)
    (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) b x)) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
      ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    ∃ cb db : ℝ, Reference.Draft.heightMargins b d cb db ∧
      ∀ (N K : ℕ) (project : E N →L[ℝ] E a) (F U : ℕ → M → E N)
        (lip : ℕ → ℝ≥0) (val : ℕ → ℝ) (L η : ℝ),
        (∀ x, project (F 0 x) = b x) →
        (∀ j < K, ∀ x, F (j + 1) x = F j x + U j x) →
        (∀ j < K, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 (fun x ↦ project (U j x))) →
        (∀ j < K, ∀ x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) (fun y ↦ project (U j y)) x‖
          ≤ (lip j : ℝ)) →
        (∀ j < K, ∀ x, ‖project (U j x)‖ ≤ val j) →
        (∑ j ∈ Finset.range K, (lip j : ℝ)) ≤ L → (∑ j ∈ Finset.range K, val j) ≤ η →
        L < cb → 2 * η < db →
        Reference.Draft.heightMargins (fun x ↦ project (F K x)) d (cb - L) (db - 2 * η) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
    ⟨auxiliary.toRiemannianMetric⟩
  intro d
  obtain ⟨cb, db, hb⟩ := Reference.exists_heightMargins_of_injective_immersion
    auxiliary b hs hi hd
  refine ⟨cb, db, hb, ?_⟩
  intro N K project F U lip val L η hstart hstep hreg hD hval hsumLip hsumVal hL hη
  have hmove (x : M) :
      project (F K x) - b x = ∑ j ∈ Finset.range K, project (U j x) := by
    rw [← hstart x]
    calc
      _ = ∑ j ∈ Finset.range K, (project (F (j + 1) x) - project (F j x)) :=
        (Finset.sum_range_sub (fun j ↦ project (F j x)) K).symm
      _ = _ := Finset.sum_congr rfl fun j hj ↦ by simp [hstep j (Finset.mem_range.mp hj)]
  apply heightMargins_of_perturbation b
    (fun x ↦ project (F K x)) d hb hL hη
  · intro x y hxy
    rw [hmove, hmove, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range K, ‖project (U j x) - project (U j y)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range K, (lip j : ℝ) * d x y := by
        apply Finset.sum_le_sum
        intro j hj
        have hjK := Finset.mem_range.mp hj
        exact Reference.height_norm_sub_le_intrinsic auxiliary (hreg j hjK) (lip j)
          (hD j hjK) x y hxy
      _ = (∑ j ∈ Finset.range K, (lip j : ℝ)) * d x y := (Finset.sum_mul _ _ _).symm
      _ ≤ L * d x y := mul_le_mul_of_nonneg_right hsumLip ENNReal.toReal_nonneg
  · intro x
    rw [hmove]
    exact (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun j hj ↦ hval j (Finset.mem_range.mp hj) x).trans hsumVal)

#print axioms exists_heightMargins_before_finite_installation

end CriticalEmbedding.Endpoint
