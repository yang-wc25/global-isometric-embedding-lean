import CriticalEmbedding.Feedback.HistoryCovectorMaps

/-! # Uniform first-owner frequency drift

Compare the two frequencies in the original reference chart before
transporting to the observing grid. A single second derivative bound
on the first-to-second transition suffices. The price is fixed before
choosing the dilation, the owners or a surviving signed word.
-/

noncomputable section
open Set Function Filter Metric Manifold IsManifold
open scoped ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence.Smoothing
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Cov" => StrongDual ℝ X
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_jacobian_drift {L : Type*} [Fintype L]
    (chart : L → OpenPartialHomeomorph M X) (smooth : ∀ i, chart i ∈ maximalAtlas IM ∞ M)
    (window : L → Set M) (compact : ∀ i, IsCompact (window i))
    (inside : ∀ i, window i ⊆ (chart i).source) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∀ (center : L → X) (scale : Pos), (scale:ℝ) ≤ 1 →
    ∀ i j (K : Set X), Convex ℝ K →
      let e := nativeChart (chart i) (center i) scale
      let d := nativeChart (chart j) (center j) scale
      let f := (d : M → X) ∘ (e.symm : X → M)
      (∀ q ∈ K, q ∈ e.target ∧ e.symm q ∈ window j ∩ window i) →
      ∀ x ∈ K, ∀ z ∈ K,
        let C := fderiv ℝ f x
        let Z := fderiv ℝ f z
        ‖C‖ ≤ bound ∧ ‖C-Z‖ ≤ bound^2*dist x z ∧
        ∀ η ξ : Cov, ‖η.comp C-ξ.comp Z‖ ≤ ‖η-ξ‖*bound+‖ξ‖*(bound^2*dist x z) := by
  obtain ⟨bound,one,paid⟩ :=
    compact_material_native_transition_price chart smooth window compact inside 2
  refine ⟨bound,one,?_⟩
  intro center scale small i j K convex e d f place x hx z hz C Z
  let U := e.target ∩ e.symm ⁻¹' d.source
  have op : IsOpen U := e.isOpen_inter_preimage_symm d.open_source
  have valid (q) (hq : q ∈ K) : q ∈ U :=
    ⟨(place q hq).1,inside j (place q hq).2.1⟩
  have smooth₁ : ContDiffOn ℝ ∞ f U := maximalTransition_contDiffOn
    (nativeChart_mem_maximalAtlas (smooth j) _ _) (nativeChart_mem_maximalAtlas (smooth i) _ _)
  have smooth₂ := smooth₁.fderiv_of_isOpen op (m:=∞) (by simp)
  have first : ‖C‖ ≤ bound := by
    simpa only [norm_iteratedFDeriv_one,pow_one] using
      paid j i (center j) (center i) scale small 1 le_rfl (by decide) x
        (place x hx).1 (place x hx).2
  have second (q) (hq : q ∈ K) : ‖fderiv ℝ (fderiv ℝ f) q‖ ≤ bound^2 := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact paid j i (center j) (center i) scale small 2 (by decide) le_rfl q
      (place q hq).1 (place q hq).2
  have moved : ‖C-Z‖ ≤ bound^2*dist x z := by
    rw [dist_eq_norm]
    exact convex.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => (smooth₂.contDiffAt (op.mem_nhds (valid q hq))).differentiableAt (by simp))
      second hz hx
  refine ⟨first,moved,?_⟩
  intro η ξ
  have split : η.comp C-ξ.comp Z = (η-ξ).comp C+ξ.comp (C-Z) := by
    ext y
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add
    (((η-ξ).opNorm_comp_le C).trans (mul_le_mul_of_nonneg_left first (norm_nonneg _)))
    ((ξ.opNorm_comp_le (C-Z)).trans (mul_le_mul_of_nonneg_left moved (norm_nonneg _))))

#print axioms history_jacobian_drift

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
