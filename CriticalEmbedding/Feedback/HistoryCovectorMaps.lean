import CriticalEmbedding.Convergence.Smoothing.CompactNativeTransitions

/-! # Two-owner transport in the registered pencil

For the chosen pair, the first owner's point determines the
transition. The second frequency is composed with its derivative.
Both directions have a common bound purchased on the original
compact chart buffers before the scale and the site are chosen.
-/

noncomputable section
open Set Function Filter Manifold IsManifold
open scoped ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence.Smoothing
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Cov" => StrongDual ℝ X
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_chart_differentials (e d : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (inside : e.symm z ∈ d.source) :
    let f := (d : M → X) ∘ (e.symm : X → M)
    let g := (e : M → X) ∘ (d.symm : X → M)
    let A := fderiv ℝ f z
    let B := fderiv ℝ g (f z)
    A.comp B = ContinuousLinearMap.id ℝ X ∧ B.comp A = ContinuousLinearMap.id ℝ X := by
  intro f g A B
  have U := (e.isOpen_inter_preimage_symm d.open_source).mem_nhds
    (show z ∈ e.target ∩ e.symm ⁻¹' d.source from ⟨hz,inside⟩)
  have left : d.symm (f z) = e.symm z := d.left_inv inside
  have fixed : g (f z) = z := (congrArg e left).trans (e.right_inv hz)
  have V := (d.isOpen_inter_preimage_symm e.open_source).mem_nhds
    (show f z ∈ d.target ∩ d.symm ⁻¹' e.source from
      ⟨d.map_source inside,show d.symm (f z) ∈ e.source by rw [left]; exact e.map_target hz⟩)
  have df : DifferentiableAt ℝ f z :=
    ((maximalTransition_contDiffOn hd he).contDiffAt U).differentiableAt (by simp)
  have dg : DifferentiableAt ℝ g (f z) :=
    ((maximalTransition_contDiffOn he hd).contDiffAt V).differentiableAt (by simp)
  have inverse : f ∘ g =ᶠ[𝓝 (f z)] id := by
    filter_upwards [V] with y hy
    change d (e.symm (e (d.symm y))) = y
    rw [e.left_inv hy.2,d.right_inv hy.1]
  have forward : g ∘ f =ᶠ[𝓝 z] id := by
    filter_upwards [U] with y hy
    change e (d.symm (d (e.symm y))) = y
    rw [d.left_inv hy.2,e.right_inv hy.1]
  have back := fderiv_comp (f z)
    (show DifferentiableAt ℝ f (g (f z)) by rwa [fixed]) dg
  rw [fixed] at back
  exact ⟨back.symm.trans (inverse.fderiv_eq.trans (by simp only [fderiv_id])),
    (fderiv_comp z dg df).symm.trans (forward.fderiv_eq.trans (by simp only [fderiv_id]))⟩

#print axioms history_chart_differentials

theorem history_covector_equiv (A B : X →L[ℝ] X) (bound : ℝ) (nn : 0 ≤ bound)
    (left : A.comp B = ContinuousLinearMap.id ℝ X) (right : B.comp A = ContinuousLinearMap.id ℝ X)
    (cost : ‖B‖ ≤ bound) :
    ∃ L : Cov ≃L[ℝ] Cov, (∀ ξ, L ξ = ξ.comp A) ∧ (∀ ξ, L.symm ξ = ξ.comp B) ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ bound := by
  let T : Cov ≃ₗ[ℝ] Cov := {
    toFun := fun ξ => ξ.comp A
    invFun := fun ξ => ξ.comp B
    left_inv := fun ξ => by
      ext x
      change ξ ((A.comp B) x) = ξ x
      rw [left] <;> rfl
    right_inv := fun ξ => by
      ext x
      change ξ ((B.comp A) x) = ξ x
      rw [right] <;> rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine ⟨T.toContinuousLinearEquiv,fun _ => rfl,fun _ => rfl,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ nn
  intro ξ
  change ‖ξ.comp B‖ ≤ bound*‖ξ‖
  rw [mul_comm]
  exact (ξ.opNorm_comp_le B).trans (mul_le_mul_of_nonneg_left cost (norm_nonneg _))

#print axioms history_covector_equiv

theorem history_covector_purchase [T2Space M] {L : Type*} [Fintype L]
    (chart : L → OpenPartialHomeomorph M X) (smooth : ∀ i, chart i ∈ maximalAtlas IM ∞ M)
    (window : L → Set M) (compact : ∀ i, IsCompact (window i))
    (inside : ∀ i, window i ⊆ (chart i).source) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∀ (center : L → X) (scale : Pos), (scale:ℝ) ≤ 1 →
    ∀ i j z,
      let e := nativeChart (chart i) (center i) scale
      let d := nativeChart (chart j) (center j) scale
      z ∈ e.target → e.symm z ∈ window i → e.symm z ∈ window j →
      let f := (d : M → X) ∘ (e.symm : X → M)
      let g := (e : M → X) ∘ (d.symm : X → M)
      ∃ T : Cov ≃L[ℝ] Cov, (∀ ξ, T ξ = ξ.comp (fderiv ℝ f z)) ∧
        (∀ ξ, T.symm ξ = ξ.comp (fderiv ℝ g (f z))) ∧
        ‖T.symm.toContinuousLinearMap‖ ≤ bound := by
  obtain ⟨bound,unit,paid⟩ := compact_material_native_transition_price chart smooth window compact inside 1
  refine ⟨bound,unit,?_⟩
  intro center scale small i j z e d hz hi hj f g
  have here : e.symm z ∈ d.source := inside j hj
  have jac := history_chart_differentials e d (nativeChart_mem_maximalAtlas (smooth i) _ _)
    (nativeChart_mem_maximalAtlas (smooth j) _ _) z hz here
  refine history_covector_equiv _ _ bound (zero_le_one.trans unit) jac.1 jac.2 ?_
  have both : d.symm (f z) ∈ window i ∩ window j := by
    rw [show d.symm (f z) = e.symm z from d.left_inv here]
    exact ⟨hi,hj⟩
  have val := paid i j (center i) (center j) scale small 1 le_rfl le_rfl
    (f z) (d.map_source here) both
  simpa only [norm_iteratedFDeriv_one,pow_one] using val

#print axioms history_covector_purchase

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
