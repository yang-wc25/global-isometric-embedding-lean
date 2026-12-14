import CriticalEmbedding.Feedback.HistoryCovectorMaps
import CriticalEmbedding.Installation.NativeNaturality
import CriticalEmbedding.Installation.InitialShapeRadius

/-! # Transport of the observed second form

Differentiate the first chain rule on the overlap itself. The already
registered inverse differential identifies the normal projection.
Thus the chart acceleration vanishes from the full bilinear array.
-/

noncomputable section
open Set Filter Function Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence.Smoothing Installation
open Installation.PolarGap
variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E N
local notation "IM" => 𝓘(ℝ,X)

theorem history_chart_second
    (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (ob own : OpenPartialHomeomorph M X)
    (o : ob ∈ maximalAtlas IM ∞ M) (i : own ∈ maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ ob.target) (active : ob.symm z ∈ own.source) :
    let f := F ∘ (ob.symm : X → M)
    let g := F ∘ (own.symm : X → M)
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ back z
    firstJetNormal (fderiv ℝ f z) = firstJetNormal (fderiv ℝ g (back z)) ∧
    ∀ u v, nativeSecondFormArray f z u v = nativeSecondFormArray g (back z) (J u) (J v) := by
  intro f g back J
  let U := ob.target ∩ (ob.symm : X → M) ⁻¹' own.source
  have opened : IsOpen U := ob.isOpen_inter_preimage_symm own.open_source
  have here : z ∈ U := ⟨hz,active⟩
  have stay (y) (hy : y ∈ U) : own.target ∈ 𝓝 (back y) :=
    own.open_target.mem_nhds (own.map_source hy.2)
  have transition : ContDiffOn ℝ ∞ back U := maximalTransition_contDiffOn i o
  have chart : ContDiffOn ℝ ∞ g own.target :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas i)).contDiffOn
  have inner (y) (hy : y ∈ U) : DifferentiableAt ℝ back y :=
    (transition.contDiffAt (opened.mem_nhds hy)).differentiableAt (by simp)
  have identity : EqOn f (g ∘ back) U := by
    intro y hy
    exact (congrArg F (own.left_inv hy.2)).symm
  have first : EqOn (fderiv ℝ f) (fun y => (fderiv ℝ g (back y)).comp (fderiv ℝ back y)) U :=
    fun y hy => (identity.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq.trans
      (fderiv_comp y ((chart.contDiffAt (stay y hy)).differentiableAt (by simp)) (inner y hy))
  have onto : Surjective J := by
    let B := fderiv ℝ ((ob : M → X) ∘ (own.symm : X → M)) (back z)
    exact fun y => ⟨B y,DFunLike.congr_fun (history_chart_differentials ob own o i z hz active).1 y⟩
  have normal : firstJetNormal (fderiv ℝ f z) = firstJetNormal (fderiv ℝ g (back z)) :=
    (congrArg (fun D₀ : X →L[ℝ] Y => firstJetNormal D₀) (first here)).trans
      (firstJetNormal_comp_surjective _ _ onto)
  have outerD := ((chart.fderiv_of_isOpen own.open_target (m:=∞) (by simp)).contDiffAt
    (stay z here)).differentiableAt (by simp)
  have innerD := ((transition.fderiv_of_isOpen opened (m:=∞) (by simp)).contDiffAt
    (opened.mem_nhds here)).differentiableAt (by simp)
  have second := (outerD.hasFDerivAt.comp z (inner z here).hasFDerivAt).clm_comp innerD.hasFDerivAt
  refine ⟨normal,?_⟩
  intro u v
  have rule : fderiv ℝ (fderiv ℝ f) z u v =
      fderiv ℝ g (back z) (fderiv ℝ (fderiv ℝ back) z u v) +
      fderiv ℝ (fderiv ℝ g) (back z) (J u) (J v) :=
    congrArg (fun T : X →L[ℝ] X →L[ℝ] Y => T u v)
      ((first.eventuallyEq_of_mem (opened.mem_nhds here)).fderiv_eq.trans second.fderiv)
  have tangent (w : X) :
      (firstJetNormal (fderiv ℝ g (back z))).starProjection (fderiv ℝ g (back z) w) = 0 := by
    change ((fderiv ℝ g (back z)).range)ᗮ.starProjection _ = _
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr
      (show fderiv ℝ g (back z) w ∈ (fderiv ℝ g (back z)).range from ⟨w,rfl⟩),sub_self]
  change (firstJetNormal (fderiv ℝ f z)).starProjection (fderiv ℝ (fderiv ℝ f) z u v) = _
  have projection : (firstJetNormal (fderiv ℝ f z)).starProjection =
      (firstJetNormal (fderiv ℝ g (back z))).starProjection :=
    congrArg (fun K : Submodule ℝ Y => K.starProjection) normal
  rw [projection,rule,map_add,tangent,zero_add]
  <;> rfl

#print axioms history_chart_second

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
