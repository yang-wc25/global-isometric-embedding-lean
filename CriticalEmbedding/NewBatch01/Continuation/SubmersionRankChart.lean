module

public import CriticalEmbedding.NewBatch01.OrdinaryHost

/-!
# The same submersion inverse on the actual rank stratum

First retain the genuine forward map `(S,P)` and its analytic inverse as an
open partial homeomorphism. Then restrict this same map to a predicate on its
first coordinate. The predicate need not define an ambient open set.
-/

@[expose] public noncomputable section

open Set Filter Topology Module
open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.NewBatch01

section AnalyticCompletion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Retain the same actual submersion and the same analytic inverse on common
open sets. The forward map is `(S,P)` on the entire ambient domain. -/
theorem exists_analytic_submersion_openChart
    (S : E → F) (T : E →L[ℝ] F) (h0 : S 0 = 0)
    (ha : AnalyticAt ℝ S 0) (hd : HasFDerivAt S T 0) (ht : Function.Surjective T) :
    ∃ (A : E ≃L[ℝ] F × (Fin (finrank ℝ T.ker) → ℝ))
      (e : OpenPartialHomeomorph E (F × (Fin (finrank ℝ T.ker) → ℝ))),
      (∀ x, (A x).1 = T x) ∧ (∀ x, e x = (S x, (A x).2)) ∧
      0 ∈ e.source ∧ e 0 = 0 ∧
      AnalyticOnNhd ℝ e e.source ∧ AnalyticOnNhd ℝ e.symm e.target := by
  let : FiniteDimensional ℝ F := Module.Finite.of_surjective T.toLinearMap ht
  obtain ⟨A,φ,ε,hε,hA,_,_,hφan,hR,hL⟩ :=
    exists_analytic_submersion_chart S T h0 ha hd ht
  let Z := F × (Fin (finrank ℝ T.ker) → ℝ)
  let H : E → Z := fun x => (S x, (A x).2)
  let B : Set Z := Metric.ball 0 ε
  let W : Set E := interior {x | H x ∈ B ∧ φ (H x) = x} ∩
    {x | AnalyticAt ℝ H x}
  let V : Set Z := B ∩ φ ⁻¹' W
  let P' := (ContinuousLinearMap.snd ℝ F (Fin (finrank ℝ T.ker) → ℝ)).comp A.toContinuousLinearMap
  have hH : AnalyticAt ℝ H 0 := ha.prod (P'.analyticAt 0)
  have hH0 : H 0 = 0 := by
    change (S 0, (A 0).2) = (0,0)
    simp [h0]
  have hnear : ∀ᶠ x in 𝓝 0, H x ∈ B := by
    apply hH.continuousAt
    rw [hH0]
    exact Metric.ball_mem_nhds _ hε
  have hW0 : 0 ∈ W := ⟨mem_interior_iff_mem_nhds.mpr (hnear.and hL), hH⟩
  have hWo : IsOpen W := isOpen_interior.inter (isOpen_analyticAt ℝ H)
  have hVo : IsOpen V := hφan.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hWo
  let e : OpenPartialHomeomorph E Z := {
    toFun := H
    invFun := φ
    source := W
    target := V
    map_source' := by
      intro x hx
      have hx' := interior_subset (s := {x | H x ∈ B ∧ φ (H x) = x}) hx.1
      refine ⟨hx'.1,?_⟩
      change φ (H x) ∈ W
      rw [hx'.2]
      exact hx
    map_target' := fun _ hx => hx.2
    left_inv' := by
      intro x hx
      exact (interior_subset (s := {x | H x ∈ B ∧ φ (H x) = x}) hx.1).2
    right_inv' := fun z hz => hR z hz.1
    open_source := hWo
    open_target := hVo
    continuousOn_toFun := fun _ hx => hx.2.continuousAt.continuousWithinAt
    continuousOn_invFun := fun _ hz => (hφan _ hz.1).continuousAt.continuousWithinAt }
  exact ⟨A,e,hA,fun _ => rfl,hW0,hH0,fun _ hx => hx.2,fun _ hz => hφan _ hz.1⟩

end AnalyticCompletion

section PredicateRestriction

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The ambient inverse on the declared target, with an explicit seed elsewhere. -/
def predicateInverse
    (e : OpenPartialHomeomorph X (Y × Z)) (S : X → Y)
    (he : ∀ x, (e x).1 = S x) (p : Y → Prop) (seed : {x : X // p (S x)})
    (z : {z : Y × Z // p z.1}) : {x : X // p (S x)} := by
  classical
  exact if hz : z.val ∈ e.target then
    ⟨e.symm z.val, by
      have h := congrArg Prod.fst (e.right_inv hz)
      rw [he] at h
      rw [h]
      exact z.property⟩
    else seed

theorem predicateInverse_val
    (e : OpenPartialHomeomorph X (Y × Z)) (S : X → Y)
    (he : ∀ x, (e x).1 = S x) (p : Y → Prop) (seed : {x : X // p (S x)})
    (z : {z : Y × Z // p z.1}) (hz : z.val ∈ e.target) :
    (predicateInverse e S he p seed z).val = e.symm z.val := by
  classical
  simp [predicateInverse, hz]

/-- Restrict the same completed submersion to a predicate on its first
coordinate, using the relative topologies of both subtypes. A seed only
totalizes the inverse outside its declared target. -/
def submersionPredicateChart
    (e : OpenPartialHomeomorph X (Y × Z)) (S : X → Y)
    (he : ∀ x, (e x).1 = S x) (p : Y → Prop) (seed : {x : X // p (S x)}) :
    OpenPartialHomeomorph {x : X // p (S x)} {z : Y × Z // p z.1} where
  toFun := fun x => ⟨e x.val, by rw [he]; exact x.property⟩
  invFun := predicateInverse e S he p seed
  source := {x | x.val ∈ e.source}
  target := {z | z.val ∈ e.target}
  map_source' := fun _ hx => e.map_source hx
  map_target' := by
    intro z hz
    change (predicateInverse e S he p seed z).val ∈ e.source
    rw [predicateInverse_val e S he p seed z hz]
    exact e.map_target hz
  left_inv' := by
    intro x hx
    apply Subtype.ext
    rw [predicateInverse_val e S he p seed _ (e.map_source hx)]
    exact e.left_inv hx
  right_inv' := by
    intro z hz
    apply Subtype.ext
    change e (predicateInverse e S he p seed z).val = z.val
    rw [predicateInverse_val e S he p seed z hz]
    exact e.right_inv hz
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage continuous_subtype_val
  continuousOn_toFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hz => hz)).congr
    intro z hz
    exact predicateInverse_val e S he p seed z hz

theorem submersionPredicateChart_apply
    (e : OpenPartialHomeomorph X (Y × Z)) (S : X → Y)
    (he : ∀ x, (e x).1 = S x) (p : Y → Prop) (seed : {x : X // p (S x)})
    (x : {x : X // p (S x)}) :
    ((submersionPredicateChart e S he p seed) x).val = e x.val := rfl

theorem submersionPredicateChart_symm_apply
    (e : OpenPartialHomeomorph X (Y × Z)) (S : X → Y)
    (he : ∀ x, (e x).1 = S x) (p : Y → Prop) (seed : {x : X // p (S x)})
    (z : {z : Y × Z // p z.1}) (hz : z.val ∈ e.target) :
    ((submersionPredicateChart e S he p seed).symm z).val = e.symm z.val :=
  predicateInverse_val e S he p seed z hz

end PredicateRestriction

section AnalyticHost

variable {E F G P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Compose an analytic chart of the actual model stratum with this very same
inverse submersion chart. Both the ordinary set and its ambient reading remain
unchanged by the restriction. -/
theorem analyticAt_submersionPredicate_host
    (e : OpenPartialHomeomorph E (F × G)) (S : E → F)
    (he : ∀ x, (e x).1 = S x) (p : F → Prop) (seed : {x : E // p (S x)})
    (g : P → {z : F × G // p z.1}) (a : P)
    (hg : AnalyticAt ℝ (fun y => (g y).val) a)
    (ha : (g a).val ∈ e.target) (hi : AnalyticAt ℝ e.symm (g a).val) :
    AnalyticAt ℝ (fun y => ((submersionPredicateChart e S he p seed).symm (g y)).val) a := by
  apply (hi.comp (f := fun y : P => (g y).val) hg).congr
  filter_upwards [hg.continuousAt (e.open_target.mem_nhds ha)] with y hy
  exact (submersionPredicateChart_symm_apply e S he p seed (g y) hy).symm

end AnalyticHost

end CriticalEmbedding.NewBatch01
