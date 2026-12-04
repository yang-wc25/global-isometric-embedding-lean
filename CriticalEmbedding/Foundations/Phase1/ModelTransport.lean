import CriticalEmbedding.Foundations.Phase1.BundleKernel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Changing the model of a smooth vector prebundle

A continuous linear equivalence of models suffices; it need not be an isometry.
The dependent fibers and their topologies are kept, the charts are
postcomposed with the fixed equivalence and the overlap matrices are
conjugated by it. The total spaces have distinct model tags.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Phase1

section Prebundle

variable {B F G : Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]

/-- The underlying fiber element and base point are unchanged by the model tag. -/
def modelRetag (p : TotalSpace F E) : TotalSpace G E := ⟨p.1, p.2⟩

/-- A pretrivialization in the new model, acting on the same dependent fibers. -/
def recoordPretrivialization (t : F ≃L[ℝ] G) (e : Pretrivialization F (π F E)) :
    Pretrivialization G (π G E) where
  toFun p := (p.1, t (e (modelRetag p)).2)
  invFun p := ⟨p.1, e.symm p.1 (t.symm p.2)⟩
  source := TotalSpace.proj ⁻¹' e.baseSet
  target := e.baseSet ×ˢ univ
  map_source' := fun _ h ↦ ⟨h, mem_univ _⟩
  map_target' := fun _ h ↦ h.1
  left_inv' := by
    rintro ⟨x,v⟩ hx
    have h : x ∈ e.baseSet := hx
    apply congrArg (TotalSpace.mk x)
    change e.symm x (t.symm (t (e ⟨x, v⟩).2)) = v
    rw [t.symm_apply_apply, e.symm_apply_apply_mk h]
  right_inv' := by
    rintro ⟨x,v⟩ hx
    have h : x ∈ e.baseSet := hx.1
    apply Prod.ext
    · rfl
    change t (e ⟨x, e.symm x (t.symm v)⟩).2 = v
    rw [e.apply_mk_symm h, t.apply_symm_apply]
  open_target := e.open_baseSet.prod isOpen_univ
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem recoordPretrivialization_isLinear (t : F ≃L[ℝ] G) (e : Pretrivialization F (π F E))
    (he : e.IsLinear ℝ) : (recoordPretrivialization t e).IsLinear ℝ where
  linear x hx := by
    have h : x ∈ e.baseSet := hx
    exact (t.toLinearEquiv.toLinearMap.comp (e.linearEquivAt ℝ x h).toLinearMap).isLinear

theorem recoordPretrivialization_symm (t : F ≃L[ℝ] G) (e : Pretrivialization F (π F E))
    {x : B} (hx : x ∈ e.baseSet) (u : G) :
    (recoordPretrivialization t e).symm x u = e.symm x (t.symm u) := by
  rw [Pretrivialization.symm_apply (recoordPretrivialization t e) hx]
  rfl

/-- Changing the coordinates on a model conjugates each actual transition. -/
def recoordTransition (t : F ≃L[ℝ] G) (A : B → F →L[ℝ] F) (x : B) : G →L[ℝ] G :=
  t.toContinuousLinearMap.comp ((A x).comp t.symm.toContinuousLinearMap)

theorem recoordTransition_apply (t : F ≃L[ℝ] G) (e d : Pretrivialization F (π F E))
    (A : B → F →L[ℝ] F)
    (hA : ∀ x ∈ e.baseSet ∩ d.baseSet, ∀ v, A x v = (d ⟨x, e.symm x v⟩).2)
    {x : B} (hx : x ∈ e.baseSet ∩ d.baseSet) (u : G) :
    recoordTransition t A x u =
      (recoordPretrivialization t d ⟨x, (recoordPretrivialization t e).symm x u⟩).2 := by
  change t (A x (t.symm u)) = t (d ⟨x, (recoordPretrivialization t e).symm x u⟩).2
  rw [recoordPretrivialization_symm t e hx.1, hA x hx]

/-- A new vector prebundle on the original fibers with a new fixed model. -/
def recoordVectorPrebundle (a : VectorPrebundle ℝ F E) (t : F ≃L[ℝ] G) :
    VectorPrebundle ℝ G E where
  pretrivializationAtlas := recoordPretrivialization t '' a.pretrivializationAtlas
  pretrivializationAt := fun b ↦ recoordPretrivialization t (a.pretrivializationAt b)
  mem_base_pretrivializationAt := a.mem_base_pretrivializationAt
  pretrivialization_mem_atlas b := ⟨_, a.pretrivialization_mem_atlas b, rfl⟩
  pretrivialization_linear' := by
    rintro _ ⟨e, he, rfl⟩
    exact recoordPretrivialization_isLinear t e (a.pretrivialization_linear' e he)
  exists_coordChange := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩
    obtain ⟨A, hA, hv⟩ := a.exists_coordChange e he d hd
    exact ⟨recoordTransition t A, continuousOn_const.clm_comp (hA.clm_comp continuousOn_const),
      fun _ hx ↦ recoordTransition_apply t e d A hv hx⟩
  totalSpaceMk_isInducing := by
    intro x
    let e := a.pretrivializationAt x
    let H := (Homeomorph.refl B).prodCongr t.toHomeomorph
    have h := H.isInducing.comp (a.totalSpaceMk_isInducing x)
    convert h using 1
    funext v
    apply Prod.ext
    · exact (e.coe_fst' (x := ⟨x,v⟩) (a.mem_base_pretrivializationAt x)).symm
    · rfl

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [ChartedSpace HB B] (I : ModelWithCorners ℝ EB HB)

theorem recoordVectorPrebundle_isContMDiff (a : VectorPrebundle ℝ F E) (t : F ≃L[ℝ] G)
    {k : ℕ∞ω} [ha : a.IsContMDiff I k] : (recoordVectorPrebundle a t).IsContMDiff I k where
  exists_contMDiffCoordChange := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩
    obtain ⟨A, hA, hv⟩ := ha.exists_contMDiffCoordChange e he d hd
    exact ⟨recoordTransition t A, contMDiffOn_const.clm_comp (hA.clm_comp contMDiffOn_const),
      fun _ hx ↦ recoordTransition_apply t e d A hv hx⟩

/-- The identity on all fiber elements gives a homeomorphism across the two
model tags and their actual prebundle topologies. -/
def recoordTotalHomeomorph (a : VectorPrebundle ℝ F E) (t : F ≃L[ℝ] G) :
    letI := a.totalSpaceTopology
    letI := (recoordVectorPrebundle a t).totalSpaceTopology
    TotalSpace F E ≃ₜ TotalSpace G E := by
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := (recoordVectorPrebundle a t).totalSpaceTopology
  letI := (recoordVectorPrebundle a t).toFiberBundle
  refine {
    toFun := modelRetag
    invFun := modelRetag
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_iff_continuousAt.mpr ?_
    continuous_invFun := continuous_iff_continuousAt.mpr ?_ }
  · intro p
    apply (FiberBundle.continuousAt_totalSpace (E := E) G _).mpr
    have h := (FiberBundle.continuousAt_totalSpace (E := E) F (id : TotalSpace F E → _) (x₀ := p)).mp continuousAt_id
    exact ⟨h.1, t.continuous.continuousAt.comp h.2⟩
  · intro p
    apply (FiberBundle.continuousAt_totalSpace (E := E) F _).mpr
    have h := (FiberBundle.continuousAt_totalSpace (E := E) G (id : TotalSpace G E → _) (x₀ := p)).mp continuousAt_id
    refine ⟨h.1, ?_⟩
    have hh := t.symm.continuous.continuousAt.comp h.2
    apply hh.congr_of_eventuallyEq
    filter_upwards with y
    change ((a.pretrivializationAt p.1) (modelRetag y)).2 =
      t.symm (t ((a.pretrivializationAt p.1) (modelRetag y)).2)
    exact (t.symm_apply_apply _).symm

/-- The same retagging maps are smooth in both directions. Thus smooth
sections already built in the old model can be transported to the new one. -/
theorem recoordTotalHomeomorph_contMDiff (a : VectorPrebundle ℝ F E) (t : F ≃L[ℝ] G)
    {k : ℕ∞ω} [a.IsContMDiff I k] :
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    letI := (recoordVectorPrebundle a t).totalSpaceTopology
    letI := (recoordVectorPrebundle a t).toFiberBundle
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) k (recoordTotalHomeomorph a t) ∧
      ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, F)) k (recoordTotalHomeomorph a t).symm := by
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := (recoordVectorPrebundle a t).totalSpaceTopology
  letI := (recoordVectorPrebundle a t).toFiberBundle
  constructor
  · intro p
    apply contMDiffAt_totalSpace.mpr
    have h := (contMDiffAt_totalSpace (IB := I) (IM := I.prod 𝓘(ℝ, F)) (n := k)
      (f := (id : TotalSpace F E → TotalSpace F E)) (x₀ := p)).mp contMDiffAt_id
    refine ⟨h.1, ?_⟩
    exact t.toContinuousLinearMap.contDiff.comp_contMDiffAt h.2
  · intro p
    apply contMDiffAt_totalSpace.mpr
    have h := (contMDiffAt_totalSpace (IB := I) (IM := I.prod 𝓘(ℝ, G)) (n := k)
      (f := (id : TotalSpace G E → TotalSpace G E)) (x₀ := p)).mp contMDiffAt_id
    refine ⟨h.1, ?_⟩
    have hh := t.symm.toContinuousLinearMap.contDiff.comp_contMDiffAt h.2
    apply hh.congr_of_eventuallyEq
    filter_upwards with y
    change ((a.pretrivializationAt p.1) (modelRetag y)).2 =
      t.symm (t ((a.pretrivializationAt p.1) (modelRetag y)).2)
    exact (t.symm_apply_apply _).symm

section HomSource

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {D : B → Type*} [∀ x, NormedAddCommGroup (D x)] [∀ x, NormedSpace ℝ (D x)]
  [TopologicalSpace (TotalSpace W D)] [FiberBundle W D] [VectorBundle ℝ W D]

/-- A smooth operator field stays smooth when its source bundle is expressed
in the equivalent model. The source fibers and the operators are literally the
same. This is the interface for a second row family on the held kernel. -/
theorem recoord_hom_source_contMDiff (a : VectorPrebundle ℝ F E) (t : F ≃L[ℝ] G)
    {k : ℕ∞ω} (L : ∀ b, E b →L[ℝ] D b) :
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    letI := a.toVectorBundle
    letI := (recoordVectorPrebundle a t).totalSpaceTopology
    letI := (recoordVectorPrebundle a t).toFiberBundle
    letI := (recoordVectorPrebundle a t).toVectorBundle
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] W)) k (fun x ↦ TotalSpace.mk' (F →L[ℝ] W) x (L x)) →
    ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] W)) k (fun x ↦ TotalSpace.mk' (G →L[ℝ] W) x (L x)) := by
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := (recoordVectorPrebundle a t).totalSpaceTopology
  letI := (recoordVectorPrebundle a t).toFiberBundle
  letI := (recoordVectorPrebundle a t).toVectorBundle
  intro hL i
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  have hcoord : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] W) k
      (fun x ↦ ContinuousLinearMap.inCoordinates F E W D i x i x (L x)) i :=
    ((contMDiffAt_hom_bundle _).mp (hL i)).2
  apply (hcoord.clm_comp (contMDiffAt_const (c := t.symm.toContinuousLinearMap))).congr_of_eventuallyEq
  filter_upwards [(trivializationAt F E i).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E i),
    (trivializationAt W D i).open_baseSet.mem_nhds (mem_baseSet_trivializationAt W D i)] with x hf hw
  have hg : x ∈ (trivializationAt G E i).baseSet := hf
  rw [ContinuousLinearMap.inCoordinates_eq hg hw, ContinuousLinearMap.inCoordinates_eq hf hw]
  apply ContinuousLinearMap.ext
  intro u
  let d := (trivializationAt W D i).continuousLinearEquivAt ℝ x hw
  change d (L x ((recoordPretrivialization t (a.pretrivializationAt i)).symm x u)) =
    d (L x ((a.pretrivializationAt i).symm x (t.symm u)))
  rw [recoordPretrivialization_symm t (a.pretrivializationAt i) hf]

end HomSource

section HomTarget

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {U : B → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [TopologicalSpace (TotalSpace W U)] [FiberBundle W U] [VectorBundle ℝ W U]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]

/-- A smooth operator field stays smooth when the model of its target bundle
is changed. Its values still lie in the very same dependent target fibers. -/
theorem recoord_hom_target_contMDiff (a : VectorPrebundle ℝ F E) (t : F ≃L[ℝ] G)
    {k : ℕ∞ω} (L : ∀ b, U b →L[ℝ] E b) :
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    letI := a.toVectorBundle
    letI := (recoordVectorPrebundle a t).totalSpaceTopology
    letI := (recoordVectorPrebundle a t).toFiberBundle
    letI := (recoordVectorPrebundle a t).toVectorBundle
    ContMDiff I (I.prod 𝓘(ℝ, W →L[ℝ] F)) k (fun x ↦ TotalSpace.mk' (W →L[ℝ] F) x (L x)) →
    ContMDiff I (I.prod 𝓘(ℝ, W →L[ℝ] G)) k (fun x ↦ TotalSpace.mk' (W →L[ℝ] G) x (L x)) := by
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := (recoordVectorPrebundle a t).totalSpaceTopology
  letI := (recoordVectorPrebundle a t).toFiberBundle
  letI := (recoordVectorPrebundle a t).toVectorBundle
  intro hL i
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  have hcoord : ContMDiffAt I 𝓘(ℝ, W →L[ℝ] F) k
      (fun x ↦ ContinuousLinearMap.inCoordinates W U F E i x i x (L x)) i :=
    ((contMDiffAt_hom_bundle _).mp (hL i)).2
  apply ((contMDiffAt_const (c := t.toContinuousLinearMap)).clm_comp hcoord).congr_of_eventuallyEq
  filter_upwards [(trivializationAt F E i).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E i),
    (trivializationAt W U i).open_baseSet.mem_nhds (mem_baseSet_trivializationAt W U i)] with x hf hw
  have hg : x ∈ (trivializationAt G E i).baseSet := hf
  rw [ContinuousLinearMap.inCoordinates_eq hw hg, ContinuousLinearMap.inCoordinates_eq hw hf]
  rfl

end HomTarget

section HomBoth

variable {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : B → Type*}
  [∀ x, NormedAddCommGroup (D x)] [∀ x, NormedSpace ℝ (D x)]

/-- Simultaneous transport of a smooth Hom-section. In the two one-sided
computations, the target equivalence multiplies on the left and the inverse
source equivalence multiplies on the right. -/
theorem recoord_hom_contMDiff (a : VectorPrebundle ℝ F E) (b : VectorPrebundle ℝ W D)
    (t : F ≃L[ℝ] G) (u : W ≃L[ℝ] Z) {k : ℕ∞ω} (L : ∀ x, E x →L[ℝ] D x) :
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    letI := a.toVectorBundle
    letI := b.totalSpaceTopology
    letI := b.toFiberBundle
    letI := b.toVectorBundle
    letI := (recoordVectorPrebundle a t).totalSpaceTopology
    letI := (recoordVectorPrebundle a t).toFiberBundle
    letI := (recoordVectorPrebundle a t).toVectorBundle
    letI := (recoordVectorPrebundle b u).totalSpaceTopology
    letI := (recoordVectorPrebundle b u).toFiberBundle
    letI := (recoordVectorPrebundle b u).toVectorBundle
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] W)) k (fun x ↦ TotalSpace.mk' (F →L[ℝ] W) x (L x)) →
    ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] Z)) k (fun x ↦ TotalSpace.mk' (G →L[ℝ] Z) x (L x)) := by
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := b.totalSpaceTopology
  letI := b.toFiberBundle
  letI := b.toVectorBundle
  letI := (recoordVectorPrebundle a t).totalSpaceTopology
  letI := (recoordVectorPrebundle a t).toFiberBundle
  letI := (recoordVectorPrebundle a t).toVectorBundle
  letI := (recoordVectorPrebundle b u).totalSpaceTopology
  letI := (recoordVectorPrebundle b u).toFiberBundle
  letI := (recoordVectorPrebundle b u).toVectorBundle
  intro h
  exact recoord_hom_target_contMDiff (W := G) I b u L
    (recoord_hom_source_contMDiff (W := W) I a t L h)

/-- The transformed matrix of the same operator has the target change
on the left and the inverse source change on the right. -/
theorem recoord_hom_inCoordinates (a : VectorPrebundle ℝ F E) (b : VectorPrebundle ℝ W D)
    (t : F ≃L[ℝ] G) (u : W ≃L[ℝ] Z) (L : ∀ x, E x →L[ℝ] D x)
    (i j x : B) (hi : x ∈ (a.pretrivializationAt i).baseSet)
    (hj : x ∈ (b.pretrivializationAt j).baseSet) :
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    letI := a.toVectorBundle
    letI := b.totalSpaceTopology
    letI := b.toFiberBundle
    letI := b.toVectorBundle
    letI := (recoordVectorPrebundle a t).totalSpaceTopology
    letI := (recoordVectorPrebundle a t).toFiberBundle
    letI := (recoordVectorPrebundle a t).toVectorBundle
    letI := (recoordVectorPrebundle b u).totalSpaceTopology
    letI := (recoordVectorPrebundle b u).toFiberBundle
    letI := (recoordVectorPrebundle b u).toVectorBundle
    ContinuousLinearMap.inCoordinates G E Z D i x j x (L x) =
      u.toContinuousLinearMap.comp
        ((ContinuousLinearMap.inCoordinates F E W D i x j x (L x)).comp t.symm.toContinuousLinearMap) := by
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := b.totalSpaceTopology
  letI := b.toFiberBundle
  letI := b.toVectorBundle
  letI := (recoordVectorPrebundle a t).totalSpaceTopology
  letI := (recoordVectorPrebundle a t).toFiberBundle
  letI := (recoordVectorPrebundle a t).toVectorBundle
  letI := (recoordVectorPrebundle b u).totalSpaceTopology
  letI := (recoordVectorPrebundle b u).toFiberBundle
  letI := (recoordVectorPrebundle b u).toVectorBundle
  have hF : x ∈ (trivializationAt F E i).baseSet := hi
  have hG : x ∈ (trivializationAt G E i).baseSet := hi
  have hW : x ∈ (trivializationAt W D j).baseSet := hj
  have hZ : x ∈ (trivializationAt Z D j).baseSet := hj
  rw [ContinuousLinearMap.inCoordinates_eq hG hZ, ContinuousLinearMap.inCoordinates_eq hF hW]
  apply ContinuousLinearMap.ext
  intro v
  let d := (trivializationAt W D j).continuousLinearEquivAt ℝ x hW
  change u (d (L x ((recoordPretrivialization t (a.pretrivializationAt i)).symm x v))) =
    u (d (L x ((a.pretrivializationAt i).symm x (t.symm v))))
  rw [recoordPretrivialization_symm t (a.pretrivializationAt i) hi]

end HomBoth

end Prebundle

/-- The identity on coordinates from the supremum norm to the Euclidean norm.
This is a continuous linear equivalence in every finite dimension. -/
def kernelModelEuclidean (d : ℕ) : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm

section Euclidean

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]

/-- Re-express any prebundle with coordinate model `Fin d → ℝ`, in particular
the constructed row kernel, using the actual Euclidean Hilbert model. -/
def euclideanModelPrebundle {d : ℕ} (a : VectorPrebundle ℝ (Fin d → ℝ) E) :
    VectorPrebundle ℝ (EuclideanSpace ℝ (Fin d)) E :=
  recoordVectorPrebundle a (kernelModelEuclidean d)

theorem euclideanModelPrebundle_isContMDiff
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    [ChartedSpace HB B] (I : ModelWithCorners ℝ EB HB) {k : ℕ∞ω} {d : ℕ}
    (a : VectorPrebundle ℝ (Fin d → ℝ) E) [a.IsContMDiff I k] :
    (euclideanModelPrebundle a).IsContMDiff I k :=
  recoordVectorPrebundle_isContMDiff I a (kernelModelEuclidean d)

end Euclidean

end CriticalEmbedding.Phase1
