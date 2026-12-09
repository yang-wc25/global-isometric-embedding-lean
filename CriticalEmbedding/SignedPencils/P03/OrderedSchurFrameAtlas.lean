import CriticalEmbedding.SignedPencils.P03.CompactSchurWitnessCover
import CriticalEmbedding.SignedPencils.P03.FourPointFiberRecovery

/-! # Ordered frame coordinates for simultaneous Schur failures

All local incidence charts use kernels of the selected material map at
their centers. Transport along the injective ordered frame expresses
their projections in a common space of ordered frames and directions.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set SignedPencilScratch MeasureTheory GlobalEmbedding.Paper
open scoped ContDiff

variable {X K H : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
private local instance orderedSchurFrameAtlasWAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

section ChangeFrame

variable (e : K ≃ₗ[ℝ] H) (T : K →ₗ[ℝ] W) (v : X)

private def newFrame := T.comp e.symm.toLinearMap

def reindexFrameLeft :
    (framedSchurForm W T v).ker ≃ₗ[ℝ] (framedSchurForm W (newFrame W e T) v).ker where
  toFun a := ⟨e (a : K),by
    change framedSchurForm W T v (e.symm (e (a : K))) = 0
    rw [e.symm_apply_apply]
    exact a.property⟩
  invFun a := ⟨e.symm (a : H),a.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply _)
  right_inv a := Subtype.ext (e.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def reindexFrameRight :
    (framedSchurForm W T v).flip.ker ≃ₗ[ℝ] (framedSchurForm W (newFrame W e T) v).flip.ker where
  toFun a := ⟨(a : X),by
    ext h
    exact DFunLike.congr_fun a.property (e.symm h)⟩
  invFun a := ⟨(a : X),by
    ext k
    have h := DFunLike.congr_fun a.property (e k)
    change (T (e.symm (e k)) : LinearMap.BilinForm ℝ X) v a = 0 at h
    rwa [e.symm_apply_apply] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A change of ordered labels preserves surjectivity of the intrinsic
operator on the two actual material kernels. -/
theorem framedSchurNormal_reindex_onto :
    Function.Surjective (framedSchurNormal W P (T.comp e.symm.toLinearMap) v) ↔
      Function.Surjective (framedSchurNormal W P T v) := by
  let l := reindexFrameLeft W e T v
  let r := reindexFrameRight W e T v
  let f : ((framedSchurForm W T v).ker →ₗ[ℝ] (framedSchurForm W T v).flip.ker →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
      ((framedSchurForm W (newFrame W e T) v).ker →ₗ[ℝ] (framedSchurForm W (newFrame W e T) v).flip.ker →ₗ[ℝ] ℝ) :=
    { toFun := fun φ => (LinearMap.lcomp ℝ ℝ r.symm.toLinearMap).comp (φ.comp l.symm.toLinearMap)
      invFun := fun ψ => (LinearMap.lcomp ℝ ℝ r.toLinearMap).comp (ψ.comp l.toLinearMap)
      left_inv := fun φ => by ext a b; simp
      right_inv := fun ψ => by ext a b; simp
      map_add' := fun _ _ => by ext a b; simp
      map_smul' := fun _ _ => by ext a b; simp }
  have hf (p : P) : f (framedSchurNormal W P T v p) = framedSchurNormal W P (newFrame W e T) v p := by
    ext a b
    rfl
  constructor
  · intro h z
    obtain ⟨p,hp⟩ := h (f z)
    exact ⟨p,f.injective ((hf p).trans hp)⟩
  · intro h z
    obtain ⟨p,hp⟩ := h (f.symm z)
    exact ⟨p,(hf p).symm.trans ((congrArg f hp).trans (f.apply_symm_apply z))⟩

end ChangeFrame

/-- The actual tuple locus in a fixed space of ordered material frames.
The independent readings are the joint evaluations at the same tuple
of directions. Its badness condition uses no reference-chart data. -/
def orderedSchurFailureTuple {G : ℕ} (r : ℕ) (T : K →ₗ[ℝ] W) (v : Fin G → X) : Prop :=
  Function.Injective T ∧
  ∃ (L : (i : Fin G) → Basis (Fin r) ℝ (framedSchurForm W T (v i)).ker)
    (R : (i : Fin G) → Basis (Fin r) ℝ (framedSchurForm W T (v i)).flip.ker),
    LinearIndependent ℝ (fun k : Fin G × Fin r => (L k.1 k.2 : K)) ∧
    LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (v k.1)).flip (R k.1 k.2 : X)) ∧
    (∀ i, v i ∉ (framedSchurForm W T (v i)).flip.ker) ∧
    ∀ i, ¬ Function.Surjective (framedSchurNormal W P T (v i))

private def referenceFrameEquiv (T : K →ₗ[ℝ] W) (hinj : Function.Injective T) :
    K ≃ₗ[ℝ] T.range.mkQ.ker :=
  (LinearEquiv.ofInjective T hinj).trans (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ T.range).symm)

private theorem reindexedFrame_center (T : K →ₗ[ℝ] W) (hinj : Function.Injective T) :
    T.comp (referenceFrameEquiv W T hinj).symm.toLinearMap = T.range.mkQ.ker.subtype := by
  ext1 a
  let e := referenceFrameEquiv W T hinj
  obtain ⟨k,rfl⟩ := e.surjective a
  change T (e.symm (e k)) = (e k : W)
  rw [e.symm_apply_apply]
  rfl

abbrev OrderedFrameTupleSpace (K : Type*) [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K] (G : ℕ) :=
  CubicKernelCoordinates (K →ₗ[ℝ] W) × (Fin G → CubicKernelCoordinates X)

private def reindexTupleCoordinates {G : ℕ} (e : K ≃ₗ[ℝ] H) :
    OrderedFrameTupleSpace W K G ≃L[ℝ] OrderedFrameTupleSpace W H G :=
  let f := (cubicKernelCoordinatesEquiv (K →ₗ[ℝ] W)).symm.trans
    ((e.arrowCongr (LinearEquiv.refl ℝ W)).trans (cubicKernelCoordinatesEquiv (H →ₗ[ℝ] W)))
  f.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ _)

private theorem reindexTupleCoordinates_apply {G : ℕ} (e : K ≃ₗ[ℝ] H) (T : K →ₗ[ℝ] W) (u : Fin G → X) :
    reindexTupleCoordinates W e (cubicKernelCoordinatesEquiv _ T,fun i => cubicKernelCoordinatesEquiv X (u i)) =
      (cubicKernelCoordinatesEquiv _ (T.comp e.symm.toLinearMap),fun i => cubicKernelCoordinatesEquiv X (u i)) := by
  apply Prod.ext
  · change cubicKernelCoordinatesEquiv _ ((e.arrowCongr (LinearEquiv.refl ℝ W))
      ((cubicKernelCoordinatesEquiv _).symm (cubicKernelCoordinatesEquiv _ T))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · rfl

private def frameTupleCoordinates {G : ℕ} (T : K →ₗ[ℝ] W) (v : Fin G → X) :
    OrderedFrameTupleSpace W K G :=
  (cubicKernelCoordinatesEquiv _ T,fun i => cubicKernelCoordinatesEquiv X (v i))

section Charts

variable {G r : ℕ}
  (hsym : ∀ q : W, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
  (hW : finrank ℝ W = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
  (J : ℕ) (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (schurDoubleStressKernel W v w) ≤ J)

set_option maxHeartbeats 800000 in
include hsym hW hn hdouble in
/-- Recenter the true incidence charts at any injective ordered frame
by using the canonical quotient of the material row space by its
range. The projected open neighborhood is in the original, fixed
ordered-frame coordinates. -/
theorem orderedSchurFailure_local_charts (T : K →ₗ[ℝ] W) (u : Fin G → X)
    (h₀ : orderedSchurFailureTuple W P r T u) :
    ∃ (A : Set (OrderedFrameTupleSpace W K G)) (I : Type) (_ : Countable I)
      (m : I → ℕ) (U : ∀ i, Set (Fin (m i) → ℝ)) (γ : ∀ i, (Fin (m i) → ℝ) → OrderedFrameTupleSpace W K G),
      IsOpen A ∧ frameTupleCoordinates W T u ∈ A ∧
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (γ i) (U i) ∧
        m i + G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ (K →ₗ[ℝ] W) + G*finrank ℝ X) ∧
      ∀ (F : K →ₗ[ℝ] W) (v : Fin G → X), frameTupleCoordinates W F v ∈ A →
        orderedSchurFailureTuple W P r F v → frameTupleCoordinates W F v ∈ ⋃ i, γ i '' U i := by
  rcases h₀ with ⟨hinj,L,R,hli,hri,hur,_⟩
  let C := T.range.mkQ
  let e := referenceFrameEquiv W T hinj
  let c := reindexTupleCoordinates (G := G) W e
  have hc : newFrame W e T = C.ker.subtype := reindexedFrame_center W T hinj
  have hl (i : Fin G) : (framedSchurForm W (newFrame W e T) (u i)).ker = leftAt W C (u i) := by
    rw [hc]; rfl
  have hr (i : Fin G) : (framedSchurForm W (newFrame W e T) (u i)).flip.ker = rightAt W C (u i) := by
    rw [hc]; rfl
  let L' := fun i => (L i).map ((reindexFrameLeft W e T (u i)).trans (LinearEquiv.ofEq _ _ (hl i)))
  let R' := fun i => (R i).map ((reindexFrameRight W e T (u i)).trans (LinearEquiv.ofEq _ _ (hr i)))
  have hli' : LinearIndependent ℝ (schurMarkedLeft W C u L') :=
    hli.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hri' : LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R' k.1 k.2 : X)) := hri
  have hur' (i : Fin G) : u i ∉ rightAt W C (u i) := by
    intro hu
    have h : u i ∈ (framedSchurForm W (newFrame W e T) (u i)).flip.ker := (hr i).symm ▸ hu
    exact hur i ((reindexFrameRight W e T (u i)).symm ⟨u i,h⟩).property
  obtain ⟨A,I,hI,m,U,γ,hA,huA,hγ,hcover⟩ := actual_projected_jointSchur_charts W C P u L' R'
    hsym hli' hri' hW hn hur' J hdouble
  have hdim : finrank ℝ (C.ker →ₗ[ℝ] W) = finrank ℝ (K →ₗ[ℝ] W) :=
    (e.arrowCongr (LinearEquiv.refl ℝ W)).finrank_eq.symm
  have hcoord (F : K →ₗ[ℝ] W) (v : Fin G → X) :
      c (frameTupleCoordinates W F v) = frameTupleCoordinates W (newFrame W e F) v :=
    reindexTupleCoordinates_apply W e F v
  refine ⟨c ⁻¹' A,I,hI,m,U,fun i => c.symm ∘ γ i,hA.preimage c.continuous,?_,?_,?_⟩
  · change c (frameTupleCoordinates W T u) ∈ A
    rw [hcoord,hc]
    exact huA
  · intro i
    exact ⟨(hγ i).1,c.symm.contDiff.comp_contDiffOn (hγ i).2.1,hdim ▸ (hγ i).2.2⟩
  · intro F v hA' hbad
    rcases hbad with ⟨_,B,D,_,_,_,hf⟩
    have hAF : frameTupleCoordinates W (newFrame W e F) v ∈ A := (hcoord F v) ▸ hA'
    have hl' (i : Fin G) : finrank ℝ (framedSchurForm W (newFrame W e F) (v i)).ker =
        finrank ℝ (leftAt W C (u i)) :=
      (reindexFrameLeft W e F (v i)).finrank_eq.symm.trans
        ((Module.finrank_eq_card_basis (B i)).trans (Module.finrank_eq_card_basis (L' i)).symm)
    have hr' (i : Fin G) : finrank ℝ (framedSchurForm W (newFrame W e F) (v i)).flip.ker =
        finrank ℝ (rightAt W C (u i)) :=
      (reindexFrameRight W e F (v i)).finrank_eq.symm.trans
        ((Module.finrank_eq_card_basis (D i)).trans (Module.finrank_eq_card_basis (R' i)).symm)
    have hs (i : Fin G) : ¬ Function.Surjective (framedSchurNormal W P (newFrame W e F) (v i)) :=
      fun h => hf i ((framedSchurNormal_reindex_onto W P e F (v i)).mp h)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover _ v hAF hl' hr' hs)
    obtain ⟨z,hz,he⟩ := hi
    exact mem_iUnion.mpr ⟨i,z,hz,(congrArg c.symm (he.trans (hcoord F v).symm)).trans (c.symm_apply_apply _)⟩

def orderedSchurFailureSet : Set (OrderedFrameTupleSpace W K G) :=
  {z | orderedSchurFailureTuple W P r ((cubicKernelCoordinatesEquiv _).symm z.1)
    (fun i => (cubicKernelCoordinatesEquiv X).symm (z.2 i))}

include hsym hW hn hdouble in
/-- Countably many genuine smooth images cover the full joint failure
set of any fixed corank, with the identical ordered-frame parameter
space for every choice of reference materials and directions. -/
theorem orderedSchurFailure_global_charts :
    ∃ (I : Type) (_ : Countable I) (m : I → ℕ) (U : ∀ i, Set (Fin (m i) → ℝ))
      (γ : ∀ i, (Fin (m i) → ℝ) → OrderedFrameTupleSpace W K G),
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (γ i) (U i) ∧
        m i + G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ (K →ₗ[ℝ] W) + G*finrank ℝ X) ∧
      orderedSchurFailureSet (K := K) (G := G) (r := r) W P ⊆ ⋃ i, γ i '' U i := by
  classical
  let B := orderedSchurFailureSet (K := K) (G := G) (r := r) W P
  let frame (b : B) := (cubicKernelCoordinatesEquiv (K →ₗ[ℝ] W)).symm b.val.1
  let axis (b : B) (i : Fin G) := (cubicKernelCoordinatesEquiv X).symm (b.val.2 i)
  have hb (b : B) : frameTupleCoordinates W (frame b) (axis b) = b.val := by
    apply Prod.ext
    · exact (cubicKernelCoordinatesEquiv _).apply_symm_apply _
    · funext i
      exact (cubicKernelCoordinatesEquiv X).apply_symm_apply _
  choose A I hI m U γ hA hc hγ hcover using fun b : B =>
    orderedSchurFailure_local_charts W P hsym hW hn J hdouble (frame b) (axis b) b.property
  obtain ⟨T,hT,hunion⟩ := TopologicalSpace.isOpen_iUnion_countable A hA
  letI : Countable T := hT.to_subtype
  letI (i : T) : Countable (I i.val) := hI i.val
  let D := (i : T) × I i.val
  refine ⟨D,inferInstance,fun i => m i.1.val i.2,fun i => U i.1.val i.2,
    fun i => γ i.1.val i.2,fun i => hγ i.1.val i.2,?_⟩
  intro x hx
  let b : B := ⟨x,hx⟩
  have hxb : frameTupleCoordinates W (frame b) (axis b) = x := hb b
  have hcov : x ∈ ⋃ i ∈ T, A i := by
    rw [hunion]
    exact mem_iUnion.mpr ⟨b, hxb ▸ hc b⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hcov
  obtain ⟨haT,hxa⟩ := mem_iUnion.mp ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp
    (hcover a (frame b) (axis b) (hxb.symm ▸ hxa) b.property)
  obtain ⟨z,hz,he⟩ := hi
  exact mem_iUnion.mpr ⟨⟨⟨a,haT⟩,i⟩,z,hz,he.trans (hb b)⟩

include hsym hW hn hdouble in
/-- Recover the full direction contribution at almost every ordered
frame. The immersed tuple may be selected after that frame is fixed. -/
theorem ae_orderedSchurFailure_avoids_immersed {d : ℕ}
    (hcost : G*finrank ℝ X < G*d + G*(finrank ℝ P-(J+G*r+1))) :
    let p := finrank ℝ (K →ₗ[ℝ] W)
    ∀ᵐ a : RealChartSpace p, ∀ (V : Set (Fin G → RealChartSpace d))
      (F : (Fin G → RealChartSpace d) → (Fin G → CubicKernelCoordinates X)) (z : Fin G → RealChartSpace d),
      IsOpen V → z ∈ V → ContDiffAt ℝ ∞ F z → Function.Injective (fderiv ℝ F z) →
        ∃ y ∈ V, ¬ orderedSchurFailureTuple W P r
          ((finBasis ℝ (K →ₗ[ℝ] W)).equivFun.symm a) (fun i => (cubicKernelCoordinatesEquiv X).symm (F y i)) := by
  obtain ⟨I,hI,m,U,γ,hγ,hcover⟩ :=
    orderedSchurFailure_global_charts (K := K) (G := G) (r := r) W P hsym hW hn J hdouble
  letI : Countable I := hI
  let e := (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ (K →ₗ[ℝ] W)) → ℝ)).toContinuousLinearEquiv
  let param := fun i x => e (γ i x).1
  let axes := fun i x => (γ i x).2
  have hm (i) : m i < finrank ℝ (K →ₗ[ℝ] W)+G*d := by
    have h := (hγ i).2.2
    omega
  have h := ae_directionTupleFiberRegular m U param axes hm
    (fun i => (e.contDiff.comp_contDiffOn (hγ i).2.1.fst).differentiableOn (by simp))
    (fun i => (hγ i).2.1.snd.differentiableOn (by simp))
  filter_upwards [h] with a ha
  intro V F z hV hz hF hi
  obtain ⟨y,hy,ha'⟩ := ha V F z hV hz hF hi
  refine ⟨y,hy,?_⟩
  intro bad
  let x : OrderedFrameTupleSpace W K G := (e.symm a,F y)
  have hx : x ∈ orderedSchurFailureSet (K := K) (G := G) (r := r) W P := by
    exact bad
  obtain ⟨i,hx'⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨b,hb,he⟩ := hx'
  apply ha' i b hb
  · exact (congrArg (fun z : OrderedFrameTupleSpace W K G => e z.1) he).trans (e.apply_symm_apply a)
  · exact congrArg Prod.snd he

end Charts

end CriticalEmbedding.SignedPencils.P03
