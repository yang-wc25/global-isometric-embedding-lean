import CriticalEmbedding.SignedPencils.P03.FourPointRealCubicCharts
import CriticalEmbedding.SignedPencils.P03.CubicGoodSheetOpen

/-!
# Recovering the single Grassmann parameter from an actual held kernel

A complement of the fixed free directions in the common annihilator
is a graph over the original kernel. At every nearby graph of the same
left nullities the actual left frames are recovered by Schur pivots.
Together with the old unmarked kernel coordinates these frames still
span. Changing the marked rows and restricting the graph map on the
unmarked part therefore reconstructs the *whole* starting graph.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Filter Set Topology SignedPencilScratch
open scoped ContDiff

section RecoverMarks

variable {I K H Z : Type*} [Fintype I]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup Z] [Module ℝ Z]
    {q : I → K} (a : MarkedKernelCoordinates q ℝ)

private theorem mark_rebuild (k : K) :
    Fintype.linearCombination ℝ q (a.read k) + (a.freePart k : K) = k := by
  change Fintype.linearCombination ℝ q (a.read k) +
    (k - Fintype.linearCombination ℝ q (a.read k)) = k
  abel

private theorem ext_on_marks_free {F G : K →ₗ[ℝ] Z}
    (hmark : ∀ i, F (q i) = G (q i)) (hfree : ∀ k : a.read.ker, F k = G k) : F = G := by
  apply LinearMap.ext
  intro k
  have hm : F (Fintype.linearCombination ℝ q (a.read k)) =
      G (Fintype.linearCombination ℝ q (a.read k)) := by
    simp only [Fintype.linearCombination_apply,map_sum,map_smul,hmark]
  calc
    F k = F (Fintype.linearCombination ℝ q (a.read k) + (a.freePart k : K)) :=
      congrArg F (mark_rebuild a k).symm
    _ = G (Fintype.linearCombination ℝ q (a.read k) + (a.freePart k : K)) := by rw [map_add,map_add,hm,hfree]
    _ = G k := congrArg G (mark_rebuild a k)

private def recoveredFrameMap (x : I → K) : K →ₗ[ℝ] K :=
  a.displacement x a.read.ker.subtype

private theorem recoveredFrameMap_center : recoveredFrameMap a q = LinearMap.id := by
  apply ext_on_marks_free a
  · intro i
    exact a.displacement_mark _ _ i
  · intro k
    exact a.displacement_free _ _ k

/-- A pivot on the entire nominated frame and its fixed complementary
space is open. It tests exactly the coordinates used to reconstruct the
kernel, including cross terms from the other three points. -/
private theorem recoveredFrameMap_pivot :
    ∃ O : Set (I → RealRowCoordinates K), IsOpen O ∧
      (fun i => realRowCoordinates K (q i)) ∈ O ∧
      ∀ x : I → K, (fun i => realRowCoordinates K (x i)) ∈ O →
        Function.Bijective (recoveredFrameMap a x) := by
  classical
  let b := finBasis ℝ K
  let E := realRowCoordinates K
  let T (z : I → RealRowCoordinates K) (j : Fin (finrank ℝ K)) :=
    (∑ i : I, a.read (b j) i • z i) + E (a.freePart (b j) : K)
  have ht (x : I → K) (j) : T (fun i => E (x i)) j = E (recoveredFrameMap a x (b j)) := by
    simp [T,recoveredFrameMap,MarkedKernelCoordinates.displacement,Fintype.linearCombination_apply]
  have hT : Continuous T := continuous_pi fun j =>
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).const_smul (a.read (b j) i))).add continuous_const
  let O := {z | LinearIndependent ℝ (T z)}
  have hi : LinearIndependent ℝ (fun j => E (b j)) :=
    b.linearIndependent.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  have h₀ : (fun i => E (q i)) ∈ O := by
    change LinearIndependent ℝ (T (fun i => E (q i)))
    rw [funext (ht q),recoveredFrameMap_center]
    exact hi
  refine ⟨O,isOpen_setOfPred_linearIndependent.preimage hT,h₀,?_⟩
  intro x hx
  have hlin : LinearIndependent ℝ (fun j => recoveredFrameMap a x (b j)) := by
    apply LinearIndependent.of_comp E.toLinearMap
    change LinearIndependent ℝ (fun j => E (recoveredFrameMap a x (b j)))
    rwa [← funext (ht x)]
  have hs := hlin.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis b).symm
  have hsur : Function.Surjective (recoveredFrameMap a x) := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hs]
    exact span_le.mpr fun _ ⟨j,hj⟩ => ⟨b j,hj⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsur,hsur⟩

/-- If the inverse chart returns the marked rows from the given graph,
and uses the original graph on the free part, its image is the given graph. -/
private theorem recoveredMark_range (base : K →ₗ[ℝ] Z) (inc : H →ₗ[ℝ] Z)
    (g : K →ₗ[ℝ] H) (x : I → K) (w : I → Z)
    (hx : Function.Surjective (recoveredFrameMap a x))
    (hw : ∀ i, base (q i)+w i = (base + inc.comp g) (x i)) :
    (base + a.displacement w ((inc.comp g).comp a.read.ker.subtype)).range =
      (base + inc.comp g).range := by
  let M := base + inc.comp g
  have he : base + a.displacement w ((inc.comp g).comp a.read.ker.subtype) =
      M.comp (recoveredFrameMap a x) := by
    apply ext_on_marks_free a
    · intro j
      simpa only [LinearMap.add_apply,LinearMap.comp_apply,recoveredFrameMap,
        MarkedKernelCoordinates.displacement_mark] using hw j
    · intro k
      change base (k : K) + a.displacement w _ (k : K) = M (a.displacement x _ (k : K))
      rw [a.displacement_free,a.displacement_free]
      rfl
  rw [he,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hx)]

end RecoverMarks

section Grassmann

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (K H : Submodule ℝ V)

def algebraicGraphLift (g : K →ₗ[ℝ] H) : K →ₗ[ℝ] V := K.subtype + H.subtype.comp g

/-- Every complement in the affine Grassmann chart is represented by
one graph. The inverse takes the projection along the actual plane. -/
theorem existsUnique_algebraicGraph (hc : IsCompl K H) (K' : Submodule ℝ V) (hc' : IsCompl K' H) :
    ∃! g : K →ₗ[ℝ] H, (algebraicGraphLift K H g).range = K' := by
  let g : K →ₗ[ℝ] H := -((H.projectionOnto K' hc'.symm).comp K.subtype)
  have h (k : K) : algebraicGraphLift K H g k = (K'.projectionOnto H hc' (k : V) : V) := by
    have he := Submodule.projection_add_projection_eq_self hc' (k : V)
    change (K'.projectionOnto H hc' (k : V) : V) + (H.projectionOnto K' hc'.symm (k : V) : V) = k at he
    change (k : V) + -(H.projectionOnto K' hc'.symm (k : V) : V) = _
    simpa only [sub_eq_add_neg] using (eq_sub_of_add_eq he).symm
  have heq : (algebraicGraphLift K H g).range = K' := by
    ext v
    constructor
    · rintro ⟨k,rfl⟩
      rw [h]
      exact (K'.projectionOnto H hc' _).property
    · intro hv
      obtain ⟨k,z,he,_⟩ := Submodule.existsUnique_add_of_isCompl hc v
      have hproj := congrArg (K'.projectionOnto H hc') he
      rw [map_add,Submodule.projectionOnto_apply_right,add_zero,
        Submodule.projectionOnto_apply_of_mem_left hc' hv] at hproj
      exact ⟨k,(h k).trans (congrArg Subtype.val hproj)⟩
  refine ⟨g,heq,?_⟩
  intro f hf
  apply LinearMap.ext
  intro k
  have hv : algebraicGraphLift K H f k ∈ (algebraicGraphLift K H g).range := by
    rw [heq,← hf]
    exact ⟨k,rfl⟩
  obtain ⟨j,hj⟩ := hv
  have he := congrArg (K.projectionOnto H hc) hj
  change K.projectionOnto H hc ((j : V)+(g j : V)) = K.projectionOnto H hc ((k : V)+(f k : V)) at he
  simp only [map_add,Submodule.projectionOnto_apply_left,Submodule.projectionOnto_apply_right,add_zero] at he
  subst j
  apply Subtype.ext
  change (k : V) + (g k : V) = (k : V) + (f k : V) at hj
  exact (add_left_cancel hj).symm

end Grassmann

section LeftFrameContinuation

variable {κ K H Z X : Type*} [Fintype κ] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

private def graphEvaluationChange (B : Z →ₗ[ℝ] Module.Dual ℝ X) (inc : H →ₗ[ℝ] Z) :
    (K →ₗ[ℝ] H) →ₗ[ℝ] (K →ₗ[ℝ] Module.Dual ℝ X) where
  toFun g := (B.comp inc).comp g
  map_add' f g := by ext k x; simp
  map_smul' c f := by ext k x; simp

/-- The pulled-back left kernel is measured on the original kernel
space. Under the graph its Schur-continued basis is an actual basis,
and its coordinates vary continuously at the original graph. -/
private theorem graphLeftFrame_continues (B : Z →ₗ[ℝ] Module.Dual ℝ X)
    (base : K →ₗ[ℝ] Z) (inc : H →ₗ[ℝ] Z) (L : Basis κ ℝ (B.comp base).ker) :
    ∃ x : RealRowCoordinates (K →ₗ[ℝ] H) → κ → RealRowCoordinates K,
      (∀ j, x 0 j = realRowCoordinates K (L j : K)) ∧
      (∀ j, ContDiffAt ℝ ∞ (fun z => x z j) 0) ∧
      ∀ᶠ z in 𝓝 0,
        let g := (realRowCoordinates (K →ₗ[ℝ] H)).symm z
        let F := B.comp (base + inc.comp g)
        finrank ℝ F.ker = finrank ℝ (B.comp base).ker →
          ∃ L' : Basis κ ℝ F.ker, ∀ j, (L' j : K) = (realRowCoordinates K).symm (x z j) := by
  let S := realRowCoordinates (K →ₗ[ℝ] H)
  let E := realRowCoordinates (K →ₗ[ℝ] Module.Dual ℝ X)
  let M := E.symm.toLinearMap
  let c := E (B.comp base)
  have hc : M c = B.comp base := E.symm_apply_apply _
  let L₀ : Basis κ ℝ (M c).ker := L.map (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker hc.symm))
  obtain ⟨Z',hZ,hsm,hnear⟩ := exists_cubic_kernel_basis_sections M c L₀
  let T := ((E.toLinearMap.comp (graphEvaluationChange B inc)).comp S.symm.toLinearMap).toContinuousLinearMap
  let A (s : RealRowCoordinates (K →ₗ[ℝ] H)) := c + T s
  have hA : ContDiff ℝ ∞ A := contDiff_const.add T.contDiff
  have h₀ : A 0 = c := by simp [A]
  have he (s) : M (A s) = B.comp (base + inc.comp (S.symm s)) := by
    change E.symm (c + E ((B.comp inc).comp (S.symm s))) = _
    rw [map_add,E.symm_apply_apply,show E.symm c = B.comp base from hc]
    ext k y
    simp
  let out := ((cubicKernelCoordinatesEquiv K).symm.trans (realRowCoordinates K)).toContinuousLinearEquiv
  refine ⟨fun s j => out (Z' (A s) j),?_,?_,?_⟩
  · intro j
    rw [h₀,hZ]
    change realRowCoordinates K ((cubicKernelCoordinatesEquiv K).symm
      (cubicKernelCoordinatesEquiv K (L₀ j : K))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · intro j
    exact out.contDiffAt.comp 0 ((h₀.symm ▸ hsm j).comp 0 hA.contDiffAt)
  have hAc : Tendsto A (𝓝 0) (𝓝 c) := by
    rw [← h₀]
    exact hA.continuous.continuousAt.tendsto
  have hev := hAc.eventually hnear
  filter_upwards [hev] with s hs hr
  have hdim : finrank ℝ (M (A s)).ker = finrank ℝ (M c).ker := by rwa [he,hc]
  obtain ⟨L₁,hL₁⟩ := hs hdim
  let L' := L₁.map (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (he s)))
  refine ⟨L',fun j => ?_⟩
  change (L₁ j : K) = (realRowCoordinates K).symm (realRowCoordinates K
    ((cubicKernelCoordinatesEquiv K).symm (Z' (A s) j)))
  rw [LinearEquiv.symm_apply_apply,hL₁]

end LeftFrameContinuation

section FourActualGraphs

variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) ℝ (rightAt W C (u i)))
    (L : (i : Fin 4) → Basis (Fin r) ℝ (leftAt W C (u i)))
    (a : MarkedKernelCoordinates (fourMarkedLeft W C u L) ℝ)

abbrev FourGrassmannMap := C.ker →ₗ[ℝ] fourFreeDirections W C u R

def fourComplementInclusion : fourFreeDirections W C u R →ₗ[ℝ] W :=
  (fourRightAnnihilator W C u R).subtype.comp (fourFreeDirections W C u R).subtype

def fourGrassmannLift (g : FourGrassmannMap W C u R) : C.ker →ₗ[ℝ] W :=
  C.ker.subtype + (fourComplementInclusion W C u R).comp g

def fourGrassmannLeft (g : FourGrassmannMap W C u R) (i : Fin 4) : Submodule ℝ C.ker :=
  ((W.subtype.flip (u i)).comp (fourGrassmannLift W C u R g)).ker

/-- Before the mixed readings are frozen, each marked displacement ranges
in the entire intersection of the common annihilator and the left radical. -/
def fourUnfrozenRows (i : Fin 4) : Submodule ℝ W :=
  fourRightAnnihilator W C u R ⊓ (W.subtype.flip (u i)).ker

private theorem fourGrassmannLift_mem (g : FourGrassmannMap W C u R) (k : C.ker) :
    fourGrassmannLift W C u R g k ∈ fourRightAnnihilator W C u R :=
  add_mem (fourRightAnnihilator_contains_kernel W C u R k.property) (g k).val.property

/-- Every nearby Grassmann graph of equal left nullities yields the
actual full row list in the common annihilator. The completion is
precisely the restriction of its own graph map. The new marked and free
parameters reconstruct this same graph in both directions. -/
theorem fourPoint_recover_nearby_grassmann (a : MarkedKernelCoordinates (fourMarkedLeft W C u L) ℝ) :
    ∃ U : Set (RealRowCoordinates (FourGrassmannMap W C u R)), IsOpen U ∧ 0 ∈ U ∧
      ∀ g : FourGrassmannMap W C u R, realRowCoordinates _ g ∈ U →
        (∀ i, finrank ℝ (fourGrassmannLeft W C u R g i) = finrank ℝ (leftAt W C (u i))) →
        ∃ (L' : (i : Fin 4) → Basis (Fin r) ℝ (fourGrassmannLeft W C u R g i))
          (v : (k : FourCubicIndex r) → fourUnfrozenRows W C u R k.1),
          (∀ k : FourCubicIndex r, fourGrassmannLift W C u R g (L' k.1 k.2 : C.ker) =
            ((L k.1 k.2 : C.ker) : W) + (v k : W)) ∧
          (C.ker.subtype + a.displacement (fun k => (v k : W))
            ((fourComplementInclusion W C u R).comp (g.comp a.read.ker.subtype))).range =
              (fourGrassmannLift W C u R g).range := by
  classical
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  let X₀ := fourRightAnnihilator W C u R
  let H := fourFreeDirections W C u R
  letI : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℝ
  let q := fourMarkedLeft W C u L
  let inc := fourComplementInclusion W C u R
  let S := realRowCoordinates (FourGrassmannMap W C u R)
  let Y := realRowCoordinates C.ker
  choose x hx hsm hL using fun i : Fin 4 =>
    graphLeftFrame_continues (W.subtype.flip (u i)) C.ker.subtype inc (L i)
  let y (s : RealRowCoordinates (FourGrassmannMap W C u R)) (k : FourCubicIndex r) := x k.1 s k.2
  have hy (k : FourCubicIndex r) : y 0 k = Y (q k) := hx k.1 k.2
  have hcy : ContinuousAt y 0 := continuousAt_pi.mpr fun k => (hsm k.1 k.2).continuousAt
  obtain ⟨O,hO,h₀,hbasis⟩ := recoveredFrameMap_pivot a
  have hyO : ∀ᶠ s in 𝓝 0, y s ∈ O := hcy.eventually
    (hO.mem_nhds (show y 0 ∈ O from (funext hy).symm ▸ h₀))
  have heq := Filter.eventually_all.mpr hL
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (hyO.and heq)
  refine ⟨U,ho,hu,?_⟩
  intro g hg hdim
  obtain ⟨hgood,hn⟩ := hU hg
  have lift (i : Fin 4) : ∃ B : Basis (Fin r) ℝ (fourGrassmannLeft W C u R g i),
      ∀ j, (B j : C.ker) = Y.symm (x i (S g) j) := by
    have h := hn i
    change (let g' := S.symm (S g)
      let F := (W.subtype.flip (u i)).comp (C.ker.subtype + inc.comp g')
      finrank ℝ F.ker = finrank ℝ ((W.subtype.flip (u i)).comp C.ker.subtype).ker →
        ∃ L' : Basis (Fin r) ℝ F.ker, ∀ j, (L' j : C.ker) = Y.symm (x i (S g) j)) at h
    simp only [LinearEquiv.symm_apply_apply] at h
    exact h (hdim i)
  choose B hB using lift
  let z (k : FourCubicIndex r) := (B k.1 k.2 : C.ker)
  let v (k : FourCubicIndex r) := fourGrassmannLift W C u R g (z k) - (q k : W)
  have hmem (k : FourCubicIndex r) : v k ∈ fourUnfrozenRows W C u R k.1 := by
    constructor
    · exact X₀.sub_mem (fourGrassmannLift_mem W C u R g (z k))
        (fourRightAnnihilator_contains_kernel W C u R (q k).property)
    · change W.subtype.flip (u k.1) (fourGrassmannLift W C u R g (z k) - (q k : W)) = 0
      rw [map_sub,show W.subtype.flip (u k.1) (fourGrassmannLift W C u R g (z k)) = 0
        from (B k.1 k.2).property,show W.subtype.flip (u k.1) (q k : W) = 0
        from (L k.1 k.2).property,sub_self]
  have hz : Function.Bijective (recoveredFrameMap a z) := by
    apply hbasis
    have hz' : (fun k => Y (z k)) = y (S g) := funext fun k =>
      (congrArg Y (hB k.1 k.2)).trans (Y.apply_symm_apply _)
    rwa [hz']
  have hmark (k) : (q k : W) + v k = fourGrassmannLift W C u R g (z k) := by
    change (q k : W) + (fourGrassmannLift W C u R g (z k) - (q k : W)) = _
    abel
  exact ⟨B,fun k => ⟨v k,hmem k⟩,fun k => (hmark k).symm,
    recoveredMark_range a C.ker.subtype inc g z v hz.2 hmark⟩


/-- The graph variable ranges over every actual held plane in this
Grassmann chart. In particular, supplying a plane here does not require
supplying a representing graph. -/
theorem fourPoint_grassmann_chart_surjective (K' : Submodule ℝ W)
    (hK : K' ≤ fourRightAnnihilator W C u R)
    (hcomp : IsCompl (K'.comap (fourRightAnnihilator W C u R).subtype) (fourFreeDirections W C u R)) :
    ∃ g : FourGrassmannMap W C u R, (fourGrassmannLift W C u R g).range = K' := by
  let X₀ := fourRightAnnihilator W C u R
  let K₀ := C.ker.comap X₀.subtype
  let H := fourFreeDirections W C u R
  let A := kernelInsideFourAnnihilator W C u R
  obtain ⟨f,hf,_⟩ := existsUnique_algebraicGraph K₀ H (fourFreeDirections_isCompl W C u R)
    (K'.comap X₀.subtype) hcomp
  let g : FourGrassmannMap W C u R := f.comp A.toLinearMap
  have eval (k : C.ker) : fourGrassmannLift W C u R g k =
      X₀.subtype (algebraicGraphLift K₀ H f (A k)) := rfl
  refine ⟨g,?_⟩
  ext w
  constructor
  · rintro ⟨k,rfl⟩
    rw [eval]
    have h : algebraicGraphLift K₀ H f (A k) ∈ (algebraicGraphLift K₀ H f).range := ⟨A k,rfl⟩
    rw [hf] at h
    exact h
  · intro hw
    let w₀ : X₀ := ⟨w,hK hw⟩
    have h : w₀ ∈ (algebraicGraphLift K₀ H f).range := by
      rw [hf]
      exact hw
    obtain ⟨k,hk⟩ := h
    refine ⟨A.symm k,?_⟩
    rw [eval,A.apply_symm_apply,hk]
    rfl

variable (P : Submodule ℝ X) (pick : Fin 2 ↪ Fin r)

/-- The base coordinates for unfreezing a point are precisely the image
of the actual mixed-reading map. -/
def fourMixedReadingMap (i : Fin 4) :
    fourUnfrozenRows W C u R i →ₗ[ℝ] (Fin 2 → Module.Dual ℝ P) :=
  (freezeCubicRows W P (fun ν => (R i (pick ν) : X))).comp (fourUnfrozenRows W C u R i).subtype

def fourMixedReadingSection (i : Fin 4) :
    (fourMixedReadingMap W C u R P pick i).range →ₗ[ℝ] fourUnfrozenRows W C u R i :=
  Classical.choose ((fourMixedReadingMap W C u R P pick i).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (fourMixedReadingMap W C u R P pick i).surjective_rangeRestrict))

private theorem fourMixedReadingSection_spec (i : Fin 4) (y : (fourMixedReadingMap W C u R P pick i).range) :
    (fourMixedReadingMap W C u R P pick i).rangeRestrict (fourMixedReadingSection W C u R P pick i y) = y :=
  DFunLike.congr_fun (Classical.choose_spec
    ((fourMixedReadingMap W C u R P pick i).rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (fourMixedReadingMap W C u R P pick i).surjective_rangeRestrict))) y

/-- Each row is the sum of its mixed readings lifted once and a unique
frozen difference. This pays the moving readings in the inverse chart. -/
def fourUnfreezeEquiv (i : Fin 4) :
    fourUnfrozenRows W C u R i ≃ₗ[ℝ]
      ((fourMixedReadingMap W C u R P pick i).range × fourFrozenRows W C u R P pick i) := by
  let A := fourUnfrozenRows W C u R i
  let F := fourMixedReadingMap W C u R P pick i
  let S := fourMixedReadingSection W C u R P pick i
  let V := fourFrozenRows W C u R P pick i
  have hs (z : F.range) : F (S z) = (z : Fin 2 → Module.Dual ℝ P) :=
    congrArg Subtype.val (fourMixedReadingSection_spec W C u R P pick i z)
  let rem : A →ₗ[ℝ] V := (A.subtype.comp (LinearMap.id - S.comp F.rangeRestrict)).codRestrict V
    (fun x => by
      refine ⟨(x-S (F.rangeRestrict x)).property,?_⟩
      change F (x - S (F.rangeRestrict x)) = 0
      rw [map_sub,hs,sub_self])
  let incl : V →ₗ[ℝ] A := Submodule.inclusion (show V ≤ A from inf_le_left)
  let fw := F.rangeRestrict.prod rem
  let bw := S.coprod incl
  refine LinearEquiv.ofLinearMap fw bw ?_ ?_
  · apply LinearMap.ext
    rintro ⟨y,z⟩
    apply Prod.ext
    · apply Subtype.ext
      change F (S y + incl z) = y
      rw [map_add,hs,show F (incl z) = 0 from z.property.2,add_zero]
    · apply Subtype.ext
      have hy : F.rangeRestrict (S y+incl z) = y := by
        apply Subtype.ext
        change F (S y + incl z) = y
        rw [map_add,hs,show F (incl z) = 0 from z.property.2,add_zero]
      change (((S y+incl z)-S (F.rangeRestrict (S y+incl z)) : A) : W) = (z : W)
      rw [hy,add_sub_cancel_left]
      rfl
  · apply LinearMap.ext
    intro x
    change S (F.rangeRestrict x) + (x - S (F.rangeRestrict x)) = x
    abel

theorem fourUnfreeze_dimensions (i : Fin 4) :
    finrank ℝ (fourUnfrozenRows W C u R i) =
      finrank ℝ (fourMixedReadingMap W C u R P pick i).range +
        finrank ℝ (fourFrozenRows W C u R P pick i) ∧
      finrank ℝ (fourMixedReadingMap W C u R P pick i).range ≤ 2 * finrank ℝ P := by
  refine ⟨(fourUnfreezeEquiv W C u R P pick i).finrank_eq.trans (by rw [Module.finrank_prod]),?_⟩
  simpa only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Subspace.dual_finrank_eq,nsmul_eq_mul] using (fourMixedReadingMap W C u R P pick i).range.finrank_le

end FourActualGraphs

end CriticalEmbedding.SignedPencils.P03
