import CriticalEmbedding.SignedPencils.P03.CubicWitnessCharts
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Projection

/-!
# Four frozen rows in a single Grassmannian

The held operator is common to all four directions. The marked right
vectors define one annihilator in the held stress space. The left rows
are independent in the original kernel, so their simultaneous variation
extends to one map on that kernel. Acting on a fixed complementary
space by the identity extends it to an ambient automorphism on an open
neighborhood. Transporting the original measurement produces the new
held kernel and the four row frames in it.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set SignedPencilScratch Topology

section FourAnnihilator

variable {X E : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup E] [Module ℂ E] {r : ℕ}
    (W : Submodule ℂ (LinearMap.BilinForm ℂ X)) (C : W →ₗ[ℂ] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) ℂ (rightAt W C (u i)))

abbrev FourCubicIndex (r : ℕ) := Fin 4 × Fin r

def fourRightReadings : W →ₗ[ℂ] (FourCubicIndex r → ℂ) :=
  LinearMap.pi fun i => (W.subtype.flip (u i.1)).flip (R i.1 i.2 : X)

def fourRightAnnihilator : Submodule ℂ W := (fourRightReadings W C u R).ker

theorem mem_fourRightAnnihilator (w : W) :
    w ∈ fourRightAnnihilator W C u R ↔
      ∀ i t, (w : LinearMap.BilinForm ℂ X) (u i) (R i t) = 0 := by
  constructor
  · intro h i t
    exact congrFun h (i,t)
  · intro h
    exact funext fun i => h i.1 i.2

theorem fourRightAnnihilator_contains_kernel : C.ker ≤ fourRightAnnihilator W C u R := by
  intro w hw
  apply (mem_fourRightAnnihilator W C u R w).mpr
  intro i t
  exact DFunLike.congr_fun (R i t).property (⟨w,hw⟩ : C.ker)

theorem fourRightAnnihilator_finrank
    (hi : LinearIndependent ℂ (fun i : FourCubicIndex r =>
      (W.subtype.flip (u i.1)).flip (R i.1 i.2 : X))) :
    finrank ℂ (fourRightAnnihilator W C u R) + 4*r = finrank ℂ W := by
  let F := fourRightReadings W C u R
  let α := fun i : FourCubicIndex r => (W.subtype.flip (u i.1)).flip (R i.1 i.2 : X)
  have hf : LinearIndependent ℂ (fun i w => α i w) :=
    hi.map' (LinearMap.ltoFun ℂ W ℂ ℂ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have h := span_flip_eq_top_iff_linearIndependent.mpr hf
  change span ℂ (F.range : Set (FourCubicIndex r → ℂ)) = ⊤ at h
  have hfull : F.range = ⊤ := by simpa only [Submodule.span_eq] using h
  have hnull := F.finrank_range_add_finrank_ker
  rw [hfull,finrank_top] at hnull
  have hdim : finrank ℂ (FourCubicIndex r → ℂ) = 4*r := by simp [FourCubicIndex]
  change finrank ℂ F.ker + 4*r = _
  omega

private def otherPointReadings (i : Fin 4) : W →ₗ[ℂ] (({k : Fin 4 // k ≠ i} × Fin r) → ℂ) :=
  LinearMap.pi fun k => (W.subtype.flip (u k.1.val)).flip (R k.1.val k.2 : X)

private theorem fourRightAnnihilator_inf_ker (i : Fin 4) :
    fourRightAnnihilator W C u R ⊓ (W.subtype.flip (u i)).ker =
      (otherPointReadings W C u R i).ker ⊓ (W.subtype.flip (u i)).ker := by
  ext w
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨funext fun k => (mem_fourRightAnnihilator W C u R w).mp h k.1.val k.2,h'⟩
  · rintro ⟨h,h'⟩
    refine ⟨(mem_fourRightAnnihilator W C u R w).mpr ?_,h'⟩
    intro k t
    by_cases hk : k = i
    · subst k
      exact DFunLike.congr_fun h' (R i t : X)
    · exact congrFun h (⟨k,hk⟩,t)

/-- The own direction costs no further right constraints on its left
radical. The other three directions cost at most 3r in total. -/
theorem fourPoint_frozen_dimension (P : Submodule ℂ X) (i : Fin 4) (b : Fin 2 → X) :
    finrank ℂ W ≤ finrank ℂ X + 3*r + 2*finrank ℂ P +
      finrank ℂ (frozenCubicRows W P (fourRightAnnihilator W C u R) (u i) b) := by
  let F := otherPointReadings W C u R i
  let L := W.subtype.flip (u i)
  have hcard : Fintype.card {k : Fin 4 // k ≠ i} = 3 := by fin_cases i <;> decide
  have hF : finrank ℂ F.range ≤ 3*r := by
    simpa only [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,hcard] using F.range.finrank_le
  have hL : finrank ℂ L.range ≤ finrank ℂ X := by
    simpa only [Subspace.dual_finrank_eq] using L.range.finrank_le
  have hkerF := F.finrank_range_add_finrank_ker
  have hkerL := L.finrank_range_add_finrank_ker
  have hsup := (F.ker ⊔ L.ker).finrank_le
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq F.ker L.ker
  have hc := finrank_le_frozenCubicRows_add W P (fourRightAnnihilator W C u R) (u i) b
  rw [fourRightAnnihilator_inf_ker] at hc
  change finrank ℂ (F.ker ⊓ L.ker) ≤ _ at hc
  omega

end FourAnnihilator

section KernelSplitting

variable {I K V : Type*} [Fintype I] [AddCommGroup K] [Module ℂ K]
    [AddCommGroup V] [Module ℂ V]

/-- Coordinates of the distinguished rows together with the unused
completion space. The coordinate left inverse exists by their joint
independence in the *one* original kernel. -/
structure MarkedKernelCoordinates (q : I → K) where
  read : K →ₗ[ℂ] (I → ℂ)
  read_synthesis : read.comp (Fintype.linearCombination ℂ q) = LinearMap.id

def markedKernelCoordinates (q : I → K) (hi : LinearIndependent ℂ q) : MarkedKernelCoordinates q :=
  let H := (Fintype.linearCombination ℂ q).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hi))
  ⟨Classical.choose H,Classical.choose_spec H⟩

namespace MarkedKernelCoordinates

variable {q : I → K} (a : MarkedKernelCoordinates q)

@[simp] theorem read_mark [DecidableEq I] (i : I) : a.read (q i) = Pi.single i 1 := by
  have h := DFunLike.congr_fun a.read_synthesis (Pi.single i 1)
  simpa only [LinearMap.comp_apply,Fintype.linearCombination_apply_single,one_smul,LinearMap.id_apply] using h

def freePart : K →ₗ[ℂ] a.read.ker :=
  (LinearMap.id - (Fintype.linearCombination ℂ q).comp a.read).codRestrict _ (fun x => by
    change a.read (x-Fintype.linearCombination ℂ q (a.read x)) = 0
    rw [map_sub,show a.read (Fintype.linearCombination ℂ q (a.read x)) = a.read x from
      DFunLike.congr_fun a.read_synthesis _,sub_self])

@[simp] theorem freePart_mark (i : I) : a.freePart (q i) = 0 := by
  classical
  apply Subtype.ext
  change q i - Fintype.linearCombination ℂ q (a.read (q i)) = 0
  simp

@[simp] theorem freePart_free (t : a.read.ker) : a.freePart (t : K) = t := by
  apply Subtype.ext
  change (t : K) - Fintype.linearCombination ℂ q (a.read t) = t
  rw [t.property,map_zero,sub_zero]

theorem finrank_free [FiniteDimensional ℂ K] :
    finrank ℂ a.read.ker + Fintype.card I = finrank ℂ K := by
  have honto : Function.Surjective a.read := fun v => ⟨Fintype.linearCombination ℂ q v,
    DFunLike.congr_fun a.read_synthesis v⟩
  have h := a.read.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr honto,finrank_top,Module.finrank_pi] at h
  omega

/-- Extend all marked displacements and one completion map at the same time. -/
def displacement (v : I → V) (G : a.read.ker →ₗ[ℂ] V) : K →ₗ[ℂ] V :=
  (Fintype.linearCombination ℂ v).comp a.read + G.comp a.freePart

@[simp] theorem displacement_mark (v : I → V) (G : a.read.ker →ₗ[ℂ] V) (i : I) :
    a.displacement v G (q i) = v i := by
  classical
  simp [displacement]

@[simp] theorem displacement_free (v : I → V) (G : a.read.ker →ₗ[ℂ] V) (t : a.read.ker) :
    a.displacement v G (t : K) = G t := by simp [displacement,t.property]

end MarkedKernelCoordinates
end KernelSplitting

section Motion

variable {V E Θ I Y : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup Θ] [Module ℂ Θ] [FiniteDimensional ℂ Θ]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] [Fintype I]

/-- Independence is retained in an open parameter neighborhood when the
same finite-dimensional parameter changes every one of the vectors. -/
private theorem joint_linear_variations_open (x : I → Y) (T : I → Θ →ₗ[ℂ] Y)
    (hx : LinearIndependent ℂ x) :
    ∃ O : Set (RowCoordinates Θ), IsOpen O ∧ 0 ∈ O ∧
      ∀ t, rowCoordinates Θ t ∈ O → LinearIndependent ℂ (fun i => x i + T i t) := by
  let e := rowCoordinates Y
  let h := rowCoordinates Θ
  let F (i : I) := ((e.toLinearMap.comp (T i)).comp h.symm.toLinearMap).toContinuousLinearMap
  let f := fun t : RowCoordinates Θ => fun i => e (x i) + F i t
  have hcont : Continuous f := continuous_pi fun i => continuous_const.add (F i).continuous
  let O := {t | LinearIndependent ℂ (f t)}
  have ho : IsOpen O := isOpen_setOfPred_linearIndependent.preimage hcont
  have h₀ : 0 ∈ O := by
    have he := hx.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    simpa only [O,mem_setOf_eq,f,map_zero,add_zero,Function.comp_def,LinearEquiv.coe_toLinearMap] using he
  refine ⟨O,ho,h₀,?_⟩
  intro t ht
  apply LinearIndependent.of_comp e.toLinearMap
  have hft : f (h t) = fun i => e (x i + T i t) := by
    funext i
    change e (x i) + e (T i (h.symm (h t))) = _
    rw [h.symm_apply_apply,map_add]
  exact hft ▸ ht

def commonKernelRetract (C : V →ₗ[ℂ] E) : V →ₗ[ℂ] C.ker :=
  C.ker.projectionOnto (Classical.choose C.ker.exists_isCompl) (Classical.choose_spec C.ker.exists_isCompl)

@[simp] theorem commonKernelRetract_kernel (C : V →ₗ[ℂ] E) (k : C.ker) :
    commonKernelRetract C (k : V) = k := C.ker.projectionOnto_apply_left _ k

def commonKernelMotion (C : V →ₗ[ℂ] E) (D : C.ker →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  LinearMap.id + D.comp (commonKernelRetract C)

@[simp] theorem commonKernelMotion_on_kernel (C : V →ₗ[ℂ] E) (D : C.ker →ₗ[ℂ] V) (k : C.ker) :
    commonKernelMotion C D (k : V) = (k : V) + D k := by simp [commonKernelMotion]

/-- The one ambient motion for all marked rows is invertible on a single
open parameter neighborhood. -/
theorem commonKernelMotion_open (C : V →ₗ[ℂ] E) (D : Θ →ₗ[ℂ] C.ker →ₗ[ℂ] V) :
    ∃ O : Set (RowCoordinates Θ), IsOpen O ∧ 0 ∈ O ∧
      ∀ t, rowCoordinates Θ t ∈ O → Function.Bijective (commonKernelMotion C (D t)) := by
  let b := finBasis ℂ V
  obtain ⟨O,ho,h₀,h⟩ := joint_linear_variations_open (fun i => b i)
    (fun i => D.flip (commonKernelRetract C (b i))) b.linearIndependent
  refine ⟨O,ho,h₀,?_⟩
  intro t ht
  let A := commonKernelMotion C (D t)
  have hi : LinearIndependent ℂ (fun i => A (b i)) := h t ht
  have hspan := hi.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis b).symm
  have hsur : Function.Surjective A := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hspan]
    exact span_le.mpr (fun _ ⟨i,hi⟩ => ⟨b i,hi⟩)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsur,hsur⟩

/-- The measurement is obtained by transporting the original map under
the common ambient automorphism. Its kernel is exactly the graph image. -/
def movedKernelMeasurement (C : V →ₗ[ℂ] E) (D : C.ker →ₗ[ℂ] V)
    (h : Function.Bijective (commonKernelMotion C D)) : V →ₗ[ℂ] E :=
  C.comp (LinearEquiv.ofBijective (commonKernelMotion C D) h).symm.toLinearMap

theorem movedKernelMeasurement_surjective (C : V →ₗ[ℂ] E) (hC : Function.Surjective C)
    (D : C.ker →ₗ[ℂ] V) (h : Function.Bijective (commonKernelMotion C D)) :
    Function.Surjective (movedKernelMeasurement C D h) :=
  hC.comp (LinearEquiv.ofBijective (commonKernelMotion C D) h).symm.surjective

theorem mem_movedKernelMeasurement_iff (C : V →ₗ[ℂ] E) (D : C.ker →ₗ[ℂ] V)
    (h : Function.Bijective (commonKernelMotion C D)) (w : V) :
    w ∈ (movedKernelMeasurement C D h).ker ↔ ∃ k : C.ker, (k : V)+D k = w := by
  let e := LinearEquiv.ofBijective (commonKernelMotion C D) h
  constructor
  · intro hw
    let k : C.ker := ⟨e.symm w,hw⟩
    refine ⟨k,?_⟩
    rw [← commonKernelMotion_on_kernel]
    exact e.apply_symm_apply w
  · rintro ⟨k,rfl⟩
    change C (e.symm ((k : V)+D k)) = 0
    rw [← commonKernelMotion_on_kernel]
    exact (congrArg C (e.symm_apply_apply (k : V))).trans k.property

theorem movedKernelMeasurement_finrank (C : V →ₗ[ℂ] E) (D : C.ker →ₗ[ℂ] V)
    (h : Function.Bijective (commonKernelMotion C D)) :
    finrank ℂ (movedKernelMeasurement C D h).ker = finrank ℂ C.ker := by
  let e := LinearEquiv.ofBijective (commonKernelMotion C D) h
  have he : (movedKernelMeasurement C D h).ker = C.ker.map e.toLinearMap := by
    ext w
    rw [mem_movedKernelMeasurement_iff]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,k.property,(commonKernelMotion_on_kernel C D k).trans hk⟩
    · rintro ⟨x,hx,hx'⟩
      exact ⟨⟨x,hx⟩,(commonKernelMotion_on_kernel C D ⟨x,hx⟩).symm.trans hx'⟩
  rw [he]
  exact (e.submoduleMap C.ker).finrank_eq.symm

end Motion

section FourFrames

variable {X E : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup E] [Module ℂ E] {r : ℕ}
    (W : Submodule ℂ (LinearMap.BilinForm ℂ X)) (C : W →ₗ[ℂ] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) ℂ (rightAt W C (u i)))
    (L : (i : Fin 4) → Basis (Fin r) ℂ (leftAt W C (u i)))
    (P : Submodule ℂ X) (pick : Fin 2 ↪ Fin r)

def fourMarkedLeft (k : FourCubicIndex r) : C.ker := (L k.1 k.2 : C.ker)

def fourFrozenRows (i : Fin 4) : Submodule ℂ W :=
  frozenCubicRows W P (fourRightAnnihilator W C u R) (u i) (fun ν => (R i (pick ν) : X))

def fourFreeDirections : Submodule ℂ (fourRightAnnihilator W C u R) :=
  Classical.choose ((C.ker.comap (fourRightAnnihilator W C u R).subtype).exists_isCompl)

theorem fourFreeDirections_isCompl :
    IsCompl (C.ker.comap (fourRightAnnihilator W C u R).subtype) (fourFreeDirections W C u R) :=
  Classical.choose_spec ((C.ker.comap (fourRightAnnihilator W C u R).subtype).exists_isCompl)

private def kernelInsideFourAnnihilator :
    C.ker ≃ₗ[ℂ] C.ker.comap (fourRightAnnihilator W C u R).subtype where
  toFun k := ⟨⟨k,fourRightAnnihilator_contains_kernel W C u R k.property⟩,k.property⟩
  invFun k := ⟨k.val.val,k.property⟩
  left_inv k := rfl
  right_inv k := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fourFreeDirections_finrank :
    finrank ℂ C.ker + finrank ℂ (fourFreeDirections W C u R) =
      finrank ℂ (fourRightAnnihilator W C u R) := by
  have h := fourFreeDirections_isCompl W C u R
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    (C.ker.comap (fourRightAnnihilator W C u R).subtype) (fourFreeDirections W C u R)
  rw [h.sup_eq_top,h.inf_eq_bot,finrank_top,finrank_bot,add_zero,
    ← (kernelInsideFourAnnihilator W C u R).finrank_eq] at hs
  exact hs.symm

variable (a : MarkedKernelCoordinates (fourMarkedLeft W C u L))

/-- Independent changes of each of the 4r marked rows and the one
completion from the unmarked part to the complement inside X₀. -/
abbrev FourKernelParameter :=
  ((k : FourCubicIndex r) → fourFrozenRows W C u R P pick k.1) ×
    (a.read.ker →ₗ[ℂ] fourFreeDirections W C u R)

def fourDisplacement : FourKernelParameter W C u R L P pick a →ₗ[ℂ] C.ker →ₗ[ℂ] W where
  toFun t := a.displacement (fun k => (t.1 k : W))
    (((fourRightAnnihilator W C u R).subtype.comp (fourFreeDirections W C u R).subtype).comp t.2)
  map_add' d d' := by
    ext k
    simp [MarkedKernelCoordinates.displacement,Fintype.linearCombination_apply,
      smul_add,Finset.sum_add_distrib] <;> abel
  map_smul' z d := by
    ext k
    simp [MarkedKernelCoordinates.displacement,Fintype.linearCombination_apply,Finset.smul_sum,
      smul_add,smul_comm]

@[simp] theorem fourDisplacement_mark (t : FourKernelParameter W C u R L P pick a) (k : FourCubicIndex r) :
    fourDisplacement W C u R L P pick a t (fourMarkedLeft W C u L k) = (t.1 k : W) :=
  a.displacement_mark _ _ k

@[simp] theorem fourDisplacement_free (t : FourKernelParameter W C u R L P pick a) (k : a.read.ker) :
    fourDisplacement W C u R L P pick a t (k : C.ker) =
      ((t.2 k : fourRightAnnihilator W C u R) : W) :=
  a.displacement_free _ _ k

theorem fourDisplacement_mem (t : FourKernelParameter W C u R L P pick a) (k : C.ker) :
    fourDisplacement W C u R L P pick a t k ∈ fourRightAnnihilator W C u R := by
  change Fintype.linearCombination ℂ (fun j => (t.1 j : W)) (a.read k) +
    ((t.2 (a.freePart k) : fourRightAnnihilator W C u R) : W) ∈ _
  apply add_mem _ (t.2 (a.freePart k)).val.property
  rw [Fintype.linearCombination_apply]
  exact (fourRightAnnihilator W C u R).sum_mem
    (fun j _ => (fourRightAnnihilator W C u R).smul_mem _ (t.1 j).property.1.1)

private theorem kernel_eval_range_finrank (C' : W →ₗ[ℂ] E) (x : X) :
    finrank ℂ ((kernelForm W C').flip x).range + finrank ℂ (rightAt W C' x) = finrank ℂ X := by
  let G := (kernelForm W C').flip x
  have he : rightAt W C' x = G.range.dualCoannihilator := by
    ext b
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · rintro hb _ ⟨k,rfl⟩
      exact DFunLike.congr_fun hb k
    · intro hb
      apply LinearMap.ext
      intro k
      exact hb (G k) ⟨k,rfl⟩
  rw [he]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq G.range

private theorem old_eval_rank_survives (i : Fin 4) :
    ∃ O : Set (RowCoordinates (FourKernelParameter W C u R L P pick a)),
      IsOpen O ∧ 0 ∈ O ∧ ∀ t, rowCoordinates _ t ∈ O →
        ∀ h : Function.Bijective (commonKernelMotion C (fourDisplacement W C u R L P pick a t)),
        let C' := movedKernelMeasurement C (fourDisplacement W C u R L P pick a t) h
        finrank ℂ ((kernelForm W C).flip (u i)).range ≤ finrank ℂ ((kernelForm W C').flip (u i)).range := by
  classical
  let B := W.subtype.flip (u i)
  let M := (kernelForm W C).flip (u i)
  let D := fourDisplacement W C u R L P pick a
  let b := finBasis ℂ M.range
  choose k hk using fun j => (b j).property
  have hind : LinearIndependent ℂ (fun j => M (k j)) := by
    simpa only [hk,Function.comp_def] using
      b.linearIndependent.map' M.range.subtype (LinearMap.ker_eq_bot.mpr M.range.subtype_injective)
  obtain ⟨O,ho,hO,h⟩ := joint_linear_variations_open (fun j => M (k j))
    (fun j => B.comp (D.flip (k j))) hind
  refine ⟨O,ho,hO,?_⟩
  intro t ht hbij
  let C' := movedKernelMeasurement C (D t) hbij
  let M' := (kernelForm W C').flip (u i)
  let w (j) : C'.ker := ⟨(k j : W)+D t (k j),
    (mem_movedKernelMeasurement_iff C (D t) hbij _).mpr ⟨k j,rfl⟩⟩
  let y (j) : M'.range := ⟨M' (w j),⟨w j,rfl⟩⟩
  have hi : LinearIndependent ℂ y := by
    apply LinearIndependent.of_comp M'.range.subtype
    have eq : M'.range.subtype ∘ y = fun j => M (k j) + (B.comp (D.flip (k j))) t := by
      funext j
      change B ((k j : W) + D t (k j)) = _
      exact map_add B _ _
    rw [eq]
    exact h t ht
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

/-- A *single* open parameter set supports all four rank pivots and the
ambient automorphism extending all independent left-row changes. -/
theorem fourPoint_common_kernel_neighborhood (hC : Function.Surjective C) :
    ∃ O : Set (RowCoordinates (FourKernelParameter W C u R L P pick a)), IsOpen O ∧ 0 ∈ O ∧
      ∀ t : FourKernelParameter W C u R L P pick a, rowCoordinates _ t ∈ O →
        ∃ C' : W →ₗ[ℂ] E, Function.Surjective C' ∧ finrank ℂ C'.ker = finrank ℂ C.ker ∧
          (∀ w : W, w ∈ C'.ker ↔ ∃ k : C.ker, (k : W)+fourDisplacement W C u R L P pick a t k = w) ∧
          C'.ker ≤ fourRightAnnihilator W C u R ∧
          (∀ i, rightAt W C' (u i) = rightAt W C (u i) ∧
            finrank ℂ (leftAt W C' (u i)) = finrank ℂ (leftAt W C (u i))) ∧
          (∀ i, ∃ L' : Basis (Fin r) ℂ (leftAt W C' (u i)), ∀ j,
            ((L' j : C'.ker) : W) = ((L i j : C.ker) : W) + (t.1 (i,j) : W)) ∧
          (∀ k : FourCubicIndex r, ∀ ν (p : P),
            ((((fourMarkedLeft W C u L k : C.ker) : W) + (t.1 k : W) : W) :
              LinearMap.BilinForm ℂ X) p (R k.1 (pick ν)) =
              kernelForm W C (fourMarkedLeft W C u L k) p (R k.1 (pick ν))) ∧
          ∀ z : a.read.ker, ((z : C.ker) : W) + ((t.2 z : fourRightAnnihilator W C u R) : W) ∈ C'.ker := by
  classical
  let D := fourDisplacement W C u R L P pick a
  obtain ⟨O₀,hO₀,h₀,ha⟩ := commonKernelMotion_open C D
  choose O hO hmem hr using old_eval_rank_survives W C u R L P pick a
  let U := O₀ ∩ ⋂ i, O i
  have hU : IsOpen U := hO₀.inter (isOpen_iInter_of_finite hO)
  refine ⟨U,hU,⟨h₀,mem_iInter.mpr hmem⟩,?_⟩
  intro t ht
  have hbij : Function.Bijective (commonKernelMotion C (D t)) := ha t ht.1
  let C' := movedKernelMeasurement C (D t) hbij
  have hk := mem_movedKernelMeasurement_iff C (D t) hbij
  have hdim := movedKernelMeasurement_finrank C (D t) hbij
  have hX : C'.ker ≤ fourRightAnnihilator W C u R := by
    intro w hw
    obtain ⟨k,rfl⟩ := (hk w).mp hw
    exact add_mem (fourRightAnnihilator_contains_kernel W C u R k.property)
      (fourDisplacement_mem W C u R L P pick a t k)
  have hnewrank (i) : rightAt W C' (u i) = rightAt W C (u i) ∧
      finrank ℂ (leftAt W C' (u i)) = finrank ℂ (leftAt W C (u i)) := by
    have hle : rightAt W C (u i) ≤ rightAt W C' (u i) := by
      intro x hx
      apply LinearMap.ext
      intro w
      let f := ((w : W) : LinearMap.BilinForm ℂ X) (u i)
      have hz : f.comp (rightAt W C (u i)).subtype = 0 := by
        apply (R i).ext
        intro j
        exact (mem_fourRightAnnihilator W C u R w).mp (hX w.property) i j
      exact DFunLike.congr_fun hz (⟨x,hx⟩ : rightAt W C (u i))
    have hrank := hr i t (mem_iInter.mp ht.2 i) hbij
    have h₁ := kernel_eval_range_finrank W C (u i)
    have h₂ := kernel_eval_range_finrank W C' (u i)
    have hmono := Submodule.finrank_mono hle
    have hsave : rightAt W C (u i) = rightAt W C' (u i) :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hn₁ := ((kernelForm W C).flip (u i)).finrank_range_add_finrank_ker
    have hn₂ := ((kernelForm W C').flip (u i)).finrank_range_add_finrank_ker
    refine ⟨hsave.symm,?_⟩
    change finrank ℂ ((kernelForm W C').flip (u i)).ker = finrank ℂ ((kernelForm W C).flip (u i)).ker
    change finrank ℂ C'.ker = finrank ℂ C.ker at hdim
    omega
  have hmark (k : FourCubicIndex r) : ∃ q' : leftAt W C' (u k.1),
      ((q' : C'.ker) : W) = ((L k.1 k.2 : C.ker) : W) + (t.1 k : W) := by
    let w := fourMarkedLeft W C u L k
    have hmem' : (w : W)+(t.1 k : W) ∈ C'.ker := (hk _).mpr
      ⟨w,by rw [show D t w = (t.1 k : W) from fourDisplacement_mark W C u R L P pick a t k]⟩
    let q' : C'.ker := ⟨(w : W)+(t.1 k : W),hmem'⟩
    refine ⟨⟨q',?_⟩,rfl⟩
    change (W.subtype.flip (u k.1)) ((w : W)+(t.1 k : W)) = 0
    rw [map_add,show (W.subtype.flip (u k.1)) (w : W) = 0 from (L k.1 k.2).property,
      show (W.subtype.flip (u k.1)) (t.1 k : W) = 0 from (t.1 k).property.1.2,add_zero]
  refine ⟨C',movedKernelMeasurement_surjective C hC (D t) hbij,hdim,hk,hX,hnewrank,?_,?_,?_⟩
  · intro i
    choose y hy using fun j => hmark (i,j)
    let inc := C'.ker.subtype.comp (leftAt W C' (u i)).subtype
    let old := C.ker.subtype.comp (leftAt W C (u i)).subtype
    have hold : LinearIndependent ℂ (fun j => old (L i j)) := (L i).linearIndependent.map' old
      (LinearMap.ker_eq_bot.mpr (C.ker.subtype_injective.comp (leftAt W C (u i)).subtype_injective))
    have hi : LinearIndependent ℂ y := by
      apply LinearIndependent.of_comp inc
      have he : inc ∘ y = (commonKernelMotion C (D t)) ∘ (fun j => old (L i j)) := by
        funext j
        change ((y j : C'.ker) : W) = commonKernelMotion C (D t) ((L i j : C.ker) : W)
        rw [hy,commonKernelMotion_on_kernel]
        exact congrArg (((L i j : C.ker) : W) + ·)
          (fourDisplacement_mark W C u R L P pick a t (i,j)).symm
      rw [he]
      exact hold.map' _ (LinearMap.ker_eq_bot.mpr hbij.1)
    have hcard := (Module.finrank_eq_card_basis (L i)).symm.trans (hnewrank i).2.symm
    let b := Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' hcard).ge
    exact ⟨b,fun j => by simpa [b] using hy j⟩
  · intro k ν p
    change kernelForm W C (fourMarkedLeft W C u L k) p (R k.1 (pick ν)) +
      ((t.1 k : W) : LinearMap.BilinForm ℂ X) p (R k.1 (pick ν)) = _
    rw [frozenCubicRows_mixed W P _ _ _ (t.1 k) p ν,add_zero]
  · intro z
    exact (hk _).mpr ⟨z,by rw [show D t (z : C.ker) = _ from fourDisplacement_free W C u R L P pick a t z]⟩

/-- Dimension of the single Grassmannian completion after the four left
planes have been nominated. The dual readings are those of the same
four right kernels. -/
theorem four_completion_dimension
    (hdual : LinearIndependent ℂ (fun i : FourCubicIndex r =>
      (W.subtype.flip (u i.1)).flip (R i.1 i.2 : X))) {n h : ℕ}
    (hker : finrank ℂ C.ker = n) (hW : finrank ℂ W = n+h) :
    finrank ℂ (a.read.ker →ₗ[ℂ] fourFreeDirections W C u R) = (n-4*r)*(h-4*r) := by
  have hT := a.finrank_free
  have hX := fourRightAnnihilator_finrank W C u R hdual
  have hF := fourFreeDirections_finrank W C u R
  have hcount : Fintype.card (FourCubicIndex r) = 4*r := by simp [FourCubicIndex]
  have h₁ : finrank ℂ a.read.ker = n-4*r := by omega
  have h₂ : finrank ℂ (fourFreeDirections W C u R) = h-4*r := by omega
  let B := finBasis ℂ a.read.ker
  rw [← (B.constr (M' := fourFreeDirections W C u R) ℂ).finrank_eq]
  simp [Module.finrank_pi_fintype,h₁,h₂]

/-- The four genuine difference spaces inherit their simultaneous lower
budget from the chosen common annihilator. -/
theorem four_frozen_dimension_sum {h n p : ℕ}
    (hW : finrank ℂ W = n+h) (hn : finrank ℂ X = n) (hP : finrank ℂ P ≤ p) :
    4*h ≤ (∑ i : Fin 4, finrank ℂ (fourFrozenRows W C u R P pick i)) + 4*(3*r+2*p) := by
  have bound (i : Fin 4) : h ≤ finrank ℂ (fourFrozenRows W C u R P pick i) + (3*r+2*p) := by
    have hrow := fourPoint_frozen_dimension W C u R P i (fun ν => (R i (pick ν) : X))
    change finrank ℂ W ≤ finrank ℂ X + 3*r + 2*finrank ℂ P + finrank ℂ (fourFrozenRows W C u R P pick i) at hrow
    omega
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    (fun i _ => bound i)

end FourFrames

end CriticalEmbedding.SignedPencils.P03
