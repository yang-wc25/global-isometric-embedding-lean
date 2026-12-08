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

variable {𝕂 : Type} [RCLike 𝕂]

abbrev FourPointCoordinates (𝕂 : Type) [RCLike 𝕂] (H : Type*) [AddCommGroup H] [Module 𝕂 H] :=
  Fin (finrank 𝕂 H) → 𝕂

def fourPointCoordinates (𝕂 : Type) [RCLike 𝕂] (H : Type*) [AddCommGroup H] [Module 𝕂 H]
    [FiniteDimensional 𝕂 H] : H ≃ₗ[𝕂] FourPointCoordinates 𝕂 H :=
  (finBasis 𝕂 H).equivFun

section FourAnnihilator

variable {X E : Type*} [AddCommGroup X] [Module 𝕂 X] [FiniteDimensional 𝕂 X]
    [AddCommGroup E] [Module 𝕂 E] {r : ℕ}
    (W : Submodule 𝕂 (LinearMap.BilinForm 𝕂 X)) (C : W →ₗ[𝕂] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) 𝕂 (rightAt W C (u i)))

abbrev FourCubicIndex (r : ℕ) := Fin 4 × Fin r

def fourRightReadings : W →ₗ[𝕂] (FourCubicIndex r → 𝕂) :=
  LinearMap.pi fun i => (W.subtype.flip (u i.1)).flip (R i.1 i.2 : X)

def fourRightAnnihilator : Submodule 𝕂 W := (fourRightReadings W C u R).ker

theorem mem_fourRightAnnihilator (w : W) :
    w ∈ fourRightAnnihilator W C u R ↔
      ∀ i t, (w : LinearMap.BilinForm 𝕂 X) (u i) (R i t) = 0 := by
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
    (hi : LinearIndependent 𝕂 (fun i : FourCubicIndex r =>
      (W.subtype.flip (u i.1)).flip (R i.1 i.2 : X))) :
    finrank 𝕂 (fourRightAnnihilator W C u R) + 4*r = finrank 𝕂 W := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup 𝕂
  let F := fourRightReadings W C u R
  let α := fun i : FourCubicIndex r => (W.subtype.flip (u i.1)).flip (R i.1 i.2 : X)
  have hf : LinearIndependent 𝕂 (fun i w => α i w) :=
    hi.map' (LinearMap.ltoFun 𝕂 W 𝕂 𝕂) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have h := span_flip_eq_top_iff_linearIndependent.mpr hf
  change span 𝕂 (F.range : Set (FourCubicIndex r → 𝕂)) = ⊤ at h
  have hfull : F.range = ⊤ := by simpa only [Submodule.span_eq] using h
  have hnull := F.finrank_range_add_finrank_ker
  rw [hfull,finrank_top] at hnull
  have hdim : finrank 𝕂 (FourCubicIndex r → 𝕂) = 4*r := by simp [FourCubicIndex]
  change finrank 𝕂 F.ker + 4*r = _
  omega

private def otherPointReadings (i : Fin 4) : W →ₗ[𝕂] (({k : Fin 4 // k ≠ i} × Fin r) → 𝕂) :=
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
theorem fourPoint_frozen_dimension (P : Submodule 𝕂 X) (i : Fin 4) (b : Fin 2 → X) :
    finrank 𝕂 W ≤ finrank 𝕂 X + 3*r + 2*finrank 𝕂 P +
      finrank 𝕂 (frozenCubicRows W P (fourRightAnnihilator W C u R) (u i) b) := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup 𝕂
  let F := otherPointReadings W C u R i
  let L := W.subtype.flip (u i)
  have hcard : Fintype.card {k : Fin 4 // k ≠ i} = 3 := by fin_cases i <;> decide
  have hF : finrank 𝕂 F.range ≤ 3*r := by
    simpa only [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,hcard] using F.range.finrank_le
  have hL : finrank 𝕂 L.range ≤ finrank 𝕂 X := by
    simpa only [Subspace.dual_finrank_eq] using L.range.finrank_le
  have hkerF := F.finrank_range_add_finrank_ker
  have hkerL := L.finrank_range_add_finrank_ker
  have hsup := (F.ker ⊔ L.ker).finrank_le
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq F.ker L.ker
  have hc := finrank_le_frozenCubicRows_add W P (fourRightAnnihilator W C u R) (u i) b
  rw [fourRightAnnihilator_inf_ker] at hc
  change finrank 𝕂 ↥(F.ker ⊓ L.ker : Submodule 𝕂 W) ≤ _ at hc
  omega

end FourAnnihilator

section KernelSplitting

variable {I K V : Type*} [Fintype I] [AddCommGroup K] [Module 𝕂 K]
    [AddCommGroup V] [Module 𝕂 V]

/-- Coordinates of the distinguished rows together with the unused
completion space. The coordinate left inverse exists by their joint
independence in the *one* original kernel. -/
structure MarkedKernelCoordinates (q : I → K) (𝕂 : Type := ℂ) [RCLike 𝕂] [Module 𝕂 K] where
  read : K →ₗ[𝕂] (I → 𝕂)
  read_synthesis : read.comp (Fintype.linearCombination 𝕂 q) = LinearMap.id

def markedKernelCoordinates (q : I → K) (hi : LinearIndependent 𝕂 q) : MarkedKernelCoordinates q 𝕂 :=
  let H := (Fintype.linearCombination 𝕂 q).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hi))
  ⟨Classical.choose H,Classical.choose_spec H⟩

namespace MarkedKernelCoordinates

variable {q : I → K} (a : MarkedKernelCoordinates q 𝕂)

@[simp] theorem read_mark [DecidableEq I] (i : I) : a.read (q i) = Pi.single i 1 := by
  have h := DFunLike.congr_fun a.read_synthesis (Pi.single i 1)
  simpa only [LinearMap.comp_apply,Fintype.linearCombination_apply_single,one_smul,LinearMap.id_apply] using h

def freePart : K →ₗ[𝕂] a.read.ker :=
  (LinearMap.id - (Fintype.linearCombination 𝕂 q).comp a.read).codRestrict _ (fun x => by
    change a.read (x-Fintype.linearCombination 𝕂 q (a.read x)) = 0
    rw [map_sub,show a.read (Fintype.linearCombination 𝕂 q (a.read x)) = a.read x from
      DFunLike.congr_fun a.read_synthesis _,sub_self])

@[simp] theorem freePart_mark (i : I) : a.freePart (q i) = 0 := by
  classical
  apply Subtype.ext
  change q i - Fintype.linearCombination 𝕂 q (a.read (q i)) = 0
  simp

@[simp] theorem freePart_free (t : a.read.ker) : a.freePart (t : K) = t := by
  apply Subtype.ext
  change (t : K) - Fintype.linearCombination 𝕂 q (a.read t) = t
  rw [t.property,map_zero,sub_zero]

theorem finrank_free [FiniteDimensional 𝕂 K] :
    finrank 𝕂 a.read.ker + Fintype.card I = finrank 𝕂 K := by
  have honto : Function.Surjective a.read := fun v => ⟨Fintype.linearCombination 𝕂 q v,
    DFunLike.congr_fun a.read_synthesis v⟩
  have h := a.read.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr honto,finrank_top,Module.finrank_pi] at h
  omega

/-- Extend all marked displacements and one completion map at the same time. -/
def displacement (v : I → V) (G : a.read.ker →ₗ[𝕂] V) : K →ₗ[𝕂] V :=
  (Fintype.linearCombination 𝕂 v).comp a.read + G.comp a.freePart

@[simp] theorem displacement_mark (v : I → V) (G : a.read.ker →ₗ[𝕂] V) (i : I) :
    a.displacement v G (q i) = v i := by
  classical
  simp [displacement]

@[simp] theorem displacement_free (v : I → V) (G : a.read.ker →ₗ[𝕂] V) (t : a.read.ker) :
    a.displacement v G (t : K) = G t := by simp [displacement,t.property]

end MarkedKernelCoordinates
end KernelSplitting

section Motion

variable {V E Θ I Y : Type*} [AddCommGroup V] [Module 𝕂 V] [FiniteDimensional 𝕂 V]
    [AddCommGroup E] [Module 𝕂 E] [AddCommGroup Θ] [Module 𝕂 Θ] [FiniteDimensional 𝕂 Θ]
    [AddCommGroup Y] [Module 𝕂 Y] [FiniteDimensional 𝕂 Y] [Fintype I]

/-- Independence is retained in an open parameter neighborhood when the
same finite-dimensional parameter changes every one of the vectors. -/
private theorem joint_linear_variations_open (x : I → Y) (T : I → Θ →ₗ[𝕂] Y)
    (hx : LinearIndependent 𝕂 x) :
    ∃ O : Set (FourPointCoordinates 𝕂 Θ), IsOpen O ∧ 0 ∈ O ∧
      ∀ t, fourPointCoordinates 𝕂 Θ t ∈ O → LinearIndependent 𝕂 (fun i => x i + T i t) := by
  let e := fourPointCoordinates 𝕂 Y
  let h := fourPointCoordinates 𝕂 Θ
  let F (i : I) := ((e.toLinearMap.comp (T i)).comp h.symm.toLinearMap).toContinuousLinearMap
  let f := fun t : FourPointCoordinates 𝕂 Θ => fun i => e (x i) + F i t
  have hcont : Continuous f := continuous_pi fun i => continuous_const.add (F i).continuous
  let O := {t | LinearIndependent 𝕂 (f t)}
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
  change LinearIndependent 𝕂 (f (h t)) at ht
  change LinearIndependent 𝕂 (fun i => e (x i + T i t))
  rw [←hft]
  exact ht

def commonKernelRetract (C : V →ₗ[𝕂] E) : V →ₗ[𝕂] C.ker :=
  C.ker.projectionOnto (Classical.choose C.ker.exists_isCompl) (Classical.choose_spec C.ker.exists_isCompl)

@[simp] theorem commonKernelRetract_kernel (C : V →ₗ[𝕂] E) (k : C.ker) :
    commonKernelRetract C (k : V) = k := C.ker.projectionOnto_apply_left _ k

def commonKernelMotion (C : V →ₗ[𝕂] E) (D : C.ker →ₗ[𝕂] V) : V →ₗ[𝕂] V :=
  LinearMap.id + D.comp (commonKernelRetract C)

@[simp] theorem commonKernelMotion_on_kernel (C : V →ₗ[𝕂] E) (D : C.ker →ₗ[𝕂] V) (k : C.ker) :
    commonKernelMotion C D (k : V) = (k : V) + D k := by simp [commonKernelMotion]

/-- The one ambient motion for all marked rows is invertible on a single
open parameter neighborhood. -/
theorem commonKernelMotion_open (C : V →ₗ[𝕂] E) (D : Θ →ₗ[𝕂] C.ker →ₗ[𝕂] V) :
    ∃ O : Set (FourPointCoordinates 𝕂 Θ), IsOpen O ∧ 0 ∈ O ∧
      ∀ t, fourPointCoordinates 𝕂 Θ t ∈ O → Function.Bijective (commonKernelMotion C (D t)) := by
  let b := finBasis 𝕂 V
  obtain ⟨O,ho,h₀,h⟩ := joint_linear_variations_open (fun i => b i)
    (fun i => D.flip (commonKernelRetract C (b i))) b.linearIndependent
  refine ⟨O,ho,h₀,?_⟩
  intro t ht
  let A := commonKernelMotion C (D t)
  have hi : LinearIndependent 𝕂 (fun i => A (b i)) := h t ht
  have hspan := hi.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis b).symm
  have hsur : Function.Surjective A := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hspan]
    exact span_le.mpr (fun _ ⟨i,hi⟩ => ⟨b i,hi⟩)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsur,hsur⟩

/-- The measurement is obtained by transporting the original map under
the common ambient automorphism. Its kernel is exactly the graph image. -/
def movedKernelMeasurement (C : V →ₗ[𝕂] E) (D : C.ker →ₗ[𝕂] V)
    (h : Function.Bijective (commonKernelMotion C D)) : V →ₗ[𝕂] E :=
  C.comp (LinearEquiv.ofBijective (commonKernelMotion C D) h).symm.toLinearMap

theorem movedKernelMeasurement_surjective (C : V →ₗ[𝕂] E) (hC : Function.Surjective C)
    (D : C.ker →ₗ[𝕂] V) (h : Function.Bijective (commonKernelMotion C D)) :
    Function.Surjective (movedKernelMeasurement C D h) :=
  hC.comp (LinearEquiv.ofBijective (commonKernelMotion C D) h).symm.surjective

theorem mem_movedKernelMeasurement_iff (C : V →ₗ[𝕂] E) (D : C.ker →ₗ[𝕂] V)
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

theorem movedKernelMeasurement_finrank (C : V →ₗ[𝕂] E) (D : C.ker →ₗ[𝕂] V)
    (h : Function.Bijective (commonKernelMotion C D)) :
    finrank 𝕂 (movedKernelMeasurement C D h).ker = finrank 𝕂 C.ker := by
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

private theorem independent_range_values {K U Z : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (M : U →ₗ[K] Z) :
    ∃ k : Fin (finrank K M.range) → U, LinearIndependent K (fun i => M (k i)) := by
  classical
  let b := finBasis K M.range
  choose k hk using fun i => (b i).property
  refine ⟨k,?_⟩
  have eq : (fun i => M (k i)) = M.range.subtype ∘ b := funext hk
  rw [eq]
  exact b.linearIndependent.map' M.range.subtype (LinearMap.ker_eq_bot.mpr M.range.subtype_injective)

private theorem kernel_evaluation_survives (C : V →ₗ[𝕂] E)
    (D : Θ →ₗ[𝕂] C.ker →ₗ[𝕂] V) (B : V →ₗ[𝕂] Y) :
    ∃ O : Set (FourPointCoordinates 𝕂 Θ), IsOpen O ∧ 0 ∈ O ∧
      ∀ t, fourPointCoordinates 𝕂 Θ t ∈ O →
        ∀ h : Function.Bijective (commonKernelMotion C (D t)),
          finrank 𝕂 (B.comp C.ker.subtype).range ≤
            finrank 𝕂 (B.comp (movedKernelMeasurement C (D t) h).ker.subtype).range := by
  classical
  let M := B.comp C.ker.subtype
  obtain ⟨k,hind⟩ := independent_range_values M
  obtain ⟨O,ho,hO,h⟩ := joint_linear_variations_open (fun j => M (k j))
    (fun j => B.comp (D.flip (k j))) hind
  refine ⟨O,ho,hO,?_⟩
  intro t ht hbij
  let C' := movedKernelMeasurement C (D t) hbij
  let M' := B.comp C'.ker.subtype
  let w (j) : C'.ker := ⟨(k j : V)+D t (k j),
    (mem_movedKernelMeasurement_iff C (D t) hbij _).mpr ⟨k j,rfl⟩⟩
  let y (j) : M'.range := ⟨M' (w j),⟨w j,rfl⟩⟩
  have hi : LinearIndependent 𝕂 y := by
    apply LinearIndependent.of_comp M'.range.subtype
    have eq : M'.range.subtype ∘ y = fun j => M (k j) + (B.comp (D.flip (k j))) t := by
      funext j
      exact map_add B _ _
    rw [eq]
    exact h t ht
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

private theorem common_evaluation_window (C : V →ₗ[𝕂] E)
    (D : Θ →ₗ[𝕂] C.ker →ₗ[𝕂] V) (B : I → V →ₗ[𝕂] Y) :
    ∃ U : Set (FourPointCoordinates 𝕂 Θ), IsOpen U ∧ 0 ∈ U ∧
      ∀ t, fourPointCoordinates 𝕂 Θ t ∈ U →
        ∃ h : Function.Bijective (commonKernelMotion C (D t)), ∀ i,
          finrank 𝕂 ((B i).comp C.ker.subtype).range ≤
            finrank 𝕂 ((B i).comp (movedKernelMeasurement C (D t) h).ker.subtype).range := by
  classical
  obtain ⟨O₀,hO₀,h₀,ha⟩ := commonKernelMotion_open C D
  choose O hO hm hr using fun i => kernel_evaluation_survives C D (B i)
  refine ⟨O₀ ∩ ⋂ i, O i,hO₀.inter (isOpen_iInter_of_finite hO),⟨h₀,mem_iInter.mpr hm⟩,?_⟩
  intro t ht
  exact ⟨ha t ht.1,fun i => hr i t (mem_iInter.mp ht.2 i) (ha t ht.1)⟩

private theorem common_evaluation_conclusion (C : V →ₗ[𝕂] E)
    (D : Θ →ₗ[𝕂] C.ker →ₗ[𝕂] V) (B : I → V →ₗ[𝕂] Y) (G : Θ → Prop)
    (sufficesAt : ∀ t (h : Function.Bijective (commonKernelMotion C (D t))),
      (∀ i, finrank 𝕂 ((B i).comp C.ker.subtype).range ≤
        finrank 𝕂 ((B i).comp (movedKernelMeasurement C (D t) h).ker.subtype).range) → G t) :
    ∃ U : Set (FourPointCoordinates 𝕂 Θ), IsOpen U ∧ 0 ∈ U ∧
      ∀ t, fourPointCoordinates 𝕂 Θ t ∈ U → G t := by
  obtain ⟨U,hU,hzero,localRank⟩ := common_evaluation_window C D B
  refine ⟨U,hU,hzero,?_⟩
  intro t ht
  obtain ⟨invertible,ranks⟩ := localRank t ht
  exact sufficesAt t invertible ranks

end Motion

section FourFrames

private local instance (priority := low) fourSubspaceGroup {A : Type*}
    [AddCommMonoid A] [Module 𝕂 A] (H : Submodule 𝕂 A) : AddCommGroup H :=
  Module.addCommMonoidToAddCommGroup 𝕂

variable {X E : Type*} [AddCommGroup X] [Module 𝕂 X] [FiniteDimensional 𝕂 X]
    [AddCommGroup E] [Module 𝕂 E] {r : ℕ}
    (W : Submodule 𝕂 (LinearMap.BilinForm 𝕂 X)) (C : W →ₗ[𝕂] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) 𝕂 (rightAt W C (u i)))
    (L : (i : Fin 4) → Basis (Fin r) 𝕂 (leftAt W C (u i)))
    (P : Submodule 𝕂 X) (pick : Fin 2 ↪ Fin r)

def fourMarkedLeft (k : FourCubicIndex r) : C.ker := (L k.1 k.2 : C.ker)

def fourFrozenRows (i : Fin 4) : Submodule 𝕂 W :=
  frozenCubicRows W P (fourRightAnnihilator W C u R) (u i) (fun ν => (R i (pick ν) : X))

private theorem fourSubmoduleComplement {A : Type*} [AddCommMonoid A] [Module 𝕂 A]
    (S : Submodule 𝕂 A) : ∃ T : Submodule 𝕂 A, IsCompl S T := by
  letI : AddCommGroup A := Module.addCommMonoidToAddCommGroup 𝕂
  exact S.exists_isCompl

def fourFreeDirections : Submodule 𝕂 (fourRightAnnihilator W C u R) :=
  Classical.choose (fourSubmoduleComplement (C.ker.comap (fourRightAnnihilator W C u R).subtype))

theorem fourFreeDirections_isCompl :
    IsCompl (C.ker.comap (fourRightAnnihilator W C u R).subtype) (fourFreeDirections W C u R) :=
  Classical.choose_spec (fourSubmoduleComplement (C.ker.comap (fourRightAnnihilator W C u R).subtype))

def kernelInsideFourAnnihilator :
    C.ker ≃ₗ[𝕂] C.ker.comap (fourRightAnnihilator W C u R).subtype where
  toFun k := ⟨⟨k,fourRightAnnihilator_contains_kernel W C u R k.property⟩,k.property⟩
  invFun k := ⟨k.val.val,k.property⟩
  left_inv k := rfl
  right_inv k := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fourFreeDirections_finrank :
    finrank 𝕂 C.ker + finrank 𝕂 (fourFreeDirections W C u R) =
      finrank 𝕂 (fourRightAnnihilator W C u R) := by
  letI : AddCommGroup (fourRightAnnihilator W C u R) := Module.addCommMonoidToAddCommGroup 𝕂
  have h := fourFreeDirections_isCompl W C u R
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    (C.ker.comap (fourRightAnnihilator W C u R).subtype) (fourFreeDirections W C u R)
  rw [h.sup_eq_top,h.inf_eq_bot,finrank_top,finrank_bot,add_zero,
    ← (kernelInsideFourAnnihilator W C u R).finrank_eq] at hs
  exact hs.symm

variable (a : MarkedKernelCoordinates (fourMarkedLeft W C u L) 𝕂)

/-- Independent changes of each of the 4r marked rows and the one
completion from the unmarked part to the complement inside X₀. -/
abbrev FourKernelParameter :=
  ((k : FourCubicIndex r) → fourFrozenRows W C u R P pick k.1) ×
    (a.read.ker →ₗ[𝕂] fourFreeDirections W C u R)

def fourDisplacement : FourKernelParameter W C u R L P pick a →ₗ[𝕂] C.ker →ₗ[𝕂] W where
  toFun t := a.displacement (fun k => (t.1 k : W))
    (((fourRightAnnihilator W C u R).subtype.comp (fourFreeDirections W C u R).subtype).comp t.2)
  map_add' d d' := by
    ext k
    simp [MarkedKernelCoordinates.displacement,Fintype.linearCombination_apply,
      smul_add,Finset.sum_add_distrib] <;> abel
  map_smul' z d := by
    apply LinearMap.ext
    intro k
    let w : W := ((d.2 (a.freePart k) : fourRightAnnihilator W C u R) : W)
    change Fintype.linearCombination 𝕂 (fun j => z • (d.1 j : W)) (a.read k) + z • w =
      z • (Fintype.linearCombination 𝕂 (fun j => (d.1 j : W)) (a.read k) + w)
    rw [smul_add]
    apply congrArg (· + z • w)
    simp only [Fintype.linearCombination_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => smul_comm (a.read k j) z (d.1 j : W))

@[simp] theorem fourDisplacement_mark (t : FourKernelParameter W C u R L P pick a) (k : FourCubicIndex r) :
    fourDisplacement W C u R L P pick a t (fourMarkedLeft W C u L k) = (t.1 k : W) :=
  a.displacement_mark _ _ k

@[simp] theorem fourDisplacement_free (t : FourKernelParameter W C u R L P pick a) (k : a.read.ker) :
    fourDisplacement W C u R L P pick a t (k : C.ker) =
      ((t.2 k : fourRightAnnihilator W C u R) : W) :=
  a.displacement_free _ _ k

theorem fourDisplacement_mem (t : FourKernelParameter W C u R L P pick a) (k : C.ker) :
    fourDisplacement W C u R L P pick a t k ∈ fourRightAnnihilator W C u R := by
  change Fintype.linearCombination 𝕂 (fun j => (t.1 j : W)) (a.read k) +
    ((t.2 (a.freePart k) : fourRightAnnihilator W C u R) : W) ∈ _
  apply add_mem _ (t.2 (a.freePart k)).val.property
  rw [Fintype.linearCombination_apply]
  exact (fourRightAnnihilator W C u R).sum_mem
    (fun j _ => (fourRightAnnihilator W C u R).smul_mem _ (t.1 j).property.1.1)

private theorem kernel_eval_range_finrank (C' : W →ₗ[𝕂] E) (x : X) :
    finrank 𝕂 ((kernelForm W C').flip x).range + finrank 𝕂 (rightAt W C' x) = finrank 𝕂 X := by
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

private def fourPointGeometryAt (t : FourKernelParameter W C u R L P pick a) : Prop :=
  ∃ C' : W →ₗ[𝕂] E, Function.Surjective C' ∧ finrank 𝕂 C'.ker = finrank 𝕂 C.ker ∧
          (∀ w : W, w ∈ C'.ker ↔ ∃ k : C.ker, (k : W)+fourDisplacement W C u R L P pick a t k = w) ∧
          C'.ker ≤ fourRightAnnihilator W C u R ∧
          (∀ i, rightAt W C' (u i) = rightAt W C (u i) ∧
            finrank 𝕂 (leftAt W C' (u i)) = finrank 𝕂 (leftAt W C (u i))) ∧
          (∀ i, ∃ L' : Basis (Fin r) 𝕂 (leftAt W C' (u i)), ∀ j,
            ((L' j : C'.ker) : W) = ((L i j : C.ker) : W) + (t.1 (i,j) : W)) ∧
          (∀ k : FourCubicIndex r, ∀ ν (p : P),
            ((((fourMarkedLeft W C u L k : C.ker) : W) + (t.1 k : W) : W) :
              LinearMap.BilinForm 𝕂 X) p (R k.1 (pick ν)) =
              kernelForm W C (fourMarkedLeft W C u L k) p (R k.1 (pick ν))) ∧
          ∀ z : a.read.ker, ((z : C.ker) : W) + ((t.2 z : fourRightAnnihilator W C u R) : W) ∈ C'.ker

private theorem fourPointGeometry_of_rank (hC : Function.Surjective C)
    (t : FourKernelParameter W C u R L P pick a)
    (hbij : Function.Bijective (commonKernelMotion C (fourDisplacement W C u R L P pick a t)))
    (hr : ∀ i, finrank 𝕂 ((kernelForm W C).flip (u i)).range ≤
      finrank 𝕂 ((kernelForm W
        (movedKernelMeasurement C (fourDisplacement W C u R L P pick a t) hbij)).flip (u i)).range) :
    fourPointGeometryAt W C u R L P pick a t := by
  classical
  let D := fourDisplacement W C u R L P pick a
  let C' := movedKernelMeasurement C (D t) hbij
  have hk := mem_movedKernelMeasurement_iff C (D t) hbij
  have hdim := movedKernelMeasurement_finrank C (D t) hbij
  have hX : C'.ker ≤ fourRightAnnihilator W C u R := by
    intro w hw
    obtain ⟨k,rfl⟩ := (hk w).mp hw
    exact add_mem (fourRightAnnihilator_contains_kernel W C u R k.property)
      (fourDisplacement_mem W C u R L P pick a t k)
  have hnewrank (i) : rightAt W C' (u i) = rightAt W C (u i) ∧
      finrank 𝕂 (leftAt W C' (u i)) = finrank 𝕂 (leftAt W C (u i)) := by
    have hle : rightAt W C (u i) ≤ rightAt W C' (u i) := by
      intro x hx
      apply LinearMap.ext
      intro w
      let f := ((w : W) : LinearMap.BilinForm 𝕂 X) (u i)
      have hz : f.comp (rightAt W C (u i)).subtype = 0 := by
        apply (R i).ext
        intro j
        exact (mem_fourRightAnnihilator W C u R w).mp (hX w.property) i j
      exact DFunLike.congr_fun hz (⟨x,hx⟩ : rightAt W C (u i))
    have hrank : finrank 𝕂 ((kernelForm W C).flip (u i)).range ≤
        finrank 𝕂 ((kernelForm W C').flip (u i)).range := hr i
    have h₁ := kernel_eval_range_finrank W C (u i)
    have h₂ := kernel_eval_range_finrank W C' (u i)
    have hmono := Submodule.finrank_mono hle
    have hsave : rightAt W C (u i) = rightAt W C' (u i) :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup 𝕂
    letI : AddCommGroup C'.ker := Module.addCommMonoidToAddCommGroup 𝕂
    have hn₁ := ((kernelForm W C).flip (u i)).finrank_range_add_finrank_ker
    have hn₂ := ((kernelForm W C').flip (u i)).finrank_range_add_finrank_ker
    refine ⟨hsave.symm,?_⟩
    change finrank 𝕂 ((kernelForm W C').flip (u i)).ker = finrank 𝕂 ((kernelForm W C).flip (u i)).ker
    change finrank 𝕂 C'.ker = finrank 𝕂 C.ker at hdim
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
    have fixedRow (j : Fin r) : ∃ v : leftAt W C' (u i),
        ((v : C'.ker) : W) = ((L i j : C.ker) : W) + (t.1 (i,j) : W) := hmark (i,j)
    choose y hy using fixedRow
    let inc := C'.ker.subtype.comp (leftAt W C' (u i)).subtype
    let old := C.ker.subtype.comp (leftAt W C (u i)).subtype
    have hold : LinearIndependent 𝕂 (fun j => old (L i j)) := (L i).linearIndependent.map' old
      (LinearMap.ker_eq_bot.mpr (C.ker.subtype_injective.comp (leftAt W C (u i)).subtype_injective))
    have hi : LinearIndependent 𝕂 y := by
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
      ((t.1 k : W) : LinearMap.BilinForm 𝕂 X) p (R k.1 (pick ν)) = _
    rw [frozenCubicRows_mixed W P _ _ _ (t.1 k) p ν,add_zero]
  · intro z
    exact (hk _).mpr ⟨z,by rw [show D t (z : C.ker) = _ from fourDisplacement_free W C u R L P pick a t z]⟩

/-- A *single* open parameter set supports all four rank pivots and the
ambient automorphism extending all independent left-row changes. -/
theorem fourPoint_common_kernel_neighborhood (hC : Function.Surjective C) :
    ∃ O : Set (FourPointCoordinates 𝕂 (FourKernelParameter W C u R L P pick a)), IsOpen O ∧ 0 ∈ O ∧
      ∀ t : FourKernelParameter W C u R L P pick a, fourPointCoordinates 𝕂 _ t ∈ O →
        ∃ C' : W →ₗ[𝕂] E, Function.Surjective C' ∧ finrank 𝕂 C'.ker = finrank 𝕂 C.ker ∧
          (∀ w : W, w ∈ C'.ker ↔ ∃ k : C.ker, (k : W)+fourDisplacement W C u R L P pick a t k = w) ∧
          C'.ker ≤ fourRightAnnihilator W C u R ∧
          (∀ i, rightAt W C' (u i) = rightAt W C (u i) ∧
            finrank 𝕂 (leftAt W C' (u i)) = finrank 𝕂 (leftAt W C (u i))) ∧
          (∀ i, ∃ L' : Basis (Fin r) 𝕂 (leftAt W C' (u i)), ∀ j,
            ((L' j : C'.ker) : W) = ((L i j : C.ker) : W) + (t.1 (i,j) : W)) ∧
          (∀ k : FourCubicIndex r, ∀ ν (p : P),
            ((((fourMarkedLeft W C u L k : C.ker) : W) + (t.1 k : W) : W) :
              LinearMap.BilinForm 𝕂 X) p (R k.1 (pick ν)) =
              kernelForm W C (fourMarkedLeft W C u L k) p (R k.1 (pick ν))) ∧
          ∀ z : a.read.ker, ((z : C.ker) : W) + ((t.2 z : fourRightAnnihilator W C u R) : W) ∈ C'.ker := by
  letI : FiniteDimensional 𝕂 (Module.Dual 𝕂 X) := inferInstance
  letI : FiniteDimensional 𝕂 (LinearMap.BilinForm 𝕂 X) :=
    inferInstanceAs (FiniteDimensional 𝕂 (X →ₗ[𝕂] Module.Dual 𝕂 X))
  letI : FiniteDimensional 𝕂 W := inferInstance
  letI : FiniteDimensional 𝕂 C.ker := inferInstance
  letI : FiniteDimensional 𝕂 a.read.ker := inferInstance
  letI : FiniteDimensional 𝕂 (fourRightAnnihilator W C u R) := inferInstance
  letI : FiniteDimensional 𝕂 (fourFreeDirections W C u R) := inferInstance
  letI : ∀ k : FourCubicIndex r, FiniteDimensional 𝕂 (fourFrozenRows W C u R P pick k.1) :=
    fun _ => inferInstance
  letI : FiniteDimensional 𝕂 (FourKernelParameter W C u R L P pick a) := by
    unfold FourKernelParameter
    infer_instance
  let D := fourDisplacement W C u R L P pick a
  let B : Fin 4 → W →ₗ[𝕂] Module.Dual 𝕂 X := fun i => W.subtype.flip (u i)
  let G := fourPointGeometryAt W C u R L P pick a
  change ∃ O : Set (FourPointCoordinates 𝕂 (FourKernelParameter W C u R L P pick a)),
    IsOpen O ∧ 0 ∈ O ∧ ∀ t : FourKernelParameter W C u R L P pick a,
      fourPointCoordinates 𝕂 (FourKernelParameter W C u R L P pick a) t ∈ O → G t
  exact common_evaluation_conclusion C D B G (fourPointGeometry_of_rank W C u R L P pick a hC)

/-- Dimension of the single Grassmannian completion after the four left
planes have been nominated. The dual readings are those of the same
four right kernels. -/
theorem four_completion_dimension
    (hdual : LinearIndependent 𝕂 (fun i : FourCubicIndex r =>
      (W.subtype.flip (u i.1)).flip (R i.1 i.2 : X))) {n h : ℕ}
    (hker : finrank 𝕂 C.ker = n) (hW : finrank 𝕂 W = n+h) :
    finrank 𝕂 (a.read.ker →ₗ[𝕂] fourFreeDirections W C u R) = (n-4*r)*(h-4*r) := by
  have hT := a.finrank_free
  have hX := fourRightAnnihilator_finrank W C u R hdual
  have hF := fourFreeDirections_finrank W C u R
  have hcount : Fintype.card (FourCubicIndex r) = 4*r := by simp [FourCubicIndex]
  have h₁ : finrank 𝕂 a.read.ker = n-4*r := by omega
  have h₂ : finrank 𝕂 (fourFreeDirections W C u R) = h-4*r := by omega
  let B := finBasis 𝕂 a.read.ker
  rw [← (B.constr (M' := fourFreeDirections W C u R) 𝕂).finrank_eq]
  simp [Module.finrank_pi_fintype,h₁,h₂]

/-- The four genuine difference spaces inherit their simultaneous lower
budget from the chosen common annihilator. -/
theorem four_frozen_dimension_sum {h n p : ℕ}
    (hW : finrank 𝕂 W = n+h) (hn : finrank 𝕂 X = n) (hP : finrank 𝕂 P ≤ p) :
    4*h ≤ (∑ i : Fin 4, finrank 𝕂 (fourFrozenRows W C u R P pick i)) + 4*(3*r+2*p) := by
  have bound (i : Fin 4) : h ≤ finrank 𝕂 (fourFrozenRows W C u R P pick i) + (3*r+2*p) := by
    have hrow := fourPoint_frozen_dimension W C u R P i (fun ν => (R i (pick ν) : X))
    change finrank 𝕂 W ≤ finrank 𝕂 X + 3*r + 2*finrank 𝕂 P + finrank 𝕂 (fourFrozenRows W C u R P pick i) at hrow
    omega
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    (fun i _ => bound i)

end FourFrames

end CriticalEmbedding.SignedPencils.P03
