import CriticalEmbedding.SignedPencils.P03.TransverseSignedDescent
import CriticalEmbedding.SignedPencils.P03.WeakKernelContinuation
import GlobalEmbedding.Paper.AvoidanceEuclideanLocalNull
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # High corank exclusion for the original measured kernel

Stack the actual measurement with evaluation at the material direction.
An onto evaluation makes variations of the measurement alone transverse
to every rank stratum of this stack. Its kernel is exactly the original
left kernel. The parameter projection then pays the square of the actual
nullity against all marking variables at once.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module MeasureTheory GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper
open scoped ContDiff

section Stack

variable {W E Z : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

abbrev MeasuredStackTarget (E Z : Type*) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup Z] [Module ℝ Z] := EuclideanSpace ℝ (Fin (finrank ℝ (E × Z)))

def measuredStackCoordinates : (E × Z) ≃L[ℝ] MeasuredStackTarget E Z :=
  (finBasis ℝ (E × Z)).equivFun.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (finrank ℝ (E × Z)) => ℝ)).symm

def measuredStackLeft : (W →L[ℝ] E) →L[ℝ] (W →L[ℝ] MeasuredStackTarget E Z) :=
  (ContinuousLinearMap.compL ℝ W E (MeasuredStackTarget E Z))
    ((measuredStackCoordinates (E := E) (Z := Z)).toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E Z))

def measuredStackRight : (W →L[ℝ] Z) →L[ℝ] (W →L[ℝ] MeasuredStackTarget E Z) :=
  (ContinuousLinearMap.compL ℝ W Z (MeasuredStackTarget E Z))
    ((measuredStackCoordinates (E := E) (Z := Z)).toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E Z))

def measuredStack (C : W →L[ℝ] E) (R : W →L[ℝ] Z) : W →L[ℝ] MeasuredStackTarget E Z :=
  measuredStackLeft C + measuredStackRight R

@[simp] theorem measuredStack_apply (C : W →L[ℝ] E) (R : W →L[ℝ] Z) (w : W) :
    measuredStack C R w = measuredStackCoordinates (C w,R w) := by
  change measuredStackCoordinates (C w,0) + measuredStackCoordinates (0,R w) = _
  rw [← map_add]
  apply congrArg (measuredStackCoordinates (E := E) (Z := Z))
  exact Prod.ext (add_zero _) (zero_add _)

theorem measuredStack_ker (C : W →L[ℝ] E) (R : W →L[ℝ] Z) :
    (measuredStack C R).ker = C.ker ⊓ R.ker := by
  ext w
  change measuredStack C R w = 0 ↔ C w = 0 ∧ R w = 0
  rw [measuredStack_apply]
  constructor
  · intro h
    have hp : (C w,R w) = 0 :=
      (measuredStackCoordinates (E := E) (Z := Z)).injective
        (h.trans (map_zero _).symm)
    exact ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩
  · rintro ⟨hC,hR⟩
    rw [hC,hR]
    exact map_zero _

/-- The stack kernel and the evaluation kernel inside the original
measurement kernel are identified by the unchanged ambient vector. -/
def measuredStackKernelEquiv (C : W →L[ℝ] E) (R : W →L[ℝ] Z) :
    (measuredStack C R).ker ≃ₗ[ℝ] (R.domRestrict C.ker).ker where
  toFun w := ⟨⟨w.val,by
    have h : w.val ∈ C.ker ⊓ R.ker := (measuredStack_ker C R) ▸ w.property
    exact h.1⟩,by
      have h : w.val ∈ C.ker ⊓ R.ker := (measuredStack_ker C R) ▸ w.property
      exact h.2⟩
  invFun w := ⟨w.val.val,by
    rw [measuredStack_ker]
    exact ⟨w.val.property,w.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Only the measurement is varied. An onto evaluation supplies the
right orbit term which removes the other component of any perturbation. -/
theorem measuredStack_normal_surjective (C : W →L[ℝ] E) (R : W →L[ℝ] Z)
    (hR : Function.Surjective R) :
    Function.Surjective ((rankQNormalBlock (measuredStack C R)).comp
      (measuredStackLeft (W := W) (E := E) (Z := Z))) := by
  obtain ⟨S,hS⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hR)
  apply (angular_normal_surjective_iff_decomposition _ _).mpr
  intro F
  let e := measuredStackCoordinates (E := E) (Z := Z)
  let F₀ := e.symm.toContinuousLinearMap.comp F
  let A := S.comp ((ContinuousLinearMap.snd ℝ E Z).comp F₀)
  let D := (ContinuousLinearMap.fst ℝ E Z).comp F₀ - C.comp A
  refine ⟨D,0,A,?_⟩
  apply ContinuousLinearMap.ext
  intro w
  apply e.symm.injective
  change e.symm (e (D w,0) + 0 + measuredStack C R (A w)) = e.symm (F w)
  rw [measuredStack_apply, map_add,map_add,map_zero,e.symm_apply_apply,e.symm_apply_apply,add_zero]
  apply Prod.ext
  · change (F₀ w).1-C (A w)+C (A w) = (F₀ w).1
    abel
  · change 0+R (S (F₀ w).2) = (F₀ w).2
    simpa only [zero_add] using DFunLike.congr_fun hS (F₀ w).2

end Stack

section RankStrata

variable {V Y A : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem square_rank_normal_dimension (B : V →L[ℝ] Y)
    (hsquare : finrank ℝ V = finrank ℝ Y) :
    finrank ℝ (B.ker →L[ℝ] B.rangeᗮ) = finrank ℝ B.ker * finrank ℝ B.ker := by
  have hnull := B.toLinearMap.finrank_range_add_finrank_ker
  have horth := B.range.finrank_add_finrank_orthogonal
  have hd : finrank ℝ B.rangeᗮ = finrank ℝ B.ker := by omega
  let e : (B.ker →ₗ[ℝ] B.rangeᗮ) ≃ₗ[ℝ] (B.ker →L[ℝ] B.rangeᗮ) :=
    LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq,Module.finrank_linearMap,hd]

/-- Every original exact-nullity point has a rank-equation neighborhood.
The codimension is the square of that actual nullity, supplied by the
normal derivative of the original family. -/
theorem exact_nullity_parameter_projection_null {p : ℕ}
    (O : Set A) (hO : IsOpen O) (F : A → V →L[ℝ] Y)
    (hF : ContDiffOn ℝ ∞ F O) (hsquare : finrank ℝ V = finrank ℝ Y)
    (projection : A → (Fin p → ℝ)) (hprojection : ContDiffOn ℝ ∞ projection O)
    (j : ℕ) (hcost : finrank ℝ A < p+j*j)
    (honto : ∀ x ∈ O, finrank ℝ (F x).ker = j →
      Function.Surjective ((rankQNormalBlock (F x)).comp (fderiv ℝ F x))) :
    volume (projection '' {x | x ∈ O ∧ finrank ℝ (F x).ker = j}) = 0 := by
  let bad := {x | x ∈ O ∧ finrank ℝ (F x).ker = j}
  apply avoidance_image_null_of_locally_null volume bad projection
  intro x hx
  let B := F x
  let U := O ∩ {z | (rankQBlockA B (F z)).IsInvertible}
  let equation := fun z => rankQSchur B (F z)
  have hU : IsOpen U :=
    ((rankQBlockA_contDiff B).comp_contDiffOn hF).continuousOn.isOpen_inter_preimage hO
      ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hxU : x ∈ U := by
    refine ⟨hx.1,?_⟩
    change (rankQBlockA (F x) (F x)).IsInvertible
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have heqn : ContDiffOn ℝ ∞ equation U := by
    intro z hz
    exact ((rankQSchur_contDiffAt B (F z) hz.2).comp z
      (hF.contDiffAt (hO.mem_nhds hz.1))).contDiffWithinAt
  have hd : fderiv ℝ equation x = (rankQNormalBlock B).comp (fderiv ℝ F x) := by
    have h := HasFDerivAt.comp (𝕜 := ℝ) (E := A) (F := V →L[ℝ] Y)
      (G := B.ker →L[ℝ] B.rangeᗮ) (f := F) (f' := fderiv ℝ F x)
      (g := rankQSchur B) (g' := rankQNormalBlock B) x
      (rankQSchur_hasFDerivAt_self B)
      ((hF.contDiffAt (hO.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt
    exact h.fderiv
  have hs : Function.Surjective (fderiv ℝ equation x) := by
    rw [hd]
    exact honto x hx.1 hx.2
  have hdim : finrank ℝ (fderiv ℝ equation x).range = j*j := by
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,square_rank_normal_dimension B hsquare]
    change finrank ℝ (F x).ker * finrank ℝ (F x).ker = j*j
    rw [hx.2]
  have hz : equation x = 0 := rankQSchur_self B
  obtain ⟨T,hT,hxT,hTU,hnull⟩ := avoidance_euclidean_local_projection_null hU heqn
    (hprojection.mono (fun _ hz => hz.1)) hxU hz (by simpa only [hdim] using hcost)
  refine ⟨T,hT,hxT,measure_mono_null ?_ hnull⟩
  rintro y ⟨z,⟨hz,hzT⟩,rfl⟩
  refine ⟨z,⟨hzT,?_⟩,rfl⟩
  exact schur_zero_of_same_kernel_finrank B (F z) (hTU hzT).2 (hz.2.trans hx.2.symm)

end RankStrata

section OriginalParameters

variable {W E Z M : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

/-- The slow evaluation may vary with every material and direction
coordinate. It remains fixed along the original coefficient parameter. -/
theorem measuredStack_parameter_derivative {p : ℕ}
    (C : ((Fin p → ℝ) × M) → W →L[ℝ] E) (R : M → W →L[ℝ] Z)
    (x : (Fin p → ℝ) × M) (hC : DifferentiableAt ℝ C x)
    (hR : DifferentiableAt ℝ (fun z : (Fin p → ℝ) × M => R z.2) x) :
    (fderiv ℝ (fun z => measuredStack (C z) (R z.2)) x).comp
        (ContinuousLinearMap.inl ℝ (Fin p → ℝ) M) =
      (measuredStackLeft (W := W) (E := E) (Z := Z)).comp
        ((fderiv ℝ C x).comp (ContinuousLinearMap.inl ℝ (Fin p → ℝ) M)) := by
  let P := Fin p → ℝ
  let left := measuredStackLeft (W := W) (E := E) (Z := Z)
  let right := measuredStackRight (W := W) (E := E) (Z := Z)
  have hleft := HasFDerivAt.comp (𝕜 := ℝ) (E := P × M) (F := W →L[ℝ] E)
    (G := W →L[ℝ] MeasuredStackTarget E Z) (f := C) (f' := fderiv ℝ C x)
    (g := left) (g' := left) x left.hasFDerivAt hC.hasFDerivAt
  have hright := HasFDerivAt.comp (𝕜 := ℝ) (E := P × M) (F := W →L[ℝ] Z)
    (G := W →L[ℝ] MeasuredStackTarget E Z) (f := fun z : P × M => R z.2)
    (f' := fderiv ℝ (fun z : P × M => R z.2) x)
    (g := right) (g' := right) x right.hasFDerivAt hR.hasFDerivAt
  have hfull := hleft.add hright
  change HasFDerivAt (fun z : P × M => measuredStack (C z) (R z.2))
    (left.comp (fderiv ℝ C x)+right.comp (fderiv ℝ (fun z : P × M => R z.2) x)) x at hfull
  have hi : HasFDerivAt (fun q : P => (q,x.2)) (ContinuousLinearMap.inl ℝ P M) x.1 :=
    (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)
  have hactual := hfull.comp x.1 hi
  have hCparam := hC.hasFDerivAt.comp x.1 hi
  have hfixed : HasFDerivAt (fun q : P => measuredStack (C (q,x.2)) (R x.2))
      (left.comp ((fderiv ℝ C x).comp (ContinuousLinearMap.inl ℝ P M))) x.1 := by
    have h := (left.hasFDerivAt.comp x.1 hCparam).add
      (hasFDerivAt_const (right (R x.2)) x.1)
    rw [add_zero] at h
    exact h
  rw [hfull.fderiv]
  exact hactual.unique hfixed

/-- All high-corank directions are excluded with one actual parameter.
The input partial derivative is that of the original measurement C.
Its conversion to the Grassmann normal is proved inside this theorem. -/
theorem measuredKernel_highCorank_projection_null {p : ℕ}
    (O : Set ((Fin p → ℝ) × M)) (hO : IsOpen O)
    (C : ((Fin p → ℝ) × M) → W →L[ℝ] E) (hC : ContDiffOn ℝ ∞ C O)
    (R : M → W →L[ℝ] Z) (hR : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × M => R z.2) O)
    (hsquare : finrank ℝ W = finrank ℝ E + finrank ℝ Z)
    (hontoR : ∀ z ∈ O, Function.Surjective (R z.2))
    (hontoC : ∀ z ∈ O, Function.Surjective ((fderiv ℝ C z).comp
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) M)))
    (r : ℕ) (hcost : finrank ℝ M < r*r) :
    volume {q : Fin p → ℝ | ∃ x : M, (q,x) ∈ O ∧
      r ≤ finrank ℝ ((R x).domRestrict (C (q,x)).ker).ker} = 0 := by
  let P := Fin p → ℝ
  let F := fun z : P × M => measuredStack (C z) (R z.2)
  have hF : ContDiffOn ℝ ∞ F O :=
    ((measuredStackLeft (W := W) (E := E) (Z := Z)).contDiff.comp_contDiffOn hC).add
      ((measuredStackRight (W := W) (E := E) (Z := Z)).contDiff.comp_contDiffOn hR)
  have hsquare' : finrank ℝ W = finrank ℝ (MeasuredStackTarget E Z) := by
    rw [← (measuredStackCoordinates (E := E) (Z := Z)).toLinearEquiv.finrank_eq,Module.finrank_prod]
    exact hsquare
  have hnormal (z : P × M) (hz : z ∈ O) :
      Function.Surjective ((rankQNormalBlock (F z)).comp (fderiv ℝ F z)) := by
    have hd := measuredStack_parameter_derivative C R z
      ((hC.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
      ((hR.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
    have hsub : Function.Surjective (((rankQNormalBlock (F z)).comp (fderiv ℝ F z)).comp
        (ContinuousLinearMap.inl ℝ P M)) := by
      rw [ContinuousLinearMap.comp_assoc,hd,← ContinuousLinearMap.comp_assoc]
      exact (measuredStack_normal_surjective (C z) (R z.2) (hontoR z hz)).comp (hontoC z hz)
    exact Function.Surjective.of_comp hsub
  let J := {j : ℕ // r ≤ j}
  let bad (j : J) : Set P := Prod.fst '' {z : P × M | z ∈ O ∧ finrank ℝ (F z).ker = j.val}
  have hnull (j : J) : volume (bad j) = 0 := by
    have hc : finrank ℝ (P × M) < p+j.val*j.val := by
      have hs : r*r ≤ j.val*j.val := Nat.mul_self_le_mul_self j.property
      have hP : finrank ℝ P = p := by simp [P]
      rw [Module.finrank_prod,hP]
      omega
    exact exact_nullity_parameter_projection_null O hO F hF hsquare' Prod.fst
      contDiff_fst.contDiffOn j.val hc (fun z hz _ => hnormal z hz)
  apply measure_mono_null (t := ⋃ j,bad j)
  · rintro q ⟨x,hx,hr⟩
    have hdim : finrank ℝ (F (q,x)).ker =
        finrank ℝ ((R x).domRestrict (C (q,x)).ker).ker :=
      (measuredStackKernelEquiv (C (q,x)) (R x)).finrank_eq
    let j : J := ⟨finrank ℝ (F (q,x)).ker,by rw [hdim]; exact hr⟩
    exact mem_iUnion.mpr ⟨j,(q,x),⟨hx,rfl⟩,rfl⟩
  · exact measure_iUnion_null hnull

/-- The election takes place in any prescribed nonempty open subset of
the same coefficient parameter space, simultaneously for every mark. -/
theorem exists_parameter_with_bounded_measuredKernel {p : ℕ}
    (O : Set ((Fin p → ℝ) × M)) (hO : IsOpen O)
    (C : ((Fin p → ℝ) × M) → W →L[ℝ] E) (hC : ContDiffOn ℝ ∞ C O)
    (R : M → W →L[ℝ] Z) (hR : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × M => R z.2) O)
    (hsquare : finrank ℝ W = finrank ℝ E + finrank ℝ Z)
    (hontoR : ∀ z ∈ O, Function.Surjective (R z.2))
    (hontoC : ∀ z ∈ O, Function.Surjective ((fderiv ℝ C z).comp
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) M)))
    (r : ℕ) (hcost : finrank ℝ M < r*r)
    (U : Set (Fin p → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U, ∀ x, (q,x) ∈ O → finrank ℝ ((R x).domRestrict (C (q,x)).ker).ker < r := by
  have hnull := measuredKernel_highCorank_projection_null O hO C hC R hR hsquare hontoR hontoC r hcost
  have hgood : ∀ᵐ q : Fin p → ℝ, ¬ ∃ x : M, (q,x) ∈ O ∧
      r ≤ finrank ℝ ((R x).domRestrict (C (q,x)).ker).ker := by
    apply ae_iff.mpr
    simpa only [not_not] using hnull
  obtain ⟨q,hq,hqgood⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (hU.measure_pos volume hne).ne' (ae_restrict_of_ae hgood)
  refine ⟨q,hq,?_⟩
  intro x hx
  exact Nat.lt_of_not_ge (fun h => hqgood ⟨x,hx,h⟩)

end OriginalParameters

section CountableMaterialCharts

variable {I : Type*} [Countable I] {p : ℕ}
    (W E Z M : I → Type*)
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, InnerProductSpace ℝ (Z i)] [∀ i, FiniteDimensional ℝ (Z i)]
    [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)] [∀ i, FiniteDimensional ℝ (M i)]

/-- The same raw coefficient is chosen for a countable family of local
material trivializations. Their stress spaces and evaluation targets
can be different; no global tangent or stress frame is required. -/
theorem ae_bounded_measuredKernel_in_all_charts
    (O : ∀ i, Set ((Fin p → ℝ) × M i)) (hO : ∀ i, IsOpen (O i))
    (C : ∀ i, ((Fin p → ℝ) × M i) → W i →L[ℝ] E i)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) (O i))
    (R : ∀ i, M i → W i →L[ℝ] Z i)
    (hR : ∀ i, ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × M i => R i z.2) (O i))
    (hsquare : ∀ i, finrank ℝ (W i) = finrank ℝ (E i)+finrank ℝ (Z i))
    (hontoR : ∀ i z, z ∈ O i → Function.Surjective (R i z.2))
    (hontoC : ∀ i z, z ∈ O i → Function.Surjective ((fderiv ℝ (C i) z).comp
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) (M i))))
    (r : ℕ) (hcost : ∀ i, finrank ℝ (M i) < r*r) :
    ∀ᵐ q : Fin p → ℝ, ∀ i x, (q,x) ∈ O i →
      finrank ℝ ((R i x).domRestrict (C i (q,x)).ker).ker < r := by
  have hgood (i : I) : ∀ᵐ q : Fin p → ℝ, ∀ x, (q,x) ∈ O i →
      finrank ℝ ((R i x).domRestrict (C i (q,x)).ker).ker < r := by
    have hn := measuredKernel_highCorank_projection_null (O i) (hO i) (C i) (hC i)
      (R i) (hR i) (hsquare i) (hontoR i) (hontoC i) r (hcost i)
    have ha : ∀ᵐ q : Fin p → ℝ, ¬ ∃ x, (q,x) ∈ O i ∧
        r ≤ finrank ℝ ((R i x).domRestrict (C i (q,x)).ker).ker := by
      apply ae_iff.mpr
      simpa only [not_not] using hn
    filter_upwards [ha] with q hq
    intro x hx
    exact Nat.lt_of_not_ge (fun hr => hq ⟨x,hx,hr⟩)
  exact ae_all_iff.mpr hgood

/-- Transfer the local kernel computations to their original material
marks and retain a previously elected full-measure property of the
same parameter. Disconnected and empty marking spaces are included. -/
theorem exists_common_parameter_with_bounded_material_nullity
    {Material : Type*} (marks : Set Material) (nullity : (Fin p → ℝ) → Material → ℕ)
    (chart : ∀ i, M i → Material)
    (O : ∀ i, Set ((Fin p → ℝ) × M i)) (hO : ∀ i, IsOpen (O i))
    (C : ∀ i, ((Fin p → ℝ) × M i) → W i →L[ℝ] E i)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) (O i))
    (R : ∀ i, M i → W i →L[ℝ] Z i)
    (hR : ∀ i, ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × M i => R i z.2) (O i))
    (hsquare : ∀ i, finrank ℝ (W i) = finrank ℝ (E i)+finrank ℝ (Z i))
    (hontoR : ∀ i z, z ∈ O i → Function.Surjective (R i z.2))
    (hontoC : ∀ i z, z ∈ O i → Function.Surjective ((fderiv ℝ (C i) z).comp
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) (M i))))
    (r : ℕ) (hcost : ∀ i, finrank ℝ (M i) < r*r)
    (U : Set (Fin p → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hcover : ∀ q ∈ U, ∀ z ∈ marks, ∃ i x, (q,x) ∈ O i ∧ chart i x = z)
    (hactual : ∀ i q x, (q,x) ∈ O i →
      nullity q (chart i x) = finrank ℝ ((R i x).domRestrict (C i (q,x)).ker).ker)
    (prior : (Fin p → ℝ) → Prop) (hprior : ∀ᵐ q : Fin p → ℝ, prior q) :
    ∃ q ∈ U, prior q ∧ ∀ z ∈ marks, nullity q z < r := by
  have hall := ae_bounded_measuredKernel_in_all_charts W E Z M O hO C hC R hR
    hsquare hontoR hontoC r hcost
  obtain ⟨q,hq,hgood⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (hU.measure_pos volume hne).ne' (ae_restrict_of_ae (hprior.and hall))
  refine ⟨q,hq,hgood.1,?_⟩
  intro z hz
  obtain ⟨i,x,hx,rfl⟩ := hcover q hq z hz
  rw [hactual i q x hx]
  exact hgood.2 i x hx

end CountableMaterialCharts

/-- Two ordinary n-dimensional marking contributions and at most n
further marks fit below the corank threshold 2S whenever n≤S². -/
theorem highCorank_mark_budget {n S marks : ℕ} (hn : 0 < n)
    (hS : n ≤ S*S) (hm : marks ≤ 3*n) : marks < (2*S)*(2*S) := by
  nlinarith

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.measuredStack_normal_surjective
#print axioms CriticalEmbedding.SignedPencils.P03.exact_nullity_parameter_projection_null
#print axioms CriticalEmbedding.SignedPencils.P03.measuredKernel_highCorank_projection_null
#print axioms CriticalEmbedding.SignedPencils.P03.exists_parameter_with_bounded_measuredKernel
#print axioms CriticalEmbedding.SignedPencils.P03.exists_common_parameter_with_bounded_material_nullity
