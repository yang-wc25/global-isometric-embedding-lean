import CriticalEmbedding.SignedPencils.P03.RealCubicPairElection

/-!
# Intrinsic rank of the discrete cubic columns

Each label defines a trilinear form on the two position coordinates and
two copies of the left stress space. Evaluating this form in a left
basis changes both left indices by that same basis change. Reframing
the right pair changes the position coordinates. The full set of
masked columns is the image under one linear equivalence for all labels.
The complex columns are obtained by extending those same stress maps.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set SignedPencilScratch TensorProduct
open scoped TensorProduct BigOperators

section Tables

variable {K L V J κ : Type*} [Field K] [AddCommGroup L] [Module K L]
    [AddCommGroup V] [Module K V]

/-- Positions are coefficients in the two-dimensional right family. The
two following arguments belong to the same left stress space. -/
abbrev CubicTensor (K L : Type*) [Field K] [AddCommGroup L] [Module K L] :=
  (Fin 2 → K) →ₗ[K] L →ₗ[K] L →ₗ[K] K

def cubicTensorCoordinates (p : Basis (Fin 2) K (Fin 2 → K)) (b : Basis κ K L) :
    CubicTensor K L ≃ₗ[K] (Fin 2 → Matrix κ κ K) :=
  (p.constr K).symm.trans (LinearEquiv.piCongrRight fun _ =>
    (b.constr K).symm.trans (LinearEquiv.piCongrRight fun _ => (b.constr K).symm))

@[simp] theorem cubicTensorCoordinates_apply (p : Basis (Fin 2) K (Fin 2 → K))
    (b : Basis κ K L) (T : CubicTensor K L) (ν : Fin 2) (c a : κ) :
    cubicTensorCoordinates p b T ν c a = T (p ν) (b c) (b a) := rfl

def flattenCubicCoordinates (K κ : Type*) [Field K] :
    (Fin 2 → Matrix κ κ K) ≃ₗ[K] (CubicRow κ → K) where
  toFun A i := A i.1 i.2.1 i.2.2
  invFun A ν c a := A (ν,c,a)
  left_inv A := rfl
  right_inv A := by funext i; rcases i with ⟨ν,c,a⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cubicRankOne (d : L →ₗ[K] K) :
    (L →ₗ[K] K) →ₗ[K] (L →ₗ[K] L →ₗ[K] K) where
  toFun f := f.smulRight d
  map_add' f g := by ext c a; simp [add_mul]
  map_smul' t f := by ext c a; simp [mul_assoc]

/-- Intrinsic tensor of a label, including its mask. -/
def labelCubicTensor (mask : K) (v : Fin 2 → V)
    (mixed : V →ₗ[K] L →ₗ[K] K) (diagonal : L →ₗ[K] K) : CubicTensor K L :=
  mask • (cubicRankOne diagonal).comp (mixed.comp (Fintype.linearCombination K v))

@[simp] theorem labelCubicTensor_apply (m : K) (v : Fin 2 → V)
    (mixed : V →ₗ[K] L →ₗ[K] K) (diagonal : L →ₗ[K] K)
    (p : Fin 2 → K) (c a : L) :
    labelCubicTensor m v mixed diagonal p c a =
      m * (mixed (Fintype.linearCombination K v p) c * diagonal a) := rfl

/-- Invertible change of the two positions, over either scalar field. -/
def cubicRightReframe (v : Fin 2 → V) (A : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) : Fin 2 → V :=
  fun ν => Fintype.linearCombination K v (A (Pi.single ν 1))

@[simp] theorem cubicRightReframe_refl (v : Fin 2 → V) :
    cubicRightReframe v (LinearEquiv.refl K _) = v := by
  funext ν
  simp [cubicRightReframe]

theorem cubicRightReframe_real {R : Type*} [AddCommGroup R] [Module ℝ R]
    (v : Fin 2 → R) (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) :
    cubicRightReframe v A = reframe v A := rfl

/-- One transformation acts on every masked label. This definition permits
different finite enumerations of the same left basis space. -/
def cubicCoordinateChange {κ' : Type*}
    (p p' : Basis (Fin 2) K (Fin 2 → K)) (b : Basis κ K L) (b' : Basis κ' K L) :
    (Fin 2 → Matrix κ κ K) ≃ₗ[K] (Fin 2 → Matrix κ' κ' K) :=
  (cubicTensorCoordinates p b).symm.trans (cubicTensorCoordinates p' b')

@[simp] theorem cubicCoordinateChange_tensor {κ' : Type*}
    (p p' : Basis (Fin 2) K (Fin 2 → K)) (b : Basis κ K L) (b' : Basis κ' K L)
    (T : CubicTensor K L) :
    cubicCoordinateChange p p' b b' (cubicTensorCoordinates p b T) =
      cubicTensorCoordinates p' b' T := by simp [cubicCoordinateChange]

private theorem span_coordinates_full {U U' : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup U'] [Module K U'] (e : U ≃ₗ[K] U') (f : J → U) :
    span K (range f) = ⊤ → span K (range (fun j => e (f j))) = ⊤ := by
  intro hf
  change span K (range (e.toLinearMap ∘ f)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span e.toLinearMap, hf, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

theorem cubic_span_coordinates_iff {U U' : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup U'] [Module K U'] (e : U ≃ₗ[K] U') (f : J → U) :
    span K (range (fun j => e (f j))) = ⊤ ↔ span K (range f) = ⊤ := by
  constructor
  · intro h
    simpa only [e.symm_apply_apply] using span_coordinates_full e.symm _ h
  · exact span_coordinates_full e f

end Tables

section Real

variable {X L κ κ' J : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup L] [Module ℝ L]

/-- Reading a stress on one label and an actual right vector. -/
def cubicMixedReading (R : Submodule ℝ X) (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : X) :
    R →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
  ((F.flip β).flip).comp R.subtype

/-- The quadratic evaluation at the same label on the other left index. -/
def cubicDiagonalReading (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : X) : L →ₗ[ℝ] ℝ :=
  (F.flip β).flip β

def realLabelCubicTensor (R : Submodule ℝ X) (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X)
    (β : X) (m : ℝ) (v : Fin 2 → R) : CubicTensor ℝ L :=
  labelCubicTensor m v (cubicMixedReading R F β) (cubicDiagonalReading F β)

theorem realLabelCubicTensor_coordinates (R : Submodule ℝ X)
    (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : X) (m : ℝ)
    (b : Basis κ ℝ L) (v : Fin 2 → R) (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) :
    cubicTensorCoordinates ((Pi.basisFun ℝ (Fin 2)).map A) b
      (realLabelCubicTensor R F β m v) =
        m • markedCubicColumn (fun a => F (b a)) (fun ν => ((reframe (X := R) v A ν : R) : X)) β := by
  funext ν c a
  change m * (F (b c) β ((Fintype.linearCombination ℝ v (A ((Pi.basisFun ℝ (Fin 2)) ν)) : R) : X) *
    F (b a) β β) = m * (F (b c) β ((reframe (X := R) v A ν : R) : X) * F (b a) β β)
  simp only [Pi.basisFun_apply,reframe]

theorem realLabelCubicTensor_original (R : Submodule ℝ X)
    (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : X) (m : ℝ) (b : Basis κ ℝ L) (v : Fin 2 → R) :
    cubicTensorCoordinates (Pi.basisFun ℝ (Fin 2)) b (realLabelCubicTensor R F β m v) =
      m • markedCubicColumn (fun a => F (b a)) (fun ν => (v ν : X)) β := by
  funext ν c a
  simp [realLabelCubicTensor,cubicMixedReading,cubicDiagonalReading,markedCubicColumn,
    Pi.basisFun_apply]

/-- The two left indices transform by the very same change of basis. The
position change is exactly the real reframe used for Gram normalization. -/
theorem real_masked_cubic_coordinate_change (R : Submodule ℝ X)
    (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : X) (m : ℝ)
    (b : Basis κ ℝ L) (b' : Basis κ' ℝ L) (v : Fin 2 → R)
    (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) :
    cubicCoordinateChange (Pi.basisFun ℝ (Fin 2)) ((Pi.basisFun ℝ (Fin 2)).map A) b b'
      (m • markedCubicColumn (fun a => F (b a)) (fun ν => (v ν : X)) β) =
      m • markedCubicColumn (fun a => F (b' a)) (fun ν => ((reframe (X := R) v A ν : R) : X)) β := by
  rw [← realLabelCubicTensor_original R F β m b v,cubicCoordinateChange_tensor,
    realLabelCubicTensor_coordinates]

theorem real_cubic_span_change_frames_iff (R : Submodule ℝ X)
    (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (b : Basis κ ℝ L) (b' : Basis κ' ℝ L) (v : Fin 2 → R)
    (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) :
    span ℝ (range (fun j => mask j • markedCubicColumn (fun a => F (b' a))
      (fun ν => ((reframe (X := R) v A ν : R) : X)) (β j))) = ⊤ ↔
    span ℝ (range (fun j => mask j • markedCubicColumn (fun a => F (b a))
      (fun ν => (v ν : X)) (β j))) = ⊤ := by
  simp_rw [← real_masked_cubic_coordinate_change R F _ _ b b' v A]
  apply cubic_span_coordinates_iff

end Real

section Complex

variable {X L κ κ' J : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup L] [Module ℝ L]

private theorem complexFunctional_tmul {R : Type*} [AddCommGroup R] [Module ℝ R]
    (f : R →ₗ[ℝ] ℝ) (t : ℂ) (x : R) :
    complexCubicFunctional f (t ⊗ₜ[ℝ] x) = t * (f x : ℂ) := by
  change f x • t = t * (f x : ℂ)
  rw [Algebra.smul_def]
  exact mul_comm _ _

private def complexFunctionalLinear {R : Type*} [AddCommGroup R] [Module ℝ R] :
    (R →ₗ[ℝ] ℝ) →ₗ[ℝ] ((ℂ ⊗[ℝ] R) →ₗ[ℂ] ℂ) where
  toFun := complexCubicFunctional
  map_add' f g := by
    apply AlgebraTensorModule.ext
    intro t x
    simp [complexFunctional_tmul,mul_add]
  map_smul' s f := by
    apply AlgebraTensorModule.ext
    intro t x
    simp [complexFunctional_tmul,Algebra.smul_def,mul_left_comm,mul_assoc,mul_comm]

private def extendReading {R Y : Type*} [AddCommGroup R] [Module ℝ R]
    [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y] (f : R →ₗ[ℝ] Y) :
    (ℂ ⊗[ℝ] R) →ₗ[ℂ] Y :=
  AlgebraTensorModule.lift ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight f)

private theorem extendReading_tmul {R Y : Type*} [AddCommGroup R] [Module ℝ R]
    [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y] (f : R →ₗ[ℝ] Y)
    (t : ℂ) (x : R) : extendReading f (t ⊗ₜ[ℝ] x) = t • f x := rfl

/-- Extend the actual mixed reading in both the right vector and the
left stress. Its first domain is the complexified physical right kernel. -/
def complexCubicMixedReading (R : Submodule ℝ X) (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : X) :
    (ℂ ⊗[ℝ] R) →ₗ[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] ℂ :=
  extendReading (complexFunctionalLinear.comp (cubicMixedReading R F β))

theorem complexCubicMixedReading_real_left (R : Submodule ℝ X)
    (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : X) (z : ℂ ⊗[ℝ] R) (l : L) :
    complexCubicMixedReading R F β z (1 ⊗ₜ[ℝ] l) =
      complexCubicFunctional ((F l β).comp R.subtype) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t x =>
    calc
      complexCubicMixedReading R F β (t ⊗ₜ[ℝ] x) (1 ⊗ₜ[ℝ] l) =
          t * complexCubicFunctional (cubicMixedReading R F β x) (1 ⊗ₜ[ℝ] l) := rfl
      _ = t * (F l β x : ℂ) := by simp only [complexCubicFunctional_one_tmul] <;> rfl
      _ = complexCubicFunctional ((F l β).comp R.subtype) (t ⊗ₜ[ℝ] x) :=
        (complexFunctional_tmul ((F l β).comp R.subtype) t x).symm
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]

def complexLabelCubicTensor (R : Submodule ℝ X) (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X)
    (β : X) (m : ℝ) (z : Fin 2 → ℂ ⊗[ℝ] R) : CubicTensor ℂ (ℂ ⊗[ℝ] L) :=
  labelCubicTensor (m : ℂ) z (complexCubicMixedReading R F β)
    (complexCubicFunctional (cubicDiagonalReading F β))

private theorem complexMaskedCubicColumn_factor (R : Submodule ℝ X)
    (F : κ → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (z : Fin 2 → ℂ ⊗[ℝ] R) (j : J) (i : CubicRow κ) :
    complexMaskedCubicColumn R F β mask z j i =
      (mask j : ℂ) * (complexCubicFunctional ((F i.2.1 (β j)).comp R.subtype) (z i.1) *
        (F i.2.2 (β j) (β j) : ℂ)) := by
  let t := mask j * F i.2.2 (β j) (β j)
  let f := (F i.2.1 (β j)).comp R.subtype
  have h := DFunLike.congr_fun (complexFunctionalLinear.map_smul t f) (z i.1)
  change complexCubicFunctional (t • f) (z i.1) = t • complexCubicFunctional f (z i.1) at h
  change complexCubicFunctional (t • f) (z i.1) = _
  rw [h,Algebra.smul_def]
  change ((mask j * F i.2.2 (β j) (β j) : ℝ) : ℂ) * complexCubicFunctional f (z i.1) = _
  push_cast
  ring

/-- In the complexification of a real left basis, coordinates of the
intrinsic tensor recover the actual complex columns of the real election. -/
theorem complexLabelCubicTensor_coordinates (R : Submodule ℝ X)
    (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (b : Basis κ ℝ L) (z : Fin 2 → ℂ ⊗[ℝ] R) (j : J)
    (A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    flattenCubicCoordinates ℂ κ (cubicTensorCoordinates ((Pi.basisFun ℂ (Fin 2)).map A)
      (b.baseChange ℂ) (complexLabelCubicTensor R F (β j) (mask j) z)) =
      complexMaskedCubicColumn R (fun a => F (b a)) β mask (cubicRightReframe z A) j := by
  funext i
  rcases i with ⟨ν,c,a⟩
  rw [complexMaskedCubicColumn_factor]
  change labelCubicTensor (mask j : ℂ) z (complexCubicMixedReading R F (β j))
    (complexCubicFunctional (cubicDiagonalReading F (β j))) (A ((Pi.basisFun ℂ (Fin 2)) ν))
    (b.baseChange ℂ c) (b.baseChange ℂ a) = _
  rw [labelCubicTensor_apply,Pi.basisFun_apply,Basis.baseChange_apply,Basis.baseChange_apply,
    complexCubicMixedReading_real_left,complexCubicFunctional_one_tmul] <;> rfl

/-- Masked columns expressed in an arbitrary complex left frame, even
if that frame is not obtained by extending a real basis. -/
def intrinsicComplexMaskedCubicColumn (R : Submodule ℝ X)
    (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (d : Basis κ ℂ (ℂ ⊗[ℝ] L)) (z : Fin 2 → ℂ ⊗[ℝ] R) (j : J) : CubicRow κ → ℂ :=
  flattenCubicCoordinates ℂ κ (cubicTensorCoordinates (Pi.basisFun ℂ (Fin 2)) d
    (complexLabelCubicTensor R F (β j) (mask j) z))

theorem intrinsicComplexMaskedCubicColumn_in_real_basis (R : Submodule ℝ X)
    (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (b : Basis κ ℝ L) (z : Fin 2 → ℂ ⊗[ℝ] R) (j : J) :
    intrinsicComplexMaskedCubicColumn R F β mask (b.baseChange ℂ) z j =
      complexMaskedCubicColumn R (fun a => F (b a)) β mask z j := by
  let A := LinearEquiv.refl ℂ (Fin 2 → ℂ)
  have hp : (Pi.basisFun ℂ (Fin 2)).map A = Pi.basisFun ℂ (Fin 2) := by
    ext ν
    rfl
  simpa only [intrinsicComplexMaskedCubicColumn, A, hp, cubicRightReframe_refl] using
    complexLabelCubicTensor_coordinates R F β mask b z j A

/-- A witness in a general complex frame is a witness on the identical
right space in any real left frame. The indicated complex reframe is
also allowed on its two positions. -/
theorem complex_cubic_span_intrinsic_iff (R : Submodule ℝ X)
    (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (b : Basis κ ℝ L) (d : Basis κ' ℂ (ℂ ⊗[ℝ] L)) (z : Fin 2 → ℂ ⊗[ℝ] R)
    (A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    span ℂ (range (complexMaskedCubicColumn R (fun a => F (b a)) β mask
      (cubicRightReframe z A))) = ⊤ ↔
    span ℂ (range (intrinsicComplexMaskedCubicColumn R F β mask d z)) = ⊤ := by
  let T (j : J) := complexLabelCubicTensor R F (β j) (mask j) z
  let e := (cubicTensorCoordinates ((Pi.basisFun ℂ (Fin 2)).map A) (b.baseChange ℂ)).trans
    (flattenCubicCoordinates ℂ κ)
  let f := (cubicTensorCoordinates (Pi.basisFun ℂ (Fin 2)) d).trans (flattenCubicCoordinates ℂ κ')
  have hc : (fun j => e (T j)) =
      complexMaskedCubicColumn R (fun a => F (b a)) β mask (cubicRightReframe z A) := by
    funext j
    exact complexLabelCubicTensor_coordinates R F β mask b z j A
  have hleft := cubic_span_coordinates_iff e T
  rw [hc] at hleft
  have hright := cubic_span_coordinates_iff f T
  change span ℂ (range (intrinsicComplexMaskedCubicColumn R F β mask d z)) = ⊤ ↔
    span ℂ (range T) = ⊤ at hright
  exact hleft.trans hright.symm

theorem complex_cubic_span_change_frames_iff (R : Submodule ℝ X)
    (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (b : Basis κ ℝ L) (b' : Basis κ' ℝ L) (z : Fin 2 → ℂ ⊗[ℝ] R)
    (A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    span ℂ (range (complexMaskedCubicColumn R (fun a => F (b' a)) β mask
      (cubicRightReframe z A))) = ⊤ ↔
    span ℂ (range (complexMaskedCubicColumn R (fun a => F (b a)) β mask z)) = ⊤ := by
  have he : intrinsicComplexMaskedCubicColumn R F β mask (b.baseChange ℂ) z =
      complexMaskedCubicColumn R (fun a => F (b a)) β mask z :=
    funext (intrinsicComplexMaskedCubicColumn_in_real_basis R F β mask b z)
  rw [← he]
  exact complex_cubic_span_intrinsic_iff R F β mask b' (b.baseChange ℂ) z A

private theorem exists_full_coordinate_span {S U U' J : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    (e : U ≃ₗ[ℂ] U') (f : S → J → U) :
    (¬ ∀ z, span ℂ (range (f z)) ≠ ⊤) ↔
      ∃ z, span ℂ (range (fun j => e (f z j))) = ⊤ := by
  classical
  push_neg
  exact exists_congr fun z => (cubic_span_coordinates_iff e (f z)).symm

/-- Perform the coordinate comparison in an arbitrary stress space before
specializing it to a nested kernel subtype. -/
private theorem complex_intrinsic_witness_iff (R : Submodule ℝ X)
    (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (d : Basis κ ℂ (ℂ ⊗[ℝ] L)) :
    (¬ ∀ z : Fin 2 → ℂ ⊗[ℝ] R, span ℂ (range (fun j =>
      complexLabelCubicTensor R F (β j) (mask j) z)) ≠ ⊤) ↔
    ∃ z : Fin 2 → ℂ ⊗[ℝ] R, span ℂ (range (intrinsicComplexMaskedCubicColumn R F β mask d z)) = ⊤ := by
  let f (z : Fin 2 → ℂ ⊗[ℝ] R) (j : J) : CubicTensor ℂ (ℂ ⊗[ℝ] L) :=
    complexLabelCubicTensor R F (β j) (mask j) z
  let e : CubicTensor ℂ (ℂ ⊗[ℝ] L) ≃ₗ[ℂ] (CubicRow κ → ℂ) :=
    (cubicTensorCoordinates (Pi.basisFun ℂ (Fin 2)) d).trans (flattenCubicCoordinates ℂ κ)
  have he (z : Fin 2 → ℂ ⊗[ℝ] R) :
      (fun j => e (f z j))=intrinsicComplexMaskedCubicColumn R F β mask d z := by
    funext j
    let coords := cubicTensorCoordinates (Pi.basisFun ℂ (Fin 2)) d
    let flat := flattenCubicCoordinates ℂ κ
    change (coords.trans flat) (f z j)=flat (coords (f z j))
    exact LinearEquiv.trans_apply (f z j)
  refine (exists_full_coordinate_span e f).trans (exists_congr fun z => ?_)
  rw [he z]

private theorem real_intrinsic_witness_iff (R : Submodule ℝ X)
    (F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (b : Basis κ ℝ L) :
    (¬ ∀ z : Fin 2 → ℂ ⊗[ℝ] R, span ℂ (range (fun j =>
      complexLabelCubicTensor R F (β j) (mask j) z)) ≠ ⊤) ↔
    ∃ z : Fin 2 → ℂ ⊗[ℝ] R, span ℂ (range (complexMaskedCubicColumn R
      (fun i => F (b i)) β mask z)) = ⊤ := by
  refine (complex_intrinsic_witness_iff R F β mask (b.baseChange ℂ)).trans (exists_congr fun z => ?_)
  have he := funext (intrinsicComplexMaskedCubicColumn_in_real_basis R F β mask b z)
  rw [he]


end Complex

section PhysicalKernels

variable {X E J κ : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (u : X)

local instance : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local instance : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
local instance : AddCommGroup (leftAt W C u) := Module.addCommMonoidToAddCommGroup ℝ

/-- The actual forms of the left kernel of the held stress pencil. -/
def cubicLeftStress : leftAt W C u →ₗ[ℝ] LinearMap.BilinForm ℝ X :=
  (kernelForm W C).comp (leftAt W C u).subtype

/-- Failure for every complex right pair on the actual kernels, expressed
without a basis on the left stress space. -/
def allPairsCubicFailure (β : J → X) (mask : J → ℝ) : Prop :=
  ∀ z : Fin 2 → ℂ ⊗[ℝ] rightAt W C u,
    span ℂ (range (fun j => complexLabelCubicTensor (rightAt W C u)
      (cubicLeftStress W C u) (β j) (mask j) z)) ≠ ⊤

theorem not_allPairsCubicFailure_iff_in_left_basis
    (β : J → X) (mask : J → ℝ) (b : Basis κ ℝ (leftAt W C u)) :
    ¬ allPairsCubicFailure W C u β mask ↔
    ∃ z : Fin 2 → ℂ ⊗[ℝ] rightAt W C u, span ℂ (range (complexMaskedCubicColumn
      (rightAt W C u) (fun a => kernelForm W C (b a : C.ker)) β mask z)) = ⊤ :=
  real_intrinsic_witness_iff (rightAt W C u) (cubicLeftStress W C u) β mask b

theorem not_allPairsCubicFailure_iff_in_complex_basis
    (β : J → X) (mask : J → ℝ) (d : Basis κ ℂ (ℂ ⊗[ℝ] leftAt W C u)) :
    ¬ allPairsCubicFailure W C u β mask ↔
    ∃ z : Fin 2 → ℂ ⊗[ℝ] rightAt W C u, span ℂ (range (intrinsicComplexMaskedCubicColumn
      (rightAt W C u) (cubicLeftStress W C u) β mask d z)) = ⊤ :=
  complex_intrinsic_witness_iff (rightAt W C u) (cubicLeftStress W C u) β mask d

/-- The same polynomial bad condition in any nominated real left basis. -/
theorem allPairsCubicFailure_iff_all_minors_zero [FiniteDimensional ℝ X]
    [Fintype κ] [DecidableEq κ] (β : J → X) (mask : J → ℝ) (b : Basis κ ℝ (leftAt W C u)) :
    allPairsCubicFailure W C u β mask ↔ ∀ σ : CubicRow κ → J, maskedCubicMinor
      (rightAt W C u) (fun a => kernelForm W C (b a : C.ker)) β mask σ = 0 := by
  classical
  have e := (not_allPairsCubicFailure_iff_in_left_basis W C u β mask b).trans
    (exists_complex_cubic_pair_iff_nonzero_minor (rightAt W C u)
      (fun a => kernelForm W C (b a : C.ker)) β mask)
  simpa only [not_not,not_exists,not_ne_iff] using not_congr e

/-- Avoiding the intrinsic bad locus supplies exactly the witness needed
to elect a real pair in the specified physical left frame. -/
theorem exists_real_cubic_pair_of_not_allPairsCubicFailure [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ E] [Fintype κ] (hC : Function.Surjective C)
    (β : J → X) (mask : J → ℝ) (b : Basis κ ℝ (leftAt W C u))
    (S : Submodule ℝ (Module.Dual ℝ E))
    (hrank : 2 ≤ finrank ℝ (S.mkQ.comp (weakReading W C hC u)).range)
    (hgood : ¬ allPairsCubicFailure W C u β mask) :
    ∃ v : Fin 2 → rightAt W C u,
      LinearIndependent ℝ (fun ν => S.mkQ (weakReading W C hC u (v ν))) ∧
      span ℝ (range (fun j => mask j • markedCubicColumn (fun a => kernelForm W C (b a : C.ker))
        (fun ν => (v ν : X)) (β j))) = ⊤ :=
  exists_real_cubic_pair_with_independent_weak W C hC S u _ β mask hrank
    ((not_allPairsCubicFailure_iff_in_left_basis W C u β mask b).mp hgood)

end PhysicalKernels

end CriticalEmbedding.SignedPencils.P03
