import CriticalEmbedding.Coefficients.IncidenceNormalQuotient
import Mathlib.LinearAlgebra.Orientation

/-!
# Integral normal orientation coefficients of the marked incidence

At a simple zero the mark derivative embeds its tangent space into the
equation space. Adapted bases of this exact sequence identify the integral
orientation lattice of its quotient with the relative orientation lattice
of the equation and mark spaces. Both lattices retain the signs of all
changes of frames. A transverse parameter slice induces the identity under
these identifications.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.IncidenceOrientation

open Function Module IncidenceNormal
open scoped Classical

/-- The integer by which a nonzero real determinant acts on a disk
generator. The value at zero will never be used as a transition. -/
def sign (x : ℝ) : ℤ := if x < 0 then -1 else 1

theorem sign_mul (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    sign (x*y)=sign x * sign y := by
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with k | k
  · simp [sign,h,k,not_lt_of_ge (le_of_lt (mul_pos_of_neg_of_neg h k))]
  · simp [sign,h,not_lt_of_ge (le_of_lt k),mul_neg_of_neg_of_pos h k]
  · simp [sign,not_lt_of_ge (le_of_lt h),k,mul_neg_of_pos_of_neg h k]
  · simp [sign,not_lt_of_ge (le_of_lt h),not_lt_of_ge (le_of_lt k),not_lt_of_ge (le_of_lt (mul_pos h k))]

theorem sign_square (x : ℝ) : sign x * sign x=1 := by
  by_cases h : x<0 <;> simp [sign,h]

@[simp] theorem sign_one : sign 1=1 := by norm_num [sign]

variable {F F' : Type*}

/-- Integral coefficients are signed coordinates in every frame, with
the indicated change of generator on an overlap. -/
def lattice (transition : F → F → ℤ) : AddSubgroup (F → ℤ) where
  carrier := {f | ∀ u v,f v=transition u v * f u}
  zero_mem' := by intro u v; simp
  add_mem' := by
    intro f g hf hg u v
    change f v+g v=transition u v*(f u+g u)
    rw [hf u v,hg u v,mul_add]
  neg_mem' := by
    intro f hf u v
    change -f v=transition u v*(-f u)
    rw [hf u v,mul_neg]

/-- Evaluation in a frame exhibits a free rank-one group. The frame also
supplies the inverse coordinate formula in every other trivialization. -/
def evaluate (transition : F → F → ℤ) (u : F)
    (unit : ∀ a,transition a a=1)
    (cocycle : ∀ a b c,transition a b*transition b c=transition a c) :
    lattice transition ≃+ ℤ where
  toFun := fun f => f.val u
  invFun := fun z => ⟨fun v => transition u v*z,by
    intro a b
    change transition u b * z = transition a b * (transition u a * z)
    rw [← cocycle u a b]
    ring⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext v
    exact (f.property u v).symm
  right_inv := by intro z; simp [unit]
  map_add' := by intro f g; rfl

/-- Restriction along a frame map with the same transition signs. -/
def pull (s : F → F → ℤ) (t : F' → F' → ℤ) (j : F' → F)
    (same : ∀ u v,s (j u) (j v)=t u v) : lattice s →+ lattice t where
  toFun := fun f => ⟨fun u => f.val (j u),fun u v => (f.property _ _).trans (by rw [same])⟩
  map_zero' := rfl
  map_add' := by intro f g; rfl

variable {D Z : Type*} [AddCommGroup D] [Module ℝ D] [AddCommGroup Z] [Module ℝ Z]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Transition on the integral orientation lattice of one real space. -/
def basisSign (a b : Basis κ ℝ D) : ℤ := sign (a.det b)

@[simp] theorem basisSign_self (a : Basis κ ℝ D) : basisSign a a=1 := by
  rw [basisSign, a.det_self, sign_one]

theorem basisSign_comp (a b c : Basis κ ℝ D) : basisSign a b*basisSign b c=basisSign a c := by
  unfold basisSign
  rw [← sign_mul _ _ (a.isUnit_det b).ne_zero (b.isUnit_det c).ne_zero,a.det_mul_det b c]

theorem basisSign_square (a b : Basis κ ℝ D) : basisSign a b*basisSign a b=1 :=
  sign_square _

theorem basisSign_map {D' : Type*} [AddCommGroup D'] [Module ℝ D']
    (e : D ≃ₗ[ℝ] D') (a b : Basis κ ℝ D) : basisSign (a.map e) (b.map e)=basisSign a b := by
  unfold basisSign
  rw [Basis.det_map]
  apply congrArg sign
  apply congrArg (fun f : κ → D => a.det f)
  funext i
  exact e.symm_apply_apply (b i)

/-- In the determinant line of the equations tensored with the dual
of the mark determinant, an inverse transition on the second factor
has the same integral sign as its forward transition. -/
def relativeSign (a b : Basis ι ℝ Z × Basis (ι ⊕ κ) ℝ D) : ℤ :=
  basisSign a.1 b.1*basisSign a.2 b.2

@[simp] theorem relativeSign_self (a : Basis ι ℝ Z × Basis (ι ⊕ κ) ℝ D) :
    relativeSign a a=1 := by simp [relativeSign]

theorem relativeSign_comp (a b c : Basis ι ℝ Z × Basis (ι ⊕ κ) ℝ D) :
    relativeSign a b*relativeSign b c=relativeSign a c := by
  unfold relativeSign
  calc
    _ = (basisSign a.1 b.1*basisSign b.1 c.1)*(basisSign a.2 b.2*basisSign b.2 c.2) := by ring
    _ = _ := by rw [basisSign_comp,basisSign_comp]

/-- Exact change of determinant for two adapted bases. The possibly
nonzero off-diagonal block records the discrepancy between the lifts
of quotient basis elements. -/
theorem adapted_det (W : Submodule ℝ D) (a b : Basis ι ℝ W)
    (u v : Basis κ ℝ (D ⧸ W)) :
    (a.sumQuot u).det (b.sumQuot v)=a.det b*u.det v := by
  let C : Matrix ι κ ℝ := Matrix.of fun i j =>
    (a.sumQuot u).repr ((b.sumQuot v) (Sum.inr j)) (Sum.inl i)
  have matrix_eq : (a.sumQuot u).toMatrix (b.sumQuot v)=
      Matrix.fromBlocks (a.toMatrix b) C 0 (u.toMatrix v) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Basis.toMatrix_apply,Matrix.fromBlocks_apply₁₁,Basis.sumQuot_inl]
      exact Basis.sumQuot_repr_inl a u (b j) i
    · rfl
    · simp only [Basis.toMatrix_apply,Matrix.fromBlocks_apply₂₁,Basis.sumQuot_inl,Matrix.zero_apply]
      exact Basis.sumQuot_repr_inr_of_mem a u (b j) (b j).property i
    · simp only [Basis.toMatrix_apply,Matrix.fromBlocks_apply₂₂,Basis.sumQuot_repr_inr,
        Submodule.mkQ_apply,Basis.sumQuot_inr]
  rw [Basis.det_apply,matrix_eq,Matrix.det_fromBlocks_zero₂₁]
  rfl

/-- Construct an equation frame by adjoining lifts of a quotient frame to
the images of a genuine simple-mark tangent frame. -/
def adapted (W : Submodule ℝ D) (e : Z ≃ₗ[ℝ] W) (z : Basis ι ℝ Z)
    (q : Basis κ ℝ (D ⧸ W)) : Basis (ι ⊕ κ) ℝ D :=
  (z.map e).sumQuot q

theorem adapted_sign (W : Submodule ℝ D) (e : Z ≃ₗ[ℝ] W) (z z' : Basis ι ℝ Z)
    (q q' : Basis κ ℝ (D ⧸ W)) :
    basisSign (adapted W e z q) (adapted W e z' q')=
      basisSign z z'*basisSign q q' := by
  have hdet := adapted_det W (z.map e) (z'.map e) q q'
  have hs := congrArg sign hdet
  rw [sign_mul _ _ ((z.map e).isUnit_det (z'.map e)).ne_zero
    (q.isUnit_det q').ne_zero] at hs
  calc
    _ = basisSign (z.map e) (z'.map e) * basisSign q q' := by
      unfold basisSign adapted
      convert! hs using 3 <;> congr! <;> exact Subsingleton.elim _ _
    _ = _ := by rw [basisSign_map]

/-- In adapted coordinates the two mark signs cancel. This holds for
unrelated choices of tangent bases at the two ends of a transition. -/
theorem relative_adapted (W : Submodule ℝ D) (e : Z ≃ₗ[ℝ] W) (z z' : Basis ι ℝ Z)
    (q q' : Basis κ ℝ (D ⧸ W)) :
    relativeSign (z,adapted W e z q) (z',adapted W e z' q')=basisSign q q' := by
  change basisSign z z' * basisSign (adapted W e z q) (adapted W e z' q')=_
  rw [adapted_sign,← mul_assoc,basisSign_square,one_mul]

abbrev RelativeLattice (ι κ Z D : Type*) [Fintype ι] [Fintype κ]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup D] [Module ℝ D] :=
  lattice (relativeSign (ι := ι) (κ := κ) (Z := Z) (D := D))

abbrev OrientationLattice (κ D : Type*) [Fintype κ] [AddCommGroup D] [Module ℝ D] :=
  lattice (basisSign (κ := κ) (D := D))

/-- Evaluation of a relative generator on an adapted pair of frames
produces its actual quotient-normal coefficient. -/
def quotientCoefficient (W : Submodule ℝ D) (e : Z ≃ₗ[ℝ] W) (z : Basis ι ℝ Z) :
    RelativeLattice ι κ Z D →+ OrientationLattice κ (D ⧸ W) :=
  pull _ _ (fun q => (z,adapted W e z q)) (relative_adapted W e z z)

theorem quotientCoefficient_independent (W : Submodule ℝ D) (e : Z ≃ₗ[ℝ] W)
    (z z' : Basis ι ℝ Z) :
    quotientCoefficient (κ := κ) W e z=quotientCoefficient W e z' := by
  apply AddMonoidHom.ext
  intro f
  apply Subtype.ext
  funext q
  have h := f.property (z,adapted W e z q) (z',adapted W e z' q)
  rw [relative_adapted,basisSign_self,one_mul] at h
  exact h.symm

/-- The signed integral normal-coefficient map is an isomorphism.
An individual quotient frame is used only to exhibit bijectivity. -/
def quotientCoefficientEquiv (W : Submodule ℝ D) (e : Z ≃ₗ[ℝ] W)
    (z : Basis ι ℝ Z) (q : Basis κ ℝ (D ⧸ W)) :
    RelativeLattice ι κ Z D ≃+ OrientationLattice κ (D ⧸ W) :=
  let a := evaluate relativeSign (z,adapted W e z q) relativeSign_self relativeSign_comp
  let b := evaluate basisSign q basisSign_self basisSign_comp
  a.trans b.symm

theorem quotientCoefficientEquiv_apply (W : Submodule ℝ D) (e : Z ≃ₗ[ℝ] W)
    (z : Basis ι ℝ Z) (q : Basis κ ℝ (D ⧸ W)) (f : RelativeLattice ι κ Z D) :
    quotientCoefficientEquiv W e z q f=quotientCoefficient W e z f := by
  apply (evaluate basisSign q basisSign_self basisSign_comp).injective
  change (evaluate basisSign q basisSign_self basisSign_comp)
    ((evaluate basisSign q basisSign_self basisSign_comp).symm
      (f.val (z,adapted W e z q)))=f.val (z,adapted W e z q)
  exact AddEquiv.apply_symm_apply _ _

/-- Changing either auxiliary basis leaves the signed integral map
unchanged on every coefficient of the mark. -/
theorem quotientCoefficientEquiv_independent (W : Submodule ℝ D) (e : Z ≃ₗ[ℝ] W)
    (z z' : Basis ι ℝ Z) (q q' : Basis κ ℝ (D ⧸ W)) :
    quotientCoefficientEquiv W e z q=quotientCoefficientEquiv W e z' q' := by
  apply AddEquiv.ext
  intro f
  rw [quotientCoefficientEquiv_apply,quotientCoefficientEquiv_apply,quotientCoefficient_independent W e z z']

variable {D' : Type*} [AddCommGroup D'] [Module ℝ D']

/-- Coordinate transport of an integral orientation coefficient. The
inverse frame action is what makes the transport covariant in the
underlying linear isomorphism. -/
def transport (e : D ≃ₗ[ℝ] D') : OrientationLattice κ D ≃+ OrientationLattice κ D' where
  toFun := pull _ _ (fun b => b.map e.symm) (basisSign_map e.symm)
  invFun := pull _ _ (fun b => b.map e) (basisSign_map e)
  left_inv := by
    intro f
    apply Subtype.ext
    funext b
    change f.val ((b.map e).map e.symm)=f.val b
    apply congrArg f.val
    exact DFunLike.ext _ _ fun i => e.symm_apply_apply (b i)
  right_inv := by
    intro f
    apply Subtype.ext
    funext b
    change f.val ((b.map e.symm).map e)=f.val b
    apply congrArg f.val
    exact DFunLike.ext _ _ fun i => e.apply_symm_apply (b i)
  map_add' := by intro f g; rfl

theorem transport_apply (e : D ≃ₗ[ℝ] D') (f : OrientationLattice κ D) (b : Basis κ ℝ D') :
    (transport e f).val b=f.val (b.map e.symm) := rfl

/-- The transition of a genuine top-form ray agrees with the generator
sign of the integral lattice. -/
theorem same_orientation_iff (a b : Basis κ ℝ D) :
    a.orientation=b.orientation ↔ basisSign a b=1 := by
  rw [a.orientation_eq_iff_det_pos b]
  have hn := (a.isUnit_det b).ne_zero
  rcases lt_or_gt_of_ne hn with h | h
  · simp [basisSign,sign,h,h.not_gt]
  · simp [basisSign,sign,h,not_lt_of_ge (le_of_lt h)]

variable {P S : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup S] [Module ℝ S]

/-- The mark tangent space in this formula is the tangent to the
projective mark, obtained by dividing the homogeneous mark directions
by their radial line. Its embedding in the original equations is
induced by their actual derivative. -/
def markImage (B : Z →ₗ[ℝ] D) (radial : Submodule ℝ Z) (simple : B.ker=radial) :
    (Z ⧸ radial) ≃ₗ[ℝ] B.range :=
  (Submodule.quotEquivOfEq radial B.ker simple.symm).trans B.quotKerEquivRange

@[simp] theorem markImage_mk (B : Z →ₗ[ℝ] D) (radial : Submodule ℝ Z)
    (simple : B.ker=radial) (v : Z) : (markImage B radial simple (radial.mkQ v) : D)=B v := by
  change (B.quotKerEquivRange ((Submodule.quotEquivOfEq radial B.ker simple.symm)
    (Submodule.Quotient.mk v)) : D)=B v
  rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivRange_apply_mk]

/-- The signed integral identification with the parameter normal of the
discriminant. Its source involves only the original mark and equation
spaces; its target is the actual quotient by the projected joint tangent. -/
def parameterCoefficient (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (onto : Surjective A)
    (radial : Submodule ℝ Z) (simple : B.ker=radial)
    (z : Basis ι ℝ (Z ⧸ radial)) (q : Basis κ ℝ (D ⧸ B.range)) :
    RelativeLattice ι κ (Z ⧸ radial) D ≃+ OrientationLattice κ (P ⧸ projectedTangent A B) :=
  (quotientCoefficientEquiv B.range (markImage B radial simple) z q).trans
    (transport (normalEquiv A B onto).symm)

/-- The actual derivative of inclusion on normal spaces. -/
def sliceEquiv (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (i : S →ₗ[ℝ] P)
    (onto : Surjective A) (small : Surjective (A.comp i)) :
    (S ⧸ projectedTangent (A.comp i) B) ≃ₗ[ℝ] (P ⧸ projectedTangent A B) :=
  LinearEquiv.ofBijective (sliceNormal A B i) (sliceNormal_bijective A B i onto small)

theorem sliceEquiv_coordinate (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (i : S →ₗ[ℝ] P)
    (onto : Surjective A) (small : Surjective (A.comp i)) (v : P ⧸ projectedTangent A B) :
    normalEquiv (A.comp i) B small ((sliceEquiv A B i onto small).symm v)=normalEquiv A B onto v := by
  let e := sliceEquiv A B i onto small
  calc
    _ = normalEquiv A B onto (e (e.symm v)) :=
      (DFunLike.congr_fun (slice_normal_commutes A B i onto small) (e.symm v)).symm
    _ = _ := by rw [e.apply_symm_apply]

/-- A transverse zero-polynomial slice carries each small oriented normal
generator to the same large generator, with the same relative mark
coefficient. This formula works on twisted integral coefficients without
an orientation choice for any bundle. -/
theorem slice_parameterCoefficient (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (i : S →ₗ[ℝ] P)
    (onto : Surjective A) (small : Surjective (A.comp i))
    (radial : Submodule ℝ Z) (simple : B.ker=radial)
    (z : Basis ι ℝ (Z ⧸ radial)) (q : Basis κ ℝ (D ⧸ B.range))
    (f : RelativeLattice ι κ (Z ⧸ radial) D) :
    transport (sliceEquiv A B i onto small)
      (parameterCoefficient (A.comp i) B small radial simple z q f)=
      parameterCoefficient A B onto radial simple z q f := by
  let u := quotientCoefficientEquiv B.range (markImage B radial simple) z q f
  apply Subtype.ext
  funext b
  change u.val ((b.map (sliceEquiv A B i onto small).symm).map (normalEquiv (A.comp i) B small))=
    u.val (b.map (normalEquiv A B onto))
  apply congrArg u.val
  exact DFunLike.ext _ _ fun j => sliceEquiv_coordinate A B i onto small (b j)

#print axioms adapted_det
#print axioms quotientCoefficientEquiv_independent
#print axioms same_orientation_iff
#print axioms parameterCoefficient
#print axioms slice_parameterCoefficient

end CriticalEmbedding.Coefficients.IncidenceOrientation
