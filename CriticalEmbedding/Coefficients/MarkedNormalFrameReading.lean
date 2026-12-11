import CriticalEmbedding.Coefficients.ResidualMarkedGerm
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# A continuous adapted frame for the quotient coefficient

The quotient basis construction may choose arbitrary lifts. Here the
normal basis already lies in the actual fixed residual complement.
Replacing arbitrary lifts by those vectors has unipotent transition
matrix. The marked coefficient can consequently be evaluated using the
actual mark-derivative columns and the fixed normal columns.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.MarkedNormalFrameReading

open Function Module IncidenceOrientation ResidualMarkedSplitting
open scoped Classical Topology

variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (T : Y →L[ℝ] Z) (B : Z →L[ℝ] Y) (inv : Bijective (T.comp B))
  (z : Basis ι ℝ Z) (q : Basis κ ℝ T.ker)

def visible : Basis (ι⊕κ) ℝ Y := (z.prod q).map (sumEquiv T B inv).toLinearEquiv

theorem visible_inl (i : ι) : visible T B inv z q (Sum.inl i)=B (z i) := by
  change B ((z.prod q) (Sum.inl i)).1+(((z.prod q) (Sum.inl i)).2 : Y)=B (z i)
  rw [Basis.prod_apply_inl_fst,Basis.prod_apply_inl_snd,Submodule.coe_zero,add_zero]

theorem visible_inr (i : κ) : visible T B inv z q (Sum.inr i)=(q i : Y) := by
  change B ((z.prod q) (Sum.inr i)).1+(((z.prod q) (Sum.inr i)).2 : Y)=(q i : Y)
  rw [Basis.prod_apply_inr_fst,Basis.prod_apply_inr_snd,map_zero,zero_add]

def libraryFrame : Basis (ι⊕κ) ℝ Y :=
  adapted B.toLinearMap.range (LinearEquiv.ofInjective B.toLinearMap (mark_injective T B inv))
    z (q.map (trueQuotient T B inv).symm)

theorem library_inl (i : ι) : libraryFrame T B inv z q (Sum.inl i)=B (z i) := by
  unfold libraryFrame adapted
  rw [Basis.sumQuot_inl]
  rfl

theorem same_normal_coordinates (y : Y) (i : κ) : (libraryFrame T B inv z q).repr y (Sum.inr i)=
    q.repr (normalComponent T B inv y) i := by
  unfold libraryFrame adapted
  rw [Basis.sumQuot_repr_inr]
  rfl

/-- The sum type has a structural equality decision, while basisSign
uses the classical decision for its abstract index type. -/
theorem basisSign_sum_matrix (a b : Basis (ι ⊕ κ) ℝ Y) :
    basisSign a b = IncidenceOrientation.sign (a.toMatrix b).det := by
  let matrixSign (dec : DecidableEq (ι ⊕ κ)) : ℤ := by
    letI : DecidableEq (ι ⊕ κ) := dec
    exact IncidenceOrientation.sign (a.toMatrix b).det
  exact congrArg matrixSign (Subsingleton.elim
    (fun i j => Classical.propDecidable (i = j))
    (inferInstance : DecidableEq (ι ⊕ κ)))

theorem adapted_transition : basisSign (libraryFrame T B inv z q) (visible T B inv z q)=1 := by
  let a := libraryFrame T B inv z q
  let b := visible T B inv z q
  let C : Matrix ι κ ℝ := Matrix.of fun i j => a.repr (b (Sum.inr j)) (Sum.inl i)
  have eq : a.toMatrix b=Matrix.fromBlocks 1 C 0 1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change a.repr (visible T B inv z q (Sum.inl j)) (Sum.inl i)=_
      rw [visible_inl,← library_inl T B inv z q j]
      simp [a,Basis.repr_self,Finsupp.single_apply,Matrix.fromBlocks_apply₁₁,Matrix.one_apply,eq_comm]
    · rfl
    · change a.repr (visible T B inv z q (Sum.inl j)) (Sum.inr i)=_
      rw [visible_inl,← library_inl T B inv z q j]
      simp [a,Basis.repr_self,Finsupp.single_apply,Matrix.fromBlocks_apply₂₁]
    · change (libraryFrame T B inv z q).repr (visible T B inv z q (Sum.inr j)) (Sum.inr i)=_
      rw [visible_inr,same_normal_coordinates,normalComponent_kernel]
      simp [Basis.repr_self,Finsupp.single_apply,Matrix.fromBlocks_apply₂₂,Matrix.one_apply,eq_comm]
  change basisSign a b = 1
  rw [basisSign_sum_matrix,eq,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one,one_mul,
    IncidenceOrientation.sign_one]

/-- Evaluating the coefficient using the true normal basis agrees with
evaluation of the relative determinant on the explicit adapted frame. -/
theorem read_visible (f : RelativeLattice ι κ Z Y) :
    (determinant T B inv z q f).val q=f.val (z,visible T B inv z q) := by
  let e := trueQuotient T B inv
  let m := LinearEquiv.ofInjective B.toLinearMap (mark_injective T B inv)
  change (quotientCoefficientEquiv B.toLinearMap.range m z (q.map e.symm) f).val (q.map e.symm)=_
  rw [quotientCoefficientEquiv_apply]
  change f.val (z,libraryFrame T B inv z q)=f.val (z,visible T B inv z q)
  have transition := f.property (z,libraryFrame T B inv z q) (z,visible T B inv z q)
  have unit : relativeSign (z,libraryFrame T B inv z q) (z,visible T B inv z q) = 1 := by
    simp only [relativeSign,basisSign_self,adapted_transition,one_mul]
  rw [unit,one_mul] at transition
  exact transition.symm

/-- On a parameter family only the marked columns move in the actual
equation coordinates. The normal columns are constant. -/
theorem visible_continuousAt {X : Type*} [TopologicalSpace X] {p : X}
    (M : X → Z →L[ℝ] Y) (valid : ∀ x,Bijective (T.comp (M x))) (smooth : ContinuousAt M p)
    (i : ι⊕κ) : ContinuousAt (fun x => visible T (M x) (valid x) z q i) p := by
  rcases i with i|i
  · simpa only [visible_inl] using smooth.clm_apply (continuousAt_const (y := z i))
  · simpa only [visible_inr] using (continuousAt_const (x := p) (y := (q i : Y)))

#print axioms adapted_transition
#print axioms read_visible
#print axioms visible_continuousAt

end CriticalEmbedding.Coefficients.MarkedNormalFrameReading
