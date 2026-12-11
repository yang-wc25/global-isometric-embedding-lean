import CriticalEmbedding.Coefficients.NestedThomTargetLifts
import Mathlib.Algebra.BigOperators.Fin

/-! Faces of an ordered cut of an original rectangle flag. The two
terms obtained by losing the shared cut vertex use the same two
remaining flags and have opposite integral coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedFlagCuts

open NestedNormalFlags NestedThomTargetLifts
open scoped Classical BigOperators

variable {I : Type} [Preorder I] {r : ℕ}

/-- A contiguous block with a specified number of edges. The endpoint
bound allows adjacent cuts to be read on the very same original flag. -/
def block (v : Flag I r) (start len : ℕ) (fit : start+len≤r) : Flag I len where
  toFun i := v ⟨start+i.val,by have := i.isLt; omega⟩
  monotone' i j h := v.monotone (Nat.add_le_add_left (show i.val≤j.val from h) start)

theorem block_front (a b : ℕ) (v : Flag I (a+b)) :
    block v 0 a (by omega)=front a b v := by
  apply OrderHom.ext
  funext i
  apply congrArg v
  exact Fin.ext (Nat.zero_add _)

theorem block_tail (a b : ℕ) (v : Flag I (a+b)) :
    block v a b (by omega)=tailFlag a b v := rfl

def early (a b : ℕ) (i : Fin (a+1)) : Fin (a+b+2) :=
  ⟨i.val,by have := i.isLt; omega⟩

def late (a b : ℕ) (j : Fin (b+1)) : Fin (a+b+2) :=
  ⟨a+1+j.val,by have := j.isLt; omega⟩

private theorem skip_value {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    (i.succAbove j).val=if j.val < i.val then j.val else j.val+1 := by
  by_cases lt : j.val < i.val
  · rw [if_pos lt,Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < i from lt)] <;> rfl
  · rw [if_neg lt,Fin.succAbove_of_le_castSucc _ _ (show i≤j.castSucc from Nat.le_of_not_gt lt)] <;> rfl

/-- A face strictly to the left of the cutting edge changes the front
and leaves the entire tail after that edge. This includes the first
vertex of the original flag. -/
theorem front_early (a b : ℕ) (v : Flag I (a+b+1)) (i : Fin (a+1)) :
    front a b («omit» v (early a b i))=
      «omit» (block v 0 (a+1) (by omega)) i.castSucc := by
  apply OrderHom.ext
  funext j
  apply congrArg v
  apply Fin.ext
  change ((early a b i).succAbove (⟨j.val,by omega⟩ : Fin (a+b+1))).val=
    0+(i.castSucc.succAbove j).val
  simp only [skip_value,early,Fin.val_castSucc,Nat.zero_add] <;> rfl

theorem tail_early (a b : ℕ) (v : Flag I (a+b+1)) (i : Fin (a+1)) :
    tailFlag a b («omit» v (early a b i))=block v (a+1) b (by omega) := by
  apply OrderHom.ext
  funext j
  apply congrArg v
  apply Fin.ext
  change ((early a b i).succAbove (⟨a+j.val,by omega⟩ : Fin (a+b+1))).val=a+1+j.val
  rw [skip_value]
  have no : ¬ a+j.val<(early a b i).val := by
    change ¬ a+j.val < i.val
    have := i.isLt
    omega
  rw [if_neg no]
  omega

/-- A face strictly to the right leaves the front intact and removes
the indicated noninitial vertex of the tail. This includes the last
vertex of the original flag. -/
theorem front_late (a b : ℕ) (v : Flag I (a+b+1)) (j : Fin (b+1)) :
    front a b («omit» v (late a b j))=block v 0 a (by omega) := by
  apply OrderHom.ext
  funext i
  apply congrArg v
  apply Fin.ext
  change ((late a b j).succAbove (⟨i.val,by omega⟩ : Fin (a+b+1))).val=0+i.val
  rw [skip_value,if_pos (show i.val<(late a b j).val by
    change i.val < a+1+j.val
    have := i.isLt
    omega),Nat.zero_add]

theorem tail_late (a b : ℕ) (v : Flag I (a+b+1)) (j : Fin (b+1)) :
    tailFlag a b («omit» v (late a b j))=«omit» (block v a (b+1) (by omega)) j.succ := by
  apply OrderHom.ext
  funext i
  apply congrArg v
  apply Fin.ext
  change ((late a b j).succAbove (⟨a+i.val,by omega⟩ : Fin (a+b+1))).val=
    a+(j.succ.succAbove i).val
  simp only [skip_value,late,Fin.val_succ]
  by_cases h : i.val < j.val+1
  · rw [if_pos h,if_pos (show a+i.val < a+1+j.val by omega)]
  · rw [if_neg h,if_neg (show ¬a+i.val < a+1+j.val by omega)]
    omega

theorem front_contact (a b : ℕ) (v : Flag I (a+b+1)) :
    «omit» (block v 0 (a+1) (by omega)) (Fin.last (a+1))=block v 0 a (by omega) := by
  apply OrderHom.ext
  funext i
  apply congrArg v
  apply Fin.ext
  change 0+((Fin.last (a+1)).succAbove i).val=0+i.val
  rw [skip_value,if_pos (show i.val<(Fin.last (a+1)).val from i.isLt)]

theorem tail_contact (a b : ℕ) (v : Flag I (a+b+1)) :
    «omit» (block v a (b+1) (by omega)) 0=block v (a+1) b (by omega) := by
  apply OrderHom.ext
  funext i
  apply congrArg v
  apply Fin.ext
  change a+((0 : Fin (b+2)).succAbove i).val=a+1+i.val
  rw [skip_value,if_neg (show ¬ i.val<(0 : Fin (b+2)).val from Nat.not_lt_zero _)]
  omega

theorem interface (a b : ℕ) (v : Flag I (a+b+1)) :
    («omit» (block v 0 (a+1) (by omega)) (Fin.last (a+1)),block v (a+1) b (by omega))=
    (block v 0 a (by omega),«omit» (block v a (b+1) (by omega)) 0) := by
  rw [front_contact,tail_contact]

variable {B : Type*} [AddCommGroup B]

/-- The two parts of a face sum are indexed without a third summand at
the cut. The extra faces arise in the two factor boundaries only. -/
theorem split_faces (a b : ℕ) (f : Fin (a+b+2) → B) :
    ∑ i,f i=(∑ i : Fin (a+1),f (early a b i))+(∑ j : Fin (b+1),f (late a b j)) := by
  let e : (Fin (a+1) ⊕ Fin (b+1)) ≃ Fin (a+b+2) :=
    finSumFinEquiv.trans (finCongr (by omega))
  have eq := e.sum_comp f
  rw [Fintype.sum_sum_type] at eq
  apply eq.symm.trans
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply congrArg f
    apply Fin.ext
    rfl
  · apply Finset.sum_congr rfl
    intro j _
    apply congrArg f
    apply Fin.ext
    rfl

def cutSign (a b : ℕ) : ℤ := (-1)^(a*b)

theorem preceding_sign (a b : ℕ) : cutSign (a+1) b * (-1)^b=cutSign a b := by
  simp only [cutSign,Nat.add_mul,Nat.one_mul,pow_add,mul_assoc,←mul_pow]
  simp

theorem following_sign (a b : ℕ) : cutSign a (b+1)=cutSign a b * (-1)^a := by
  simp only [cutSign,Nat.mul_add,Nat.mul_one,pow_add]

theorem vertical_sign (a b : ℕ) :
    cutSign a b*((-1)^b : ℤ)*(-1)^a=cutSign a b*(-1)^(a+b) := by
  rw [pow_add]
  ring

theorem contact_sign (a b : ℕ) :
    (cutSign (a+1) b * (-1)^b)*(-1)^(a+1) = -cutSign a (b+1) := by
  rw [preceding_sign,following_sign,pow_succ]
  ring

/-- A fixed target flag degree receives exactly two boundary sums. The
hypotheses read the same early, late and contact terms in the original
chain group. The formula also applies to morphisms between modules. -/
theorem weighted_cut_faces (a b : ℕ) (whole : Fin (a+b+2) → B)
    (left : Fin (a+2) → B) (right : Fin (b+2) → B)
    (left_read : ∀ i : Fin (a+1),left i.castSucc=whole (early a b i))
    (right_read : ∀ j : Fin (b+1),right j.succ=whole (late a b j))
    (contact : left (Fin.last (a+1))=right 0) :
    (cutSign (a+1) b * (-1)^b) • (∑ i,((-1:ℤ)^i.val) • left i)+
      cutSign a (b+1) • (∑ j,((-1:ℤ)^j.val) • right j)=
      cutSign a b • (∑ s,((-1:ℤ)^s.val) • whole s) := by
  rw [Fin.sum_univ_castSucc (fun i : Fin (a+2) => ((-1:ℤ)^i.val) • left i),
    Fin.sum_univ_succ (fun j : Fin (b+2) => ((-1:ℤ)^j.val) • right j),
    split_faces a b (fun s => ((-1:ℤ)^s.val) • whole s)]
  simp only [smul_add,Fin.val_castSucc,Fin.val_last,Fin.val_zero,Fin.val_succ,pow_zero,
    one_smul,left_read,right_read,contact]
  have can : (cutSign (a+1) b * (-1)^b) • (((-1:ℤ)^(a+1)) • right 0)+
      cutSign a (b+1) • right 0=0 := by
    rw [←mul_smul,contact_sign,neg_smul,neg_add_cancel]
  have late_sum : cutSign a (b+1) • (∑ j : Fin (b+1),((-1:ℤ)^(j.val+1)) • whole (late a b j))=
      cutSign a b • (∑ j : Fin (b+1),((-1:ℤ)^(late a b j).val) • whole (late a b j)) := by
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [←mul_smul,←mul_smul,following_sign,mul_assoc,←pow_add]
    apply congrArg (fun h : ℤ => (cutSign a b*h) • whole (late a b j))
    apply congrArg (fun q : ℕ => (-1:ℤ)^q)
    change a+(j.val+1)=a+1+j.val
    omega
  rw [late_sum]
  simp only [early] at *
  rw [←add_assoc,add_assoc ((cutSign (a+1) b * (-1)^b) • _),can,add_zero,preceding_sign]

/-- The actual cut identity for a possibly noncommensurate pair of
carriers. A reader may depend simultaneously on both remaining flags. -/
theorem flag_cut_boundary (a b : ℕ) (v : Flag I (a+b+1)) (read : Flag I a → Flag I b → B) :
    (cutSign (a+1) b * (-1)^b) •
      (∑ i : Fin (a+2),((-1:ℤ)^i.val) •
        read («omit» (block v 0 (a+1) (by omega)) i) (block v (a+1) b (by omega)))+
    cutSign a (b+1) •
      (∑ j : Fin (b+2),((-1:ℤ)^j.val) •
        read (block v 0 a (by omega)) («omit» (block v a (b+1) (by omega)) j))=
    cutSign a b • (∑ s : Fin (a+b+2),((-1:ℤ)^s.val) •
      read (front a b («omit» v s)) (tailFlag a b («omit» v s))) := by
  apply weighted_cut_faces
  · intro i
    rw [front_early,tail_early]
  · intro j
    rw [front_late,tail_late]
  · rw [front_contact,tail_contact]

#print axioms block
#print axioms block_front
#print axioms block_tail
#print axioms early
#print axioms late
#print axioms front_early
#print axioms tail_early
#print axioms front_late
#print axioms tail_late
#print axioms front_contact
#print axioms tail_contact
#print axioms interface
#print axioms split_faces
#print axioms cutSign
#print axioms preceding_sign
#print axioms following_sign
#print axioms vertical_sign
#print axioms contact_sign
#print axioms weighted_cut_faces
#print axioms flag_cut_boundary

end CriticalEmbedding.Coefficients.NestedFlagCuts
