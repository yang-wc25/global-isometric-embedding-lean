import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Total exterior degree of a direct sum

The graded tensor description of the full exterior algebra embeds each
bidegree in the total exterior power. Reading the two homogeneous degrees
recovers that summand. Vandermonde's equality of the finite dimensions
makes their sum exhaustive.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module DirectSum
open scoped TensorProduct

variable (E F : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

abbrev ExteriorBidegree (q : ℕ) (i : Fin (q + 1)) :=
  (⋀[ℂ]^i.val E) ⊗[ℂ] (⋀[ℂ]^(q-i.val) F)

private def gradeRead (E : Type*) [AddCommGroup E] [Module ℂ E] (i : ℕ) :
    ExteriorAlgebra ℂ E →ₗ[ℂ] (⋀[ℂ]^i E) :=
  (DirectSum.component ℂ ℕ (fun j => ⋀[ℂ]^j E) i).comp
    (DirectSum.decomposeLinearEquiv (fun j => ⋀[ℂ]^j E)).toLinearMap

private theorem gradeRead_self (i : ℕ) (v : ⋀[ℂ]^i E) : gradeRead E i v.val = v := by
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_same (fun j => ⋀[ℂ]^j E) v.property

private theorem gradeRead_ne {i j : ℕ} (h : i ≠ j) (v : ⋀[ℂ]^i E) : gradeRead E j v.val = 0 := by
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_ne (fun k => ⋀[ℂ]^k E) v.property h

/-- Forgetting the graded multiplication gives the ordinary tensor of
the two full exterior algebras. -/
private def fullExteriorProduct :
    ExteriorAlgebra ℂ (E × F) ≃ₗ[ℂ] (ExteriorAlgebra ℂ E ⊗[ℂ] ExteriorAlgebra ℂ F) :=
  (ExteriorAlgebra.prodEquivTensor ℂ E F).toLinearEquiv.trans
    (GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i E) (fun i : ℕ => ⋀[ℂ]^i F)).symm

private def bidegreeToAlgebra (q : ℕ) (i : Fin (q+1)) :
    ExteriorBidegree E F q i →ₗ[ℂ] ExteriorAlgebra ℂ (E × F) :=
  (fullExteriorProduct E F).symm.toLinearMap.comp
    (TensorProduct.map (Submodule.subtype (⋀[ℂ]^i.val E))
      (Submodule.subtype (⋀[ℂ]^(q-i.val) F)))

private theorem bidegreeToAlgebra_tmul (q : ℕ) (i : Fin (q+1))
    (x : ⋀[ℂ]^i.val E) (y : ⋀[ℂ]^(q-i.val) F) :
    bidegreeToAlgebra E F q i (x ⊗ₜ[ℂ] y) =
      ExteriorAlgebra.map (LinearMap.inl ℂ E F) x.val *
        ExteriorAlgebra.map (LinearMap.inr ℂ E F) y.val :=
  ExteriorAlgebra.prodEquivTensor_symm_tmul ℂ E F x.val y.val

private theorem bidegree_mem (q : ℕ) (i : Fin (q+1)) (v : ExteriorBidegree E F q i) :
    bidegreeToAlgebra E F q i v ∈ ⋀[ℂ]^q (E × F) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    let a := exteriorPower.map i.val (LinearMap.inl ℂ E F) x
    let b := exteriorPower.map (q-i.val) (LinearMap.inr ℂ E F) y
    have hw := (exteriorPower.wedge ℂ (E × F) i.val (q-i.val) a b).property
    change a.val * b.val ∈ ⋀[ℂ]^(i.val + (q-i.val)) (E × F) at hw
    rw [show i.val + (q-i.val) = q by omega] at hw
    rw [bidegreeToAlgebra_tmul]
    simpa only [a,b,exteriorPower.coe_map] using hw
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

def exteriorBidegreeInclude (q : ℕ) (i : Fin (q+1)) :
    ExteriorBidegree E F q i →ₗ[ℂ] (⋀[ℂ]^q (E × F)) :=
  (bidegreeToAlgebra E F q i).codRestrict _ (bidegree_mem E F q i)

def exteriorBidegreeRead (q : ℕ) (i : Fin (q+1)) :
    (⋀[ℂ]^q (E × F)) →ₗ[ℂ] ExteriorBidegree E F q i :=
  (TensorProduct.map (gradeRead E i.val) (gradeRead F (q-i.val))).comp
    ((fullExteriorProduct E F).toLinearMap.comp (Submodule.subtype (⋀[ℂ]^q (E × F))))

private theorem read_pure (q : ℕ) (i j : Fin (q+1))
    (x : ⋀[ℂ]^j.val E) (y : ⋀[ℂ]^(q-j.val) F) :
    exteriorBidegreeRead E F q i (exteriorBidegreeInclude E F q j (x ⊗ₜ[ℂ] y)) =
      gradeRead E i.val x.val ⊗ₜ[ℂ] gradeRead F (q-i.val) y.val := by
  change TensorProduct.map _ _ ((fullExteriorProduct E F)
    ((fullExteriorProduct E F).symm ((x : ExteriorAlgebra ℂ E) ⊗ₜ[ℂ] (y : ExteriorAlgebra ℂ F)))) = _
  rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]

theorem exteriorBidegreeRead_self (q : ℕ) (i : Fin (q+1)) (v : ExteriorBidegree E F q i) :
    exteriorBidegreeRead E F q i (exteriorBidegreeInclude E F q i v) = v := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => rw [read_pure, gradeRead_self, gradeRead_self]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem exteriorBidegreeRead_other (q : ℕ) {i j : Fin (q+1)} (h : j ≠ i)
    (v : ExteriorBidegree E F q j) :
    exteriorBidegreeRead E F q i (exteriorBidegreeInclude E F q j v) = 0 := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    rw [read_pure, gradeRead_ne E (fun hv => h (Fin.ext hv)), TensorProduct.zero_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, zero_add]

/-- Add the finitely many wedge inclusions along the total-degree diagonal. -/
def exteriorBidegreeSum (q : ℕ) :
    ((i : Fin (q+1)) → ExteriorBidegree E F q i) →ₗ[ℂ] (⋀[ℂ]^q (E × F)) :=
  LinearMap.lsum ℂ (ExteriorBidegree E F q) ℂ (exteriorBidegreeInclude E F q)

theorem exteriorBidegreeSum_read (q : ℕ) (i : Fin (q+1))
    (v : (j : Fin (q+1)) → ExteriorBidegree E F q j) :
    exteriorBidegreeRead E F q i (exteriorBidegreeSum E F q v) = v i := by
  classical
  simp only [exteriorBidegreeSum,LinearMap.lsum_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  rw [map_sum, Finset.sum_eq_single i]
  · exact exteriorBidegreeRead_self E F q i (v i)
  · intro j _ h
    exact exteriorBidegreeRead_other E F q h (v j)
  · simp

private theorem exterior_inclusion_natural {H J : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup J] [Module ℂ J] (f : H →ₗ[ℂ] H) (s : J →ₗ[ℂ] J) (a : H →ₗ[ℂ] J)
    (h : s.comp a = a.comp f) (x : ExteriorAlgebra ℂ H) :
    ExteriorAlgebra.map s (ExteriorAlgebra.map a x) =
      ExteriorAlgebra.map a (ExteriorAlgebra.map f x) := by
  exact (DFunLike.congr_fun (ExteriorAlgebra.map_comp_map a s) x).trans
    ((congrArg (fun m => ExteriorAlgebra.map m x) h).trans
      (DFunLike.congr_fun (ExteriorAlgebra.map_comp_map f a) x).symm)

theorem exteriorBidegreeInclude_natural (q : ℕ) (i : Fin (q+1)) (S : E →ₗ[ℂ] E)
    (T : F →ₗ[ℂ] F) (v : ExteriorBidegree E F q i) :
    exteriorBidegreeInclude E F q i
      (TensorProduct.map (exteriorPower.map i.val S) (exteriorPower.map (q-i.val) T) v) =
      exteriorPower.map q (S.prodMap T) (exteriorBidegreeInclude E F q i v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    apply Subtype.ext
    rw [TensorProduct.map_tmul, exteriorPower.coe_map]
    change bidegreeToAlgebra E F q i _ = ExteriorAlgebra.map _ (bidegreeToAlgebra E F q i _)
    rw [bidegreeToAlgebra_tmul, bidegreeToAlgebra_tmul, map_mul]
    simp only [exteriorPower.coe_map]
    have hl : (S.prodMap T).comp (LinearMap.inl ℂ E F) = (LinearMap.inl ℂ E F).comp S := by
      ext z <;> simp
    have hr : (S.prodMap T).comp (LinearMap.inr ℂ E F) = (LinearMap.inr ℂ E F).comp T := by
      ext z <;> simp
    rw [exterior_inclusion_natural _ _ _ hl, exterior_inclusion_natural _ _ _ hr]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

private theorem finite_exteriorBidegree (q : ℕ) (i : Fin (q+1)) :
    FiniteDimensional ℂ (ExteriorBidegree E F q i) :=
  ((finBasis ℂ (⋀[ℂ]^i.val E)).tensorProduct
    (finBasis ℂ (⋀[ℂ]^(q-i.val) F))).finiteDimensional_of_finite

private theorem exteriorBidegree_finrank (q : ℕ) :
    finrank ℂ ((i : Fin (q+1)) → ExteriorBidegree E F q i) = finrank ℂ (⋀[ℂ]^q (E × F)) := by
  letI (i : Fin (q+1)) : FiniteDimensional ℂ (ExteriorBidegree E F q i) := finite_exteriorBidegree E F q i
  rw [Module.finrank_pi_fintype ℂ (M := ExteriorBidegree E F q)]
  have hterm (i : Fin (q+1)) : finrank ℂ (ExteriorBidegree E F q i) =
      (finrank ℂ E).choose i.val * (finrank ℂ F).choose (q-i.val) := by
    change finrank ℂ ((⋀[ℂ]^i.val E) ⊗[ℂ] (⋀[ℂ]^(q-i.val) F)) = _
    rw [Module.finrank_tensorProduct,exteriorPower.finrank_eq,exteriorPower.finrank_eq]
  simp only [hterm,exteriorPower.finrank_eq,Module.finrank_prod]
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Fin.sum_univ_eq_sum_range (fun a : ℕ => (finrank ℂ E).choose a * (finrank ℂ F).choose (q-a)) (q+1)

/-- An algebraic isomorphism for the whole homogeneous part, including
the endpoints with one exterior factor of degree zero. -/
def exteriorBidegreeEquiv (q : ℕ) :
    ((i : Fin (q+1)) → ExteriorBidegree E F q i) ≃ₗ[ℂ] (⋀[ℂ]^q (E × F)) := by
  letI (i : Fin (q+1)) : FiniteDimensional ℂ (ExteriorBidegree E F q i) := finite_exteriorBidegree E F q i
  letI : AddCommGroup ((i : Fin (q+1)) → ExteriorBidegree E F q i) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup ↥(⋀[ℂ]^q (E × F)) := Module.addCommMonoidToAddCommGroup ℂ
  let f := exteriorBidegreeSum E F q
  have hf : Function.Injective f := by
    intro x y h
    funext i
    exact (exteriorBidegreeSum_read E F q i x).symm.trans
      ((congrArg (exteriorBidegreeRead E F q i) h).trans (exteriorBidegreeSum_read E F q i y))
  exact LinearMap.linearEquivOfInjective (K := ℂ) (V := (i : Fin (q+1)) → ExteriorBidegree E F q i)
    (V₂ := ↥(⋀[ℂ]^q (E × F))) f hf (exteriorBidegree_finrank E F q)

#print axioms exteriorBidegreeEquiv

end CriticalEmbedding.SignedPencils.P02
