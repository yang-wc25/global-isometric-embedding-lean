module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.AddCircle.Real

/-! Prime and finite-order differences of the actual additive-circle characters,
manuscript lines 1187–1190. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open scoped Classical

variable {I J G : Type*} [Fintype I] [AddCommGroup G]

/-- The character obtained by summing the integer multiples in one actual row. -/
def integerRowCharacter (a : I → ℤ) : (I → G) →+ G where
  toFun θ := ∑ j, a j • θ j
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

@[simp] theorem integerRowCharacter_apply (a : I → ℤ) (θ : I → G) :
    integerRowCharacter a θ = ∑ j, a j • θ j := rfl

/-- The residue `k mod m` is the angle `k/m` times the actual period. -/
noncomputable def residueCircleMap (T : ℝ) [Fact (0 < T)] (m : ℕ) [NeZero m] :
    ZMod m →+ AddCircle T :=
  (AddCircle.equivAddCircle 1 T one_ne_zero (Fact.out : 0 < T).ne').toAddMonoidHom.comp
    ZMod.toAddCircle

theorem residueCircleMap_injective (T : ℝ) [Fact (0 < T)] (m : ℕ) [NeZero m] :
    Function.Injective (residueCircleMap T m) :=
  (AddCircle.equivAddCircle 1 T one_ne_zero (Fact.out : 0 < T).ne').injective.comp
    (ZMod.toAddCircle_injective m)

/-- Every point killed by the modulus has a residue representative. -/
theorem residueCircleMap_surjective_on_torsion (T : ℝ) [Fact (0 < T)]
    (m : ℕ) [NeZero m] (x : AddCircle T) (hx : m • x = 0) :
    ∃ b : ZMod m, residueCircleMap T m b = x := by
  obtain ⟨k, _, hk⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos m)).mp hx
  refine ⟨k, ?_⟩
  change (AddCircle.equivAddCircle 1 T one_ne_zero _) (ZMod.toAddCircle (k : ZMod m)) = x
  simpa only [ZMod.toAddCircle_natCast, AddCircle.equivAddCircle_apply_mk, inv_one, one_mul]
    using hk

/-- Reading a residue vector and embedding its answer is exactly the integral
circle character of the embedded vector. -/
theorem residueCircleMap_dot (T : ℝ) [Fact (0 < T)] (m : ℕ) [NeZero m]
    (a : I → ℤ) (v : I → ZMod m) :
    residueCircleMap T m (dotProduct (fun j => (a j : ZMod m)) v) =
      integerRowCharacter a (fun j => residueCircleMap T m (v j)) := by
  simp only [integerRowCharacter_apply, dotProduct, map_sum, ← map_zsmul, zsmul_eq_mul]

variable [Fintype J]

/-- A test against every nonzero vector at one prime detects every nonzero
angle tuple killed by this prime. -/
theorem primeTorsionCharacterDetection (T : ℝ) [Fact (0 < T)] {m : ℕ} [Fact m.Prime]
    (A : Matrix J I ℤ) (L : ℕ)
    (hdet : ∀ v : I → ZMod m, v ≠ 0 →
      L ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v ≠ 0).card)
    (θ : I → AddCircle T) (hθ : θ ≠ 0) (hmθ : m • θ = 0) :
    L ≤ (Finset.univ.filter fun i => integerRowCharacter (A i) θ ≠ 0).card := by
  choose v hv using fun j => residueCircleMap_surjective_on_torsion T m (θ j) (congrFun hmθ j)
  have hmap : (fun j => residueCircleMap T m (v j)) = θ := funext hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hθ
    funext j
    simpa only [Pi.zero_apply, map_zero] using congrFun hmap.symm j
  apply (hdet v hv0).trans
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hzero
  have hmapped := residueCircleMap_dot T m (A i) v
  rw [hmap, hzero] at hmapped
  exact (Finset.mem_filter.mp hi).2
    (residueCircleMap_injective T m (hmapped.trans (map_zero _).symm))

/-- Passing to a multiple of prime order preserves every row which vanishes
on the original angle tuple. This elects a common finite-order detection bound. -/
theorem finiteOrderCharacterDetection (T : ℝ) [Fact (0 < T)] (A : Matrix J I ℤ) (L : ℕ)
    (hdet : ∀ (m : ℕ), m.Prime → ∀ v : I → ZMod m, v ≠ 0 →
      L ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v ≠ 0).card)
    (θ : I → AddCircle T) (hθ : θ ≠ 0) (hfin : IsOfFinAddOrder θ) :
    L ≤ (Finset.univ.filter fun i => integerRowCharacter (A i) θ ≠ 0).card := by
  have hord : addOrderOf θ ≠ 1 := fun h => hθ (AddMonoid.addOrderOf_eq_one_iff.mp h)
  obtain ⟨m, hm, hdiv⟩ := Nat.exists_prime_and_dvd hord
  let : Fact m.Prime := ⟨hm⟩
  let k := addOrderOf θ / m
  have hprime : addOrderOf (k • θ) = m := addOrderOf_nsmul_addOrderOf_sub hfin.addOrderOf_pos.ne' hdiv
  have hnonzero : k • θ ≠ 0 := by
    intro hz
    rw [hz, addOrderOf_zero] at hprime
    exact hm.ne_one hprime.symm
  have hkill : m • (k • θ) = 0 := by
    rw [← hprime]
    exact addOrderOf_nsmul_eq_zero (k • θ)
  apply (primeTorsionCharacterDetection T A L (hdet m hm) (k • θ) hnonzero hkill).trans
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hzero
  exact (Finset.mem_filter.mp hi).2 (by rw [map_nsmul, hzero, smul_zero])

#print axioms integerRowCharacter_apply
#print axioms residueCircleMap_injective
#print axioms residueCircleMap_surjective_on_torsion
#print axioms residueCircleMap_dot
#print axioms primeTorsionCharacterDetection
#print axioms finiteOrderCharacterDetection

end CriticalEmbedding.Coefficients.Continuation
