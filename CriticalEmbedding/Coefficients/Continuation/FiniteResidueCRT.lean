module

public import CriticalEmbedding.Coefficients.Continuation.ResidueLattice
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

/-! Simultaneous integral realization of prescribed finite residue arrays
in the numerical direction neighborhoods at manuscript lines 1140–1165. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set

/-- Combine the prescribed coordinate residues into one integral class modulo the
product. Every representative of that class realizes all the given arrays. -/
theorem finiteCoprimeResidueLift {P ι : Type*} [Fintype P] (m : P → ℕ)
    (hpos : ∀ p, 0 < m p) (hcop : Pairwise fun p q => (m p).Coprime (m q))
    (residue : (p : P) → ι → ZMod (m p)) :
    ∃ r : ι → ℤ, ∀ a : ι → ℤ,
      (∀ i, a i ≡ r i [ZMOD ((∏ p, m p : ℕ) : ℤ)]) →
      ∀ p i, (a i : ZMod (m p)) = residue p i := by
  classical
  let crt (i : ι) := Nat.chineseRemainderOfFinset (fun p => (residue p i).val) m
    Finset.univ (fun p _ => (hpos p).ne') (fun _ _ _ _ hpq => hcop hpq)
  let r (i : ι) : ℤ := (crt i).val
  refine ⟨r, ?_⟩
  intro a hclass p i
  let : NeZero (m p) := ⟨(hpos p).ne'⟩
  have hd : m p ∣ ∏ t, m t := Finset.dvd_prod_of_mem m (Finset.mem_univ p)
  have hd' : (m p : ℤ) ∣ ((∏ t, m t : ℕ) : ℤ) := by exact_mod_cast hd
  have ha : (a i : ZMod (m p)) = (r i : ZMod (m p)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr ((hclass i).of_dvd hd')
  have hn : ((crt i).val : ZMod (m p)) = ((residue p i).val : ZMod (m p)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((crt i).property p (Finset.mem_univ p))
  exact ha.trans (by simpa only [r, Int.cast_natCast] using hn.trans (ZMod.natCast_zmod_val _))

/-- For each sufficiently large common scale the same integer array realizes all
the finite residue data and approximates the entire real array. -/
theorem finiteCoprimeResiduesAtAllLargeScales {P ι : Type*} [Fintype P] [Fintype ι]
    (m : P → ℕ) (hpos : ∀ p, 0 < m p)
    (hcop : Pairwise fun p q => (m p).Coprime (m q))
    (residue : (p : P) → ι → ZMod (m p)) (v : ι → ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N ∧ ∃ a : ι → ℤ,
      (∀ p i, (a i : ZMod (m p)) = residue p i) ∧ ‖scaledIntegerVector a N - v‖ < η := by
  obtain ⟨r, hr⟩ := finiteCoprimeResidueLift m hpos hcop residue
  let M : ℕ := ∏ p, m p
  have hM : 0 < M := Finset.prod_pos (fun p _ => hpos p)
  obtain ⟨N₀, h⟩ := residueLatticeAtAllLargeScales (M : ℤ) (by exact_mod_cast hM) r v η hη
  refine ⟨N₀, ?_⟩
  intro N hN
  obtain ⟨hn, hm, hdist⟩ := h N hN
  exact ⟨hn, residueRound (M : ℤ) r v N, hr _ hm, hdist⟩

/-- The prime-indexed version also places the actual integer array in the open
cone and its rescaling in the prescribed real neighborhood. The modulus set
and the coordinate type may be empty. -/
theorem finitePrimeResiduesInOpenCone {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (residue : (p : S) → ι → ZMod p.val) (v : ι → ℝ) (U V : Set (ι → ℝ))
    (hU : IsOpen U) (hvU : v ∈ U) (hV : IsOpen V) (hvV : v ∈ V)
    (hcone : ∀ t : ℝ, 0 < t → ∀ w ∈ U, t • w ∈ U) (Nmin : ℕ) :
    ∃ N > Nmin, ∃ a : ι → ℤ, (∀ (p : S) i, (a i : ZMod p.val) = residue p i) ∧
      scaledIntegerVector a N ∈ V ∧ (fun i => (a i : ℝ)) ∈ U := by
  classical
  let m : S → ℕ := Subtype.val
  have hpos (p : S) : 0 < m p := (hprime p.val p.property).pos
  have hcop : Pairwise fun p q : S => (m p).Coprime (m q) := by
    intro p q hne
    exact (Nat.coprime_primes (hprime p.val p.property) (hprime q.val q.property)).mpr
      (fun h => hne (Subtype.ext h))
  obtain ⟨r, hr⟩ := finiteCoprimeResidueLift m hpos hcop residue
  let M : ℕ := ∏ p, m p
  have hM : 0 < M := Finset.prod_pos (fun p _ => hpos p)
  obtain ⟨N, hN, a, hclass, hV', hU'⟩ :=
    residueLatticeInOpenCone (M : ℤ) (by exact_mod_cast hM) r v U V hU hvU hV hvV hcone Nmin
  exact ⟨N, hN, a, hr a hclass, hV', hU'⟩

#print axioms finiteCoprimeResidueLift
#print axioms finiteCoprimeResiduesAtAllLargeScales
#print axioms finitePrimeResiduesInOpenCone

end CriticalEmbedding.Coefficients.Continuation
