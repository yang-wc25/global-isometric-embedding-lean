import CriticalEmbedding.Convergence.NativeHarmonicGramPrice

/-!
# Radial prices on resonances of a selected letter

An annulus may reduce only a few of the local velocity prices.
The estimate uses the reduced price in a single slot of every resonant
ordered pair. In particular a contraction with two reduced prices only
needs one factor of decay.
-/

noncomputable section
open Set Filter Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Correction.Phase1

variable {n : ℕ} {M κ : Type*} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

private theorem native_resonance_selected {I : Type*} [Fintype I] (N : ℕ)
    (k : I → κ →₀ ℤ) (a b u v : I → ℝ) (m : κ →₀ ℤ) (R : ℝ)
    (left : ∀ i, 0 ≤ u i ∧ u i ≤ a i) (right : ∀ j, 0 ≤ v j ∧ v j ≤ b j)
    (cover : ∀ i j, k i-k j=m ∨ k i+k j=m → u i ≤ a i/R ∨ v j ≤ b j/R) :
    forcingResonancePrice N k u v m ≤ forcingResonancePrice N k a b m/R := by
  unfold forcingResonancePrice
  rw [Finset.sum_div]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [Finset.sum_div]
  refine Finset.sum_le_sum ?_
  intro j _
  have cost (hit : k i-k j=m ∨ k i+k j=m) : u i*v j ≤ a i*b j/R := by
    rcases cover i j hit with h|h
    · exact (mul_le_mul h (right j).2 (right j).1 ((left i).1.trans h)).trans_eq
        (div_mul_eq_mul_div _ _ _)
    · exact (mul_le_mul (left i).2 h (right j).1 ((left i).1.trans (left i).2)).trans_eq
        (mul_div_assoc _ _ _).symm
  have term (x : κ →₀ ℤ) (active : x = m → k i-k j=m ∨ k i+k j=m) :
      (if x=m then (2:ℝ)^N*u i*v j else 0) ≤ (if x=m then (2:ℝ)^N*a i*b j else 0)/R := by
    by_cases h : x=m
    · simp only [if_pos h]
      rw [mul_assoc,mul_assoc ((2:ℝ)^N) (a i),mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (cost (active h)) (by positivity)
    · simp only [if_neg h,zero_div,le_refl]
  rw [add_div]
  exact add_le_add (term _ Or.inl) (term _ Or.inr)

variable {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
  (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
  (N : ℕ) {a u : Option (Fin A.count) → ℝ} {b v : Option (Fin B.count) → ℝ}
  {m : κ →₀ ℤ} {R : ℝ}

/-- Only a resonant ordered pair needs a paid operand. The two unused
halves of the disjoint tables have identically zero price. -/
theorem native_integer_gram_selected
    (left : ∀ i, 0 ≤ u i ∧ u i ≤ a i) (right : ∀ j, 0 ≤ v j ∧ v j ≤ b j)
    (cover : ∀ i j, ka.slotLabel i-kb.slotLabel j=m ∨ ka.slotLabel i+kb.slotLabel j=m →
      u i ≤ a i/R ∨ v j ≤ b j/R) :
    integerGramSourcePrice ka kb N u v m ≤ integerGramSourcePrice ka kb N a b m/R := by
  unfold integerGramSourcePrice
  apply native_resonance_selected
  · rintro (i|i)
    · exact left i
    · exact ⟨le_rfl,le_rfl⟩
  · rintro (j|j)
    · exact ⟨le_rfl,le_rfl⟩
    · exact right j
  · rintro (i|i) (j|j) hit
    · exact Or.inr (zero_div R).ge
    · exact cover i j hit
    · exact Or.inl (zero_div R).ge
    · exact Or.inl (zero_div R).ge

/-- A nonzero coefficient of the output forces that same letter in at
least one of the two input slots, including signed differences. -/
theorem native_integer_gram_at_letter
    (l : κ) (live : m l ≠ 0)
    (left : ∀ i, 0 ≤ u i ∧ u i ≤ a i) (right : ∀ j, 0 ≤ v j ∧ v j ≤ b j)
    (paidLeft : ∀ i, ka.slotLabel i l ≠ 0 → u i ≤ a i/R)
    (paidRight : ∀ j, kb.slotLabel j l ≠ 0 → v j ≤ b j/R) :
    integerGramSourcePrice ka kb N u v m ≤ integerGramSourcePrice ka kb N a b m/R := by
  apply native_integer_gram_selected ka kb N left right
  intro i j resonance
  by_cases hi : ka.slotLabel i l = 0
  · right
    apply paidRight
    intro hj
    apply live
    rcases resonance with h|h
    · rw [← h,Finsupp.sub_apply,hi,hj,sub_zero]
    · rw [← h,Finsupp.add_apply,hi,hj,add_zero]
  · exact Or.inl (paidLeft i hi)

/-- Unrelated letters keep the ordinary price. Even on a charged
letter, the ordinary price suffices on annuli of radius below one. -/
def nativeHarmonicLetterPrice (label : κ →₀ ℤ) (l : κ) (A R : ℝ) : ℝ :=
  if label l = 0 then A else min A (A/R)

/-- The higher weight is only needed on the occupied portion of this
letter's actual support. Elsewhere all derivatives vanish on a germ. -/
theorem ForcingJet.native_harmonic_letter
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ell : {t : ℝ // 0 < t}} {U Z : Set (E n)} {f : E n → V} {fee : ℝ}
    (ordinary : ForcingJet N ell U Z f fee) (label : κ →₀ ℤ) (l : κ) (pos : 0 < R)
    (charged : label l ≠ 0 → ∀ z ∈ Z, z ∈ tsupport f → ForcingJet N ell U {z} f (fee/R)) :
    ForcingJet N ell U Z f (nativeHarmonicLetterPrice label l fee R) := by
  unfold nativeHarmonicLetterPrice
  by_cases free : label l = 0
  · rw [if_pos free]
    exact ordinary
  rw [if_neg free]
  have nonneg := div_nonneg ordinary.budget.2.1 pos.le
  refine ⟨ordinary.smooth,ordinary.budget.1,le_min ordinary.budget.2.1 nonneg,?_⟩
  intro k hk z hz
  refine le_min (ordinary.budget.2.2 k hk z hz) ?_
  by_cases hit : z ∈ tsupport f
  · exact (charged free z hz hit).budget.2.2 k hk z (mem_singleton z)
  · have off : f =ᶠ[𝓝 z] (fun _ ↦ (0 : V)) := notMem_tsupport_iff_eventuallyEq.mp hit
    rw [(off.iteratedFDeriv ℝ k).eq_of_nhds]
    have zero : ForcingJet N ell U Z (fun _ ↦ (0 : V)) 0 := ForcingJet.zero
    exact (zero.budget.2.2 k hk z hz).trans nonneg

/-- Price the two occupied tables at one common letter. A resonance
containing that letter necessarily includes a charged operand. -/
theorem native_integer_gram_letter_price
    (l : κ) (live : m l ≠ 0) (pos : 0 < R) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    integerGramSourcePrice ka kb N
      (fun i ↦ nativeHarmonicLetterPrice (ka.slotLabel i) l (a i) R)
      (fun j ↦ nativeHarmonicLetterPrice (kb.slotLabel j) l (b j) R) m ≤
        integerGramSourcePrice ka kb N a b m/R := by
  have bounds (label : κ →₀ ℤ) (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ nativeHarmonicLetterPrice label l t R ∧ nativeHarmonicLetterPrice label l t R ≤ t := by
    unfold nativeHarmonicLetterPrice
    split
    · exact ⟨ht,le_rfl⟩
    · exact ⟨le_min ht (div_nonneg ht pos.le),min_le_left _ _⟩
  refine native_integer_gram_at_letter ka kb N l live
    (fun i ↦ bounds _ _ (ha i)) (fun j ↦ bounds _ _ (hb j)) ?_ ?_
  · intro i paid
    rw [nativeHarmonicLetterPrice,if_neg paid]
    exact min_le_right _ _
  · intro j paid
    rw [nativeHarmonicLetterPrice,if_neg paid]
    exact min_le_right _ _

/-- Charge one operand whenever the letter is present. In the other
operand its coefficient must equal the signed output coefficient to
be needed when the first one is absent. -/
def nativeHarmonicOperandPrice (full : Bool) (label : κ →₀ ℤ) (l : κ) (k : ℤ) (fee R : ℝ) : ℝ :=
  if full = true ∨ label l = k ∨ label l = -k then nativeHarmonicLetterPrice label l fee R
  else fee

def nativeHarmonicOperandTable {I : Type*} (full : Bool) (labels : I → κ →₀ ℤ)
    (l : κ) (k : ℤ) (fees : I → ℝ) (R : ℝ) (i : I) : ℝ :=
  nativeHarmonicOperandPrice full (labels i) l k (fees i) R

theorem ForcingJet.native_harmonic_operand
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ell : {t : ℝ // 0 < t}} {U Z : Set (E n)} {f : E n → V} {fee : ℝ}
    (ordinary : ForcingJet N ell U Z f fee) (full : Bool) (label : κ →₀ ℤ) (l : κ) (k : ℤ)
    (pos : 0 < R)
    (paid : label l ≠ 0 → (full = true ∨ label l = k ∨ label l = -k) →
      ∀ z ∈ Z, z ∈ tsupport f → ForcingJet N ell U {z} f (fee/R)) :
    ForcingJet N ell U Z f (nativeHarmonicOperandPrice full label l k fee R) := by
  unfold nativeHarmonicOperandPrice
  split
  · rename_i h
    exact ForcingJet.native_harmonic_letter (N:=N) ordinary label l pos (fun live ↦ paid live h)
  · exact ordinary

/-- The same table works for both signs. It charges a lower order
partner only on slots whose coefficient could account for the entire
selected letter without any contribution from the other slot. -/
theorem native_integer_gram_operands
    (l : κ) (k : ℤ) (fullLeft fullRight : Bool) (full : fullLeft = true ∨ fullRight = true)
    (live : m l ≠ 0) (sign : m l = k ∨ m l = -k)
    (pos : 0 < R) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    integerGramSourcePrice ka kb N
      (nativeHarmonicOperandTable fullLeft ka.slotLabel l k a R)
      (nativeHarmonicOperandTable fullRight kb.slotLabel l k b R) m ≤
        integerGramSourcePrice ka kb N a b m/R := by
  have bounds (side : Bool) (label : κ →₀ ℤ) (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ nativeHarmonicOperandPrice side label l k t R ∧
      nativeHarmonicOperandPrice side label l k t R ≤ t := by
    unfold nativeHarmonicOperandPrice nativeHarmonicLetterPrice
    split_ifs
    all_goals first | exact ⟨ht,le_rfl⟩ | exact ⟨le_min ht (div_nonneg ht pos.le),min_le_left _ _⟩
  have cut (side : Bool) (label : κ →₀ ℤ) (t : ℝ) (hit : label l ≠ 0)
      (selected : side = true ∨ label l = k ∨ label l = -k) :
      nativeHarmonicOperandPrice side label l k t R ≤ t/R := by
    rw [nativeHarmonicOperandPrice,if_pos selected,nativeHarmonicLetterPrice,if_neg hit]
    exact min_le_right _ _
  refine native_integer_gram_selected ka kb N
    (fun i ↦ bounds fullLeft (ka.slotLabel i) _ (ha i))
    (fun j ↦ bounds fullRight (kb.slotLabel j) _ (hb j)) ?_
  intro i j resonance
  have relation : ka.slotLabel i l-kb.slotLabel j l=m l ∨ ka.slotLabel i l+kb.slotLabel j l=m l := by
    rcases resonance with h|h
    · left
      rw [← h,Finsupp.sub_apply]
    · right
      rw [← h,Finsupp.add_apply]
  rcases full with h|h
  · by_cases hi : ka.slotLabel i l = 0
    · exact Or.inr (cut fullRight (kb.slotLabel j) _ (by omega) (Or.inr (by omega)))
    · exact Or.inl (cut fullLeft (ka.slotLabel i) _ hi (Or.inl h))
  · by_cases hj : kb.slotLabel j l = 0
    · exact Or.inl (cut fullLeft (ka.slotLabel i) _ (by omega) (Or.inr (by omega)))
    · exact Or.inr (cut fullRight (kb.slotLabel j) _ hj (Or.inl h))

#print axioms ForcingJet.native_harmonic_operand
#print axioms native_integer_gram_operands

#print axioms ForcingJet.native_harmonic_letter
#print axioms native_integer_gram_letter_price
#print axioms native_integer_gram_selected
#print axioms native_integer_gram_at_letter

end CriticalEmbedding.Convergence
end
