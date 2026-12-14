import CriticalEmbedding.Convergence.NativeHarmonicSelectedPrice
import CriticalEmbedding.Feedback.PurchasedGramClocks

/-!
# Annular prices of ordered physical Gram rows

The two orders of a mixed product need opposite choices of the operand
carrying the selected letter. A partner pays the higher radial weight
only when its own coefficient can account for the entire output.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M κ : Type*} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Pos" => {t : ℝ // 0 < t}

/-- Only occupied slots pay for a higher moment. The two quadratures
may have different supports and use their own zero germs. -/
theorem native_harmonic_occupied_clocks
    {count N : ℕ} {ell : Pos} {U Z : Set X} {R : ℝ}
    (F : PurchasedClocks n count) (a : Option (Fin count) → ℝ)
    (full : Bool) (labels : Option (Fin count) → κ →₀ ℤ) (l : κ) (k : ℤ) (pos : 0 < R)
    (ordinary : PurchasedClockJets N ell U Z F a)
    (occupied : ∀ i, labels i l ≠ 0 → (full = true ∨ labels i l = k ∨ labels i l = -k) →
      let re := fun z ↦ (F z i).1
      let im := fun z ↦ (F z i).2
      ∀ z ∈ Z, z ∈ tsupport re ∪ tsupport im →
        ForcingJet N ell U {z} re (a i/R) ∧ ForcingJet N ell U {z} im (a i/R)) :
    (∀ i, 0 ≤ a i) ∧ PurchasedClockJets N ell U Z F
      (nativeHarmonicOperandTable full labels l k a R) := by
  refine ⟨fun i ↦ (ordinary i).1.budget.2.1,?_⟩
  intro i
  constructor
  · exact ForcingJet.native_harmonic_operand (N:=N) (ordinary i).1 full (labels i) l k pos
      (fun live hit z hz used ↦ (occupied i live hit z hz (Or.inl used)).1)
  · exact ForcingJet.native_harmonic_operand (N:=N) (ordinary i).2 full (labels i) l k pos
      (fun live hit z hz used ↦ (occupied i live hit z hz (Or.inr used)).2)

variable {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
  {pc : WeightCarrierTable C}
  (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
  (kc : LiftedWeightCarriers pc (κ →₀ ℤ))

/-- For the two mixed orientations use the first weight as the main
operand in both. In the fourth-order self product charge the second
weight on the left and its partner on the right. -/
theorem native_harmonic_ordered_price
    (N : ℕ) {a a' : Option (Fin A.count) → ℝ} {b b' : Option (Fin B.count) → ℝ}
    {c c' : Option (Fin C.count) → ℝ} {m : κ →₀ ℤ} (i : Fin 3) (l : κ) (k : ℤ)
    {R : ℝ} (pos : 0 < R) (live : m l ≠ 0) (sign : m l = k ∨ m l = -k)
    (ha : ∀ j, 0 ≤ a j) (ha' : ∀ j, 0 ≤ a' j)
    (hb : 1 ≤ i.val → ∀ j, 0 ≤ b j) (hb' : 1 ≤ i.val → ∀ j, 0 ≤ b' j)
    (hc : 2 ≤ i.val → ∀ j, 0 ≤ c j) (hc' : 2 ≤ i.val → ∀ j, 0 ≤ c' j) :
    purchasedOrderedPrice ka kb kc N
      (nativeHarmonicOperandTable true ka.slotLabel l k a R)
      (nativeHarmonicOperandTable (decide (1 ≤ i.val)) ka.slotLabel l k a' R)
      (nativeHarmonicOperandTable (decide (2 ≤ i.val)) kb.slotLabel l k b R)
      (nativeHarmonicOperandTable false kb.slotLabel l k b' R)
      (nativeHarmonicOperandTable false kc.slotLabel l k c R)
      (nativeHarmonicOperandTable false kc.slotLabel l k c' R) m i ≤
        purchasedOrderedPrice ka kb kc N a a' b b' c c' m i/R := by
  fin_cases i
  · exact native_integer_gram_operands ka ka N l k true false (Or.inl rfl) live sign pos ha ha'
  · have ab := native_integer_gram_operands ka kb N l k true false (Or.inl rfl) live sign pos ha (hb' le_rfl)
    have ba := native_integer_gram_operands kb ka N l k false true (Or.inr rfl) live sign pos (hb le_rfl) ha'
    exact (add_le_add ab ba).trans_eq (add_div _ _ _).symm
  · have ac := native_integer_gram_operands ka kc N l k true false (Or.inl rfl) live sign pos ha (hc' le_rfl)
    have ca := native_integer_gram_operands kc ka N l k false true (Or.inr rfl) live sign pos (hc le_rfl) ha'
    have bb := native_integer_gram_operands kb kb N l k true false (Or.inl rfl) live sign pos
      (hb (by decide)) (hb' (by decide))
    have mixed := (add_le_add ac ca).trans_eq (add_div _ _ _).symm
    exact (add_le_add mixed bb).trans_eq (add_div _ _ _).symm

private theorem native_harmonic_reader_nonneg
    (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (reader : V →L[ℝ] W) :
    0 ≤ ‖reader‖ := norm_nonneg reader

/-- The two signed ordered estimates use the same mask, transition and
stress map. Their sum pays that common factor once. -/
theorem native_harmonic_fold_of_ordered
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ)
    {a a' u u' : Option (Fin A.count) → ℝ} {b b' v v' : Option (Fin B.count) → ℝ}
    {c c' w w' : Option (Fin C.count) → ℝ} {m : κ →₀ ℤ} {i : Fin 3}
    {R T P : ℝ} (ht : 0 ≤ T) (hp : 0 ≤ P)
    (plus : purchasedOrderedPrice ka kb kc N u u' v v' w w' m i ≤
      purchasedOrderedPrice ka kb kc N a a' b b' c c' m i/R)
    (minus : purchasedOrderedPrice ka kb kc N u u' v v' w w' (-m) i ≤
      purchasedOrderedPrice ka kb kc N a a' b b' c c' (-m) i/R) :
    purchasedFoldedPrice ka kb kc j N u u' v v' w w' m i T P ≤
      purchasedFoldedPrice ka kb kc j N a a' b b' c c' m i T P/R := by
  have transition : 0 ≤ forcingTransitionPrice T N := by
    unfold forcingTransitionPrice
    refine Finset.sum_nonneg ?_
    intro k _
    unfold packetTransportPrice
    positivity
  have stress := @native_harmonic_reader_nonneg (ChartForm X) (StrongDual ℝ S)
    (ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := StrongDual ℝ X))
    (ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := X) (F := StrongDual ℝ X))
    (ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := S) (F := ℝ))
    (ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := S) (F := ℝ))
    (integerFeedbackStressRead j)
  simp only [purchasedFoldedPrice,mul_div_assoc,add_div]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add plus minus) transition) stress)
    (mul_nonneg (by positivity) hp)

/-- The signed pair retains its original mask, Jacobian and stress
reader. Both signs use the very same list of charged slots. -/
theorem native_harmonic_folded_price
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ)
    {a a' : Option (Fin A.count) → ℝ} {b b' : Option (Fin B.count) → ℝ}
    {c c' : Option (Fin C.count) → ℝ} {m : κ →₀ ℤ} (i : Fin 3) (l : κ)
    {R T P : ℝ} (pos : 0 < R) (live : m l ≠ 0) (ht : 0 ≤ T) (hp : 0 ≤ P)
    (ha : ∀ j, 0 ≤ a j) (ha' : ∀ j, 0 ≤ a' j)
    (hb : 1 ≤ i.val → ∀ j, 0 ≤ b j) (hb' : 1 ≤ i.val → ∀ j, 0 ≤ b' j)
    (hc : 2 ≤ i.val → ∀ j, 0 ≤ c j) (hc' : 2 ≤ i.val → ∀ j, 0 ≤ c' j) :
    purchasedFoldedPrice ka kb kc j N
      (nativeHarmonicOperandTable true ka.slotLabel l (m l) a R)
      (nativeHarmonicOperandTable (decide (1 ≤ i.val)) ka.slotLabel l (m l) a' R)
      (nativeHarmonicOperandTable (decide (2 ≤ i.val)) kb.slotLabel l (m l) b R)
      (nativeHarmonicOperandTable false kb.slotLabel l (m l) b' R)
      (nativeHarmonicOperandTable false kc.slotLabel l (m l) c R)
      (nativeHarmonicOperandTable false kc.slotLabel l (m l) c' R) m i T P ≤
        purchasedFoldedPrice ka kb kc j N a a' b b' c c' m i T P/R := by
  have active : (-m) l ≠ 0 := by rw [Finsupp.neg_apply]; exact neg_ne_zero.mpr live
  have plus := native_harmonic_ordered_price ka kb kc N i l (m l) pos live (Or.inl rfl)
    ha ha' hb hb' hc hc'
  have minus := native_harmonic_ordered_price ka kb kc N i l (m l) pos active (Or.inr (by rw [Finsupp.neg_apply]))
    ha ha' hb hb' hc hc'
  exact native_harmonic_fold_of_ordered ka kb kc j N ht hp plus minus

#print axioms native_harmonic_fold_of_ordered
#print axioms native_harmonic_occupied_clocks
#print axioms native_harmonic_ordered_price
#print axioms native_harmonic_folded_price

/-- An annulus on the solving chart is observed through the original
transition. The signed rows use the same mask as the unweighted pair,
and their common upper bound is the old folded price divided by the
one radial factor. -/
theorem native_harmonic_ordered_rows
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (e ob : OpenPartialHomeomorph M X)
    (m : κ →₀ ℤ) (i : Fin 3) (l : κ) (live : m l ≠ 0) (mask : X → ℝ)
    (F F' : PurchasedClocks n A.count) (G G' : PurchasedClocks n B.count)
    (H H' : PurchasedClocks n C.count)
    {N : ℕ} {ell : Pos} (one : (ell:ℝ) ≤ 1) {U Ω Z : Set X}
    (openU : IsOpen U) (openΩ : IsOpen Ω) (inside : Z ⊆ Ω)
    (a a' : Option (Fin A.count) → ℝ) (b b' : Option (Fin B.count) → ℝ)
    (c c' : Option (Fin C.count) → ℝ) {T P R : ℝ} (pos : 0 < R) (ht : 0 ≤ T)
    (cutoff : ForcingJet N ell Ω Z mask P) :
    let φ := (ob : M → X) ∘ (e.symm : X → M)
    let fee := purchasedFoldedPrice ka kb kc j N a a' b b' c c' m i T P
    let rows := purchasedOrderedRows ka kb kc j e ob m i mask F F' G G' H H'
    ContDiffOn ℝ ∞ φ Ω → MapsTo φ Ω U →
    (∀ z ∈ Z, ∀ d, 1 ≤ d → d ≤ N+1 → ‖iteratedFDeriv ℝ d φ z‖ ≤ T^d) →
    ((∀ t, 0 ≤ a t) ∧ PurchasedClockJets N ell U (φ '' Z) F
      (nativeHarmonicOperandTable true ka.slotLabel l (m l) a R)) →
    ((∀ t, 0 ≤ a' t) ∧ PurchasedClockJets N ell U (φ '' Z) F'
      (nativeHarmonicOperandTable (decide (1 ≤ i.val)) ka.slotLabel l (m l) a' R)) →
    (1 ≤ i.val → (∀ t, 0 ≤ b t) ∧ PurchasedClockJets N ell U (φ '' Z) G
      (nativeHarmonicOperandTable (decide (2 ≤ i.val)) kb.slotLabel l (m l) b R)) →
    (1 ≤ i.val → (∀ t, 0 ≤ b' t) ∧ PurchasedClockJets N ell U (φ '' Z) G'
      (nativeHarmonicOperandTable false kb.slotLabel l (m l) b' R)) →
    (2 ≤ i.val → (∀ t, 0 ≤ c t) ∧ PurchasedClockJets N ell U (φ '' Z) H
      (nativeHarmonicOperandTable false kc.slotLabel l (m l) c R)) →
    (2 ≤ i.val → (∀ t, 0 ≤ c' t) ∧ PurchasedClockJets N ell U (φ '' Z) H'
      (nativeHarmonicOperandTable false kc.slotLabel l (m l) c' R)) →
    0 ≤ fee ∧ (∀ y ∉ tsupport mask, rows.1 y = 0 ∧ rows.2 y = 0) ∧
      IntegerReturnInput Ω Z (tsupport mask) (ell:ℝ) N (fee/R) rows := by
  intro φ fee rows reg maps transition fa fa' gb gb' hc hc'
  have charged := purchased_ordered_rows_jet ka kb kc j e ob m i mask F F' G G' H H'
    one openU openΩ inside
    (nativeHarmonicOperandTable true ka.slotLabel l (m l) a R)
    (nativeHarmonicOperandTable (decide (1 ≤ i.val)) ka.slotLabel l (m l) a' R)
    (nativeHarmonicOperandTable (decide (2 ≤ i.val)) kb.slotLabel l (m l) b R)
    (nativeHarmonicOperandTable false kb.slotLabel l (m l) b' R)
    (nativeHarmonicOperandTable false kc.slotLabel l (m l) c R)
    (nativeHarmonicOperandTable false kc.slotLabel l (m l) c' R)
    T P ht cutoff reg maps transition fa.2 fa'.2
    (fun h ↦ (gb h).2) (fun h ↦ (gb' h).2) (fun h ↦ (hc h).2) (fun h ↦ (hc' h).2)
  have bound := native_harmonic_folded_price ka kb kc j N i l pos live ht cutoff.budget.2.1
    fa.1 fa'.1 (fun h ↦ (gb h).1) (fun h ↦ (gb' h).1) (fun h ↦ (hc h).1) (fun h ↦ (hc' h).1)
  have paid : 0 ≤ fee/R := charged.1.budget.2.1.trans bound
  have nonneg : 0 ≤ fee := by simpa only [zero_mul] using (le_div_iff₀ pos).mp paid
  have off (y : X) (hy : y ∉ tsupport mask) : rows.1 y = 0 ∧ rows.2 y = 0 := by
    have zero : mask y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp only [rows,purchasedOrderedRows,zero,zero_smul,and_self]
  exact ⟨nonneg,off,charged.1.smooth,charged.2.smooth,fun y _ hy ↦ off y hy,
    fun d hd z hz ↦ ⟨(charged.1.budget.2.2 d hd z hz).trans bound,
      (charged.2.budget.2.2 d hd z hz).trans bound⟩⟩

#print axioms native_harmonic_ordered_rows

end CriticalEmbedding.Convergence
end
