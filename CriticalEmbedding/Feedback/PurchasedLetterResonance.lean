import CriticalEmbedding.Feedback.PurchasedGramClocks

/-!
# Inheritance of a moment at a surviving letter

A sum or difference that contains the requested letter must have a
parent containing it. Each contributing ordered pair therefore pays
that letter's moment at least once. The mean still pays the ordinary
price. Only a single common spatial center is used in a given estimate.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Installation.FirstJetClass Installation.PolarGap Correction.Phase1
open Installation.NativeAccelerationJets CriticalEmbedding.Phase1 Correction.IntegerCarriers

variable {n : ℕ} {M κ : Type*} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Label" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

def purchasedLetterDivisor (l : κ) (r : ℝ) (p : ℕ) (m : Label) : ℝ :=
  if m l = 0 then 1 else max 1 (r^p)

theorem purchased_letter_divisor_one (l : κ) (r : ℝ) (p : ℕ) (m : Label) :
    1 ≤ purchasedLetterDivisor l r p m := by
  unfold purchasedLetterDivisor
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem purchased_letter_divisor_neg (l : κ) (r : ℝ) (p : ℕ) (m : Label) :
    purchasedLetterDivisor l r p (-m) = purchasedLetterDivisor l r p m := by
  simp only [purchasedLetterDivisor,Finsupp.neg_apply,neg_eq_zero]

/-- The same implication handles both signed selections, including a
collision at which the product contributes to both entries. -/
theorem purchased_letter_parent (l : κ) (r : ℝ) (p : ℕ) (a b m : Label)
    (resonance : a-b = m ∨ a+b = m) :
    purchasedLetterDivisor l r p m ≤ purchasedLetterDivisor l r p a * purchasedLetterDivisor l r p b := by
  have left := purchased_letter_divisor_one l r p a
  have right := purchased_letter_divisor_one l r p b
  by_cases hz : m l = 0
  · rw [show purchasedLetterDivisor l r p m = 1 from if_pos hz]
    exact one_le_mul_of_one_le_of_one_le left right
  have present : a l ≠ 0 ∨ b l ≠ 0 := by
    by_contra! gone
    apply hz
    rcases resonance with h | h
    · rw [← h,Finsupp.sub_apply,gone.1,gone.2,sub_zero]
    · rw [← h,Finsupp.add_apply,gone.1,gone.2,add_zero]
  rcases present with ha | hb
  · have eq : purchasedLetterDivisor l r p m = purchasedLetterDivisor l r p a := by
      simp only [purchasedLetterDivisor,if_neg hz,if_neg ha]
    rw [eq]
    exact le_mul_of_one_le_right (zero_le_one.trans left) right
  · have eq : purchasedLetterDivisor l r p m = purchasedLetterDivisor l r p b := by
      simp only [purchasedLetterDivisor,if_neg hz,if_neg hb]
    rw [eq]
    exact le_mul_of_one_le_left (zero_le_one.trans right) left

theorem purchased_letter_resonance {I : Type*} [Fintype I] (N : ℕ)
    (k : I → Label) (a b : I → ℝ) (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i)
    (l : κ) (r : ℝ) (p : ℕ) (m : Label) :
    let D₀ := purchasedLetterDivisor l r p
    forcingResonancePrice N k (fun i => a i/D₀ (k i)) (fun i => b i/D₀ (k i)) m ≤
      forcingResonancePrice N k a b m / D₀ m := by
  intro D₀
  have pos (s : Label) : 0 < D₀ s := zero_lt_one.trans_le (purchased_letter_divisor_one l r p s)
  unfold forcingResonancePrice
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have bound (h : k i-k j = m ∨ k i+k j = m) :
      (2:ℝ)^N*(a i/D₀ (k i))*(b j/D₀ (k j)) ≤ (2:ℝ)^N*a i*b j/D₀ m := by
    rw [← mul_div_assoc,div_mul_div_comm]
    exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by positivity) (na i)) (nb j))
      (pos m) (purchased_letter_parent l r p (k i) (k j) m h)
  rw [add_div]
  apply add_le_add
  · by_cases h : k i - k j = m
    · simpa only [if_pos h] using bound (Or.inl h)
    · simp only [if_neg h,zero_div,le_rfl]
  · by_cases h : k i + k j = m
    · simpa only [if_pos h] using bound (Or.inr h)
    · simp only [if_neg h,zero_div,le_rfl]

variable {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
  {pc : WeightCarrierTable C}
  (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
  (kc : LiftedWeightCarriers pc (κ →₀ ℤ))

def purchasedLetterFee (a : Option (Fin A.count) → ℝ) (l : κ) (r : ℝ) (p : ℕ)
    (s : Option (Fin A.count)) : ℝ :=
  a s/purchasedLetterDivisor l r p (ka.slotLabel s)

theorem purchased_letter_mean (a : Option (Fin A.count) → ℝ) (l : κ) (r : ℝ) (p : ℕ) :
    purchasedLetterFee ka a l r p none = a none := by
  simp [purchasedLetterFee,purchasedLetterDivisor,LiftedWeightCarriers.slotLabel]

theorem purchased_letter_gram (N : ℕ) (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ)
    (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i) (l : κ) (r : ℝ) (p : ℕ) (m : Label) :
    integerGramSourcePrice ka kb N (purchasedLetterFee ka a l r p) (purchasedLetterFee kb b l r p) m ≤
      integerGramSourcePrice ka kb N a b m / purchasedLetterDivisor l r p m := by
  let I := Option (Fin A.count) ⊕ Option (Fin B.count)
  let L : I → ℝ := Sum.elim a (fun _ => 0)
  let R : I → ℝ := Sum.elim (fun _ => 0) b
  let D₀ := fun i => purchasedLetterDivisor l r p (jointVelocityLabels ka kb i)
  have left : ∀ i, 0 ≤ L i := by
    rintro (i | i)
    · exact na i
    · exact le_rfl
  have right : ∀ i, 0 ≤ R i := by
    rintro (i | i)
    · exact le_rfl
    · exact nb i
  have fst : (Sum.elim (purchasedLetterFee ka a l r p) (fun _ => 0) : I → ℝ) =
      fun i => L i/D₀ i := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (zero_div _).symm
  have snd : (Sum.elim (fun _ => 0) (purchasedLetterFee kb b l r p) : I → ℝ) =
      fun i => R i/D₀ i := by
    funext i
    cases i with
    | inl i => exact (zero_div _).symm
    | inr i => rfl
  unfold integerGramSourcePrice
  rw [fst,snd]
  exact purchased_letter_resonance N (jointVelocityLabels ka kb) L R left right l r p m


theorem purchased_letter_ordered (N : ℕ)
    (a a' : Option (Fin A.count) → ℝ) (b b' : Option (Fin B.count) → ℝ)
    (c c' : Option (Fin C.count) → ℝ) (l : κ) (r : ℝ) (p : ℕ) (m : Label) (i : Fin 3)
    (na : ∀ s, 0 ≤ a s) (na' : ∀ s, 0 ≤ a' s)
    (nb : 1 ≤ i.val → ∀ s, 0 ≤ b s) (nb' : 1 ≤ i.val → ∀ s, 0 ≤ b' s)
    (nc : 2 ≤ i.val → ∀ s, 0 ≤ c s) (nc' : 2 ≤ i.val → ∀ s, 0 ≤ c' s) :
    purchasedOrderedPrice ka kb kc N (purchasedLetterFee ka a l r p) (purchasedLetterFee ka a' l r p)
      (purchasedLetterFee kb b l r p) (purchasedLetterFee kb b' l r p)
      (purchasedLetterFee kc c l r p) (purchasedLetterFee kc c' l r p) m i ≤
      purchasedOrderedPrice ka kb kc N a a' b b' c c' m i / purchasedLetterDivisor l r p m := by
  fin_cases i
  · exact purchased_letter_gram ka ka N a a' na na' l r p m
  · have ab := purchased_letter_gram ka kb N a b' na (nb' le_rfl) l r p m
    have ba := purchased_letter_gram kb ka N b a' (nb le_rfl) na' l r p m
    have pair := add_le_add ab ba
    rw [← add_div] at pair
    exact pair
  · have ac := purchased_letter_gram ka kc N a c' na (nc' le_rfl) l r p m
    have ca := purchased_letter_gram kc ka N c a' (nc le_rfl) na' l r p m
    have bb := purchased_letter_gram kb kb N b b' (nb (by decide)) (nb' (by decide)) l r p m
    have pair := add_le_add ac ca
    rw [← add_div] at pair
    have all := add_le_add pair bb
    rw [← add_div] at all
    exact all

private abbrev purchasedLetterStressNorm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : Norm (ChartForm V →L[ℝ] StrongDual ℝ W) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ W)

attribute [local instance 2400] purchasedLetterStressNorm

theorem purchased_letter_folded_price (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ)
    (a a' : Option (Fin A.count) → ℝ) (b b' : Option (Fin B.count) → ℝ)
    (c c' : Option (Fin C.count) → ℝ) (l : κ) (r : ℝ) (p : ℕ) (m : Label) (i : Fin 3)
    (na : ∀ s, 0 ≤ a s) (na' : ∀ s, 0 ≤ a' s)
    (nb : 1 ≤ i.val → ∀ s, 0 ≤ b s) (nb' : 1 ≤ i.val → ∀ s, 0 ≤ b' s)
    (nc : 2 ≤ i.val → ∀ s, 0 ≤ c s) (nc' : 2 ≤ i.val → ∀ s, 0 ≤ c' s)
    (T P : ℝ) (nt : 0 ≤ T) (np : 0 ≤ P) :
    purchasedFoldedPrice ka kb kc j N (purchasedLetterFee ka a l r p) (purchasedLetterFee ka a' l r p)
      (purchasedLetterFee kb b l r p) (purchasedLetterFee kb b' l r p)
      (purchasedLetterFee kc c l r p) (purchasedLetterFee kc c' l r p) m i T P ≤
      purchasedFoldedPrice ka kb kc j N a a' b b' c c' m i T P / purchasedLetterDivisor l r p m := by
  have bound (s : Label) := purchased_letter_ordered ka kb kc N a a' b b' c c' l r p s i
    na na' nb nb' nc nc'
  have pair := add_le_add (bound m) (bound (-m))
  rw [purchased_letter_divisor_neg,← add_div] at pair
  have move : 0 ≤ forcingTransitionPrice T N := by
    unfold forcingTransitionPrice
    apply Finset.sum_nonneg
    intro k _
    unfold packetTransportPrice
    positivity
  have test : 0 ≤ ‖integerFeedbackStressRead j‖ :=
    ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead j)
  have weight : 0 ≤ (2:ℝ)^N*P := by positivity
  dsimp only [purchasedFoldedPrice]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left pair move) test) weight).trans_eq (by ring)

/-- These are the two actual clock jets at a common observer. The
moment is required only on parents where the target letter occurs.
The map to its owner, its native center and the width are fixed before
testing any pair of source slots. -/
def PurchasedLetterJets (N : ℕ) (ell : Pos) (U Z : Set X)
    (F : PurchasedClocks n A.count) (a : Option (Fin A.count) → ℝ)
    (l : κ) (p : ℕ) (owner : X → X) (center : X) (d₂ : Pos) : Prop :=
  PurchasedClockJets N ell U Z F a ∧
  ∀ s, ka.slotLabel s l ≠ 0 → ∀ r > (0:ℝ),
    (∀ x ∈ Z, r ≤ ‖(d₂:ℝ)⁻¹ • (owner x-center)‖) →
      ForcingJet N ell U Z (fun x => (F x s).1) (a s/r^p) ∧
      ForcingJet N ell U Z (fun x => (F x s).2) (a s/r^p)

theorem purchased_letter_table {N : ℕ} {ell : Pos} {U Z : Set X}
    {F : PurchasedClocks n A.count} {a : Option (Fin A.count) → ℝ}
    {l : κ} {p : ℕ} {owner : X → X} {center : X} {d₂ : Pos}
    (jets : PurchasedLetterJets ka N ell U Z F a l p owner center d₂)
    {r : ℝ} (hr : 0 < r) (far : ∀ x ∈ Z, r ≤ ‖(d₂:ℝ)⁻¹ • (owner x-center)‖) :
    PurchasedClockJets N ell U Z F (purchasedLetterFee ka a l r p) := by
  intro s
  by_cases absent : ka.slotLabel s l = 0
  · simpa only [purchasedLetterFee,purchasedLetterDivisor,if_pos absent,div_one] using jets.1 s
  rcases le_total 1 (r^p) with big | small
  · simpa only [purchasedLetterFee,purchasedLetterDivisor,if_neg absent,max_eq_right big] using
      jets.2 s absent r hr far
  simpa only [purchasedLetterFee,purchasedLetterDivisor,if_neg absent,max_eq_left small,div_one] using jets.1 s

/-- A radial bound bought on every open annulus holds on a closed
sampling annulus without changing the radius. Approach the requested
radius from below at a sample on its boundary. -/
theorem purchased_letter_closed_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {p : ℕ} {ell : Pos} {U Z : Set X} {f : X → V} {a r : ℝ}
    (op : IsOpen U) (inside : Z ⊆ U) (ordinary : ForcingJet N ell U U f a)
    {ρ : X → ℝ} (regular : ContinuousOn ρ U) (rp : 0 < r) (far : ∀ x ∈ Z, r ≤ ρ x)
    (annular : ∀ t > (0:ℝ), ∀ O : Set X, IsOpen O → O ⊆ U → (∀ x ∈ O, t ≤ ρ x) →
      ForcingJet N ell O O f (a/t^p)) : ForcingJet N ell U Z f (a/r^p) := by
  refine ⟨ordinary.smooth,ordinary.budget.1,div_nonneg ordinary.budget.2.1 (pow_nonneg rp.le _),?_⟩
  intro k hk z hz
  have tends : Tendsto (fun t : ℝ => a/t^p) (𝓝[<] r) (𝓝 (a/r^p)) :=
    (show ContinuousAt (fun t : ℝ => a/t^p) r from
      continuousAt_const.div (continuousAt_id.pow p) (pow_ne_zero _ rp.ne')).continuousWithinAt
  apply ge_of_tendsto tends
  have positive : ∀ᶠ t : ℝ in 𝓝[<] r, 0 < t :=
    (show ∀ᶠ t : ℝ in 𝓝 r, 0 < t from lt_mem_nhds rp).filter_mono nhdsWithin_le_nhds
  have less : ∀ᶠ t : ℝ in 𝓝[<] r, t < r := self_mem_nhdsWithin
  filter_upwards [positive,less] with t ht htr
  let O := {x | x ∈ U ∧ t < ρ x}
  have opened : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have mem := op.mem_nhds hy.1
    exact Filter.inter_mem mem ((regular.continuousAt mem) (Ioi_mem_nhds hy.2))
  have hit : z ∈ O := ⟨inside hz,htr.trans_le (far z hz)⟩
  exact (annular t ht O opened (fun _ h => h.1) (fun _ h => h.2.le)).budget.2.2 k hk z hit

/-- Apply the moment in the original owner's coordinates. All six
ordered parents use this very same map and center. The output is a
pair of jets for the original signed cutoff, with both Jacobians. -/
theorem purchased_letter_rows (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (e ob : OpenPartialHomeomorph M X) (m : Label) (i : Fin 3) (mask : X → ℝ)
    (F F' : PurchasedClocks n A.count) (G G' : PurchasedClocks n B.count)
    (H H' : PurchasedClocks n C.count)
    {N : ℕ} {ell : Pos} (one : (ell:ℝ) ≤ 1) {U Ω Z : Set X}
    (openU : IsOpen U) (openΩ : IsOpen Ω) (inside : Z ⊆ Ω)
    (a a' : Option (Fin A.count) → ℝ) (b b' : Option (Fin B.count) → ℝ)
    (c c' : Option (Fin C.count) → ℝ) (T P : ℝ) (positive : 0 ≤ T)
    (cutoff : ForcingJet N ell Ω Z mask P)
    (l : κ) (p : ℕ) (owner : X → X) (center : X) (d₂ : Pos) (r : ℝ) (hr : 0 < r) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let seed := purchasedFoldedPrice ka kb kc j N a a' b b' c c' m i T P
    let rows := purchasedOrderedRows ka kb kc j e ob m i mask F F' G G' H H'
    let cost := seed / purchasedLetterDivisor l r p m
    ContDiffOn ℝ ∞ R Ω → MapsTo R Ω U →
    (∀ z ∈ Z, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ T^k) →
    (∀ z ∈ Z, r ≤ ‖(d₂:ℝ)⁻¹ • (owner (R z)-center)‖) →
    PurchasedLetterJets ka N ell U (R '' Z) F a l p owner center d₂ →
    PurchasedLetterJets ka N ell U (R '' Z) F' a' l p owner center d₂ →
    (1 ≤ i.val → PurchasedLetterJets kb N ell U (R '' Z) G b l p owner center d₂) →
    (1 ≤ i.val → PurchasedLetterJets kb N ell U (R '' Z) G' b' l p owner center d₂) →
    (2 ≤ i.val → PurchasedLetterJets kc N ell U (R '' Z) H c l p owner center d₂) →
    (2 ≤ i.val → PurchasedLetterJets kc N ell U (R '' Z) H' c' l p owner center d₂) →
    ForcingJet N ell Ω Z rows.1 cost ∧ ForcingJet N ell Ω Z rows.2 cost := by
  intro R seed rows cost reg maps move far fa fa' gb gb' hc hc'
  have samples : ∀ x ∈ R '' Z, r ≤ ‖(d₂:ℝ)⁻¹ • (owner x-center)‖ := by
    rintro _ ⟨z,hz,rfl⟩
    exact far z hz
  have bill := purchased_letter_folded_price ka kb kc j N a a' b b' c c' l r p m i
    (fun s => (fa.1 s).1.budget.2.1) (fun s => (fa'.1 s).1.budget.2.1)
    (fun h s => ((gb h).1 s).1.budget.2.1) (fun h s => ((gb' h).1 s).1.budget.2.1)
    (fun h s => ((hc h).1 s).1.budget.2.1) (fun h s => ((hc' h).1 s).1.budget.2.1)
    T P positive cutoff.budget.2.1
  have jet := purchased_ordered_rows_jet ka kb kc j e ob m i mask F F' G G' H H'
    one openU openΩ inside _ _ _ _ _ _ T P positive cutoff reg maps move
    (purchased_letter_table ka fa hr samples) (purchased_letter_table ka fa' hr samples)
    (fun h => purchased_letter_table kb (gb h) hr samples)
    (fun h => purchased_letter_table kb (gb' h) hr samples)
    (fun h => purchased_letter_table kc (hc h) hr samples)
    (fun h => purchased_letter_table kc (hc' h) hr samples)
  exact ⟨jet.1.increase bill,jet.2.increase bill⟩


/-- The actual primary has one slot per injected letter. Only that
slot needs the far estimate. In particular no condition is imposed
on the location of any other primary or on the mean. -/
theorem purchased_letter_primary (tag : Fin A.count → κ) (unique : Injective tag)
    (shape : ∀ s, ka.label s = Finsupp.single (tag s) 1)
    (s : Fin A.count) {N p : ℕ} {ell d₂ : Pos} {U Z : Set X} {center : X}
    (op : IsOpen U) (inside : Z ⊆ U) {F : PurchasedClocks n A.count} {a : Option (Fin A.count) → ℝ}
    (ordinary : PurchasedClockJets N ell U U F a)
    (weighted : ∀ r > (0:ℝ), ∀ O : Set X, IsOpen O → O ⊆ U →
      (∀ x ∈ O, r ≤ ‖(d₂:ℝ)⁻¹ • (x-center)‖) →
      ForcingJet N ell O O (fun x => (F x (some s)).1) (a (some s)/r^p) ∧
      ForcingJet N ell O O (fun x => (F x (some s)).2) (a (some s)/r^p)) :
    PurchasedLetterJets ka N ell U Z F a (tag s) p id center d₂ := by
  have lower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {f : X → V} {b : ℝ} (jet : ForcingJet N ell U U f b) : ForcingJet N ell U Z f b :=
    ⟨jet.smooth,jet.budget.1,jet.budget.2.1,fun k hk z hz => jet.budget.2.2 k hk z (inside hz)⟩
  refine ⟨fun i => ⟨lower (ordinary i).1,lower (ordinary i).2⟩,?_⟩
  intro i active r hr far
  have eq : i = some s := by
    cases i with
    | none => exact (active rfl).elim
    | some j =>
      change ka.label j (tag s) ≠ 0 at active
      rw [shape] at active
      by_cases yes : tag j = tag s
      · rw [unique yes]
      exact (active (by simp [Finsupp.single_apply,yes,Ne.symm yes])).elim
  subst i
  let ρ : X → ℝ := fun x => ‖(d₂:ℝ)⁻¹ • (x-center)‖
  have cont : ContinuousOn ρ U :=
    (continuous_const.smul (continuous_id.sub continuous_const)).norm.continuousOn
  exact ⟨purchased_letter_closed_jet op inside (ordinary (some s)).1 cont hr far
      (fun t positive O ho sub band => (weighted t positive O ho sub band).1),
    purchased_letter_closed_jet op inside (ordinary (some s)).2 cont hr far
      (fun t positive O ho sub band => (weighted t positive O ho sub band).2)⟩

/-- Use the same domain and outer body as the paid inverse. The
annular request changes only the set on which derivatives are read
and the upper bound, even when the observed source is zero. -/
theorem purchased_letter_input
    {rows : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)}
    {N : ℕ} {ell : Pos} {Ω Z K : Set X} {fee upper r : ℝ} {p : ℕ} {l : κ} {m : Label}
    (off : ∀ y ∈ Ω, y ∉ K → rows.1 y = 0 ∧ rows.2 y = 0)
    (marked : m l ≠ 0) (positive : 0 < r) (up : 0 < upper) (budget : fee ≤ upper)
    (pair : ForcingJet N ell Ω Z rows.1 (fee/purchasedLetterDivisor l r p m) ∧
      ForcingJet N ell Ω Z rows.2 (fee/purchasedLetterDivisor l r p m)) :
    0 < upper/r^p ∧ IntegerReturnInput Ω Z K ell N (upper/r^p) rows := by
  have hr := pow_pos positive p
  have bound : fee/purchasedLetterDivisor l r p m ≤ upper/r^p := by
    rw [show purchasedLetterDivisor l r p m = max 1 (r^p) from if_neg marked]
    exact (div_le_div_of_nonneg_right budget (zero_le_one.trans (le_max_left _ _))).trans
      (div_le_div_of_nonneg_left up.le hr (le_max_right _ _))
  exact ⟨div_pos up hr,pair.1.smooth,pair.2.smooth,off,fun k hk z hz =>
    ⟨(pair.1.budget.2.2 k hk z hz).trans bound,(pair.2.budget.2.2 k hk z hz).trans bound⟩⟩

#print axioms purchased_letter_primary
#print axioms purchased_letter_input

#print axioms purchased_letter_divisor_one
#print axioms purchased_letter_divisor_neg
#print axioms purchased_letter_parent
#print axioms purchased_letter_resonance
#print axioms purchased_letter_mean
#print axioms purchased_letter_gram
#print axioms purchased_letter_ordered
#print axioms purchased_letter_folded_price
#print axioms purchased_letter_table
#print axioms purchased_letter_closed_jet
#print axioms purchased_letter_rows

end CriticalEmbedding.Convergence
end
