import CriticalEmbedding.Coefficients.FundedRestrictedRelations

/-!
# Original held slots for the funded complex prefix

Reserve labels are fixed in the original unrelated scalar family, before
any deletion is specified. We enumerate the surviving special positions
and surviving reserve first, and then every other surviving ordinary
position. The three lists account for the entire held inventory.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FundedPrefixInventory

open Function Set Matrix ComplexPrefix PhysicalPrefix MaterialDirection FundedRestricted
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.MasterGroup
  CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.FundedGraph
  CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.SharpBaseline
  CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section Lists

variable {W : Type*} [Fintype W] {q r : ℕ}

/-- The physical slot of every unrelated square. A deletion is always a
set of original held positions, including any changed funded positions. -/
def ordinary (slot : W ↪ Fin q) : Finset (Fin q) := Finset.univ.map slot

def reserved (slot : W ↪ Fin q) (reserve : Fin r ↪ W) : Finset (Fin q) :=
  Finset.univ.map (reserve.trans slot)

def specials (slot : W ↪ Fin q) (erased : Finset (Fin q)) : Finset (Fin q) :=
  (Finset.univ \ ordinary slot) \ erased

def isolates (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) : Finset (Fin q) :=
  reserved slot reserve \ erased

def remaining (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) : Finset (Fin q) :=
  (ordinary slot \ reserved slot reserve) \ erased

theorem reserved_subset (slot : W ↪ Fin q) (reserve : Fin r ↪ W) :
    reserved slot reserve ⊆ ordinary slot := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
  exact Finset.mem_map.mpr ⟨reserve i,Finset.mem_univ _,rfl⟩

theorem specials_not_ordinary (slot : W ↪ Fin q) (erased : Finset (Fin q)) {j : Fin q}
    (hj : j ∈ specials slot erased) : j ∉ ordinary slot :=
  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2

theorem isolates_reserved (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) {j : Fin q}
    (hj : j ∈ isolates slot reserve erased) : ∃ i, slot (reserve i) = j := by
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hj).1
  exact ⟨i,hi⟩

theorem remaining_ordinary (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) {j : Fin q}
    (hj : j ∈ remaining slot reserve erased) : ∃ i, slot i = j := by
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1
  exact ⟨i,hi⟩

theorem specials_isolates_disjoint (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) :
    Disjoint (specials slot erased) (isolates slot reserve erased) := by
  apply Finset.disjoint_left.mpr
  intro j hj h
  exact specials_not_ordinary slot erased hj (reserved_subset slot reserve (Finset.mem_sdiff.mp h).1)

theorem initial_remaining_disjoint (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) :
    Disjoint (specials slot erased ∪ isolates slot reserve erased) (remaining slot reserve erased) := by
  apply Finset.disjoint_left.mpr
  intro j hj hm
  obtain ⟨ho,hn⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1
  rcases Finset.mem_union.mp hj with hs | hr
  · exact specials_not_ordinary slot erased hs ho
  · exact hn (Finset.mem_sdiff.mp hr).1

theorem union_survivors (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) :
    (specials slot erased ∪ isolates slot reserve erased) ∪ remaining slot reserve erased = Finset.univ \ erased := by
  ext j
  by_cases ho : j ∈ ordinary slot <;> by_cases hr : j ∈ reserved slot reserve <;>
    simp [specials,isolates,remaining,ho,hr]

/-- The reserve is counted in the initial block alone. The append has
exactly as many rows as the genuine remaining ordinary list. -/
theorem exact_inventory (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) :
    ((specials slot erased).card + (isolates slot reserve erased).card) +
      (remaining slot reserve erased).card + erased.card = q := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ erased)
  rw [← union_survivors slot reserve erased,Finset.card_union_of_disjoint (initial_remaining_disjoint slot reserve erased),
    Finset.card_union_of_disjoint (specials_isolates_disjoint slot reserve erased)] at h
  simpa only [Finset.card_univ,Fintype.card_fin] using h

theorem surviving_reserve_count (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) :
    r ≤ (isolates slot reserve erased).card + erased.card := by
  have h : (reserved slot reserve).card ≤ (isolates slot reserve erased).card + erased.card :=
    Finset.card_le_card_sdiff_add_card
  simpa only [reserved,Finset.card_map,Finset.card_univ,Fintype.card_fin] using h

theorem surviving_reserve_le (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) :
    (isolates slot reserve erased).card ≤ r := by
  have h := Finset.card_le_card (Finset.sdiff_subset (s := reserved slot reserve) (t := erased))
  simpa only [isolates,reserved,Finset.card_map,Finset.card_univ,Fintype.card_fin] using h

def ordered (s : Finset (Fin q)) : Fin s.card ↪ Fin q := (s.orderEmbOfFin rfl).toEmbedding

theorem ordered_mem (s : Finset (Fin q)) (j : Fin s.card) : ordered s j ∈ s :=
  s.orderEmbOfFin_mem rfl j

theorem ordered_surjects (s : Finset (Fin q)) {j : Fin q} (hj : j ∈ s) :
    ∃ i, ordered s i = j := by
  change j ∈ Set.range (s.orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  exact hj

/-- Recover the genuine raw labels, not an independently numbered
surrogate. Each selected row index retains its original table slot. -/
def liftLabels {V : Type*} (slot : V ↪ Fin q) (s : Finset (Fin q))
    (hs : ∀ j ∈ s, ∃ i, slot i = j) : Fin s.card ↪ V where
  toFun j := (hs _ (ordered_mem s j)).choose
  inj' := by
    intro i j he
    apply (ordered s).injective
    exact (hs _ (ordered_mem s i)).choose_spec.symm.trans
      ((congrArg slot he).trans (hs _ (ordered_mem s j)).choose_spec)

theorem liftLabels_slot {V : Type*} (slot : V ↪ Fin q) (s : Finset (Fin q))
    (hs : ∀ j ∈ s, ∃ i, slot i = j) (i : Fin s.card) :
    slot (liftLabels slot s hs i) = ordered s i := (hs _ (ordered_mem s i)).choose_spec

def reserveIndices (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) :
    Fin (isolates slot reserve erased).card ↪ Fin r :=
  liftLabels (reserve.trans slot) _ (fun _ h => isolates_reserved slot reserve erased h)

def reserveNames (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) :
    Fin (isolates slot reserve erased).card ↪ W := (reserveIndices slot reserve erased).trans reserve

def remainingNames (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) :
    Fin (remaining slot reserve erased).card ↪ W :=
  liftLabels slot _ (fun _ h => remaining_ordinary slot reserve erased h)

theorem reserveNames_slot (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (i : Fin (isolates slot reserve erased).card) :
    slot (reserveNames slot reserve erased i) = ordered (isolates slot reserve erased) i :=
  liftLabels_slot (reserve.trans slot) _ _ i

theorem remainingNames_slot (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (i : Fin (remaining slot reserve erased).card) :
    slot (remainingNames slot reserve erased i) = ordered (remaining slot reserve erased) i :=
  liftLabels_slot slot _ _ i

theorem remainingNames_ne_reserveNames (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (i : Fin (remaining slot reserve erased).card) (j : Fin (isolates slot reserve erased).card) :
    remainingNames slot reserve erased i ≠ reserveNames slot reserve erased j := by
  intro hh
  have he := congrArg slot hh
  rw [remainingNames_slot,reserveNames_slot] at he
  have hi := ordered_mem (remaining slot reserve erased) i
  have hj := ordered_mem (isolates slot reserve erased) j
  rw [he] at hi
  exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2 (Finset.mem_sdiff.mp hj).1

def appendSlots {V : Type*} {a b : ℕ} (f : Fin a ↪ V) (g : Fin b ↪ V)
    (hs : ∀ i j, f i ≠ g j) : Fin (a+b) ↪ V :=
  finSumFinEquiv.symm.toEmbedding.trans
    ⟨Sum.elim f g,by
      rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (f.injective he)
      · exact (hs i j he).elim
      · exact (hs j i he.symm).elim
      · exact congrArg Sum.inr (g.injective he)⟩

theorem appendSlots_left {V : Type*} {a b : ℕ} (f : Fin a ↪ V) (g : Fin b ↪ V)
    (hs : ∀ i j, f i ≠ g j) (i : Fin a) :
    appendSlots f g hs (finSumFinEquiv (.inl i)) = f i := by
  change Sum.elim f g (finSumFinEquiv.symm (finSumFinEquiv (.inl i))) = _
  simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

theorem appendSlots_right {V : Type*} {a b : ℕ} (f : Fin a ↪ V) (g : Fin b ↪ V)
    (hs : ∀ i j, f i ≠ g j) (i : Fin b) :
    appendSlots f g hs (finSumFinEquiv (.inr i)) = g i := by
  change Sum.elim f g (finSumFinEquiv.symm (finSumFinEquiv (.inr i))) = _
  simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

theorem ordered_disjoint {a b : Finset (Fin q)} (h : Disjoint a b) (i : Fin a.card) (j : Fin b.card) :
    ordered a i ≠ ordered b j := by
  intro he
  have hj := ordered_mem b j
  rw [← he] at hj
  exact Finset.disjoint_left.mp h (ordered_mem a i) hj

def initial (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) :
    Fin ((specials slot erased).card+(isolates slot reserve erased).card) ↪ Fin q :=
  appendSlots (ordered _) (ordered _) (ordered_disjoint (specials_isolates_disjoint slot reserve erased))

theorem initial_left (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (i : Fin (specials slot erased).card) :
    initial slot reserve erased (finSumFinEquiv (.inl i)) = ordered (specials slot erased) i :=
  appendSlots_left _ _ _ i

theorem initial_right (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (i : Fin (isolates slot reserve erased).card) :
    initial slot reserve erased (finSumFinEquiv (.inr i)) = slot (reserveNames slot reserve erased i) :=
  (appendSlots_right _ _ _ i).trans (reserveNames_slot slot reserve erased i).symm

theorem initial_paid (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (i : Fin ((specials slot erased).card+(isolates slot reserve erased).card)) :
    initial slot reserve erased i ∉ ordinary slot ∨ ∃ j, initial slot reserve erased i = slot (reserve j) := by
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective i
  cases u with
  | inl j =>
    rw [initial_left]
    exact Or.inl (specials_not_ordinary slot erased (ordered_mem (specials slot erased) j))
  | inr j => exact Or.inr ⟨reserveIndices slot reserve erased j,initial_right slot reserve erased j⟩

end Lists

section Original

variable {q r n v a : ℕ} {W : Type*} [Fintype W]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

private theorem twice_le_succ_of_reserve {n s a : ℕ} (h : 80*(1+s+2*a)≤n) : 2*a≤n+1 := by
  omega

/-- A single reserve of the required cardinality can be fixed on one
absolute tail, before any point, mark, perturbation, or erased list. -/
theorem exists_full_reserve :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ hn : 0<n, ∀ {W : Type*} [Fintype W] {q : ℕ},
      q=(n-1).choose 2 → (Fin q ≃ FullPositions n hn W) →
      Nonempty (Fin (2*n*(Nat.sqrt n+1)) ↪ W) := by
  obtain ⟨n₀,h₀⟩ := inertiaSquareRootReserve 7000024
  refine ⟨n₀,?_⟩
  intro n hn₀ hn W _ q hq name
  let S := Nat.sqrt n+1
  have hs := h₀ n hn₀ (7000024*S) le_rfl
  have hsmall : 2*(7000024*S) ≤ n+1 := twice_le_succ_of_reserve hs
  have hprod : 2*(7000024*n*S) ≤ (n+1)*n := by
    calc
      _ = (2*(7000024*S))*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hsmall
  have hfloor : 7000024*n*S ≤ (n+1).choose 2 := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel]
    omega
  have hname := released_ordinary hn hq name
  simp only [ordinarySlots,Finset.card_map,Finset.card_univ] at hname
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  change 2*n*S ≤ Fintype.card W
  change (n+1).choose 2 ≤ Fintype.card W+7000022*n*S at hname
  have hsplit : 7000024*n*S = 7000022*n*S+2*n*S := by ring
  omega

theorem one_two_inventory (hn : 2 ≤ n) (hq : q=(n-1).choose 2)
    (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) :
    let rows := (specials slot erased).card+(isolates slot reserve erased).card+(remaining slot reserve erased).card
    slots (n-1) = rows+erased.card+(n-1) ∧ slots (n-2) = rows+erased.card := by
  have h := exact_inventory slot reserve erased
  obtain ⟨h₁,h₂⟩ := slots_one_two hn
  dsimp only
  omega

/-- On the original numbered funded table the actual concatenation is
accepted by the elected integer graph window. Its input is the original
reserve, shared across all erasures. -/
theorem physical_initial_integer_bound (hn : 9 ≤ n) (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ i j, l i j ≠ 0) (hr : ∀ i j, r i j ≠ 0)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (erased : Finset (Fin q)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n (show 0<n by omega)) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n (show 0<n by omega) W)
    (P : Matrix (Fin n) (Fin v) ℂ) (T : Matrix (Fin a) (Fin n) ℂ) (ha : n-2 ≤ a) (hT : T.rank=a)
    (hwin : ∀ g : SparseStarMenu n v (6000000000+2) (extendedDegree (oldDegree n)+1),
      ∀ a₁ ≥ n-2, ∀ A : Matrix (Fin a₁) (Fin n) ℂ, A.rank=a₁ →
        sampledGraphNullity g.val (A*P) ≤ 16*((extendedDegree (oldDegree n)+1)+1)) :
    let layout := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)
    let rows := fundedSquares layout enabled c name
    let live := initial (ordinarySlot name) reserve erased
    Module.finrank ℂ (Matrix.of (restrictedInitial T (materialRows P (namedDecode e rows live)))).transpose.mulVecLin.ker ≤
      16*((extendedDegree (oldDegree n)+1)+1) :=
  funded_initial_integer_bound (L := 2) hn e l r hl hr reserve le_rfl enabled c hc name _
    (initial_paid (ordinarySlot name) reserve erased) P T ha hT hwin

end Original

section AffineReserve

open Manifold MeasureTheory

variable {q p n : ℕ} {W J E H M : Type*} [Fintype W] [Fintype J] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- The fixed full reserve, after deleting each admissible physical
list, excludes low-rank forms everywhere at a single original affine
parameter. Reserve labels embed into the raw scalar family, independent
of how many of the deleted positions belonged to either master. -/
theorem ae_physical_reserve (C : ℕ) (slot : W ↪ Fin q) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (rawLabel : W ↪ J) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A J) (f₀ : J → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (hn : max 36 (4*C+4) ≤ n) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (c : A.centers) (erased : Finset (Fin q)),
      erased.card ≤ C*(Nat.sqrt n+1) → ∀ x ∈ (extChartAt I (c : M)).target,
      Reserve (Nat.sqrt n+1)
        (fun i => (affineMaterialReadings A coords f₀ b c (t,x)
          (rawLabel (reserveNames slot reserve erased i))).2) := by
  let D := {erased : Finset (Fin q) // erased.card ≤ C*(Nat.sqrt n+1)}
  let number (d : D) := (isolates slot reserve d.val).card
  let live (d : D) : Fin (number d) ↪ J := (reserveNames slot reserve d.val).trans rawLabel
  have hinv (d : D) : 2*n*(Nat.sqrt n+1) ≤ number d+C*(Nat.sqrt n+1) :=
    (surviving_reserve_count slot reserve d.val).trans (Nat.add_le_add_left d.property _)
  filter_upwards [ae_affine_isolate_reserve A coords f₀ hf b number live hn hinv] with t ht
  intro c erased h x hx
  exact ht c ⟨erased,h⟩ x hx

end AffineReserve

end CriticalEmbedding.Coefficients.FundedPrefixInventory
