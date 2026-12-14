import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry

/-! A common price book can be selected even when each test reads the
entire execution. The first unavoidable stage has a prefix which excludes
all earlier tests on every admissible continuation of that prefix. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence
open scoped NNReal

/-- The four weights of the iteration are charged before the transfer
blocks and the terminal amplitude are chosen. -/
structure SpatialGridPriceBook where
  primaryK : ℕ → ℝ≥0
  primaryFee : ℕ → ℝ≥0
  inverse : ℕ → Fin 3 → MixedInverseRates
  kernel : ℕ → Fin 3 → MaterialGridKernelCosts
  seed : ℕ → NativeGridSeedCosts

/-- Only the entry at r is prescribed. Other stages still supply the
actual executed prefix, so they cannot be erased from the failure. -/
def SpatialGridPriceBook.AgreesAt (plan quote : SpatialGridPriceBook) (r : ℕ) : Prop :=
  plan.primaryK r = quote.primaryK r ∧ plan.primaryFee r = quote.primaryFee r ∧
  plan.inverse r = quote.inverse r ∧ plan.kernel r = quote.kernel r ∧ plan.seed r = quote.seed r

/-- All five entries at k come from the same offer. -/
private def funded_book (offers : ℕ → SpatialGridPriceBook) : SpatialGridPriceBook :=
  ⟨fun k ↦ (offers k).primaryK k, fun k ↦ (offers k).primaryFee k,
    fun k ↦ (offers k).inverse k, fun k ↦ (offers k).kernel k, fun k ↦ (offers k).seed k⟩

/-- Initial value for the empty prefix. No entry is used as an estimate. -/
private def funded_start : SpatialGridPriceBook :=
  let rate := ForcingSeedRate.fixed 1
  let unit : {t : ℝ // 0 < t} := ⟨1,zero_lt_one⟩
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ ⟨1,1,1,1,1,1,1,unit,1⟩,
    fun _ _ ↦ ⟨1,1,1⟩, fun _ ↦ ⟨fun _ ↦ rate,rate,rate,fun _ ↦ rate,
      fun _ ↦ 1,fun _ ↦ unit,fun _ ↦ 1,fun _ ↦ 1⟩⟩

/-- The prefix is fixed before the quote. The remaining tail may still
depend on the quote, and is included in the complete executing book. -/
def SpatialGridPriceBook.BlockedPrefix (bad : SpatialGridPriceBook → ℕ → Prop) : Prop :=
  ∃ r : ℕ, ∃ past : SpatialGridPriceBook, ∀ offer : SpatialGridPriceBook,
    ∃ plan : SpatialGridPriceBook, (∀ k < r, plan.AgreesAt past k) ∧
      plan.AgreesAt offer r ∧ bad plan r

namespace SpatialGridPriceBook

theorem AgreesAt.refl (plan : SpatialGridPriceBook) (r : ℕ) : plan.AgreesAt plan r :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem AgreesAt.trans {a b c : SpatialGridPriceBook} {r : ℕ}
    (left : a.AgreesAt b r) (right : b.AgreesAt c r) : a.AgreesAt c r :=
  ⟨left.1.trans right.1,left.2.1.trans right.2.1,left.2.2.1.trans right.2.2.1,
    left.2.2.2.1.trans right.2.2.2.1,left.2.2.2.2.trans right.2.2.2.2⟩

/-- A tariff restriction is local to its stage. A failure test is free
to inspect the whole book, including the unexecuted tail. -/
def LocalTariff (allowed : ℕ → SpatialGridPriceBook → Prop) : Prop :=
  ∀ i a b, AgreesAt a b i → allowed i a → allowed i b

/-- Earlier tests are ruled out even on other admissible books with
the same entries through the tested stage. At the obstruction, all five
entries of the quote must be retained on a single admissible book. -/
def FirstBlockedPrefix (allowed : ℕ → SpatialGridPriceBook → Prop)
    (bad : SpatialGridPriceBook → ℕ → Prop) : Prop :=
  ∃ r : ℕ, ∃ past : SpatialGridPriceBook, (∀ i, allowed i past) ∧
    (∀ i < r, ∀ plan : SpatialGridPriceBook, (∀ j, allowed j plan) →
      (∀ k ≤ i, plan.AgreesAt past k) → ¬ bad plan i) ∧
    ∀ offer : SpatialGridPriceBook, allowed r offer →
      ∃ plan : SpatialGridPriceBook, (∀ j, allowed j plan) ∧
        (∀ k < r, plan.AgreesAt past k) ∧ plan.AgreesAt offer r ∧ bad plan r

end SpatialGridPriceBook

/-- Choose at each stage a quote excluding that stage on all admissible
continuations, whenever one exists. A failure of the diagonal execution
ensures that this choice must be impossible somewhere. Take the first
such index, before asking for any quote at that index. -/
theorem funded_first_blocked_prefix (allowed : ℕ → SpatialGridPriceBook → Prop)
    (locality : SpatialGridPriceBook.LocalTariff allowed)
    (available : ∀ i, ∃ plan, allowed i plan)
    (bad : SpatialGridPriceBook → ℕ → Prop)
    (every : ∀ plan : SpatialGridPriceBook, (∀ i, allowed i plan) → ∃ i, bad plan i) :
    SpatialGridPriceBook.FirstBlockedPrefix allowed bad := by
  classical
  let miss (i : ℕ) (past offer : SpatialGridPriceBook) :=
    ∃ plan : SpatialGridPriceBook, (∀ j, allowed j plan) ∧
      (∀ k < i, plan.AgreesAt past k) ∧ plan.AgreesAt offer i ∧ bad plan i
  let forced (i : ℕ) (past : SpatialGridPriceBook) :=
    ∀ offer : SpatialGridPriceBook, allowed i offer → miss i past offer
  have step (i : ℕ) (past : SpatialGridPriceBook) :
      ∃ offer, allowed i offer ∧ (¬ forced i past → ¬ miss i past offer) := by
    by_cases stuck : forced i past
    · obtain ⟨offer,ok⟩ := available i
      exact ⟨offer,ok,fun free ↦ (free stuck).elim⟩
    obtain ⟨offer,noHit⟩ := not_forall.mp stuck
    have ok : allowed i offer := by
      by_contra denied
      exact noHit (fun good ↦ (denied good).elim)
    exact ⟨offer,ok,fun _ hit ↦ noHit (fun _ ↦ hit)⟩
  choose nextOffer spec using step
  let advance (i : ℕ) (past : SpatialGridPriceBook) :=
    funded_book (fun k ↦ if k < i then past else nextOffer i past)
  let chain : ℕ → SpatialGridPriceBook :=
    Nat.rec (motive:=fun _ ↦ SpatialGridPriceBook) funded_start advance
  let past := funded_book (fun i ↦ nextOffer i (chain i))
  have matchAt (i : ℕ) : past.AgreesAt (nextOffer i (chain i)) i :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  have ok (i : ℕ) : allowed i past :=
    locality i (nextOffer i (chain i)) past ⟨rfl,rfl,rfl,rfl,rfl⟩ (spec i (chain i)).1
  have before (i : ℕ) : ∀ k < i, past.AgreesAt (chain i) k := by
    induction i with
    | zero => exact fun k h ↦ (Nat.not_lt_zero k h).elim
    | succ i ih =>
      intro k hk
      change past.AgreesAt (advance i (chain i)) k
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt | eq
      · simpa only [advance,funded_book,SpatialGridPriceBook.AgreesAt,if_pos lt] using ih k lt
      · subst k
        simpa only [advance,funded_book,SpatialGridPriceBook.AgreesAt,if_neg (Nat.lt_irrefl i)]
          using matchAt i
  have stuck : ∃ i, forced i (chain i) := by
    obtain ⟨i,hit⟩ := every past ok
    refine ⟨i,?_⟩
    by_contra free
    exact (spec i (chain i)).2 free ⟨past,ok,before i,matchAt i,hit⟩
  let r := Nat.find stuck
  have first : forced r (chain r) := Nat.find_spec stuck
  refine ⟨r,past,ok,?_,?_⟩
  · intro i hi plan accepts through hit
    have free : ¬ forced i (chain i) := Nat.find_min stuck hi
    exact (spec i (chain i)).2 free
      ⟨plan,accepts,fun k hk ↦ (through k hk.le).trans (before i k hk),
        (through i le_rfl).trans (matchAt i),hit⟩
  · intro offer admissible
    obtain ⟨plan,accepts,prior,same,hit⟩ := first offer admissible
    refine ⟨plan,accepts,?_,same,hit⟩
    intro k hk
    obtain ⟨k₁,k₂,k₃,k₄,k₅⟩ := before r k hk
    exact (prior k hk).trans ⟨k₁.symm,k₂.symm,k₃.symm,k₄.symm,k₅.symm⟩

/-- The unrestricted selection still records the safe prefix. -/
theorem funded_safe_prefix (bad : SpatialGridPriceBook → ℕ → Prop)
    (every : ∀ plan : SpatialGridPriceBook, ∃ r, bad plan r) :
    ∃ r : ℕ, ∃ past : SpatialGridPriceBook,
      (∀ i < r, ∀ plan : SpatialGridPriceBook, (∀ k ≤ i, plan.AgreesAt past k) → ¬ bad plan i) ∧
      ∀ offer : SpatialGridPriceBook, ∃ plan : SpatialGridPriceBook,
        (∀ k < r, plan.AgreesAt past k) ∧ plan.AgreesAt offer r ∧ bad plan r := by
  obtain ⟨r,past,_,safe,blocked⟩ := funded_first_blocked_prefix (fun _ _ ↦ True)
    (fun _ _ _ _ ok ↦ ok) (fun _ ↦ ⟨funded_start,trivial⟩) bad (fun plan _ ↦ every plan)
  refine ⟨r,past,fun i hi plan ↦ safe i hi plan (fun _ ↦ trivial),?_⟩
  intro offer
  obtain ⟨plan,_,prior,same,hit⟩ := blocked offer trivial
  exact ⟨plan,prior,same,hit⟩

theorem funded_blocked_prefix (bad : SpatialGridPriceBook → ℕ → Prop)
    (every : ∀ plan : SpatialGridPriceBook, ∃ r, bad plan r) :
    SpatialGridPriceBook.BlockedPrefix bad := by
  obtain ⟨r,past,_,blocked⟩ := funded_safe_prefix bad every
  exact ⟨r,past,blocked⟩

/-- A fixed schedule admitting failures for every threshold vector
has one stage that fails at arbitrarily small positive thresholds. -/
theorem funded_recurs (bad : ℕ → ℝ → Prop)
    (every : ∀ limit : ℕ → ℝ, (∀ r, 0 < limit r) → ∃ r, bad r (limit r)) :
    ∃ r, ∀ t : ℝ, 0 < t → bad r t := by
  classical
  by_contra no
  have avoidStage (r : ℕ) : ∃ t : ℝ, 0 < t ∧ ¬ bad r t := by
    have miss : ¬ ∀ t : ℝ, 0 < t → bad r t := fun ok ↦ no ⟨r,ok⟩
    obtain ⟨t,ht⟩ := not_forall.mp miss
    have pos : 0 < t := by
      by_contra hn
      exact ht (fun h ↦ (hn h).elim)
    exact ⟨t,pos,fun h ↦ ht (fun _ ↦ h)⟩
  choose limit pos reject using avoidStage
  obtain ⟨r,hr⟩ := every limit pos
  exact reject r hr


#print axioms SpatialGridPriceBook
#print axioms SpatialGridPriceBook.AgreesAt
#print axioms SpatialGridPriceBook.AgreesAt.refl
#print axioms SpatialGridPriceBook.AgreesAt.trans
#print axioms SpatialGridPriceBook.BlockedPrefix
#print axioms SpatialGridPriceBook.LocalTariff
#print axioms SpatialGridPriceBook.FirstBlockedPrefix
#print axioms funded_first_blocked_prefix
#print axioms funded_safe_prefix
#print axioms funded_blocked_prefix
#print axioms funded_recurs

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
