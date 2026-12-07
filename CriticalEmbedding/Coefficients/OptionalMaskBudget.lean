import CriticalEmbedding.Coefficients.Continuation.AbsoluteScoreBudgets
import CriticalEmbedding.Coefficients.Continuation.OldPlaneInventory
import CriticalEmbedding.Coefficients.Continuation.PreselectedSiteCutoffs
import CriticalEmbedding.Incidence.Interfaces
import CriticalEmbedding.Incidence.SiteCost

/-! Actual turnoff products for the original optional lines. A marked
point disables its original star. A marked edge disables only its own line.
Distinct sites with a common point target are counted only once in the
star bill. The earlier flag buffers have their own disjoint family. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Continuation Incidence Function Set Filter Manifold
open scoped ContDiff BigOperators Classical Topology

variable {Site Point Line : Type*} [DecidableEq Point] [DecidableEq Line]

def siteTurnoff (star : Point → Finset Line) (tag : Site → Point ⊕ Line) (s : Site) : Finset Line :=
  Sum.elim star (fun l => {l}) (tag s)

def pointTurnoffNames (tag : Site → Point ⊕ Line) (t : Finset Site) : Finset Point :=
  t.biUnion (fun s => Sum.elim (fun p => {p}) (fun _ => ∅) (tag s))

private def singletonTurnoffs (tag : Site → Point ⊕ Line) (t : Finset Site) : Finset Line :=
  t.biUnion (fun s => Sum.elim (fun _ => ∅) (fun j => {j}) (tag s))

theorem pointTurnoffNames_mono (tag : Site → Point ⊕ Line) : Monotone (pointTurnoffNames tag) := by
  intro a b hab i hi
  obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨s, hab hs, h⟩

/-- Distinct point stars are charged once. The number of direct line
turnoffs is bounded by the number of sites, independently of graph size. -/
theorem old_lines_turnoff_card (star : Point → Finset Line) (tag : Site → Point ⊕ Line)
    (Δ : ℕ) (hdegree : ∀ p, (star p).card ≤ Δ) (t : Finset Site) :
    (t.biUnion (siteTurnoff star tag)).card ≤ (pointTurnoffNames tag t).card * Δ + t.card := by
  classical
  have hsub : t.biUnion (siteTurnoff star tag) ⊆
      (pointTurnoffNames tag t).biUnion star ∪ singletonTurnoffs tag t := by
    intro i hi
    obtain ⟨s, hs, hh⟩ := Finset.mem_biUnion.mp hi
    cases h : tag s with
    | inl p =>
      have hp : p ∈ pointTurnoffNames tag t := Finset.mem_biUnion.mpr ⟨s, hs, by simp [h]⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, by simpa [siteTurnoff, h] using hh⟩)
    | inr j =>
      apply Finset.mem_union_right _
      exact Finset.mem_biUnion.mpr ⟨s, hs, by simpa [siteTurnoff, h] using hh⟩
  have hd : (singletonTurnoffs tag t).card ≤ t.card := by
    have h := Finset.card_biUnion_le_card_mul t
      (fun s => Sum.elim (fun _ : Point => (∅ : Finset Line)) (fun j => {j}) (tag s)) 1
      (fun s _ => by cases tag s <;> simp)
    simpa only [singletonTurnoffs, Nat.mul_one] using h
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_biUnion_le_card_mul _ star Δ (fun p _ => hdegree p)) hd))

section ActualMasks

variable [Fintype Site] [Fintype Line] {M : Type*} [TopologicalSpace M]

/-- The flag selector and each affected donor selector vanish from the
multiplicative mask through their actual unit plateaus. -/
def oldOptionalMask (star : Point → Finset Line) (tag : Site → Point ⊕ Line)
    (flag : Line → M → ℝ) (switch : Site → M → ℝ) (i : Line) (x : M) : ℝ :=
  (1 - flag i x) * ∏ s ∈ (Finset.univ.filter fun s => i ∈ siteTurnoff star tag s),
    (1 - switch s x)

theorem oldOptionalMask_zero_at_flag (star : Point → Finset Line) (tag : Site → Point ⊕ Line)
    (flag : Line → M → ℝ) (switch : Site → M → ℝ) (i : Line) (x : M) (h : flag i x = 1) :
    oldOptionalMask star tag flag switch i x = 0 := by simp [oldOptionalMask, h]

theorem oldOptionalMask_zero_at_donor (star : Point → Finset Line) (tag : Site → Point ⊕ Line)
    (flag : Line → M → ℝ) (switch : Site → M → ℝ) (i : Line) (s : Site) (x : M)
    (hi : i ∈ siteTurnoff star tag s) (h : switch s x = 1) :
    oldOptionalMask star tag flag switch i x = 0 := by
  classical
  unfold oldOptionalMask
  rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hi⟩)
    (by rw [h, sub_self]), mul_zero]

theorem oldOptionalMask_changed_subset (star : Point → Finset Line) (tag : Site → Point ⊕ Line)
    (flag : Line → M → ℝ) (switch : Site → M → ℝ) (x : M) :
    (Finset.univ.filter fun i => oldOptionalMask star tag flag switch i x ≠ 1) ⊆
      activeSiteNames flag x ∪ (activeSiteNames switch x).biUnion (siteTurnoff star tag) := by
  classical
  intro i hi
  by_contra h
  have hflag : flag i x = 0 := by
    by_contra hne
    apply h
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_tsupport _ hne⟩)
  have hprod : (∏ s ∈ (Finset.univ.filter fun s => i ∈ siteTurnoff star tag s), (1 - switch s x)) = 1 := by
    apply Finset.prod_eq_one
    intro s hs
    have hswitch : switch s x = 0 := by
      by_contra hne
      apply h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_tsupport _ hne⟩, (Finset.mem_filter.mp hs).2⟩)
    simp [hswitch]
  exact (Finset.mem_filter.mp hi).2 (by simp [oldOptionalMask, hflag, hprod])

/-- The full transition set obeys the same bound as its closed-core
inventory. A disjoint flag family costs one extra line. -/
theorem oldOptionalMask_budget {Color : Type*} [Fintype Color]
    (star : Point → Finset Line) (tag : Site → Point ⊕ Line) (Δ : ℕ)
    (hdegree : ∀ p, (star p).card ≤ Δ)
    (K : Site → Set M) (F : Line → Set M) (color : Site → Color)
    (hcolor : ∀ s t, s ≠ t → color s = color t → Disjoint (K s) (K t))
    (hflag : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hpairs : ∀ x, (pointTurnoffNames tag (siteCoreNames K x)).card ≤ 2)
    (flag : Line → M → ℝ) (switch : Site → M → ℝ)
    (hs : ∀ t : Finset Site, (⋂ i ∈ t, K i) = ∅ → (⋂ i ∈ t, tsupport (switch i)) = ∅)
    (hf : ∀ t : Finset Line, (⋂ i ∈ t, F i) = ∅ → (⋂ i ∈ t, tsupport (flag i)) = ∅)
    (x : M) :
    (Finset.univ.filter fun i => oldOptionalMask star tag flag switch i x ≠ 1).card ≤
      1 + 2*Δ + Fintype.card Color := by
  have h1 := colored_site_tsupport_card_le F flag (fun _ => (0 : Fin 1))
    (fun i j hij _ => hflag i j hij) hf x
  have h2 := colored_site_tsupport_card_le K switch color hcolor hs x
  have hp := site_cost_le_of_core_cost K switch hs (fun t => (pointTurnoffNames tag t).card)
    (by intro a b h; exact Finset.card_le_card (pointTurnoffNames_mono tag h)) 2 hpairs x
  have h := (Finset.card_le_card (oldOptionalMask_changed_subset star tag flag switch x)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (old_lines_turnoff_card star tag Δ hdegree
      (activeSiteNames switch x)) _))
  have hstar := Nat.mul_le_mul_right Δ hp
  simp only [Fintype.card_fin] at h1
  omega

end ActualMasks

section SmoothMasks

variable [Fintype Site] [Fintype Line]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem oldOptionalMask_contMDiff (star : Point → Finset Line) (tag : Site → Point ⊕ Line)
    (flag : Line → M → ℝ) (switch : Site → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (flag i))
    (hs : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (switch s)) (i : Line) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (oldOptionalMask star tag flag switch i) := by
  have hone : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 : ℝ)) := contMDiff_const
  have hprod (t : Finset Site) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ∏ s ∈ t, (1 - switch s x)) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using hone
    | insert s t hst ih =>
      simpa only [Finset.prod_insert hst, Pi.mul_def, Pi.sub_def] using (hone.sub (hs s)).mul ih
  exact (hone.sub (hf i)).mul (hprod _)

theorem oldOptionalMask_range {X : Type*} (star : Point → Finset Line) (tag : Site → Point ⊕ Line)
    (flag : Line → X → ℝ) (switch : Site → X → ℝ)
    (hf : ∀ i, range (flag i) ⊆ Icc 0 1) (hs : ∀ s, range (switch s) ⊆ Icc 0 1)
    (i : Line) : range (oldOptionalMask star tag flag switch i) ⊆ Icc 0 1 := by
  rintro _ ⟨x, rfl⟩
  have hcomp {a : ℝ} (h : a ∈ Icc 0 1) : 1-a ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  have hmul {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a*b ∈ Icc 0 1 :=
    ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)⟩
  have hprod (t : Finset Site) : (∏ s ∈ t, (1-switch s x)) ∈ Icc (0:ℝ) 1 := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert s t hst ih =>
      rw [Finset.prod_insert hst]
      exact hmul (hcomp (hs s (mem_range_self x))) ih
  exact hmul (hcomp (hf i (mem_range_self x))) (hprod _)

variable [CompactSpace M] [T2Space M]

/-- Data delivered by one countable-library choice on the given cores. The
inner donor and flag functions are the actual modifications. The old-line
masks vanish near their entire closed supports, including transitions. -/
structure OldMaskLayout (star : Point → Finset Line) (tag : Site → Point ⊕ Line)
    (K U : Site → Set M) (F V : Line → Set M) (budget : ℕ)
    (flag switchFlag : Line → M → ℝ) (donor switchDonor : Site → M → ℝ) : Prop where
  donor_smooth : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (donor s)
  flag_smooth : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (flag i)
  donor_range : ∀ s, range (donor s) ⊆ Icc 0 1
  flag_range : ∀ i, range (flag i) ⊆ Icc 0 1
  donor_core : ∀ s, K s ⊆ interior {x | donor s x = 1}
  flag_core : ∀ i, F i ⊆ interior {x | flag i x = 1}
  donor_buffer : ∀ s, tsupport (donor s) ⊆ U s
  flag_buffer : ∀ i, tsupport (flag i) ⊆ V i
  donor_incidence : ∀ t : Finset Site, (⋂ s ∈ t, tsupport (donor s)) = ∅ ↔ (⋂ s ∈ t, K s) = ∅
  mask_smooth : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (oldOptionalMask star tag switchFlag switchDonor i)
  mask_range : ∀ i, range (oldOptionalMask star tag switchFlag switchDonor i) ⊆ Icc 0 1
  donor_zero : ∀ s i, i ∈ siteTurnoff star tag s → tsupport (donor s) ⊆
    interior {x | oldOptionalMask star tag switchFlag switchDonor i x = 0}
  flag_zero : ∀ i, tsupport (flag i) ⊆
    interior {x | oldOptionalMask star tag switchFlag switchDonor i x = 0}
  changed : ∀ x, (Finset.univ.filter fun i =>
    oldOptionalMask star tag switchFlag switchDonor i x ≠ 1).card ≤ budget
  selector_smooth : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (switchDonor s)
  selector_plateau : ∀ s, tsupport (donor s) ⊆ interior {x | switchDonor s x = 1}
  selector_incidence : ∀ t : Finset Site,
    (⋂ s ∈ t, tsupport (switchDonor s)) = ∅ ↔ (⋂ s ∈ t, K s) = ∅
  selector_range : ∀ s, range (switchDonor s) ⊆ Icc 0 1
  flag_selector_range : ∀ i, range (switchFlag i) ⊆ Icc 0 1
  flag_selector_smooth : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (switchFlag i)
  flag_selector_plateau : ∀ i, tsupport (flag i) ⊆ interior {x | switchFlag i x = 1}

/-- The same countable menus are fixed before the point/edge site cores and
old flag buffers are known. A nested selection makes each modification
finish on the outer turnoff plateau. -/
theorem exists_oldOptionalMask_layouts {Color : Type*} [Fintype Color] :
    ∃ siteMenu : Set (Site → M → ℝ), ∃ lineMenu : Set (Line → M → ℝ),
      siteMenu.Countable ∧ lineMenu.Countable ∧
      ∀ (star : Point → Finset Line) (tag : Site → Point ⊕ Line) (Δ : ℕ),
      (∀ p, (star p).card ≤ Δ) →
      ∀ (K U : Site → Set M) (F V : Line → Set M) (color : Site → Color),
      (∀ s, IsCompact (K s) ∧ IsOpen (U s) ∧ K s ⊆ U s) →
      (∀ i, IsCompact (F i) ∧ IsOpen (V i) ∧ F i ⊆ V i) →
      (∀ s t, s ≠ t → color s = color t → Disjoint (K s) (K t)) →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
      (∀ x, (pointTurnoffNames tag (siteCoreNames K x)).card ≤ 2) →
      ∃ flag ∈ lineMenu, ∃ switchFlag ∈ lineMenu, ∃ donor ∈ siteMenu, ∃ switchDonor ∈ siteMenu,
        OldMaskLayout I star tag K U F V (1 + 2*Δ + Fintype.card Color) flag switchFlag donor switchDonor := by
  obtain ⟨S, hSc, hSprop, hS⟩ := existsPreselectedIncidenceSiteCutoffs (D := Site) (M := M) I
  obtain ⟨L, hLc, hLprop, hL⟩ := existsPreselectedIncidenceSiteCutoffs (D := Line) (M := M) I
  refine ⟨S, L, hSc, hLc, ?_⟩
  intro star tag Δ hdegree K U F V color hKU hFV hcolor hflag hpairs
  obtain ⟨Os, sw, hsw, hOs, _, hplateS, hincS⟩ := hS K U hKU
  obtain ⟨Of, sf, hsf, hOf, _, hplateF, hincF⟩ := hL F V hFV
  let PS (s : Site) := interior {x | sw s x = 1} ∩ U s
  let PF (i : Line) := interior {x | sf i x = 1} ∩ V i
  obtain ⟨Oa, a, ha, hOa, _, hpa, hia⟩ := hS K PS (fun s =>
    ⟨(hKU s).1, isOpen_interior.inter (hKU s).2.1, fun x hx => ⟨(hplateS s).1 hx, (hKU s).2.2 hx⟩⟩)
  obtain ⟨Ob, b, hb, hOb, _, hpb, _⟩ := hL F PF (fun i =>
    ⟨(hFV i).1, isOpen_interior.inter (hFV i).2.1, fun x hx => ⟨(hplateF i).1 hx, (hFV i).2.2 hx⟩⟩)
  have hsa (s : Site) : tsupport (a s) ⊆ PS s :=
    (hpa s).2.1.trans (subset_closure.trans (hOa s).2.2.1)
  have hfb (i : Line) : tsupport (b i) ⊆ PF i :=
    (hpb i).2.1.trans (subset_closure.trans (hOb i).2.2.1)
  refine ⟨b, hb, sf, hsf, a, ha, sw, hsw, ?_⟩
  refine ⟨fun s => (hSprop a ha s).1, fun i => (hLprop b hb i).1,
    fun s => (hSprop a ha s).2.1, fun i => (hLprop b hb i).2.1,
    fun s => (hpa s).1, fun i => (hpb i).1, fun s x hx => (hsa s hx).2,
    fun i x hx => (hfb i hx).2, hia,
    oldOptionalMask_contMDiff I star tag sf sw (fun i => (hLprop sf hsf i).1)
      (fun s => (hSprop sw hsw s).1),
    oldOptionalMask_range star tag sf sw (fun i => (hLprop sf hsf i).2.1)
      (fun s => (hSprop sw hsw s).2.1), ?_, ?_, ?_, fun s => (hSprop sw hsw s).1,
    fun s x hx => (hsa s hx).1, hincS, fun s => (hSprop sw hsw s).2.1,
    fun i => (hLprop sf hsf i).2.1, fun i => (hLprop sf hsf i).1, fun i x hx => (hfb i hx).1⟩
  · intro s i hi x hx
    exact interior_mono (fun y hy => oldOptionalMask_zero_at_donor star tag sf sw i s y hi hy) (hsa s hx).1
  · intro i x hx
    exact interior_mono (fun y hy => oldOptionalMask_zero_at_flag star tag sf sw i y hy) (hfb i hx).1
  · exact oldOptionalMask_budget star tag Δ hdegree K F color hcolor hflag hpairs sf sw
      (fun t => (hincS t).mpr) (fun t => (hincF t).mpr)

end SmoothMasks

section RetainedPlane

abbrev RetainedOldLineName (n : ℕ) := Fin (2*n) ⊕ Fin (2*n)

def retainedPointStar {n : ℕ} (hn : 0 < n) (p : RetainedPlanePoint n) : Finset (RetainedOldLineName n) :=
  Finset.univ.filter fun i => p ∈ oldRetainedLines n hn i

theorem retainedPointStar_card {n : ℕ} (hn : 0 < n) (p : RetainedPlanePoint n) :
    (retainedPointStar hn p).card ≤ 2^retainedPlaneExponent n + 1 := by
  classical
  let e : ↥(retainedPointStar hn p) ≃ {i : RetainedOldLineName n // p ∈ oldRetainedLines n hn i} :=
    { toFun := fun i => ⟨i.val, (Finset.mem_filter.mp i.property).2⟩
      invFun := fun i => ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, ← Nat.card_eq_fintype_card]
  exact oldPointDegree_le hn p

def retainedOldMaskLoss (n : ℕ) : ℕ :=
  let Δ := 2^retainedPlaneExponent n + 1
  1 + 2*Δ + siteColorBound Δ

theorem retainedOldMaskLoss_squared {n : ℕ} (hn : 0 < n) :
    (retainedOldMaskLoss n)^2 ≤ 2048*n := by
  let Q := 2^retainedPlaneExponent n
  have hq : Q^2 < 16*n := retainedOrderSquare_lt hn
  have hcost : retainedOldMaskLoss n = 4*Q+26 := by unfold retainedOldMaskLoss siteColorBound; dsimp [Q]; omega
  rw [hcost]
  by_cases hQ : 4 ≤ Q
  · calc
      (4*Q+26)^2 ≤ (11*Q)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 121*Q^2 := by ring
      _ ≤ 2048*n := by omega
  · calc
      (4*Q+26)^2 ≤ (38 : ℕ)^2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2048*n := by omega

theorem retainedOldMask_listBudget {n : ℕ} (htail : 6400*(2048+1) ≤ n) :
    (123*n+39)/40 + retainedOldMaskLoss n ≤ (31*n+9)/10 :=
  fixedScoreListBudget (by omega) (maskBudget_of_squared htail (retainedOldMaskLoss_squared (by omega)))

/-- For the actual retained plane and its color count, the constructed
masks pay the exact list reserve for every marked-point pullback. This is
the zero-mask premise of the bundle score-floor theorem. -/
theorem oldMaskLayout_score_budget {Site E H M Mark : Type*} [Fintype Site]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} (htail : 6400*(2048+1) ≤ n)
    (tag : Site → RetainedPlanePoint n ⊕ RetainedOldLineName n)
    (K U : Site → Set M) (F V : RetainedOldLineName n → Set M)
    (flag sf : RetainedOldLineName n → M → ℝ) (donor sw : Site → M → ℝ)
    (h : OldMaskLayout I (retainedPointStar (n := n) (by omega)) tag K U F V
      (retainedOldMaskLoss n) flag sf donor sw) (foot : Mark → M) :
    (123*n+39)/40 + retainedOldMaskLoss n ≤ (31*n+9)/10 ∧
      ∀ k, (Finset.univ.filter fun i =>
        oldOptionalMask (retainedPointStar (n := n) (by omega)) tag sf sw i (foot k) = 0).card ≤
        retainedOldMaskLoss n := by
  refine ⟨retainedOldMask_listBudget htail, fun k => (Finset.card_le_card ?_).trans (h.changed (foot k))⟩
  intro i hi
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans_ne zero_ne_one⟩

/-- On the concrete plane, a single menu selection supplies both the
physical smooth masks and the two inequalities used by the masked score
floor. The upper bound holds at every material point, so it can be read
on a compact marked host with any footpoint map. -/
theorem exists_retained_old_masks {Site E H M : Type*} [Fintype Site]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    {n : ℕ} (htail : 6400*(2048+1) ≤ n) :
    ∃ S : Set (Site → M → ℝ), ∃ L : Set (RetainedOldLineName n → M → ℝ),
      S.Countable ∧ L.Countable ∧
      ∀ (tag : Site → RetainedPlanePoint n ⊕ RetainedOldLineName n)
        (K U : Site → Set M) (F V : RetainedOldLineName n → Set M)
        (color : Site → Fin (siteColorBound (2^retainedPlaneExponent n + 1))),
      (∀ s, IsCompact (K s) ∧ IsOpen (U s) ∧ K s ⊆ U s) →
      (∀ i, IsCompact (F i) ∧ IsOpen (V i) ∧ F i ⊆ V i) →
      (∀ s t, s ≠ t → color s = color t → Disjoint (K s) (K t)) →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
      (∀ x, (pointTurnoffNames tag (siteCoreNames K x)).card ≤ 2) →
      ∃ flag ∈ L, ∃ sf ∈ L, ∃ donor ∈ S, ∃ sw ∈ S,
        OldMaskLayout I (retainedPointStar (n := n) (by omega)) tag K U F V (retainedOldMaskLoss n)
            flag sf donor sw ∧
        (123*n+39)/40 + retainedOldMaskLoss n ≤ (31*n+9)/10 ∧
        ∀ x, (Finset.univ.filter fun i =>
          oldOptionalMask (retainedPointStar (n := n) (by omega)) tag sf sw i x = 0).card ≤
            retainedOldMaskLoss n := by
  have hn : 0 < n := by omega
  let Δ := 2^retainedPlaneExponent n + 1
  obtain ⟨S, L, hS, hL, hselect⟩ := exists_oldOptionalMask_layouts
    (Site := Site) (Point := RetainedPlanePoint n) (Line := RetainedOldLineName n)
    (Color := Fin (siteColorBound Δ)) (M := M) I
  refine ⟨S, L, hS, hL, ?_⟩
  intro tag K U F V color hKU hFV hc hf hp
  obtain ⟨f, h1, b, h2, a, h3, w, h4, h⟩ := hselect (retainedPointStar hn) tag Δ
    (retainedPointStar_card hn) K U F V color hKU hFV hc hf hp
  have hl : OldMaskLayout I (retainedPointStar hn) tag K U F V (retainedOldMaskLoss n) f b a w := by
    simpa only [Fintype.card_fin, retainedOldMaskLoss, Δ] using h
  exact ⟨f, h1, b, h2, a, h3, w, h4, hl, oldMaskLayout_score_budget I htail tag K U F V f b a w hl id⟩

end RetainedPlane

#print axioms exists_oldOptionalMask_layouts
#print axioms exists_retained_old_masks

end CriticalEmbedding.Coefficients
