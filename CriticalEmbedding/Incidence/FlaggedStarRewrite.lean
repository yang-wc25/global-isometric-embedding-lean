import CriticalEmbedding.Incidence.RetainedOldRows
import CriticalEmbedding.Incidence.IncidenceCover

/-!
# The finite flag potentials and removal of an old star

The exact flags in the old held system are projective first-kernel vectors
on one, two or three named slots.  They can be tested using one finite list
of scalar potentials with constant coefficients.  Moving the private fields
in rewritten slots never affects a flag on the remaining lines.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.OldClassification

open scoped Classical

universe w

variable {L A : Type*}

/-- `none` names a singleton line. A point pair names its common line,
its two ordered leaves, and a boolean recording the presence of the center.
Both orientations may occur in this finite list. -/
abbrev FlagLabel (L A : Type*) := L × Option (Bool × A × A)

/-- The elected graph issues only pairs of distinct incident leaves. -/
def Issued (r : L → A → ℝ) (j : FlagLabel L A) : Prop :=
  match j.2 with
  | none => True
  | some (_,a,b) => a ≠ b ∧ r j.1 a ≠ 0 ∧ r j.1 b ≠ 0

private def delta {I : Type*} (i j : I) : ℝ := by
  classical
  exact if i = j then 1 else 0

/-- A constant representative of the projective flag. The pair is normalized
by `r i a * u_a = 1`. For a triple the center is normalized to one and both
weighted leaves equal minus one. -/
def flagVector (r : L → A → ℝ) (j : FlagLabel L A) : L ⊕ A → ℝ :=
  match j.2 with
  | none => Sum.elim (delta j.1) (fun _ => 0)
  | some (center,a,b) => Sum.elim (fun i => if center then delta j.1 i else 0)
      (fun p => (if center then -(r j.1 a)⁻¹ else (r j.1 a)⁻¹) * delta a p - (r j.1 b)⁻¹ * delta b p)

section Classification

variable {r : L → A → ℝ} {u : L ⊕ A → ℝ}

private theorem issued_flagVector_ne_zero (j : FlagLabel L A) (hj : Issued r j) : flagVector r j ≠ 0 := by
  classical
  rcases j with ⟨i, _ | ⟨c,a,b⟩⟩
  · intro h
    have hi := congrFun h (.inl i)
    simpa [flagVector, delta] using hi
  · obtain ⟨hab, ha, _⟩ := hj
    intro h
    have hval := congrFun h (.inr a)
    cases c <;> simpa [flagVector, delta, Ne.symm hab, ha] using hval

/-- A flag in the entrywise old classification is a nonzero multiple of one
of these actual, finitely indexed readings. -/
theorem exists_issued_flag (h : Flag r u) :
    ∃ j : FlagLabel L A, Issued r j ∧ ∃ t : ℝ, t ≠ 0 ∧ u = t • flagVector r j := by
  classical
  rcases h with ⟨i, hi, hl, hp⟩ | ⟨i, a, b, hab, ha, hb, hout, hia, hib, hpair | htriple⟩
  · refine ⟨(i,none), trivial, u (.inl i), hi, ?_⟩
    funext v
    rcases v with l | p
    · by_cases h : i = l
      · subst l; simp [flagVector, delta]
      · simp [flagVector, delta, h, hl l (Ne.symm h)]
    · simp [flagVector, hp]
  · obtain ⟨hl, hmass⟩ := hpair
    refine ⟨(i,some (false,a,b)), ⟨hab, hia, hib⟩, r i a * u (.inr a), mul_ne_zero hia ha, ?_⟩
    funext v
    rcases v with l | p
    · simp [flagVector, hl]
    · by_cases hpa : p = a
      · subst p
        simp [flagVector, delta, hab.symm] <;> field_simp [hia] <;> ring
      · by_cases hpb : p = b
        · subst p
          simp [flagVector, delta, hab] <;> field_simp [hib] <;> linarith
        · simp [flagVector, delta, Ne.symm hpa, Ne.symm hpb, hout p hpa hpb]
  · obtain ⟨hi, hl, hwa, hwb⟩ := htriple
    refine ⟨(i,some (true,a,b)), ⟨hab, hia, hib⟩, u (.inl i), hi, ?_⟩
    funext v
    rcases v with l | p
    · by_cases h : i = l
      · subst l; simp [flagVector, delta]
      · simp [flagVector, delta, h, hl l (Ne.symm h)]
    · by_cases hpa : p = a
      · subst p
        simp [flagVector, delta, hab.symm] <;> field_simp [hia] <;> linarith
      · by_cases hpb : p = b
        · subst p
          simp [flagVector, delta, hab] <;> field_simp [hib] <;> linarith
        · simp [flagVector, delta, Ne.symm hpa, Ne.symm hpb, hout p hpa hpb]

/-- Conversely every issued reading gives precisely its advertised exceptional
support for every nonzero normalization. -/
theorem flag_of_issued (j : FlagLabel L A) (hj : Issued r j) (t : ℝ) (ht : t ≠ 0) :
    Flag r (t • flagVector r j) := by
  classical
  rcases j with ⟨i, _ | ⟨center, a, b⟩⟩
  · exact Or.inl ⟨i, by simpa [flagVector, delta] using ht,
      fun l hl => by simp [flagVector, delta, hl.symm], fun p => by simp [flagVector]⟩
  · obtain ⟨hab, hia, hib⟩ := hj
    cases center
    · refine Or.inr ⟨i,a,b,hab, ?_, ?_, ?_, hia, hib, Or.inl ⟨?_, ?_⟩⟩
      · simp [flagVector, delta, hab.symm, hia, ht]
      · simp [flagVector, delta, hab, hib, ht]
      · intro p hpa hpb
        simp [flagVector, delta, Ne.symm hpa, Ne.symm hpb]
      · intro l; simp [flagVector]
      · simp [flagVector, delta, hab, hab.symm] <;> field_simp [hia, hib] <;> ring
    · refine Or.inr ⟨i,a,b,hab, ?_, ?_, ?_, hia, hib, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
      · simp [flagVector, delta, hab.symm, hia, ht]
      · simp [flagVector, delta, hab, hib, ht]
      · intro p hpa hpb
        simp [flagVector, delta, Ne.symm hpa, Ne.symm hpb]
      · simpa [flagVector, delta] using ht
      · intro l hl; simp [flagVector, delta, hl.symm]
      · simp [flagVector, delta, hab.symm] <;> field_simp [hia] <;> ring
      · simp [flagVector, delta, hab] <;> field_simp [hib] <;> ring

/-- The complete projective exceptional list for arbitrary old supports. -/
theorem flag_iff_exists_issued : Flag r u ↔
    ∃ j : FlagLabel L A, Issued r j ∧ ∃ t : ℝ, t ≠ 0 ∧ u = t • flagVector r j := by
  constructor
  · exact exists_issued_flag
  · rintro ⟨j,hj,t,ht,rfl⟩
    exact flag_of_issued j hj t ht

end Classification

/-- The reading in material coordinates is the genuine linear combination of
one, two, or three actual elementary firsts from the same matrix. -/
def flagReading {κ : Type*} (r : L → A → ℝ) (j : FlagLabel L A)
    (P : Matrix κ (L ⊕ A) ℝ) (k : κ) : ℝ :=
  match j.2 with
  | none => P k (.inl j.1)
  | some (center,a,b) => (if center then P k (.inl j.1) else 0) +
      (if center then -(r j.1 a)⁻¹ else (r j.1 a)⁻¹) * P k (.inr a) - (r j.1 b)⁻¹ * P k (.inr b)

private theorem sum_delta {I : Type*} [Fintype I] (f : I → ℝ) (i : I) :
    ∑ j, f j * delta i j = f i := by
  classical
  simp [delta, mul_ite]

/-- Material substitution uses the actual character components. No
independent first variation is assigned to a derived flag combination. -/
theorem mulVec_flagVector {κ : Type*} [Fintype L] [Fintype A]
    (P : Matrix κ (L ⊕ A) ℝ) (r : L → A → ℝ) (j : FlagLabel L A) :
    P.mulVec (flagVector r j) = flagReading r j P := by
  classical
  funext k
  rcases j with ⟨i, _ | ⟨center,a,b⟩⟩
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, flagVector, flagReading, sum_delta]
  · have hsum (x : A) (t : ℝ) : (∑ p, P k (.inr p) * (t * delta x p)) = t * P k (.inr x) := by
      calc
        _ = ∑ p, t * (P k (.inr p) * delta x p) :=
          Finset.sum_congr rfl (fun p _ => mul_left_comm _ _ _)
        _ = _ := by rw [← Finset.mul_sum, sum_delta]
    cases center <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, flagVector, flagReading,
        mul_sub, Finset.sum_sub_distrib, sum_delta, hsum] <;> ring

/-- Exact finite test for the named exceptional kernel vectors at one point. -/
theorem no_flag_in_first_kernel_iff {κ : Type*} [Fintype L] [Fintype A]
    (P : Matrix κ (L ⊕ A) ℝ) (r : L → A → ℝ) :
    (∀ u, P.mulVec u = 0 → ¬ Flag r u) ↔ ∀ j, Issued r j → flagReading r j P ≠ 0 := by
  constructor
  · intro h j hj hz
    have hu : Flag r (flagVector r j) := by simpa using flag_of_issued j hj 1 one_ne_zero
    exact h _ ((mulVec_flagVector P r j).trans hz) hu
  · intro h u hu hflag
    obtain ⟨j,hj,t,ht,rfl⟩ := exists_issued_flag hflag
    rw [Matrix.mulVec_smul, mulVec_flagVector] at hu
    exact h j hj ((smul_eq_zero.mp hu).resolve_left ht)

/-- Graph after deleting the entire old line and replacing all its incident
positions by independent isolates of type `O`. -/
def rewrittenShifts {O : Type*} (r : L → A → ℝ) (removed : L) (i : {i : L // i ≠ removed}) : A ⊕ O → ℝ :=
  Sum.elim (r i.val) (fun _ => 0)

/-- Assemble the genuine remaining old differentials and the supplementary
firsts on the rewritten slots, all on the same material tangent space. -/
def rewrittenFirsts {κ O : Type*} (P : Matrix κ (L ⊕ A) ℝ) (removed : L) (F : Matrix κ O ℝ) :
    Matrix κ ({i : L // i ≠ removed} ⊕ (A ⊕ O)) ℝ :=
  fun k => Sum.elim (fun i => P k (.inl i.val)) (Sum.elim (fun a => P k (.inr a)) (F k))

/-- A flag reading enabled after a whole-star replacement is an original
reading on a different line. No condition on the supplementary firsts `F`
occurs. Their slots have zero incidence column and cannot be leaves. -/
theorem rewrittenReading_from_other_line {κ O : Type*} (r : L → A → ℝ) (removed : L)
    (P : Matrix κ (L ⊕ A) ℝ) (F : Matrix κ O ℝ)
    (j : FlagLabel {i : L // i ≠ removed} (A ⊕ O)) (hj : Issued (rewrittenShifts r removed) j) :
    ∃ l : FlagLabel L A, l.1 ≠ removed ∧ Issued r l ∧
      flagReading (rewrittenShifts r removed) j (rewrittenFirsts P removed F) = flagReading r l P := by
  rcases j with ⟨i, _ | ⟨center,p,q⟩⟩
  · exact ⟨(i.val,none), i.property, trivial, rfl⟩
  · obtain ⟨hpq, hpi, hqi⟩ := hj
    rcases p with a | o
    · rcases q with b | o
      · exact ⟨(i.val,some (center,a,b)), i.property, ⟨fun e => hpq (congrArg Sum.inl e), hpi, hqi⟩, rfl⟩
      · exact (hqi rfl).elim
    · exact (hpi rfl).elim

/-- Removing the one flagged star excludes every flag in the rewritten
first kernel wherever all original flag readings on other lines are nonzero.
In particular no positive-multiplier pattern has introduced a new flag. -/
theorem no_flag_after_star_rewrite {κ O : Type*} [Fintype L] [Fintype A] [Fintype O]
    (r : L → A → ℝ) (removed : L) (P : Matrix κ (L ⊕ A) ℝ) (F : Matrix κ O ℝ)
    (hother : ∀ j : FlagLabel L A, j.1 ≠ removed → Issued r j → flagReading r j P ≠ 0) :
    ∀ u, (rewrittenFirsts P removed F).mulVec u = 0 → ¬ Flag (rewrittenShifts r removed) u := by
  apply (no_flag_in_first_kernel_iff _ _).mpr
  intro j hj
  obtain ⟨l, hline, hissued, heq⟩ := rewrittenReading_from_other_line r removed P F j hj
  rw [heq]
  exact hother l hline hissued

private theorem live_line_is_owner {r : L → A → ℝ} {j : FlagLabel L A} {i : L}
    (h : flagVector r j (.inl i) ≠ 0) : i = j.1 := by
  classical
  by_contra hn
  rcases j with ⟨l, _ | ⟨center,a,b⟩⟩
  · exact h (by simpa [flagVector, delta, Ne.symm hn])
  · cases center <;> exact h (by simp [flagVector, delta, Ne.symm hn])

private theorem live_point_incident {r : L → A → ℝ} {j : FlagLabel L A} (hj : Issued r j)
    {p : A} (h : flagVector r j (.inr p) ≠ 0) : r j.1 p ≠ 0 := by
  classical
  rcases j with ⟨i, _ | ⟨center,a,b⟩⟩
  · exact (h rfl).elim
  · obtain ⟨hab, hia, hib⟩ := hj
    by_cases hpa : p = a
    · simpa [hpa] using hia
    · by_cases hpb : p = b
      · simpa [hpb] using hib
      · exact (h (by simp [flagVector, delta, Ne.symm hpa, Ne.symm hpb])).elim

/-- Even when both leaf orders name the same projective vector, its
associated retained line is unique. -/
theorem flag_line_unique {r : L → A → ℝ} (hrect : NoRectangle r)
    {j l : FlagLabel L A} (hj : Issued r j) (hl : Issued r l) {t : ℝ}
    (heq : flagVector r j = t • flagVector r l) : j.1 = l.1 := by
  classical
  have active (s : L ⊕ A) (hs : flagVector r j s ≠ 0) : flagVector r l s ≠ 0 := by
    intro hz
    exact hs (by rw [heq, Pi.smul_apply, hz, smul_zero])
  rcases j with ⟨i, _ | ⟨center,a,b⟩⟩
  · exact live_line_is_owner (active (.inl i) (by simp [flagVector, delta]))
  · obtain ⟨hab, hia, hib⟩ := hj
    by_contra hn
    have ha : flagVector r (i,some (center,a,b)) (.inr a) ≠ 0 := by
      cases center <;> simp [flagVector, delta, hab.symm, hia]
    have hb : flagVector r (i,some (center,a,b)) (.inr b) ≠ 0 := by
      cases center <;> simp [flagVector, delta, hab, hib]
    exact hrect hn hab hia hib (live_point_incident hl (active _ ha))
      (live_point_incident hl (active _ hb))

/-- Every issued vector is short enough for the original rectangular test. -/
theorem flag_supportCard_le [Fintype L] [Fintype A] (r : L → A → ℝ) (j : FlagLabel L A) :
    supportCard (flagVector r j) ≤ 3 := by
  classical
  rcases j with ⟨i, _ | ⟨c,a,b⟩⟩
  · have hs : (Finset.univ.filter fun p => flagVector r (i,none) p ≠ 0) ⊆ {Sum.inl i} := by
      intro p hp
      have hv := (Finset.mem_filter.mp hp).2
      cases p with
      | inl l => exact Finset.mem_singleton.mpr (congrArg Sum.inl (live_line_is_owner hv))
      | inr a => exact (hv rfl).elim
    exact (Finset.card_le_card hs).trans (by simp)
  · let S : Finset (L ⊕ A) := {Sum.inl i, Sum.inr a, Sum.inr b}
    have hs : (Finset.univ.filter fun p => flagVector r (i,some (c,a,b)) p ≠ 0) ⊆ S := by
      intro p hp
      have hv := (Finset.mem_filter.mp hp).2
      cases p with
      | inl l =>
        have he : l = i := live_line_is_owner hv
        simp [S, he]
      | inr d =>
        by_contra hn
        have ha : a ≠ d := fun he => hn (by simp [S, he])
        have hb : b ≠ d := fun he => hn (by simp [S, he])
        exact hv (by simp [flagVector, delta, ha, hb])
    exact (Finset.card_le_card hs).trans Finset.card_le_three

/-- The rectangular short-null election separates the simultaneously
critical flag readings on different associated lines. -/
theorem critical_readings_same_line {n d : ℕ} [Fintype L] [Fintype A]
    {P : Matrix (Fin n) (L ⊕ A) ℝ} {r : L → A → ℝ} (hrect : NoRectangle r)
    (hunique : UniqueShortNull P d) (hd : 3 ≤ d) (j l : FlagLabel L A)
    (hj : Issued r j) (hl : Issued r l) (hzj : flagReading r j P = 0) (hzl : flagReading r l P = 0) :
    j.1 = l.1 := by
  have short (v : FlagLabel L A) (hv : Issued r v) (hz : flagReading r v P = 0) :
      IsShortNull P d (flagVector r v) :=
    ⟨issued_flagVector_ne_zero v hv, (flag_supportCard_le r v).trans hd, (mulVec_flagVector P r v).trans hz⟩
  obtain ⟨t, _, heq⟩ := hunique _ _ (short l hl hzl) (short j hj hzj)
  exact flag_line_unique hrect hj hl heq

section Buffers

open Set Metric

variable {X : Type*} [TopologicalSpace X] {κ : Type*}

/-- All flag readings selected by a fixed finite eligibility rule stay alive. -/
def regularRegion (r : L → A → ℝ) (P : X → Matrix κ (L ⊕ A) ℝ)
    (selected : FlagLabel L A → Prop) : Set X :=
  {x | ∀ j, selected j → Issued r j → flagReading r j (P x) ≠ 0}

private theorem continuous_flagReading (r : L → A → ℝ) (P : X → Matrix κ (L ⊕ A) ℝ)
    (hc : ∀ k s, Continuous (fun x => P x k s)) (j : FlagLabel L A) :
    Continuous (fun x => flagReading r j (P x)) := by
  apply continuous_pi
  intro k
  rcases j with ⟨i, _ | ⟨center,a,b⟩⟩
  · exact hc k (.inl i)
  · have hi := hc k (.inl i)
    have ha := hc k (.inr a)
    have hb := hc k (.inr b)
    cases center <;> simp [flagReading] <;> fun_prop

theorem isOpen_regularRegion [Finite L] [Finite A] (r : L → A → ℝ)
    (P : X → Matrix κ (L ⊕ A) ℝ) (hc : ∀ k s, Continuous (fun x => P x k s))
    (selected : FlagLabel L A → Prop) : IsOpen (regularRegion r P selected) := by
  classical
  let U := fun j : FlagLabel L A => {x : X | selected j → Issued r j → flagReading r j (P x) ≠ 0}
  have hopen (j : FlagLabel L A) : IsOpen (U j) := by
    by_cases hs : selected j
    · by_cases hi : Issued r j
      · simpa [U, hs, hi] using isOpen_ne_fun (continuous_flagReading r P hc j)
          (continuous_const : Continuous (fun _ : X => (0 : κ → ℝ)))
      · simp [U, hi]
    · simp [U, hs]
  have heq : regularRegion r P selected = ⋂ j, U j := by ext; simp [regularRegion, U]
  rw [heq]
  exact isOpen_iInter_of_finite hopen

/-- Critical set of the issued potentials whose associated line is `i`. -/
def criticalLine (r : L → A → ℝ) (P : X → Matrix κ (L ⊕ A) ℝ) (i : L) : Set X :=
  (regularRegion r P (fun j => j.1 = i))ᶜ

theorem mem_criticalLine {r : L → A → ℝ} {P : X → Matrix κ (L ⊕ A) ℝ} {i : L} {x : X} :
    x ∈ criticalLine r P i ↔ ∃ j : FlagLabel L A, j.1 = i ∧ Issued r j ∧ flagReading r j (P x) = 0 := by
  classical
  change (¬ ∀ j, j.1 = i → Issued r j → flagReading r j (P x) ≠ 0) ↔ _
  push_neg
  rfl

/-- The entire critical set of a line lies in one open region on which all
flag readings on other lines are nonzero. -/
theorem criticalLine_subset_other_regular {n d : ℕ} [Fintype L] [Fintype A]
    {r : L → A → ℝ} {P : X → Matrix (Fin n) (L ⊕ A) ℝ} (hrect : NoRectangle r)
    (hunique : ∀ x, UniqueShortNull (P x) d) (hd : 3 ≤ d) (i : L) :
    criticalLine r P i ⊆ regularRegion r P (fun j => j.1 ≠ i) := by
  intro x hx j hji hj hz
  obtain ⟨l, hli, hl, hzl⟩ := mem_criticalLine.mp hx
  exact hji ((critical_readings_same_line hrect (hunique x) hd j l hj hl hz hzl).trans hli)

end Buffers

open Set Metric

/-- One common physical thickness works for every line, including a line
with no critical sites. At all smaller radii the closed buffers of distinct
lines remain disjoint, and replacing the corresponding star excludes every
flag throughout its closed buffer. The underlying rank-two and short-null
tests on the supplementary firsts are separate geometric inputs. -/
theorem exists_disjoint_flag_star_buffers {X : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype L] [Fintype A] {n d : ℕ} (r : L → A → ℝ)
    (P : X → Matrix (Fin n) (L ⊕ A) ℝ) (hc : ∀ k s, Continuous (fun x => P x k s))
    (hrect : NoRectangle r) (hunique : ∀ x, UniqueShortNull (P x) d) (hd : 3 ≤ d) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ s : ℝ, s ≤ radius →
      (∀ i j : L, i ≠ j → Disjoint (cthickening s (criticalLine r P i)) (cthickening s (criticalLine r P j))) ∧
      (∀ i x, x ∈ cthickening s (criticalLine r P i) → ∀ (O : Type w) [Fintype O] (F : Matrix (Fin n) O ℝ) u,
        (rewrittenFirsts (P x) i F).mulVec u = 0 → ¬ Flag (rewrittenShifts r i) u) := by
  classical
  let K := criticalLine r P
  let U := fun i : L => regularRegion r P (fun j => j.1 ≠ i)
  let bad := (Finset.univ : Finset (Finset L)).filter (fun f => 1 < f.card)
  have hK (i : L) : IsCompact (K i) := (isOpen_regularRegion r P hc (fun j => j.1 = i)).isClosed_compl.isCompact
  have hU (i : L) : IsOpen (U i) := isOpen_regularRegion r P hc _
  have hin (i : L) : K i ⊆ U i := criticalLine_subset_other_regular hrect hunique hd i
  have hempty (f : Finset L) (hf : f ∈ bad) : (⋂ i ∈ f, K i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Finset.mem_filter.mp hf).2
    have hxi := mem_iInter.mp (mem_iInter.mp hx i) hi
    have hxj := mem_iInter.mp (mem_iInter.mp hx j) hj
    obtain ⟨label, hl, issued, hz⟩ := mem_criticalLine.mp hxj
    exact (hin i hxi) label (fun he => hij (he.symm.trans hl)) issued hz
  obtain ⟨rad, hrad, good⟩ := exists_closed_buffers_preserving_intersections K U hK bad Finset.univ
    hempty (fun i _ => hU i) (fun i _ => hin i)
  refine ⟨rad, hrad, ?_⟩
  intro s hs
  obtain ⟨hdisj, hreg⟩ := good s hs
  constructor
  · intro i j hij
    have hbad : ({i,j} : Finset L) ∈ bad := by simp [bad, hij]
    have he := hdisj _ hbad
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hx : x ∈ ⋂ k ∈ ({i,j} : Finset L), cthickening s (K k) := by
      apply mem_iInter.mpr
      intro k
      apply mem_iInter.mpr
      intro hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hi
      · exact hj
    rw [he] at hx
    exact hx
  · intro i x hx O _ F
    exact no_flag_after_star_rewrite r i (P x) F (hreg i (Finset.mem_univ i) hx)

/-- On the zero-multiplier portion outside the actual critical loci the
original firsts already exclude all named flags. -/
theorem no_flag_away_from_critical_lines {X κ : Type*} [TopologicalSpace X]
    [Fintype L] [Fintype A] (r : L → A → ℝ) (P : X → Matrix κ (L ⊕ A) ℝ) {x : X}
    (hout : ∀ i, x ∉ criticalLine r P i) : ∀ u, (P x).mulVec u = 0 → ¬ Flag r u := by
  apply (no_flag_in_first_kernel_iff _ _).mpr
  intro j hj hz
  exact hout j.1 (mem_criticalLine.mpr ⟨j,rfl,hj,hz⟩)

end CriticalEmbedding.Incidence.OldClassification
