import CriticalEmbedding.Incidence.OldRelationClassification
import CriticalEmbedding.Coefficients.Continuation.OldPlaneInventory

/-!
# Classification for the named rows of the retained plane

The array here is formed from the same physical shifts as the elected old
incidence data.  A separate point index is adjoined for each unrelated or
rewritten name.  Its zero inverse-shift column gives it exactly the required
isolated-vertex equations.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.OldClassification

open scoped BigOperators

variable {L A O : Type*} {inc : L → A → Prop}

/-- The actual reciprocal shift on each edge, extended by zero on omitted
edges and on all isolated vertices. -/
def inverseShifts (c : OldRows.Edge inc → ℝ) (i : L) : A ⊕ O → ℝ := by
  classical
  exact Sum.elim (fun a => if h : inc i a then (c ⟨(i,a), h⟩)⁻¹ else 0) (fun _ => 0)

@[simp] theorem inverseShifts_point (c : OldRows.Edge inc → ℝ) (i : L) (a : A) (h : inc i a) :
    inverseShifts (O := O) c i (.inl a) = (c ⟨(i,a), h⟩)⁻¹ := by
  classical
  simp [inverseShifts, h]

@[simp] theorem inverseShifts_isolate (c : OldRows.Edge inc → ℝ) (i : L) (o : O) :
    inverseShifts c i (.inr o) = 0 := rfl

/-- Deleting incidences and adjoining arbitrary isolated slots cannot
create a four-cycle in the retained graph. -/
theorem noRectangle_inverseShifts (c : OldRows.Edge inc → ℝ)
    (hgraph : ∀ {i j a b}, i ≠ j → a ≠ b → inc i a → inc i b → inc j a → inc j b → False) :
    NoRectangle (inverseShifts (O := O) c) := by
  classical
  intro i j p q hij hpq hip hiq hjp hjq
  have edge (l : L) (a : A) (h : inverseShifts (O := O) c l (.inl a) ≠ 0) : inc l a := by
    by_contra hn
    exact h (by simp [inverseShifts, hn])
  rcases p with a | o
  · rcases q with b | o
    · exact hgraph hij (fun e => hpq (congrArg Sum.inl e)) (edge i a hip) (edge i b hiq)
        (edge j a hjp) (edge j b hjq)
    · exact hiq rfl
  · exact hip rfl

private def edgeFirst {B : Type*} (i : L) (a : B) (c : ℝ) : L ⊕ B → ℝ :=
  fun s => OldRows.elementaryCoordinate (.inl i) s - c * OldRows.elementaryCoordinate (.inr a) s

private theorem point_square_held {B : Type*} [Fintype B] (r : L → B → ℝ) (p : B) :
    Held r (Funded.covectorSquare (OldRows.elementaryCoordinate (.inr p))) := by
  classical
  constructor
  · intro i j _
    simp [Funded.covectorSquare, OldRows.elementaryCoordinate]
  · intro a b hab
    by_cases ha : p = a
    · subst a
      simp [Funded.covectorSquare, OldRows.elementaryCoordinate, hab]
    · simp [Funded.covectorSquare, OldRows.elementaryCoordinate, ha]
  · intro i a _
    simp [Funded.covectorSquare, OldRows.elementaryCoordinate]
  · intro i
    simp [Funded.covectorSquare, OldRows.elementaryCoordinate]

private theorem shifted_square_held {B : Type*} [Fintype B] (r : L → B → ℝ)
    (l : L) (p : B) (c : ℝ) (he : r l p * c = 1) :
    Held r (Funded.covectorSquare (edgeFirst l p c)) := by
  classical
  have hl (i : L) : edgeFirst l p c (.inl i) = if l = i then 1 else 0 := by
    simp [edgeFirst, OldRows.elementaryCoordinate]
  have hp (a : B) : edgeFirst l p c (.inr a) = if p = a then -c else 0 := by
    by_cases h : p = a <;> simp [edgeFirst, OldRows.elementaryCoordinate, h]
  have entry (s t : L ⊕ B) : Funded.covectorSquare (edgeFirst l p c) s t =
      edgeFirst l p c s * edgeFirst l p c t := rfl
  constructor
  · intro i j hij
    by_cases hi : l = i
    · subst i
      simp [entry, hl, hij]
    · simp [entry, hl, hi]
  · intro a b hab
    by_cases ha : p = a
    · subst a
      simp [entry, hp, hab]
    · simp [entry, hp, ha]
  · intro i a hzero
    by_cases hi : l = i
    · subst i
      by_cases ha : p = a
      · subst a
        rw [hzero, zero_mul] at he
        norm_num at he
      · simp [entry, hp, ha]
    · simp [entry, hl, hi]
  · intro i
    by_cases hi : l = i
    · subst i
      simp only [entry, hl, if_pos rfl, one_mul, hp]
      rw [Finset.sum_eq_single p]
      · simp [he]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · simp [entry, hl, hi]

variable [Fintype L] [Fintype A] [Fintype O] [Fintype (OldRows.Edge inc)]

/-- All physical held names obey the line readings. This includes private
isolates from a positive rewrite. Optional line squares are absent. -/
theorem formalRow_held (c : OldRows.Edge inc → ℝ) (hc : ∀ e, c e ≠ 0)
    (name : OldRows.Name inc O) : Held (inverseShifts c) (OldRows.formalRow c name) := by
  classical
  rw [OldRows.formalRow_eq_square]
  rcases name with a | (e | o)
  · change Held (inverseShifts (O := O) c)
      (Funded.covectorSquare (OldRows.elementaryCoordinate (Sum.inr (Sum.inl a))))
    exact point_square_held (inverseShifts (O := O) c) (Sum.inl a)
  · have he : inverseShifts (O := O) c e.val.1 (Sum.inl e.val.2) * c e = 1 := by
      rw [inverseShifts_point c _ _ e.property]
      exact inv_mul_cancel₀ (hc e)
    change Held (inverseShifts (O := O) c)
      (Funded.covectorSquare (edgeFirst e.val.1 (Sum.inl e.val.2) (c e)))
    exact shifted_square_held (inverseShifts (O := O) c) e.val.1 (Sum.inl e.val.2) (c e) he
  · change Held (inverseShifts (O := O) c)
      (Funded.covectorSquare (OldRows.elementaryCoordinate (Sum.inr (Sum.inr o))))
    exact point_square_held (inverseShifts (O := O) c) (Sum.inr o)

/-- The symmetry used by the rank-two factorization holds for the actual
named matrices and every combination of them. -/
theorem formalRow_combination_isSymm {q : ℕ} (c : OldRows.Edge inc → ℝ)
    (name : Fin q → OldRows.Name inc O) (t : Fin q → ℝ) :
    (combination (fun i => OldRows.formalRow c (name i)) t).IsSymm := by
  have hsym (x : OldRows.Name inc O) (s v : OldRows.Vertex L A O) :
      OldRows.formalRow c x s v = OldRows.formalRow c x v s := by
    rcases x with a | (e | o) <;> exact mul_comm _ _
  ext s v
  change combination (fun i => OldRows.formalRow c (name i)) t v s = _
  simp only [combination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsym (name i) v s]

/-- Relabeling the actual named table by its finite position numbers
preserves the old coefficients, including the isolated-name coordinates. -/
theorem relabeled_formalRow_injective {q : ℕ} (c : OldRows.Edge inc → ℝ)
    (hc : ∀ e, c e ≠ 0) (name : Fin q ≃ OldRows.Name inc O) :
    Function.Injective (combinationLinearMap (fun i => OldRows.formalRow c (name i))) := by
  classical
  have reindex (t : Fin q → ℝ) : combination (fun i => OldRows.formalRow c (name i)) t =
      Fintype.linearCombination ℝ (OldRows.formalRow c) (fun j => t (name.symm j)) := by
    rw [Fintype.linearCombination_apply]
    simpa [combination] using name.sum_comp (fun j => t (name.symm j) • OldRows.formalRow c j)
  intro s t h
  change combination _ s = combination _ t at h
  rw [reindex, reindex] at h
  have he := OldRows.linearCombination_formalRow_injective (O := O) c hc h
  funext i
  simpa using congrFun he (name i)

/-- Exactly the old-table corank bound, for a specified graph of genuine
incidences. Its hypotheses now contain only the sparse and short first-jet
tests and exclusion of the named flags at this point. The row data, line
readings, formal symmetry and coordinate injectivity follow from synthesis. -/
theorem namedOldRows_corankAtMostOne {n q : ℕ} (c : OldRows.Edge inc → ℝ)
    (hc : ∀ e, c e ≠ 0) (name : Fin q ≃ OldRows.Name inc O)
    (hgraph : ∀ {i j a b}, i ≠ j → a ≠ b → inc i a → inc i b → inc j a → inc j b → False)
    (P : Matrix (Fin n) (OldRows.Vertex L A O) ℝ) (support : (Fin q → ℝ) → Set (OldRows.Vertex L A O))
    (hrank : ∀ t, combination (actualRows P (fun j => OldRows.formalRow c (name j))) t = 0 →
      (combination (fun j => OldRows.formalRow c (name j)) t).rank ≤ 2)
    (hcols : ∀ t k, k ∉ support t → ∀ j, combination (fun i => OldRows.formalRow c (name i)) t j k = 0)
    (hunion : ∀ t s, combination (actualRows P (fun j => OldRows.formalRow c (name j))) t = 0 →
      combination (actualRows P (fun j => OldRows.formalRow c (name j))) s = 0 → t ≠ 0 → s ≠ 0 →
      Module.finrank ℝ (Funded.supportedFirstKernel P (support t ∪ support s)) ≤ 1)
    (hflags : ∀ t, combination (actualRows P (fun j => OldRows.formalRow c (name j))) t = 0 → t ≠ 0 →
      ∀ u, u ≠ 0 → u ∈ Funded.supportedFirstKernel P (support t) → ¬ Flag (inverseShifts c) u) :
    BaselineCorankAtMostOne (actualRows P (fun j => OldRows.formalRow c (name j))) :=
  oldRows_corankAtMostOne (inverseShifts c) (noRectangle_inverseShifts c hgraph) P _
    (relabeled_formalRow_injective c hc name) (fun i => formalRow_held c hc (name i))
    support (formalRow_combination_isSymm c name) hrank hcols hunion hflags

open CriticalEmbedding.Coefficients.Continuation

/-- The graph hypothesis of the named classification is unconditional on
the chosen `4n` retained lines of the least-order finite projective plane. -/
theorem retained_noRectangle {n : ℕ} (hn : 0 < n)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ) :
    NoRectangle (inverseShifts (O := O) c) := by
  apply noRectangle_inverseShifts
  intro i j a b hij hab hia hib hja hjb
  exact hab (oldLines_noFourCycle hn hij hia hib hja hjb)

/-- The support used in the short rectangular test is read from the formal
matrix itself.  It neither counts held names nor treats sums of public
covectors as new independent firsts. -/
def columnSet {I : Type*} (D : Matrix I I ℝ) : Set I := {j | ∃ i, D i j ≠ 0}

theorem zero_off_columnSet {I : Type*} (D : Matrix I I ℝ) {j : I} (hj : j ∉ columnSet D)
    (i : I) : D i j = 0 := by
  by_contra h
  exact hj ⟨i, h⟩

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _

local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

/-- The row and incidence arguments are now specialized to the actual old
plane. The geometric inputs concern the same matrix of genuine elementary
firsts: rank on evaluated nulls, rectangular first-kernel dimension, and
absence of a named flag for these potentials. -/
theorem retainedOldRows_corankAtMostOne {n q : ℕ} (hn : 0 < n)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ) (hc : ∀ e, c e ≠ 0)
    (name : Fin q ≃ OldRows.Name (fun i p => p ∈ oldRetainedLines n hn i) O)
    (P : Matrix (Fin n) (OldRows.Vertex (Fin (2*n) ⊕ Fin (2*n)) (RetainedPlanePoint n) O) ℝ) :
    let rows := fun i => OldRows.formalRow c (name i)
    let actual := actualRows P rows
    let S := fun t => columnSet (combination rows t)
    (∀ t, combination actual t = 0 → (combination rows t).rank ≤ 2) →
    (∀ t s, combination actual t = 0 → combination actual s = 0 → t ≠ 0 → s ≠ 0 →
      Module.finrank ℝ (Funded.supportedFirstKernel P (S t ∪ S s)) ≤ 1) →
    (∀ t, combination actual t = 0 → t ≠ 0 → ∀ u, u ≠ 0 → u ∈ Funded.supportedFirstKernel P (S t) →
      ¬ Flag (inverseShifts c) u) → BaselineCorankAtMostOne actual := by
  intro rows actual S hrank hunion hflags
  exact namedOldRows_corankAtMostOne c hc name (fun hij hab hia hib hja hjb =>
    hab (oldLines_noFourCycle hn hij hia hib hja hjb)) P S hrank
    (fun t _ h => zero_off_columnSet (combination rows t) h) hunion hflags

end CriticalEmbedding.Incidence.OldClassification
