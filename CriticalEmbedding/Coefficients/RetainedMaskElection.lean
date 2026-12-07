import CriticalEmbedding.Coefficients.PurePointSites
import CriticalEmbedding.Incidence.FlaggedStarRewrite
import Mathlib.Topology.VectorBundle.Riemannian

/-! The point and flagged-line cutoffs on nontrivial material bundles.
Global scalar Gram readings recover exactly the relations among the named
sections in each material fiber. They are only used to construct compact
sets and their open buffers. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Function Bundle Manifold Incidence Incidence.OldClassification Continuation
open scoped Classical BigOperators Topology InnerProductSpace ContDiff

section Gram

variable {J W : Type*} [Fintype J] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Read a vector through inner products with the whole original family,
then restrict to vectors in the span of this family. -/
def fiberGram (R : J → W) : Matrix (Fin (Fintype.card J)) J ℝ :=
  fun k i => ⟪R i, R ((Fintype.equivFin J).symm k)⟫_ℝ

private theorem inner_sum_eq_zero_iff (R : J → W) (t : J → ℝ) :
    (∀ j, ⟪∑ i, t i • R i, R j⟫_ℝ = 0) ↔ (∑ i, t i • R i) = 0 := by
  constructor
  · intro h
    have hz : ⟪∑ i, t i • R i, ∑ j, t j • R j⟫_ℝ = 0 := by
      rw [inner_sum]
      simp [real_inner_smul_right, h]
    by_contra hn
    exact (real_inner_self_pos.mpr hn).ne' hz
  · intro h j
    rw [h, inner_zero_left]

theorem fiberGram_mulVec_eq_zero_iff (R : J → W) (t : J → ℝ) :
    (fiberGram R).mulVec t = 0 ↔ (∑ i, t i • R i) = 0 := by
  have he (k : Fin (Fintype.card J)) : (fiberGram R).mulVec t k =
      ⟪∑ i, t i • R i, R ((Fintype.equivFin J).symm k)⟫_ℝ := by
    simp only [Matrix.mulVec, dotProduct, fiberGram, sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← inner_sum_eq_zero_iff]
  constructor
  · intro hm j
    simpa only [he, Equiv.symm_apply_apply, Pi.zero_apply] using congrFun hm ((Fintype.equivFin J) j)
  · intro h
    exact funext fun k => (he k).trans (h _)

variable {q : ℕ}

/-- Encode each true held section by its Gram row. Repeating each scalar
across the final matrix index fits the existing held relation API without
a nonempty-index hypothesis. -/
def fiberHeldRows (R : Fin q → W) : Fin q → Matrix (Fin q) (Fin q) ℝ :=
  fun i j _ => ⟪R i, R j⟫_ℝ

theorem fiberHeldRows_combination_iff (R : Fin q → W) (t : Fin q → ℝ) :
    combination (fiberHeldRows R) t = 0 ↔ (∑ i, t i • R i) = 0 := by
  have h (j k : Fin q) : combination (fiberHeldRows R) t j k = ⟪∑ i, t i • R i, R j⟫_ℝ := by
    simp [combination, fiberHeldRows, Matrix.sum_apply, Matrix.smul_apply, sum_inner, real_inner_smul_left]
  rw [← inner_sum_eq_zero_iff]
  constructor
  · intro hm j
    exact (h j j).symm.trans (congrFun (congrFun hm j) j)
  · intro hs
    exact funext fun j => funext fun k => (h j k).trans (hs j)

theorem fiberHeldRows_ker (R : Fin q → W) :
    (combinationLinearMap (fiberHeldRows R)).ker = (Fintype.linearCombination ℝ R).ker := by
  ext t
  change combination (fiberHeldRows R) t = 0 ↔ Fintype.linearCombination ℝ R t = 0
  rw [Fintype.linearCombination_apply]
  exact fiberHeldRows_combination_iff R t

end Gram

section Bundle

variable {M S : Type*} [TopologicalSpace M] [NormedAddCommGroup S] [NormedSpace ℝ S]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace S W)] [FiberBundle S W] [VectorBundle ℝ S W]
  [IsContinuousRiemannianBundle S W]

theorem continuous_fiberGram {J : Type*} [Fintype J] (R : (x : M) → J → W x)
    (hc : ∀ i, Continuous (fun x => TotalSpace.mk' S x (R x i))) (k : Fin (Fintype.card J)) (i : J) :
    Continuous (fun x => fiberGram (R x) k i) :=
  (hc i).inner_bundle (hc _)

theorem continuous_fiberHeldRows {q : ℕ} (R : (x : M) → Fin q → W x)
    (hc : ∀ i, Continuous (fun x => TotalSpace.mk' S x (R x i))) (i j k : Fin q) :
    Continuous (fun x => fiberHeldRows (R x) i j k) :=
  (hc i).inner_bundle (hc j)

variable [CompactSpace M] [T2Space M]

/-- The old flags are computed from actual covector sections even when
their material bundle has no global frame. The unique-short-null test is
queried on the literal sums of these sections. -/
theorem physical_flag_cores {L A : Type*} [Fintype L] [Fintype A]
    (r : L → A → ℝ) (R : (x : M) → L ⊕ A → W x)
    (hc : ∀ i, Continuous (fun x => TotalSpace.mk' S x (R x i)))
    (hrect : NoRectangle r) {d : ℕ} (hd : 3 ≤ d)
    (hshort : ∀ x (u v : L ⊕ A → ℝ), u ≠ 0 → supportCard u ≤ d → (∑ i, u i • R x i) = 0 →
      v ≠ 0 → supportCard v ≤ d → (∑ i, v i • R x i) = 0 → ∃ c : ℝ, c ≠ 0 ∧ v = c • u) :
    let P := fun x => fiberGram (R x)
    let F := criticalLine r P
    let V := fun i => regularRegion r P (fun j => j.1 ≠ i)
    (∀ i, IsCompact (F i) ∧ IsOpen (V i) ∧ F i ⊆ V i) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
      ∀ i x, x ∈ F i ↔ ∃ j : FlagLabel L A, j.1 = i ∧ Issued r j ∧
        (∑ a, flagVector r j a • R x a) = 0 := by
  intro P F V
  have hP := continuous_fiberGram R hc
  have hu (x : M) : UniqueShortNull (P x) d := fun u v h k =>
    hshort x u v h.1 h.2.1 ((fiberGram_mulVec_eq_zero_iff _ _).mp h.2.2)
      k.1 k.2.1 ((fiberGram_mulVec_eq_zero_iff _ _).mp k.2.2)
  have hkeep := criticalLine_subset_other_regular hrect hu hd
  refine ⟨fun i => ⟨(isOpen_regularRegion r P hP (fun j => j.1 = i)).isClosed_compl.isCompact,
      isOpen_regularRegion r P hP _, hkeep i⟩, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨t, ht, hissued, hz⟩ := mem_criticalLine.mp hxj
    exact (hkeep i hxi) t (fun h => hij (h.symm.trans ht)) hissued hz
  · intro i x
    rw [mem_criticalLine]
    constructor
    · rintro ⟨j,hj,hissued,hzero⟩
      exact ⟨j,hj,hissued,(fiberGram_mulVec_eq_zero_iff (R x) (flagVector r j)).mp
        ((mulVec_flagVector (fiberGram (R x)) r j).trans hzero)⟩
    · rintro ⟨j,hj,hissued,hzero⟩
      exact ⟨j,hj,hissued,(mulVec_flagVector (fiberGram (R x)) r j).symm.trans
        ((fiberGram_mulVec_eq_zero_iff (R x) (flagVector r j)).mpr hzero)⟩

/-- Actual bundle rows give point-eligibility neighborhoods, with no
global material chart or trivialization. Equality of their relation
spaces with the global Gram observations is derived above. -/
theorem physical_point_neighborhoods {H : Type*} [TopologicalSpace H] [SecondCountableTopology H]
    [ChartedSpace H M] {L A O : Type*} [Fintype L] [Fintype A] [Fintype O]
    {inc : L → A → Prop} [Fintype (OldRows.Edge inc)] {q : ℕ}
    (name : Fin q ≃ OldRows.Name inc O) (c : OldRows.Edge inc → ℝ) (R : (x : M) → Fin q → W x)
    (hc : ∀ i, Continuous (fun x => TotalSpace.mk' S x (R x i)))
    (hcor : ∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (R x)).ker ≤ 1)
    (hformal : ∀ x w, (∑ i, w i • R x i) = 0 → (∀ i ∉ range (oldPointSlot name), w i = 0) →
      (combination (fun i => OldRows.formalRow c (name i)) w).rank ≤ 2)
    (U : A → Set M) (hU : ∀ a, IsOpen (U a))
    (hcore : ∀ a, purePointCore (oldPointSlot name) (fun x => fiberHeldRows (R x)) a ⊆ U a) :
    ∃ V : A → Set M,
      (∀ a, IsOpen (V a) ∧ closure (V a) ⊆ U a) ∧
      (∀ x (w : Fin q → ℝ), w ≠ 0 → (∑ i, w i • R x i) = 0 → (∀ i ∉ range (oldPointSlot name), w i = 0) →
        ∃ a, x ∈ V a) ∧
      (∀ x, (siteCoreNames (fun a => closure (V a)) x).card ≤ 2) ∧
      ∀ a x, x ∈ closure (V a) → ∀ w : Fin q → ℝ,
        (∀ i, |w i| ≤ 1) → (∃ j, |w j| = 1) → (∑ i, w i • R x i) = 0 →
          1/2 < |w (oldPointSlot name a)| := by
  let B := fun x => fiberHeldRows (R x)
  have hB (x : M) : BaselineCorankAtMostOne (B x) := by
    unfold BaselineCorankAtMostOne
    rw [fiberHeldRows_ker]
    exact hcor x
  obtain ⟨V, hV, hcount, hstrong⟩ := exists_oldPoint_eligibility (H := H) name c B
    (continuous_fiberHeldRows R hc) hB
    (fun x w h => hformal x w ((fiberHeldRows_combination_iff _ _).mp h)) U hU hcore
  refine ⟨V, fun a => ⟨(hV a).1, (hV a).2.2⟩, ?_, hcount, ?_⟩
  · intro x w hw hk hp
    obtain ⟨a, ha⟩ := mem_purePointCore_of_relation (oldPointSlot name) B w hw
      ((fiberHeldRows_combination_iff _ _).mpr hk) hp
    exact ⟨a, (hV a).2.1 ha⟩
  · exact fun a x hx w hw hm hk => hstrong a x hx w hw hm ((fiberHeldRows_combination_iff _ _).mpr hk)

end Bundle

section RetainedElection

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _

abbrev OldRetainedInc {n : ℕ} (hn : 0 < n) (l : RetainedOldLineName n) (a : RetainedPlanePoint n) : Prop :=
  a ∈ oldRetainedLines n hn l

local instance {n : ℕ} (hn : 0 < n) : Fintype (OldRows.Edge (OldRetainedInc hn)) := Fintype.ofFinite _

variable {Site O M H E S T : Type*} [Fintype Site] [Fintype O]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {W D : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, NormedAddCommGroup (D x)] [∀ x, InnerProductSpace ℝ (D x)]
  [TopologicalSpace (TotalSpace S W)] [FiberBundle S W] [VectorBundle ℝ S W] [IsContinuousRiemannianBundle S W]
  [TopologicalSpace (TotalSpace T D)] [FiberBundle T D] [VectorBundle ℝ T D] [IsContinuousRiemannianBundle T D]

/-- On the retained plane, simultaneously elect the admissible point
regions, the actual critical-line masks, and the smooth donor switches.
The colored cores chosen afterward only need to be subordinate to their
elected point regions. Both the erased-row and optional-score inputs can
read exactly the inner donor array produced here. -/
theorem exists_physical_retained_masks {n q d : ℕ} (htail : 6400*(2048+1) ≤ n) (hd : 3 ≤ d)
    (c : OldRows.Edge (OldRetainedInc (n := n) (by omega)) → ℝ)
    (name : Fin q ≃ OldRows.Name (OldRetainedInc (n := n) (by omega)) O)
    (held : (x : M) → Fin q → W x)
    (firsts : (x : M) → OldRows.Vertex (RetainedOldLineName n) (RetainedPlanePoint n) O → D x)
    (hh : ∀ i, Continuous (fun x => TotalSpace.mk' S x (held x i)))
    (hf : ∀ i, Continuous (fun x => TotalSpace.mk' T x (firsts x i)))
    (hcor : ∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (held x)).ker ≤ 1)
    (hformal : ∀ x w, (∑ i, w i • held x i) = 0 → (∀ i ∉ range (oldPointSlot name), w i = 0) →
      (combination (fun i => OldRows.formalRow c (name i)) w).rank ≤ 2)
    (hshort : ∀ x u v, u ≠ 0 → supportCard u ≤ d → (∑ i, u i • firsts x i) = 0 →
      v ≠ 0 → supportCard v ≤ d → (∑ i, v i • firsts x i) = 0 → ∃ c : ℝ, c ≠ 0 ∧ v = c • u)
    (Upt : RetainedPlanePoint n → Set M) (hUpt : ∀ a, IsOpen (Upt a))
    (hcore : ∀ a, purePointCore (oldPointSlot name) (fun x => fiberHeldRows (held x)) a ⊆ Upt a) :
    let r := inverseShifts (O := O) c
    let P := fun x => fiberGram (firsts x)
    let F := criticalLine r P
    let Vf := fun l => regularRegion r P (fun j => j.1 ≠ l)
    ∃ S₀ : Set (Site → M → ℝ), ∃ L₀ : Set (RetainedOldLineName n → M → ℝ),
      S₀.Countable ∧ L₀.Countable ∧ ∃ A : RetainedPlanePoint n → Set M,
      (∀ p, IsOpen (A p) ∧ closure (A p) ⊆ Upt p) ∧
      (∀ x (w : Fin q → ℝ), w ≠ 0 → (∑ i, w i • held x i) = 0 → (∀ i ∉ range (oldPointSlot name), w i = 0) →
        ∃ p, x ∈ A p) ∧
      (∀ p x, x ∈ closure (A p) → ∀ w : Fin q → ℝ, (∀ i, |w i| ≤ 1) →
        (∃ j, |w j| = 1) → (∑ i, w i • held x i) = 0 → 1/2 < |w (oldPointSlot name p)|) ∧
      (∀ l x, x ∈ F l ↔ ∃ j : FlagLabel (RetainedOldLineName n) (RetainedPlanePoint n ⊕ O),
        j.1 = l ∧ Issued r j ∧ (∑ a, flagVector r j a • firsts x a) = 0) ∧
      ∀ (tag : Site → RetainedPlanePoint n ⊕ RetainedOldLineName n) (K U : Site → Set M)
        (color : Site → Fin (siteColorBound (2^retainedPlaneExponent n+1))),
      (∀ s, IsCompact (K s) ∧ IsOpen (U s) ∧ K s ⊆ U s) →
      (∀ s t, s ≠ t → color s = color t → Disjoint (K s) (K t)) →
      (∀ s p, tag s = .inl p → K s ⊆ closure (A p)) →
      ∃ f ∈ L₀, ∃ sf ∈ L₀, ∃ a ∈ S₀, ∃ sw ∈ S₀,
        OldMaskLayout I (retainedPointStar (n := n) (by omega)) tag K U F Vf (retainedOldMaskLoss n)
          f sf a sw ∧
        (123*n+39)/40 + retainedOldMaskLoss n ≤ (31*n+9)/10 ∧
        ∀ x, (Finset.univ.filter fun i =>
          oldOptionalMask (retainedPointStar (n := n) (by omega)) tag sf sw i x = 0).card ≤
            retainedOldMaskLoss n := by
  letI : SecondCountableTopology H := I.secondCountableTopology
  intro r P F Vf
  have hn : 0 < n := by omega
  obtain ⟨hF, hdisj, hflag⟩ := physical_flag_cores r firsts hf (retained_noRectangle (O := O) hn c) hd hshort
  obtain ⟨A, hA, hcov, hcount, hstrong⟩ := physical_point_neighborhoods (H := H) name c held hh hcor hformal
    Upt hUpt hcore
  obtain ⟨S₀, L₀, hS, hL, hselect⟩ := exists_retained_old_masks (Site := Site) (M := M) I htail
  refine ⟨S₀, L₀, hS, hL, A, hA, hcov, hstrong, hflag, ?_⟩
  intro tag K U color hKU hc hs
  exact hselect tag K U F Vf color hKU hF hc hdisj (pointTurnoffNames_card_of_subordinate tag K A hs hcount)

end RetainedElection

#print axioms physical_flag_cores
#print axioms exists_physical_retained_masks

end CriticalEmbedding.Coefficients
