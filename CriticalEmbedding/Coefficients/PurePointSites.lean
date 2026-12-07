import CriticalEmbedding.Coefficients.OptionalMaskBudget
import CriticalEmbedding.Incidence.RetainedOldRows

/-! Point-donor neighborhoods for the old held table. Compact witnesses
use representatives with largest absolute coordinate equal to one. This
normalization is invariant under sign and exists for every nonzero vector.
It makes the favorable closed sets easy to project to the material space
without choosing an orientation of the relation line. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Function Incidence
open scoped Classical BigOperators Topology

section OldTable

variable {L A O : Type*} [Fintype L] [Fintype A] [Fintype O]
    {inc : L → A → Prop} [Fintype (OldRows.Edge inc)]

/-- On point slots the literal retained generators recover a diagonal
principal submatrix as soon as the edge coefficients vanish. -/
theorem purePoint_principal (c : OldRows.Edge inc → ℝ)
    (w : OldRows.Name inc O → ℝ) (hedge : ∀ e, w (.inr (.inl e)) = 0) :
    let a : A → OldRows.Vertex L A O := fun i => .inr (.inl i)
    (Fintype.linearCombination ℝ (OldRows.formalRow c) w).submatrix a a =
      Matrix.diagonal (fun i => w (.inl i)) := by
  classical
  ext i j
  rw [Fintype.linearCombination_apply]
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.sum_sum_type, hedge, zero_mul, Finset.sum_const_zero, zero_add]
  change (∑ k : A, w (.inl k) *
    ((if (Sum.inr (Sum.inl k) : OldRows.Vertex L A O) = .inr (.inl i) then (1:ℝ) else 0) *
     (if (Sum.inr (Sum.inl k) : OldRows.Vertex L A O) = .inr (.inl j) then (1:ℝ) else 0))) +
    (∑ o : O, w (.inr (.inr o)) *
      ((if (Sum.inr (Sum.inr o) : OldRows.Vertex L A O) = .inr (.inl i) then (1:ℝ) else 0) *
       (if (Sum.inr (Sum.inr o) : OldRows.Vertex L A O) = .inr (.inl j) then (1:ℝ) else 0))) = _
  by_cases hij : i = j
  · subst j
    simp [Matrix.diagonal_apply, mul_ite]
  · simp [Matrix.diagonal_apply, mul_ite, hij, Ne.symm hij]

theorem purePoint_card_of_oldRank (c : OldRows.Edge inc → ℝ)
    (w : OldRows.Name inc O → ℝ) (hedge : ∀ e, w (.inr (.inl e)) = 0)
    (hrank : (Fintype.linearCombination ℝ (OldRows.formalRow c) w).rank ≤ 2) :
    (Finset.univ.filter fun a : A => w (.inl a) ≠ 0).card ≤ 2 := by
  classical
  let a : A → OldRows.Vertex L A O := fun i => .inr (.inl i)
  have h := ((Fintype.linearCombination ℝ (OldRows.formalRow c) w).rank_submatrix_le a a).trans hrank
  rw [purePoint_principal c w hedge, Matrix.rank_diagonal] at h
  let e : ↥(Finset.univ.filter fun i : A => w (.inl i) ≠ 0) ≃ {i : A // w (.inl i) ≠ 0} :=
    { toFun := fun i => ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
      invFun := fun i => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_coe _).symm.le.trans ((Fintype.card_congr e).le.trans h)

end OldTable

section RelationLocus

variable {M A : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [Fintype A]
variable {n q : ℕ}

private def unitBox (q : ℕ) : Set (Fin q → ℝ) := Set.pi univ (fun _ => Icc (-1:ℝ) 1)

private theorem unitBox_compact (q : ℕ) : IsCompact (unitBox q) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem abs_le_one_of_box {w : Fin q → ℝ} (hw : w ∈ unitBox q) (i : Fin q) : |w i| ≤ 1 :=
  abs_le.mpr (hw i (mem_univ i))

theorem baselineRelations_proportional {rows : Fin q → Matrix (Fin n) (Fin n) ℝ}
    (hr : BaselineCorankAtMostOne rows) {w v : Fin q → ℝ} (hw : w ≠ 0)
    (hwk : combination rows w = 0) (hvk : combination rows v = 0) :
    ∃ c : ℝ, v = c • w := by
  let K := LinearMap.ker (combinationLinearMap rows)
  let W : K := ⟨w, hwk⟩
  let V : K := ⟨v, hvk⟩
  have hW : W ≠ 0 := fun h => hw (congrArg Subtype.val h)
  letI : Nontrivial K := ⟨⟨W, 0, hW⟩⟩
  have hd := Nat.le_antisymm hr (Module.finrank_pos (R := ℝ) (M := K))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hd hW V
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- A closed coordinate chart of the projectivized pure point relation
locus, projected to the actual material space. -/
def purePointCore (slot : A ↪ Fin q) (rows : M → Fin q → Matrix (Fin n) (Fin n) ℝ) (a : A) : Set M :=
  {x | ∃ w ∈ unitBox q, w (slot a) = 1 ∧ combination (rows x) w = 0 ∧
    ∀ i ∉ range slot, w i = 0}

theorem isClosed_materialCombination (rows : M → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ i a b, Continuous (fun x => rows x i a b)) :
    IsClosed {z : M × (Fin q → ℝ) | combination (rows z.1) z.2 = 0} := by
  have h : Continuous (fun z : M × (Fin q → ℝ) => combination (rows z.1) z.2) := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    change Continuous (fun z : M × (Fin q → ℝ) => (∑ i, z.2 i • rows z.1 i) a b)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp continuous_snd).mul ((hc i a b).comp continuous_fst))
  exact isClosed_eq h continuous_const

theorem purePointCore_compact (slot : A ↪ Fin q) (rows : M → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ i a b, Continuous (fun x => rows x i a b)) (a : A) :
    IsCompact (purePointCore slot rows a) := by
  let X : Set (M × (Fin q → ℝ)) := (univ : Set M) ×ˢ unitBox q
  let P : Set (M × (Fin q → ℝ)) := {z | z.2 (slot a) = 1}
  let R : Set (M × (Fin q → ℝ)) := {z | combination (rows z.1) z.2 = 0}
  let T : Set (M × (Fin q → ℝ)) := ⋂ i : {i : Fin q // i ∉ range slot}, {z | z.2 i.val = 0}
  have hP : IsClosed P := isClosed_eq ((continuous_apply _).comp continuous_snd) continuous_const
  have hT : IsClosed T := isClosed_iInter fun i =>
    isClosed_eq ((continuous_apply i.val).comp continuous_snd) continuous_const
  have hX : IsCompact X := isCompact_univ.prod (unitBox_compact q)
  have hcmp := (hX.inter_right (hP.inter ((isClosed_materialCombination rows hc).inter hT))).image continuous_fst
  convert hcmp using 1
  ext x
  constructor
  · rintro ⟨w, hw, ha, hr, ht⟩
    exact ⟨(x,w), ⟨⟨mem_univ _, hw⟩, ha, hr, mem_iInter.mpr (fun i => ht i.1 i.2)⟩, rfl⟩
  · rintro ⟨⟨y,w⟩, ⟨⟨_, hw⟩, ha, hr, ht⟩, rfl⟩
    exact ⟨w, hw, ha, hr, fun i hi => mem_iInter.mp ht ⟨i,hi⟩⟩

/-- Every pure nonzero relation has a signed, normalized representative in
one of the compact charts. At that point every coefficient has magnitude
at most that of the selected one. -/
theorem mem_purePointCore_of_relation (slot : A ↪ Fin q)
    (rows : M → Fin q → Matrix (Fin n) (Fin n) ℝ) {x : M}
    (w : Fin q → ℝ) (hw : w ≠ 0) (hr : combination (rows x) w = 0)
    (hpure : ∀ i ∉ range slot, w i = 0) :
    ∃ a, x ∈ purePointCore slot rows a := by
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q)) (fun k => |w k|)
    ⟨j, Finset.mem_univ _⟩
  have hi : w i ≠ 0 := by
    have h := (abs_pos.mpr hj).trans_le (hmax j (Finset.mem_univ _))
    exact abs_pos.mp h
  have him : i ∈ range slot := by by_contra h; exact hi (hpure i h)
  obtain ⟨a, rfl⟩ := him
  let c : ℝ := (w (slot a))⁻¹
  refine ⟨a, c • w, ?_, ?_, ?_, ?_⟩
  · intro k _
    apply abs_le.mp
    change |c * w k| ≤ 1
    rw [abs_mul]
    have h : |w k| ≤ |w (slot a)| := hmax k (Finset.mem_univ _)
    calc
      |c| * |w k| ≤ |c| * |w (slot a)| := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = 1 := by rw [← abs_mul]; simp [c, hi]
  · change c*w (slot a) = 1
    simp [c,hi]
  · change combinationLinearMap (rows x) (c • w) = 0
    rw [map_smul]
    change c • combination (rows x) w = 0
    simp [hr]
  · intro i hi
    change c*w i = 0
    simp [hpure i hi]

theorem purePointCore_card (slot : A ↪ Fin q) (rows : M → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hcor : ∀ x, BaselineCorankAtMostOne (rows x))
    (hrank : ∀ x w, combination (rows x) w = 0 → (∀ i ∉ range slot, w i = 0) →
      (Matrix.diagonal (fun a => w (slot a))).rank ≤ 2) (x : M) :
    (siteCoreNames (purePointCore slot rows) x).card ≤ 2 := by
  classical
  by_cases he : (siteCoreNames (purePointCore slot rows) x).Nonempty
  · obtain ⟨a, ha⟩ := he
    obtain ⟨w, _, hwa, hw, hp⟩ := (Finset.mem_filter.mp ha).2
    have hne : w ≠ 0 := by
      intro hz
      simpa [hz] using hwa
    have hr := hrank x w hw hp
    rw [Matrix.rank_diagonal] at hr
    let f : ↥(siteCoreNames (purePointCore slot rows) x) → {b : A // w (slot b) ≠ 0} := fun b =>
      ⟨b.1, by
        obtain ⟨v, _, hvb, hv, _⟩ := (Finset.mem_filter.mp b.2).2
        obtain ⟨c, hc⟩ := baselineRelations_proportional (hcor x) hne hw hv
        intro hz
        simpa [hc, hz] using hvb⟩
    have hi : Injective f := by
      intro b d hbd
      apply Subtype.ext
      exact congrArg (fun z : {b : A // w (slot b) ≠ 0} => z.val) hbd
    exact (Fintype.card_coe _).symm.le.trans ((Fintype.card_le_of_injective f hi).trans hr)
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp

private def weakAt (slot : A ↪ Fin q) (rows : M → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (a : A) (j : Fin q) : Set M :=
  {x | ∃ w ∈ unitBox q, |w j| = 1 ∧ combination (rows x) w = 0 ∧ |w (slot a)| ≤ 1/2}

private theorem weakAt_compact (slot : A ↪ Fin q) (rows : M → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ i a b, Continuous (fun x => rows x i a b)) (a : A) (j : Fin q) :
    IsCompact (weakAt slot rows a j) := by
  let X : Set (M × (Fin q → ℝ)) := (univ : Set M) ×ˢ unitBox q
  let P : Set (M × (Fin q → ℝ)) := {z | |z.2 j| = 1}
  let W : Set (M × (Fin q → ℝ)) := {z | |z.2 (slot a)| ≤ 1/2}
  have hP : IsClosed P := isClosed_eq (((continuous_apply _).comp continuous_snd).abs) continuous_const
  have hW : IsClosed W := isClosed_le (((continuous_apply _).comp continuous_snd).abs) continuous_const
  have hX : IsCompact X := isCompact_univ.prod (unitBox_compact q)
  have hcmp := (hX.inter_right (hP.inter ((isClosed_materialCombination rows hc).inter hW))).image continuous_fst
  convert hcmp using 1
  ext x
  constructor
  · rintro ⟨w, hw, ha, hr, ht⟩
    exact ⟨(x,w), ⟨⟨mem_univ _, hw⟩, ha, hr, ht⟩, rfl⟩
  · rintro ⟨⟨y,w⟩, ⟨⟨_, hw⟩, ha, hr, ht⟩, rfl⟩
    exact ⟨w, hw, ha, hr, ht⟩

private theorem purePointCore_not_weak (slot : A ↪ Fin q) (rows : M → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hcor : ∀ x, BaselineCorankAtMostOne (rows x)) (a : A) :
    purePointCore slot rows a ⊆ (⋃ j, weakAt slot rows a j)ᶜ := by
  rintro x ⟨w, hw, ha, hker, _⟩ hbad
  obtain ⟨j, v, _, hj, hvker, hvweak⟩ := mem_iUnion.mp hbad
  have hne : w ≠ 0 := by intro he; simpa [he] using ha
  obtain ⟨c, rfl⟩ := baselineRelations_proportional (hcor x) hne hker hvker
  change |c * w j| = 1 at hj
  change |c * w (slot a)| ≤ 1/2 at hvweak
  rw [ha, mul_one] at hvweak
  rw [abs_mul] at hj
  have := mul_le_mul_of_nonneg_left (abs_le_one_of_box hw j) (abs_nonneg c)
  linarith

/-- Material open neighborhoods for point eligibility, chosen before
colored site shrinking. Every normalized relation meeting such a region
has the strictly positive half bound, including mixed relations. Distinct
point names occurring on closed neighborhoods still number at most two. -/
theorem exists_purePoint_neighborhoods {H : Type*} [TopologicalSpace H] [SecondCountableTopology H]
    [ChartedSpace H M] (slot : A ↪ Fin q) (rows : M → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ i a b, Continuous (fun x => rows x i a b))
    (hcor : ∀ x, BaselineCorankAtMostOne (rows x))
    (hrank : ∀ x w, combination (rows x) w = 0 → (∀ i ∉ range slot, w i = 0) →
      (Matrix.diagonal (fun a => w (slot a))).rank ≤ 2)
    (U : A → Set M) (hU : ∀ a, IsOpen (U a)) (hcore : ∀ a, purePointCore slot rows a ⊆ U a) :
    ∃ V : A → Set M,
      (∀ a, IsOpen (V a) ∧ purePointCore slot rows a ⊆ V a ∧ closure (V a) ⊆ U a) ∧
      (∀ x, (siteCoreNames (fun a => closure (V a)) x).card ≤ 2) ∧
      ∀ a x, x ∈ closure (V a) → ∀ w : Fin q → ℝ,
        (∀ i, |w i| ≤ 1) → (∃ j, |w j| = 1) → combination (rows x) w = 0 → 1/2 < |w (slot a)| := by
  let K := purePointCore slot rows
  let G (a : A) := U a ∩ (⋃ j, weakAt slot rows a j)ᶜ
  have hopen (a : A) : IsOpen (G a) := (hU a).inter
    (isClosed_iUnion_of_finite (fun j => (weakAt_compact slot rows hc a j).isClosed)).isOpen_compl
  have hsub (a : A) : K a ⊆ G a := fun x hx =>
    ⟨hcore a hx, purePointCore_not_weak slot rows hcor a hx⟩
  obtain ⟨V, hV, hinc⟩ := exists_material_buffers_preserving_all_incidence (H := H) K G
    (purePointCore_compact slot rows hc) hopen hsub
  refine ⟨V, fun a => ⟨(hV a).1, (hV a).2.1, (hV a).2.2.1.trans inter_subset_left⟩, ?_, ?_⟩
  · intro x
    let t := siteCoreNames (fun a => closure (V a)) x
    have hn : (⋂ a ∈ t, K a).Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      intro h
      exact eq_empty_iff_forall_notMem.mp ((hinc t).mpr h) x
        (mem_iInter₂.mpr fun a ha => (Finset.mem_filter.mp ha).2)
    obtain ⟨y, hy⟩ := hn
    have hs : t ⊆ siteCoreNames K y := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_iInter₂.mp hy a ha⟩
    exact (Finset.card_le_card hs).trans (purePointCore_card slot rows hcor hrank y)
  · intro a x hx w hw hm hr
    by_contra! h
    obtain ⟨j,hj⟩ := hm
    apply ((hV a).2.2.1 hx).2
    exact mem_iUnion.mpr ⟨j, w, fun i _ => abs_le.mp (hw i), hj, hr, h⟩

/-- A colored core at a point tag only has to stay inside its named
eligibility neighborhood. Repeated marks cause no additional charge. -/
theorem pointTurnoffNames_card_of_subordinate {Site Line : Type*} [Fintype Site] [DecidableEq A]
    (tag : Site → A ⊕ Line) (K : Site → Set M) (V : A → Set M)
    (hsub : ∀ s a, tag s = .inl a → K s ⊆ closure (V a))
    (hcount : ∀ x, (siteCoreNames (fun a => closure (V a)) x).card ≤ 2) (x : M) :
    (pointTurnoffNames tag (siteCoreNames K x)).card ≤ 2 := by
  apply (Finset.card_le_card ?_).trans (hcount x)
  intro a ha
  obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.mp ha
  cases heq : tag s with
  | inl b =>
    have hab : a = b := by simpa [heq] using h
    subst b
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub s a heq ((Finset.mem_filter.mp hs).2)⟩
  | inr l => simp [heq] at h

end RelationLocus

section PhysicalOldPoints

variable {L A O M : Type*} [Fintype L] [Fintype A] [Fintype O]
    {inc : L → A → Prop} [Fintype (OldRows.Edge inc)]
    [TopologicalSpace M]
    [CompactSpace M] [T2Space M] {q n : ℕ}

/-- The point injection uses the same held row enumeration as the actual
matrix. No relabeling of a coefficient is chosen at a material point. -/
def oldPointSlot (name : Fin q ≃ OldRows.Name inc O) : A ↪ Fin q where
  toFun := fun a => name.symm (.inl a)
  inj' := fun _ _ h => Sum.inl.inj (name.symm.injective h)

/-- Specialize the compact core election to the formal, named held
table. The old rank-exclusion theorem is queried only on an actual null
relation with all nonpoint coefficients zero. -/
theorem exists_oldPoint_eligibility {H : Type*} [TopologicalSpace H] [SecondCountableTopology H]
    [ChartedSpace H M] (name : Fin q ≃ OldRows.Name inc O)
    (c : OldRows.Edge inc → ℝ) (rows : M → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ i a b, Continuous (fun x => rows x i a b))
    (hcor : ∀ x, BaselineCorankAtMostOne (rows x))
    (hformal : ∀ x w, combination (rows x) w = 0 → (∀ i ∉ range (oldPointSlot name), w i = 0) →
      (combination (fun i => OldRows.formalRow c (name i)) w).rank ≤ 2)
    (U : A → Set M) (hU : ∀ a, IsOpen (U a))
    (hcore : ∀ a, purePointCore (oldPointSlot name) rows a ⊆ U a) :
    ∃ V : A → Set M,
      (∀ a, IsOpen (V a) ∧ purePointCore (oldPointSlot name) rows a ⊆ V a ∧ closure (V a) ⊆ U a) ∧
      (∀ x, (siteCoreNames (fun a => closure (V a)) x).card ≤ 2) ∧
      ∀ a x, x ∈ closure (V a) → ∀ w : Fin q → ℝ,
        (∀ i, |w i| ≤ 1) → (∃ j, |w j| = 1) → combination (rows x) w = 0 →
          1/2 < |w (oldPointSlot name a)| := by
  refine exists_purePoint_neighborhoods (H := H) (oldPointSlot name) rows hc hcor ?_ U hU hcore
  intro x w hnull hpure
  let t : OldRows.Name inc O → ℝ := fun j => w (name.symm j)
  have he (e : OldRows.Edge inc) : t (.inr (.inl e)) = 0 := by
    apply hpure
    rintro ⟨a, ha⟩
    have h : (Sum.inl a : OldRows.Name inc O) = .inr (.inl e) := name.symm.injective ha
    cases h
  have hrel : combination (fun i => OldRows.formalRow c (name i)) w =
      Fintype.linearCombination ℝ (OldRows.formalRow c) t := by
    simpa [combination, t, Fintype.linearCombination_apply] using name.sum_comp
      (fun j => w (name.symm j) • OldRows.formalRow c j)
  have hfull := hformal x w hnull hpure
  rw [hrel] at hfull
  let inj : A → OldRows.Vertex L A O := fun a => .inr (.inl a)
  have h := ((Fintype.linearCombination ℝ (OldRows.formalRow c) t).rank_submatrix_le inj inj).trans hfull
  rw [purePoint_principal c t he] at h
  exact h

end PhysicalOldPoints

#print axioms purePoint_card_of_oldRank
#print axioms exists_oldPoint_eligibility

end CriticalEmbedding.Coefficients
