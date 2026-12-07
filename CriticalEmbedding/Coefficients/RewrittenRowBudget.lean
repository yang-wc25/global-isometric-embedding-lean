import CriticalEmbedding.Coefficients.RewrittenRowEmbedding

/-! Sparse graphs of the actual padded rewritten combinations. Only the
genuine original isolates consume the long-support allowance. The moved
edges at a mark inject into the points of a single old line. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {A L I₀ Q T : Type*} [Fintype A] [Fintype L] [Fintype I₀] [Fintype Q] [Fintype T]
  {inc : L → A → Prop} [Fintype (Edge inc)] {m q n s v : ℕ}

def genuineActive (o : Option L)
    (name : Fin q ≃ FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T) (w : Fin q → ℝ) : Finset I₀ :=
  Finset.univ.filter fun i => w (ordinarySlot name (.inl i)) ≠ 0

theorem genuineActive_original (o : Option L) (name : Fin q ≃ FullName (Name inc I₀) Q T) (w : Fin q → ℝ) :
    genuineActive o (name.trans (fullEquiv o)) w = activeOrdinary name w := by
  ext i
  change i∈Finset.univ.filter _ ↔ i∈Finset.univ.filter _
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem ambient_ordinary_at (o : Option L)
    (name : Fin q ≃ FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T)
    (allName : Fin s ≃ FullName (Name inc (I₀ ⊕ Edge inc)) Q T) (i : I₀ ⊕ Moved inc o) :
    ordinarySlot allName (isolateEmbedding o i) = nameInclusion o name allName (ordinarySlot name i) := by
  simp [nameInclusion,ordinarySlot,ordinaryName,ambientName,Function.Embedding.sumMap]

theorem unused_edge_outside (o : Option L)
    (name : Fin q ≃ FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T)
    (allName : Fin s ≃ FullName (Name inc (I₀ ⊕ Edge inc)) Q T) (t : Edge inc) (ht : some t.val.1 ≠ o) :
    ordinarySlot allName (.inr t) ∉ range (nameInclusion o name allName) := by
  rintro ⟨j,hj⟩
  have he : ambientName o (name j) = ordinaryName (.inr t) := by
    change allName.symm (ambientName o (name j))=allName.symm (ordinaryName (.inr t)) at hj
    exact allName.symm.injective hj
  rcases h : name j with (p | (e | (i | f))) | b <;> try rw [h] at he
  · cases he
  · cases he
  · cases he
  · have hft : f.val = t := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj he)))
    exact ht (hft ▸ f.property)
  · cases he

/-- All nonzero ambient ordinary coefficients are supported on genuine
active original positions together with the edges from the deleted
line. The other potential edge slots add no fee at this mark. -/
theorem padded_active_bound (o : Option L)
    (name : Fin q ≃ FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T)
    (allName : Fin s ≃ FullName (Name inc (I₀ ⊕ Edge inc)) Q T) (w : Fin q → ℝ) :
    (activeOrdinary allName (ambientCoefficient (nameInclusion o name allName) w)).card ≤
      (genuineActive o name w).card + Fintype.card A := by
  let f := nameInclusion o name allName
  let in₁ : I₀ ↪ I₀ ⊕ Edge inc := Function.Embedding.inl
  let in₂ : Moved inc o ↪ I₀ ⊕ Edge inc := (Function.Embedding.subtype _).trans Function.Embedding.inr
  let K := (genuineActive o name w).map in₁ ∪ Finset.univ.map in₂
  have hsub : activeOrdinary allName (ambientCoefficient f w) ⊆ K := by
    intro t ht
    have hne := (Finset.mem_filter.mp ht).2
    rcases t with i | e
    · have hid : ordinarySlot allName (.inl i) = f (ordinarySlot name (.inl i)) :=
        ambient_ordinary_at o name allName (.inl i)
      rw [hid,ambientCoefficient_at] at hne
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩,rfl⟩)
    · by_cases h : some e.val.1 = o
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨e,h⟩,Finset.mem_univ _,rfl⟩)
      · exact (hne (ambientCoefficient_outside f w _ (unused_edge_outside o name allName e h))).elim
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
    simp only [Finset.card_map,Finset.card_univ]
    exact Nat.add_le_add_left (moved_card_le_points (inc := inc) o) _))

def rewrittenPlaneFintype (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
def rewrittenFlagFintype (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

abbrev oldIncidence (hn : 0 < n) (l : OldLine n) (p : RetainedPlanePoint n) := p ∈ oldRetainedLines n hn l

private theorem trim_rewritten_rows {Z F L' : Type*} [Fintype Z] [Fintype F]
    (hn : 9≤n) (split : Fin v ≃ Z ⊕ F) (K : Finset Z) (whole : Fin v → Finset (Fin v))
    (M : Matrix (Fin v) (Fin v) ℝ) (diag : L' → Fin v)
    (degree : ∀ i,(whole i).card ≤ extendedDegree (oldDegree n)+1)
    (closed : ∀ l,diag l∈whole (diag l)) (special : ∀ l z,split (diag l)≠Sum.inl z)
    (support : ∀ i j,j∉whole i → M i j=0)
    (inactive : ∀ i z,split i=Sum.inl z → z∉K → ∀ j,M i j=0)
    (size : Fintype.card F≤7000000*n) (active : K.card≤39*n) :
    ∃ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      (∀ l,diag l∈g.val (diag l)) ∧ ∀ i j,j∉g.val i → M i j=0 := by
  let rows := retainedRows split K
  let g := trim whole rows
  have rowSize : rows.card≤7000039*n := by
    have h := retainedRows_card split K
    change rows.card ≤ _ at h
    omega
  have area : ∑ i,(g i).card ≤ 6000000000*n*(Nat.sqrt n+1) := by
    calc
      _ ≤ rows.card*(846*(Nat.sqrt n+1)) := trim_sum whole rows _ (fun i => (degree i).trans (closed_star_846 hn))
      _ ≤ (7000039*n)*(846*(Nat.sqrt n+1)) := Nat.mul_le_mul_right _ rowSize
      _ = (7000039*846)*n*(Nat.sqrt n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  refine ⟨⟨g,fun i => (trim_card whole rows i).trans (degree i),area⟩,?_,?_⟩
  · intro l
    have inside : diag l∈rows := by
      by_contra h
      obtain ⟨z,eq,_⟩ := missing_row split K _ h
      exact special l z eq
    simpa only [g,trim,if_pos inside] using closed l
  · intro i j hj
    by_cases hi : i∈rows
    · exact support i j (fun h => hj (by simpa only [g,trim,if_pos hi] using h))
    · obtain ⟨z,eq,hz⟩ := missing_row split K i hi
      exact inactive i z eq hz j

private theorem inactive_funded_row {W : Type*} [Fintype W]
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin q ≃ FullName (Name inc W) Q T) (w : Fin q → ℝ)
    (z : W) (hz : z ∉ activeOrdinary name w) (i : AllVertices L A W (Fin (m+12)) Q T) :
    combination (fundedSquares layout enabled c name) w (ordinaryVertex z) i=0 := by
  have zero : w (ordinarySlot name z)=0 := by
    by_contra h
    exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  change (∑ j,w j • fundedSquares layout enabled c name j) (ordinaryVertex z) i = 0
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h : name t=ordinaryName z
  · have ht : t=ordinarySlot name z := name.injective (h.trans (name.apply_symm_apply _).symm)
    simp [ht,zero]
  · change w t*(tableFirst layout enabled (old c) (fallback c) (name t) (ordinaryVertex z)*_)=0
    rw [ordinary_entry,if_neg h,zero_mul,mul_zero]

private theorem ambient_combination_symmetric {W : Type*} [Fintype W]
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin q ≃ FullName (Name inc W) Q T) (w : Fin q → ℝ) :
    (combination (fundedSquares layout enabled c name) w).IsSymm := by
  ext i j
  change (∑ k,w k • fundedSquares layout enabled c name k) j i =
    (∑ k,w k • fundedSquares layout enabled c name k) i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun k _ => congrArg (fun z : ℝ => w k*z) (mul_comm _ _))

def rewrittenLineGraph {L' R : Type*} (n Δ : ℕ) (diag : L' → Fin v)
    (M : R → Matrix (Fin v) (Fin v) ℝ) (short : R → Prop) : Prop :=
  ∃ whole : Fin v → Finset (Fin v),(∀ i,(whole i).card≤Δ+1) ∧
    (∀ j,diag j∈whole (diag j)) ∧
    (∀ w,(M w).IsSymm ∧ ∀ i j,j∉whole i → M w i j=0) ∧
    ∀ w,short w → ∃ g : SparseStarMenu n v 6000000000 Δ,
      (∀ j,diag j∈g.val (diag j)) ∧ ∀ i j,j∉g.val i → M w i j=0

/-- The untrimmed formal combination in the full physical register. -/
def fullRegisteredMatrix (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) {I : Type*} [Fintype I] (full : Fin s ≃ FullName (Name inc I) Q T)
    (e : Fin v → FundingVertex L A I Q T m) (w : Fin s → ℝ) : Matrix (Fin v) (Fin v) ℝ :=
  (combination (fundedSquares layout enabled c full) w).submatrix e e

/-- The actual zero-padded rewritten matrix on the same ambient positions. -/
def rewrittenRegisteredMatrix (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I₀) Q T) (o : Option L)
    (e : Fin v → FundingVertex L A (I₀ ⊕ Edge inc) Q T m) (w : Fin q → ℝ) : Matrix (Fin v) (Fin v) ℝ :=
  (paddedSquare (vertexEmbedding o) (combination (fundedSquares layout enabled (keptScale c o)
    (name.trans (fullEquiv o))) w)).submatrix e e

private theorem ambient_graph_rows {W : Type*} [Fintype W]
    (hn : 9≤n) (pos : 0<n) (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j,l a j≠0) (hr : ∀ a j,r a j≠0)
    (enabled : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j,c j≠0)
    (name : Fin s ≃ FullPositions n pos W) :
    let Δ := extendedDegree (oldDegree n)
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    rewrittenLineGraph n Δ (fun j : OldLine n => e.symm (.inl (.inl j)))
      (fullRegisteredMatrix layout enabled c name e) (fun w => (activeOrdinary name w).card≤39*n) := by
  intro Δ layout
  let B := fundedSquares layout enabled c name
  let S : PhysicalVertices n W → Finset (PhysicalVertices n W) := fullStar (oldStar (oldIncidence pos)) layout
  let whole (i : Fin v) := (S (e i)).map e.symm.toEmbedding
  have degree (i : Fin v) : (whole i).card≤Δ+1 := by
    rw [show (whole i).card=(S (e i)).card from Finset.card_map _]
    exact (named_fullStar_card (fun j => (oldLineDegree pos j).le) (oldPointDegree_le pos) l r hl hr (e i)).trans (Nat.le_succ _)
  have closed (j : OldLine n) : e.symm (.inl (.inl j))∈whole (e.symm (.inl (.inl j))) := by
    apply Finset.mem_map.mpr
    refine ⟨.inl (.inl j),?_,rfl⟩
    rw [e.apply_symm_apply]
    simp only [S,fullStar,Finset.mem_image]
    refine ⟨.inl j,?_,rfl⟩
    simp [oldStar]
  have support (w : Fin s → ℝ) (i j : Fin v) (hj : j∉whole i) : combination B w (e i) (e j)=0 :=
    baseline_supported layout enabled c hc name w (e i) (e j)
      (fun h => hj (Finset.mem_map.mpr ⟨e j,h,e.symm_apply_apply j⟩))
  refine ⟨whole,degree,closed,fun w => ⟨(ambient_combination_symmetric layout enabled c name w).submatrix e,support w⟩,?_⟩
  intro w active
  let split : Fin v ≃ W ⊕ PhysicalVertices n Empty := e.trans splitOrdinary
  apply trim_rewritten_rows hn split (activeOrdinary name w) whole ((combination B w).submatrix e e)
    (fun j : OldLine n => e.symm (.inl (.inl j))) degree closed _ (support w) _ (special_card_le pos) active
  · intro j z he
    change splitOrdinary (e (e.symm (.inl (.inl j))))=Sum.inl z at he
    rw [e.apply_symm_apply] at he
    cases he
  · intro i z he hz j
    have eq : e i=ordinaryVertex z := splitOrdinary.injective he
    change combination B w (e i) (e j)=0
    rw [eq]
    exact inactive_funded_row layout enabled c name w z hz (e j)

private theorem pull_graph_with_lines {L' R S : Type*} (diag : L' → Fin v) (Δ : ℕ)
    (M : R → Matrix (Fin v) (Fin v) ℝ) (N : S → Matrix (Fin v) (Fin v) ℝ)
    (p : R → Prop) (t : S → Prop) (u : R → S) (same : ∀ w,M w=N (u w))
    (short : ∀ w,p w → t (u w)) (graph : rewrittenLineGraph n Δ diag N t) :
    rewrittenLineGraph n Δ diag M p := by
  obtain ⟨whole,degrees,closed,full,small⟩ := graph
  refine ⟨whole,degrees,closed,?_,?_⟩
  · intro w
    rw [same w]
    exact full (u w)
  · intro w hw
    rw [same w]
    exact small (u w) (short w hw)

private theorem compensated_count (o : Option L)
    (name : Fin q ≃ FullName (Name inc I₀) Q T)
    (full : Fin s ≃ FullName (Name inc (I₀ ⊕ Edge inc)) Q T)
    (w : Fin q → ℝ) (limit : Fintype.card A ≤ 36*n)
    (hw : unrelatedCount (ordinarySlots name) w≤3*n) :
    (activeOrdinary full (ambientCoefficient (nameInclusion o (name.trans (fullEquiv o)) full) w)).card≤39*n := by
  have counts := padded_active_bound o (name.trans (fullEquiv o)) full w
  rw [genuineActive_original] at counts
  have original : (activeOrdinary name w).card≤3*n := (activeOrdinary_card name w).le.trans hw
  exact counts.trans ((Nat.add_le_add original limit).trans (by omega))

private theorem old_point_allowance (pos : 0<n) : Fintype.card (RetainedPlanePoint n)≤36*n := by
  have h := oldVertexCount_le pos
  rw [Nat.card_sum,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  omega

private theorem padded_submatrix_identity {V : Type*}
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c : Edge inc → ℝ) (o : Option L)
    (name : Fin q ≃ FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T)
    (full : Fin s ≃ FullName (Name inc (I₀ ⊕ Edge inc)) Q T)
    (e : V → FundingVertex L A (I₀ ⊕ Edge inc) Q T m) (w : Fin q → ℝ) :
    (paddedSquare (vertexEmbedding o) (combination (fundedSquares layout en (keptScale c o) name) w)).submatrix e e =
      (combination (fundedSquares layout en c full) (ambientCoefficient (nameInclusion o name full) w)).submatrix e e :=
  congrArg (fun X => Matrix.submatrix X e e) (padded_funded_table layout en c o name full w)

private theorem padded_registered_graph (Δ : ℕ) (diag : L → Fin v)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I₀) Q T) (o : Option L)
    (e : Fin v → FundingVertex L A (I₀ ⊕ Edge inc) Q T m) (hA : Fintype.card A≤36*n)
    (graph : ∀ {s : ℕ} (full : Fin s ≃ FullName (Name inc (I₀ ⊕ Edge inc)) Q T),
      rewrittenLineGraph n Δ diag (fullRegisteredMatrix layout enabled c full e)
        (fun w => (activeOrdinary full w).card≤39*n)) :
    rewrittenLineGraph n Δ diag (rewrittenRegisteredMatrix layout enabled c name o e)
      (fun w => unrelatedCount (ordinarySlots name) w≤3*n) := by
  let J := FullName (Name inc (I₀ ⊕ Edge inc)) Q T
  let s := Fintype.card J
  let full : Fin s ≃ J := (Fintype.equivFin J).symm
  let red := name.trans (fullEquiv (inc := inc) o)
  let u (w : Fin q → ℝ) := ambientCoefficient (nameInclusion o red full) w
  let M := rewrittenRegisteredMatrix layout enabled c name o e
  let N := fullRegisteredMatrix layout enabled c full e
  let p (w : Fin q → ℝ) := unrelatedCount (ordinarySlots name) w≤3*n
  let t (w : Fin s → ℝ) := (activeOrdinary full w).card≤39*n
  have same (w : Fin q → ℝ) : M w=N (u w) :=
    padded_submatrix_identity layout enabled c o red full e w
  exact pull_graph_with_lines diag Δ M N p t u same (fun w hw => compensated_count o name full w hA hw) (graph full)

/-- The graph used in the actual registered sparse-jet test. The
short branch bounds the number of original unrelated positions.
Both bounds hold on the same menu element, with the published absolute
constant. The untrimmed degree graph works for any two relations. -/
theorem rewritten_row_graph_with_line_diagonals (hn : 9 ≤ n) (pos : 0 < n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (enabled : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n)) :
    rewrittenLineGraph n (extendedDegree (oldDegree n)) (fun j : OldLine n => e.symm (.inl (.inl j)))
      (rewrittenRegisteredMatrix (m := colors n)
        (fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)) enabled c name o e)
      (fun w => unrelatedCount (ordinarySlots name) w≤3*n) :=
  padded_registered_graph (A := RetainedPlanePoint n) (L := OldLine n) (I₀ := I₀)
    (Q := Quints n) (T := Triples n) (inc := oldIncidence pos) (m := colors n)
    (extendedDegree (oldDegree n)) (fun j : OldLine n => e.symm (.inl (.inl j)))
    (fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)) enabled c name o e
    (old_point_allowance pos) (fun {s} full => ambient_graph_rows (s := s) hn pos e l r hl hr enabled c hc full)

private theorem forget_graph_lines {L' R : Type*} (diag : L' → Fin v) (Δ : ℕ)
    (M : R → Matrix (Fin v) (Fin v) ℝ) (p : R → Prop) (h : rewrittenLineGraph n Δ diag M p) :
    ∃ whole : Fin v → Finset (Fin v),(∀ i,(whole i).card≤Δ+1) ∧
      (∀ w,(M w).IsSymm ∧ ∀ i j,j∉whole i → M w i j=0) ∧
      ∀ w,p w → ∃ g : SparseStarMenu n v 6000000000 Δ,∀ i j,j∉g.val i → M w i j=0 := by
  obtain ⟨whole,degrees,_,full,small⟩ := h
  refine ⟨whole,degrees,full,?_⟩
  intro w hw
  obtain ⟨g,_,hg⟩ := small w hw
  exact ⟨g,hg⟩

/-- The original graph interface with the same absolute inventory. -/
theorem rewritten_row_graph (hn : 9 ≤ n) (pos : 0 < n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (enabled : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n)) :
    let Δ := extendedDegree (oldDegree n)
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    let D := rewrittenRegisteredMatrix (m := colors n) layout enabled c name o e
    ∃ whole : Fin v → Finset (Fin v), (∀ i, (whole i).card ≤ Δ+1) ∧
      (∀ w : Fin q → ℝ, (D w).IsSymm ∧ ∀ i k, k ∉ whole i → D w i k = 0) ∧
      ∀ w : Fin q → ℝ, unrelatedCount (ordinarySlots name) w ≤ 3*n →
        ∃ g : SparseStarMenu n v 6000000000 Δ, ∀ i k, k ∉ g.val i → D w i k = 0 := by
  intro Δ layout D
  exact forget_graph_lines (n := n) (fun j : OldLine n => e.symm (.inl (.inl j))) Δ D
    (fun w => unrelatedCount (ordinarySlots name) w≤3*n)
    (rewritten_row_graph_with_line_diagonals hn pos e l r hl hr enabled c hc name o)

#print axioms rewritten_row_graph_with_line_diagonals
#print axioms rewritten_row_graph

end CriticalEmbedding.Coefficients.FlagStarRows
