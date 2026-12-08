import CriticalEmbedding.Coefficients.FundedDirectionWindow
import CriticalEmbedding.Coefficients.RewrittenInstalledElection

/-!
# The reserve inside the elected C04 sparse menu

The actual reserve consists of original ordinary vertices. Every such
row of the special graph is empty. Adding its single diagonal therefore
does not increase the maximum degree. The special area is at most
5922000000 n (sqrt n + 1), leaving room for the entire two-n reserve in
the original 6000000000 menu. This is the menu actually provided by the
common integer election.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FundedDirection

open Matrix Set Function Manifold MeasureTheory ComplexPrefix PhysicalPrefix MaterialDirection FundedRestricted
  FundedPrefixInventory IntegerFundedPrefix Continuation
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.MasterGroup
  CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.FundedGraph
  CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.SharpBaseline
  CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.PhysicalRegister
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n q v a h k : ℕ}

section Reserve

variable {W : Type*} [Fintype W]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- The sharper area and the exact zero rows are retained together. -/
theorem special_menu_with_empty_ordinary (hn : 9 ≤ n) (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0) :
    let pos : 0 < n := by omega
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    ∃ g : SparseStarMenu n v 5922000000 (extendedDegree (oldDegree n)),
      (∀ o : W, g.val (e.symm (ordinaryVertex o)) = ∅) ∧
      ∀ (enabled : Fin 2 → Prop) (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → ℝ),
        (∀ j, c j ≠ 0) → ∀ (name : Fin k ≃ FullPositions n pos W) (j : Fin k), j ∉ ordinarySlots name →
        ((fundedSquares layout enabled c name j).submatrix e e).map (algebraMap ℝ ℂ) ∈ graphStressSpace g.val := by
  intro pos layout
  let inc := fun (j : OldLine n) (p : RetainedPlanePoint n) => p ∈ oldRetainedLines n pos j
  let allStars : PhysicalVertices n W → Finset (PhysicalVertices n W) := fullStar (oldStar inc) layout
  let whole (i : Fin v) := (allStars (e i)).map e.symm.toEmbedding
  let split : Fin v ≃ W ⊕ PhysicalVertices n Empty := e.trans splitOrdinary
  let keep := retainedRows split ∅
  let trimmed := trim whole keep
  have hdeg (i : Fin v) : (whole i).card ≤ extendedDegree (oldDegree n)+1 := by
    rw [show (whole i).card = (allStars (e i)).card from Finset.card_map _]
    exact (named_fullStar_card (Δ := oldDegree n) (fun j => (oldLineDegree pos j).le) (oldPointDegree_le pos) l r hl hr (e i)).trans (Nat.le_succ _)
  have hcount : keep.card ≤ 7000000*n := by
    simpa only [Finset.card_empty,zero_add] using (retainedRows_card split ∅).trans
      (Nat.add_le_add_left (special_card_le pos) (∅ : Finset W).card)
  have harea : (∑ i, (trimmed i).card) ≤ 5922000000*n*(Nat.sqrt n+1) := by
    calc
      _ ≤ keep.card*(846*(Nat.sqrt n+1)) := trim_sum whole keep _ (fun i => (hdeg i).trans (closed_star_846 hn))
      _ ≤ (7000000*n)*(846*(Nat.sqrt n+1)) := Nat.mul_le_mul_right _ hcount
      _ = 5922000000*n*(Nat.sqrt n+1) := by ring
  refine ⟨⟨trimmed,fun i => (trim_card whole keep i).trans (hdeg i),harea⟩,?_,?_⟩
  · intro o
    change trim whole keep (e.symm (ordinaryVertex o)) = ∅
    apply if_neg
    intro hi
    have hout : split (e.symm (ordinaryVertex o)) = Sum.inl o := by
      change splitOrdinary (e (e.symm (ordinaryVertex o))) = Sum.inl o
      rw [e.apply_symm_apply]
      rfl
    simp only [keep,retainedRows,Finset.map_empty,Finset.empty_union] at hi
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hi
    have hh := congrArg split ha
    change split (split.symm (Sum.inr a)) = split (e.symm (ordinaryVertex o)) at hh
    rw [split.apply_symm_apply,hout] at hh
    exact Sum.noConfusion hh
  · intro enabled c hc name j hj
    let B := fundedSquares layout enabled c name
    have hsym : (B j).IsSymm := by
      ext i l
      exact mul_comm _ _
    refine ⟨(hsym.submatrix e).map _,?_⟩
    intro i s hs
    suffices hh : B j (e i) (e s) = 0 by
      change algebraMap ℝ ℂ (B j (e i) (e s)) = 0
      rw [hh,map_zero]
    by_cases hi : i ∈ keep
    · have ho : e s ∉ allStars (e i) := by
        intro hh
        apply hs
        change s ∈ trim whole keep i
        rw [trim,if_pos hi]
        exact Finset.mem_map.mpr ⟨e s,hh,e.symm_apply_apply s⟩
      have he := baseline_supported layout enabled c hc name (Pi.single j (1 : ℝ)) (e i) (e s) ho
      have hsB : combination B (Pi.single j 1) = B j := by
        change Fintype.linearCombination ℝ B (Pi.single j 1) = _
        rw [Fintype.linearCombination_apply_single,one_smul]
      change combination B (Pi.single j 1) (e i) (e s) = 0 at he
      simpa only [hsB] using he
    · obtain ⟨o,ho,_⟩ := missing_row split (∅ : Finset W) i hi
      have hcoord : e i = ordinaryVertex o := splitOrdinary.injective ho
      have hn' : name j ≠ ordinaryName o := by
        intro h
        have eq : ordinarySlot name o = j := name.injective ((name.apply_symm_apply _).trans h.symm)
        exact hj (Finset.mem_map.mpr ⟨o,Finset.mem_univ _,eq⟩)
      change tableFirst layout enabled (old c) (fallback c) (name j) (e i) * _ = 0
      rw [hcoord,ordinary_entry,if_neg hn',zero_mul]

/-- The original reserve occupies empty ordinary rows, so both its
degree and its full area fit the already elected menu. -/
theorem reserve_in_original_menu {r₀ : ℕ} (hn : 9 ≤ n) (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (reserve : Fin r₀ ↪ W) (hres : r₀ ≤ 2*n*(Nat.sqrt n+1)) :
    let pos : 0<n := by omega
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    ∃ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      (∀ (enabled : Fin 2 → Prop) (c : PhysicalShift n pos), (∀ j, c j ≠ 0) →
        ∀ (name : Fin k ≃ FullPositions n pos W) (j : Fin k), j ∉ ordinarySlots name →
        ((fundedSquares layout enabled c name j).submatrix e e).map (algebraMap ℝ ℂ) ∈ graphStressSpace g.val) ∧
      ∀ i, Matrix.single (reserveOwner e reserve i) (reserveOwner e reserve i) (1 : ℂ) ∈ graphStressSpace g.val := by
  intro pos layout
  obtain ⟨g,hzero,hg⟩ := special_menu_with_empty_ordinary (k := k) hn e l r hl hr
  let Z := Finset.univ.map (reserveOwner e reserve)
  let stars := includeIsolatedDiagonals g.val Z
  have hz : Z.card ≤ 2*n*(Nat.sqrt n+1) := by simpa only [Z,Finset.card_map,Finset.card_univ,Fintype.card_fin] using hres
  have hd (i : Fin v) : (stars i).card ≤ extendedDegree (oldDegree n)+1 := by
    by_cases hi : i ∈ Z
    · obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
      have hgi : g.val i = ∅ := by
        rw [← hj]
        exact hzero (reserve j)
      simp only [stars,includeIsolatedDiagonals,if_pos hi,hgi,Finset.card_insert_of_notMem
        (Finset.notMem_empty _),Finset.card_empty]
      omega
    · simpa only [stars,includeIsolatedDiagonals,if_neg hi] using g.property.1 i
  have hb : (∑ i, (stars i).card) ≤ 6000000000*n*(Nat.sqrt n+1) := by
    calc
      _ ≤ (∑ i, (g.val i).card)+Z.card := (includeIsolatedDiagonals_bill g.val Z).2
      _ ≤ 5922000000*n*(Nat.sqrt n+1)+2*n*(Nat.sqrt n+1) := Nat.add_le_add g.property.2 hz
      _ = 5922000002*n*(Nat.sqrt n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  refine ⟨⟨stars,hd,hb⟩,?_,?_⟩
  · intro enabled c hc name j hj
    exact previous_mem _ _ (hg enabled c hc name j hj)
  · intro j
    exact single_isolate_mem g.val Z _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)

/-- Initial relations, including the whole fixed reserve and arbitrary
permitted deletions, are bounded by the actual integer menu. -/
theorem initial_bound_original_menu (hn : 9 ≤ n) (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (erased : Finset (Fin q)) (enabled : Fin 2 → Prop)
    (c : PhysicalShift n (show 0<n by omega)) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n (show 0<n by omega) W)
    (P : Matrix (Fin n) (Fin v) ℂ) (T : Matrix (Fin a) (Fin n) ℂ) (ha : n-2 ≤ a) (hT : T.rank=a)
    (hwin : ∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      ∀ b ≥ n-2, ∀ A : Matrix (Fin b) (Fin n) ℂ, A.rank=b →
        sampledGraphNullity g.val (A*P) ≤ 16*(extendedDegree (oldDegree n)+1)) :
    let layout := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)
    let rows := fundedSquares layout enabled c name
    let live := initial (ordinarySlot name) reserve erased
    Module.finrank ℂ (Matrix.of (restrictedInitial T (materialRows P (namedDecode e rows live)))).transpose.mulVecLin.ker ≤
      16*(extendedDegree (oldDegree n)+1) := by
  intro layout rows live
  obtain ⟨g,hsp,his⟩ := reserve_in_original_menu (k := q) hn e l r hl hr reserve le_rfl
  have hf : Injective (namedDecode e rows live) :=
    namedDecode_injective e rows live (fullTable_faithful layout enabled c hc name)
  have hmem (j : Fin ((specials (ordinarySlot name) erased).card+(isolates (ordinarySlot name) reserve erased).card)) :
      ((rows (live j)).submatrix e e).map (algebraMap ℝ ℂ) ∈ graphStressSpace g.val := by
    rcases initial_paid (ordinarySlot name) reserve erased j with h | ⟨i,hi⟩
    · exact hsp enabled c hc name _ h
    · have eq : ((rows (live j)).submatrix e e).map (algebraMap ℝ ℂ) =
          Matrix.single (reserveOwner e reserve i) (reserveOwner e reserve i) 1 := by
        change live j = ordinarySlot name (reserve i) at hi
        rw [hi]
        exact ordinary_row_matrix (b := colors n) layout enabled c name e (reserve i)
      exact (congrArg (fun A : Ambient v => A ∈ graphStressSpace g.val) eq).mpr (his i)
  apply integer_relation_bound T P (namedDecode e rows live) hf g.val _ _ (hwin g a ha T hT)
  intro coeff
  change (∑ i, coeff i • ((rows (live i)).submatrix e e).map (algebraMap ℝ ℂ)) ∈ graphStressSpace g.val
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)

/-- The absolute C04 count now consumes precisely the graph guarantee
exported by `InstalledIntegerTable.graph`, with no enlarged menu premise. -/
theorem quotient_bound_original_menu (hn : 9 ≤ n)
    (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ i j, l i j ≠ 0) (hr : ∀ i j, r i j ≠ 0)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (erased : Finset (Fin q))
    (hdrop : erased.card ≤ 35*(Nat.sqrt n+1)) (enabled : Fin 2 → Prop)
    (c : PhysicalShift n (show 0<n by omega)) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n (show 0<n by omega) W)
    (P : Matrix (Fin n) (Fin v) ℂ) (T : Matrix (Fin a) (Fin n) ℂ)
    (ha : n-2 ≤ a) (hT : T.rank=a) (extra : ℕ)
    (hinv : slots a ≤ (specials (ordinarySlot name) erased).card+
      (isolates (ordinarySlot name) reserve erased).card+
      (remaining (ordinarySlot name) reserve erased).card+erased.card+extra)
    (hwin : ∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      ∀ b ≥ n-2, ∀ A : Matrix (Fin b) (Fin n) ℂ, A.rank=b →
        sampledGraphNullity g.val (A*P) ≤ 16*(extendedDegree (oldDegree n)+1))
    (hcount : let layout := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)
      let F := namedDecode e (fundedSquares layout enabled c name) (initial (ordinarySlot name) reserve erased)
      let B := restrictedInitial T (materialRows P F)
      largePrefixStalls ((Nat.sqrt n+1)/4) (Matrix.of B).mulVecLin.ker
        (List.ofFn fun i => reading T (remainingFirsts (by omega) name e P reserve erased i)) < 32*(Nat.sqrt n+1)) :
    let layout := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)
    let F := namedDecode e (fundedSquares layout enabled c name) (initial (ordinarySlot name) reserve erased)
    let B := restrictedInitial T (materialRows P F)
    Module.finrank ℂ (Matrix.of (appendOrdinary B T (remainingFirsts (by omega) name e P reserve erased))).mulVecLin.ker ≤
      extra+13603*(Nat.sqrt n+1) := by
  intro layout F B
  have hi := initial_bound_original_menu hn e l r hl hr reserve erased enabled c hc name P T ha hT hwin
  have hd : extendedDegree (oldDegree n)+1 ≤ 846*(Nat.sqrt n+1) := by
    have h := reserve_closed_star_846 hn
    omega
  exact prefix_count_bound B T (remainingFirsts (by omega) name e P reserve erased) hi hinv hd hdrop hcount

/-- Both C04 directional estimates use the smaller, actually elected menu. -/
theorem physical_one_two_original_menu (hn : 9 ≤ n) (hq : q=(n-1).choose 2)
    (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ i j, l i j ≠ 0) (hr : ∀ i j, r i j ≠ 0)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (erased : Finset (Fin q))
    (hdrop : erased.card ≤ 35*(Nat.sqrt n+1)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n (show 0<n by omega)) → ℝ)
    (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n (show 0<n by omega) W)
    (P : Matrix (Fin n) (Fin v) ℂ)
    (hwin : ∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      ∀ a₁ ≥ n-2, ∀ A : Matrix (Fin a₁) (Fin n) ℂ, A.rank=a₁ →
        sampledGraphNullity g.val (A*P) ≤ 16*(extendedDegree (oldDegree n)+1))
    (hcount : ∀ a ∈ ({n-1,n-2} : Finset ℕ), ∀ j : Fin a ↪ Fin n,
      ∀ G : Matrix (Fin a) (Fin (n-a)) ℂ,
      let T := materialGraphPlane (completeFirstPivot j).choose G
      let layout := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)
      let F := namedDecode e (fundedSquares layout enabled c name) (initial (ordinarySlot name) reserve erased)
      largePrefixStalls ((Nat.sqrt n+1)/4) (Matrix.of (restrictedInitial T (materialRows P F))).mulVecLin.ker
        (List.ofFn fun i => reading T (remainingFirsts (by omega) name e P reserve erased i)) < 32*(Nat.sqrt n+1)) :
    let layout := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)
    let C := materialRows P (namedDecode e (fundedSquares layout enabled c name) (initial (ordinarySlot name) reserve erased))
    let x := remainingFirsts (by omega) name e P reserve erased
    (∀ u : Fin n → ℂ, u ≠ 0 →
      Module.finrank ℂ (directional (Submodule.span ℂ ({u} : Set (Fin n → ℂ))) C x) ≤
        (n-1)+13603*(Nat.sqrt n+1)) ∧
    (∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
      Module.finrank ℂ (directional (Submodule.span ℂ (range u)) C x) ≤ 13603*(Nat.sqrt n+1)) := by
  intro layout C x
  obtain ⟨hone,htwo⟩ := one_two_inventory (by omega : 2 ≤ n) hq (ordinarySlot name) reserve erased
  constructor
  · intro u hu
    apply one_direction_bound u hu C x
    intro j G
    exact quotient_bound_original_menu hn e l r hl hr reserve erased hdrop enabled c hc name P _
      (by omega) (graph_full_rank _ _) (n-1) (le_of_eq hone) hwin (hcount _ (by simp) j G)
  · intro u hu
    apply two_direction_bound u hu C x
    intro j G
    have hi : slots (n-2) ≤ (specials (ordinarySlot name) erased).card+
        (isolates (ordinarySlot name) reserve erased).card+
        (remaining (ordinarySlot name) reserve erased).card+erased.card+0 := by omega
    simpa only [zero_add] using quotient_bound_original_menu hn e l r hl hr reserve erased hdrop enabled c hc name P _
      (by omega) (graph_full_rank _ _) 0 hi hwin (hcount _ (by simp) j G)


/-- Retained original rows may have distinct nonzero factors. -/
theorem held_one_two_original_menu (hn : 9 ≤ n) (hq : q=(n-1).choose 2)
    (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ i j, l i j ≠ 0) (hr : ∀ i j, r i j ≠ 0)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (erased : Finset (Fin q))
    (hdrop : erased.card ≤ 35*(Nat.sqrt n+1)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n (show 0<n by omega)) → ℝ)
    (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n (show 0<n by omega) W)
    (P : Matrix (Fin n) (Fin v) ℂ)
    (hwin : ∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      ∀ a₁ ≥ n-2, ∀ T : Matrix (Fin a₁) (Fin n) ℂ, T.rank=a₁ →
        sampledGraphNullity g.val (T*P) ≤ 16*(extendedDegree (oldDegree n)+1))
    (hcount : ∀ a ∈ ({n-1,n-2} : Finset ℕ), ∀ j : Fin a ↪ Fin n,
      ∀ G : Matrix (Fin a) (Fin (n-a)) ℂ,
      let T := materialGraphPlane (completeFirstPivot j).choose G
      let layout := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)
      let F := namedDecode e (fundedSquares layout enabled c name) (initial (ordinarySlot name) reserve erased)
      largePrefixStalls ((Nat.sqrt n+1)/4) (Matrix.of (restrictedInitial T (materialRows P F))).mulVecLin.ker
        (List.ofFn fun i => reading T (remainingFirsts (by omega) name e P reserve erased i)) < 32*(Nat.sqrt n+1))
    (A : Fin k → Ambient n) (place : Fin q → Fin k) (scale : Fin q → ℂ)
    (hscale : ∀ j ∉ erased, scale j ≠ 0)
    (hkept : let layout := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)
      ∀ j ∉ erased, A (place j) = scale j • namedAmbient e P (fundedSquares layout enabled c name) j) :
    (∀ u : Fin n → ℂ, u ≠ 0 →
      Module.finrank ℂ (held (Submodule.span ℂ ({u} : Set (Fin n → ℂ))) A) ≤ (n-1)+13603*(Nat.sqrt n+1)) ∧
    (∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
      Module.finrank ℂ (held (Submodule.span ℂ (range u)) A) ≤ 13603*(Nat.sqrt n+1)) := by
  let layout := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)
  obtain ⟨hone,htwo⟩ := physical_one_two_original_menu hn hq e l r hl hr reserve erased hdrop enabled c hc name P hwin hcount
  have hle (U : Submodule ℂ (Fin n → ℂ)) :=
    held_le_original (by omega) layout enabled c name e P reserve erased A place scale hscale hkept U
  exact ⟨fun u hu => (Submodule.finrank_mono (hle _)).trans (hone u hu),
    fun u hu => (Submodule.finrank_mono (hle _)).trans (htwo u hu)⟩


end Reserve

section SameParameterOriginalMenu

variable {W L R U N Z E H M : Type*} [Fintype W] [Fintype L] [Fintype R] [Fintype U] [Fintype N]
  [Countable Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {p : ℕ}

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

theorem held_one_two_of_original_pass (hn : 9 ≤ n) (hq : q=(n-1).choose 2) (pos : 0<n)
    (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (raw : PhysicalRegister.RawNames n W L L U ↪ N) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ i j, l i j ≠ 0) (hr : ∀ i j, r i j ≠ 0)
    (numbers : Num n U L L) (shift : PhysicalShift n pos) (hshift : ∀ j, shift j ≠ 0)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (basis : Module.Basis (Fin n) ℝ E) (t : Fin p → ℝ)
    (hpass : DenseFundedCharacters.Pass 35 pos name e raw reserve atlas coords f₀ basis t
      (fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)) shift numbers)
    (center : atlas.centers) (x : E) (hx : x ∈ (extChartAt I (center : M)).target)
    (erased : Finset (Fin q)) (hdrop : erased.card ≤ 35*(Nat.sqrt n+1)) (enabled : Fin 2 → Bool)
    (A : Fin k → Ambient n) (place : Fin q → Fin k) (scale : Fin q → ℂ)
    (hscale : ∀ j ∉ erased, scale j ≠ 0)
    (hwin : let P := actualSparseColumns (e.trans PhysicalRegister.channel) numbers
        (affineRestrictedElementaryReadings atlas f₀ basis raw (Equiv.refl (Fin n)).toEmbedding center (coords t,x));
      ∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
        ∀ a ≥ n-2, ∀ T : Matrix (Fin a) (Fin n) ℂ, T.rank=a →
          sampledGraphNullity g.val (T*P) ≤ 16*(extendedDegree (oldDegree n)+1))
    (hkept : let P := actualSparseColumns (e.trans PhysicalRegister.channel) numbers
        (affineRestrictedElementaryReadings atlas f₀ basis raw (Equiv.refl (Fin n)).toEmbedding center (coords t,x));
      let layout := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i);
      ∀ j ∉ erased, A (place j) = scale j •
        namedAmbient e P (fundedSquares layout (fun i => enabled i = true) shift name) j) :
    (∀ u : Fin n → ℂ, u ≠ 0 →
      Module.finrank ℂ (held (Submodule.span ℂ ({u} : Set (Fin n → ℂ))) A) ≤ (n-1)+13603*(Nat.sqrt n+1)) ∧
    (∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
      Module.finrank ℂ (held (Submodule.span ℂ (range u)) A) ≤ 13603*(Nat.sqrt n+1)) := by
  let α := affineRestrictedElementaryReadings atlas f₀ basis raw (Equiv.refl (Fin n)).toEmbedding center (coords t,x)
  let P := actualSparseColumns (e.trans PhysicalRegister.channel) numbers α
  apply held_one_two_original_menu hn hq e l r hl hr reserve erased hdrop (fun i => enabled i = true)
    shift hshift name P hwin ?_ A place scale hscale hkept
  intro a ha j G
  have hc : a=n-1 ∨ a=n-2 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using ha
  have ha' : a ≤ n := by omega
  have hd : n-a ≤ 2 := by omega
  have h := hpass center erased hdrop enabled a (n-a) ha' hd (completeFirstPivot j).choose x hx (fun i l => G i l)
  dsimp only at h ⊢
  change largePrefixStalls ((Nat.sqrt n+1)/4)
    (Matrix.of (restrictedInitial (materialGraphPlane (completeFirstPivot j).choose G)
      (materialRows P (namedDecode e (fundedSquares _ _ shift name)
        (initial (ordinarySlot name) reserve erased))))).mulVecLin.ker
    (List.ofFn fun i => reading (materialGraphPlane (completeFirstPivot j).choose G)
      (remainingFirsts pos name e P reserve erased i)) < _
  dsimp only [P]
  rw [remainingFirsts_actual]
  exact h


end SameParameterOriginalMenu

#print axioms reserve_in_original_menu
#print axioms held_one_two_of_original_pass

end CriticalEmbedding.Coefficients.FundedDirection



