import CriticalEmbedding.Coefficients.DenseFundedCharacterElection

/-!
# The actual funded one- and two-direction bounds

The sparse integer window bounds the true initial relation space. The
chronological election bounds the true number of later stalls. This
module combines those two quantities on their original named rows,
including the selected reserve, and transfers the resulting dimension
bound to any finished held table retaining those same rows up to
individual nonzero factors. The constant is absolute and does not
depend on the material point, the metric, or a measuring parameter.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FundedDirection

open Matrix Set Function Manifold MeasureTheory ComplexPrefix PhysicalPrefix MaterialDirection FundedRestricted
  FundedPrefixInventory IntegerFundedPrefix Continuation
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.MasterGroup
  CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.FundedGraph
  CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.SharpBaseline
  CriticalEmbedding.Incidence.OldRows
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n q v a h m k : ℕ}

/-- The integer relation bound is used directly. No assertion about
openness of a formal rank-sixteen cut is needed after integer election. -/
theorem prefix_count_bound {Δ S drop extra Cdeg Cdrop : ℕ}
    (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (x : Fin m → Fin n → ℂ)
    (hinit : Module.finrank ℂ (Matrix.of B).transpose.mulVecLin.ker ≤ 16*(Δ+1))
    (hinv : slots a ≤ h+m+drop+extra) (hΔ : Δ+1 ≤ Cdeg*S) (hdrop : drop ≤ Cdrop*S)
    (hc : largePrefixStalls (S/4) (Matrix.of B).mulVecLin.ker
      (List.ofFn fun j => reading T (x j)) < 32*S) :
    Module.finrank ℂ (Matrix.of (appendOrdinary B T x)).mulVecLin.ker ≤
      extra+(Cdrop+16*Cdeg+32)*S := by
  let scores := List.ofFn fun j => reading T (x j)
  have hl : scores.length = m := List.length_ofFn
  have hs : largePrefixStalls (S/4) (Matrix.of B).mulVecLin.ker scores ≤ 32*S := hc.le
  rw [← appended_eq_kernel]
  change Module.finrank ℂ (appendedKernel (Matrix.of B).mulVecLin.ker scores) ≤ _
  obtain small | large := restrictedHeldCount (Matrix.of B) scores (S/4)
  · simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  · simp only [Nat.add_mul,Nat.mul_assoc]
    omega

/-- Adding the reserve diagonal still fits the original absolute
closed-star allowance. The extra diagonal is charged explicitly. -/
theorem reserve_closed_star_846 (hn : 9 ≤ n) :
    (extendedDegree (oldDegree n)+1)+1 ≤ 846*(Nat.sqrt n+1) := by
  have hs : 3 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
  have hp := order_le_sqrt (show 0<n by omega)
  rw [extendedDegree_formula]
  unfold oldDegree
  omega

/-- On the absolute large-dimension tail the same graph, including
the reserve diagonal, has the sharper fee used by the installed pencil. -/
theorem reserve_closed_star_400 (hn : 0<n) (hs : 200 ≤ Nat.sqrt n) :
    (extendedDegree (oldDegree n)+1)+1 ≤ 400*(Nat.sqrt n+1) := by
  have hp := order_le_sqrt hn
  rw [extendedDegree_formula]
  unfold oldDegree
  omega

section IntegerInterface

/-- A concrete equality of all coefficient combinations identifies
the installed initial rows with the named material congruence. -/
theorem initial_eq_materialRows (P : Matrix (Fin n) (Fin v) ℂ)
    (F : (Fin h → ℂ) →ₗ[ℂ] Ambient v) (C : Fin h → Ambient n)
    (actual : ∀ c, P*F c*P.transpose = ∑ i, c i • C i) :
    C = materialRows P F := by
  funext i
  have h := actual (Pi.single i 1)
  have one : (∑ j, (Pi.single i 1 : Fin h → ℂ) j • C j) = C i := by
    simp [Pi.single_apply,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
  rw [one] at h
  change C i = push P (F (Pi.single i 1))
  rw [push_apply]
  exact h.symm

/-- Integer windows supply a bound on the actual relation dimension.
This is the interface for downstream measured-row structures, which
may specify congruence by a full coefficient identity. It never asks
the integer point to inherit a formal rank bound from the real seed. -/
theorem integer_directional_bound {Δ S drop extra Cdeg Cdrop : ℕ}
    (U : Submodule ℂ (Fin n → ℂ)) (ha : Module.finrank ℂ U+a=n) (ha' : n-2 ≤ a)
    (P : Matrix (Fin n) (Fin v) ℂ) (F : (Fin h → ℂ) →ₗ[ℂ] Ambient v)
    (injective : Function.Injective F) (star : Fin v → Finset (Fin v))
    (supported : ∀ c, F c ∈ graphStressSpace star)
    (C : Fin h → Ambient n) (actual : ∀ c, P*F c*P.transpose = ∑ i, c i • C i)
    (x : Fin m → Fin n → ℂ) (inventory : slots a ≤ h+m+drop+extra)
    (degree : Δ+1 ≤ Cdeg*S) (dropped : drop ≤ Cdrop*S)
    (window : ∀ b ≥ n-2, ∀ T : Matrix (Fin b) (Fin n) ℂ, T.rank=b →
      sampledGraphNullity star (T*P) ≤ 16*(Δ+1))
    (counts : ∀ (j : Fin a ↪ Fin n) (G : Matrix (Fin a) (Fin (n-a)) ℂ),
      let T := materialGraphPlane (completeFirstPivot j).choose G
      largePrefixStalls (S/4) (Matrix.of (restrictedInitial T C)).mulVecLin.ker
        (List.ofFn fun i => reading T (x i)) < 32*S) :
    Module.finrank ℂ (directional U C x) ≤ extra+(Cdrop+16*Cdeg+32)*S := by
  have heq := initial_eq_materialRows P F C actual
  apply transfer_graph_bound U ha C x
  intro j G
  let T := materialGraphPlane (completeFirstPivot j).choose G
  obtain ⟨R,hR⟩ := materialGraphPlane_rightInverse (completeFirstPivot j).choose G
  have full : T.rank=a := by
    have h := Matrix.rank_mul_le_left T R
    rw [show T*R=1 from hR,Matrix.rank_one,Fintype.card_fin] at h
    exact le_antisymm (by simpa using T.rank_le_card_height) h
  have hinit : Module.finrank ℂ (Matrix.of (restrictedInitial T C)).transpose.mulVecLin.ker ≤ 16*(Δ+1) := by
    rw [heq]
    exact integer_relation_bound T P F injective star supported Δ (window a ha' T full)
  exact prefix_count_bound (restrictedInitial T C) T x hinit inventory degree dropped (counts j G)

end IntegerInterface

section NamedRows

variable {V W : Type*} [Fintype W] {r : ℕ}

/-- Every original held position has its actual material matrix. -/
def namedAmbient (e : Fin v ≃ V) (P : Matrix (Fin n) (Fin v) ℂ)
    (rows : Fin q → Matrix V V ℝ) : Fin q → Ambient n :=
  fun i => push P (((rows i).submatrix e e).map (algebraMap ℝ ℂ))

theorem materialRows_named (e : Fin v ≃ V) (P : Matrix (Fin n) (Fin v) ℂ)
    (rows : Fin q → Matrix V V ℝ) (live : Fin h ↪ Fin q) :
    materialRows P (namedDecode e rows live) = fun i => namedAmbient e P rows (live i) := by
  funext i
  change push P ((Fintype.linearCombination ℂ
    (fun j => ((rows (live j)).submatrix e e).map (algebraMap ℝ ℂ))) (Pi.single i 1)) = _
  rw [Fintype.linearCombination_apply_single,one_smul]
  rfl

theorem push_single (P : Matrix (Fin n) (Fin v) ℂ) (s : Fin v) :
    push P (Matrix.single s s 1) = ordinaryRow (P.col s) := by
  have one : P * Matrix.single s s (1 : ℂ) =
      Matrix.of (fun i j => if j=s then P i s else 0) := by
    ext i j
    by_cases hj : j=s
    · subst j
      simp [Matrix.mul_apply,Matrix.single_apply]
    · simp [Matrix.mul_apply,Matrix.single_apply,hj,Ne.symm hj]
  rw [push_apply,one]
  ext i j
  simp [ordinaryRow,Matrix.mul_apply,Matrix.of_apply,Matrix.col,Matrix.transpose_apply]

theorem initial_not_erased (slot : W ↪ Fin q) (reserve : Fin r ↪ W)
    (erased : Finset (Fin q)) (i : Fin ((specials slot erased).card+(isolates slot reserve erased).card)) :
    initial slot reserve erased i ∉ erased := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j =>
    rw [initial_left]
    exact (Finset.mem_sdiff.mp (ordered_mem (specials slot erased) j)).2
  | inr j =>
    rw [initial_right,reserveNames_slot]
    exact (Finset.mem_sdiff.mp (ordered_mem (isolates slot reserve erased) j)).2

theorem remaining_not_erased (slot : W ↪ Fin q) (reserve : Fin r ↪ W)
    (erased : Finset (Fin q)) (i : Fin (remaining slot reserve erased).card) :
    ordered (remaining slot reserve erased) i ∉ erased :=
  (Finset.mem_sdiff.mp (ordered_mem (remaining slot reserve erased) i)).2

end NamedRows

section PhysicalRows

variable {W : Type*} [Fintype W]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

theorem namedAmbient_ordinary (pos : 0<n)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → ℝ)
    (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (P : Matrix (Fin n) (Fin v) ℂ) (j : W) :
    namedAmbient e P (fundedSquares layout enabled c name) (ordinarySlot name j) =
      ordinaryRow (P.col (e.symm (ordinaryVertex j))) := by
  exact (congrArg (fun A : Matrix (Fin v) (Fin v) ℂ => push P A)
    (ordinary_row_matrix (b := colors n) layout enabled c name e j)).trans (push_single P _)

/-- The remaining list reads the same original ordinary columns. -/
def remainingFirsts (pos : 0<n) (name : Fin q ≃ FullPositions n pos W)
    (e : Fin v ≃ PhysicalVertices n W) (P : Matrix (Fin n) (Fin v) ℂ)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (erased : Finset (Fin q)) :
    Fin (remaining (ordinarySlot name) reserve erased).card → Fin n → ℂ :=
  fun i => P.col (e.symm (ordinaryVertex (remainingNames (ordinarySlot name) reserve erased i)))

/-- The reserve, the integer graph window and the chronological count
refer to one and the same restricted material matrix. -/
theorem physical_quotient_bound (hn : 9 ≤ n)
    (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ i j, l i j ≠ 0) (hr : ∀ i j, r i j ≠ 0)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (erased : Finset (Fin q))
    (hdrop : erased.card ≤ 35*(Nat.sqrt n+1)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n (show 0<n by omega)) → ℝ)
    (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n (show 0<n by omega) W)
    (P : Matrix (Fin n) (Fin v) ℂ) (T : Matrix (Fin a) (Fin n) ℂ)
    (ha : n-2 ≤ a) (hT : T.rank=a) (extra : ℕ)
    (hinv : slots a ≤ (specials (ordinarySlot name) erased).card+
      (isolates (ordinarySlot name) reserve erased).card+
      (remaining (ordinarySlot name) reserve erased).card+erased.card+extra)
    (hwin : ∀ g : SparseStarMenu n v (6000000000+2) (extendedDegree (oldDegree n)+1),
      ∀ a₁ ≥ n-2, ∀ A : Matrix (Fin a₁) (Fin n) ℂ, A.rank=a₁ →
        sampledGraphNullity g.val (A*P) ≤ 16*((extendedDegree (oldDegree n)+1)+1))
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
  have hi := physical_initial_integer_bound hn e l r hl hr reserve erased enabled c hc name P T ha hT hwin
  exact prefix_count_bound B T (remainingFirsts (by omega) name e P reserve erased) hi hinv
    (reserve_closed_star_846 hn) hdrop hcount

/-- A right inverse of the actual quotient graph pays its full row
rank, independently of the material matrix being restricted. -/
theorem graph_full_rank (e : (Fin a ⊕ Fin (n-a)) ≃ Fin n)
    (G : Matrix (Fin a) (Fin (n-a)) ℂ) : (materialGraphPlane e G).rank=a := by
  obtain ⟨R,hR⟩ := materialGraphPlane_rightInverse e G
  have h := Matrix.rank_mul_le_left (materialGraphPlane e G) R
  rw [hR,Matrix.rank_one,Fintype.card_fin] at h
  exact le_antisymm (by simpa using (materialGraphPlane e G).rank_le_card_height) h

/-- Both directional bounds are derived from the same original table,
the same reserve and the same deleted set. The two-direction estimate
has no linear-in-n leading term. -/
theorem physical_one_two (hn : 9 ≤ n) (hq : q=(n-1).choose 2)
    (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ i j, l i j ≠ 0) (hr : ∀ i j, r i j ≠ 0)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (erased : Finset (Fin q))
    (hdrop : erased.card ≤ 35*(Nat.sqrt n+1)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n (show 0<n by omega)) → ℝ)
    (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n (show 0<n by omega) W)
    (P : Matrix (Fin n) (Fin v) ℂ)
    (hwin : ∀ g : SparseStarMenu n v (6000000000+2) (extendedDegree (oldDegree n)+1),
      ∀ a₁ ≥ n-2, ∀ A : Matrix (Fin a₁) (Fin n) ℂ, A.rank=a₁ →
        sampledGraphNullity g.val (A*P) ≤ 16*((extendedDegree (oldDegree n)+1)+1))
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
    exact physical_quotient_bound hn e l r hl hr reserve erased hdrop enabled c hc name P _
      (by omega) (graph_full_rank _ _) (n-1) (le_of_eq hone) hwin (hcount _ (by simp) j G)
  · intro u hu
    apply two_direction_bound u hu C x
    intro j G
    have hi : slots (n-2) ≤ (specials (ordinarySlot name) erased).card+
        (isolates (ordinarySlot name) reserve erased).card+
        (remaining (ordinarySlot name) reserve erased).card+erased.card+0 := by omega
    simpa only [zero_add] using physical_quotient_bound hn e l r hl hr reserve erased hdrop enabled c hc name P _
      (by omega) (graph_full_rank _ _) 0 hi hwin (hcount _ (by simp) j G)

/-- A final held table may contain additional rows and any changes at
the erased names. Every retained original row has its own nonzero
factor; neither a common factor nor an equality of the whole tables is
assumed. This includes a measuring solution varying over an interval. -/
theorem held_le_original (pos : 0<n)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → ℝ)
    (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (P : Matrix (Fin n) (Fin v) ℂ)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (erased : Finset (Fin q))
    (A : Fin k → Ambient n) (place : Fin q → Fin k) (scale : Fin q → ℂ)
    (hscale : ∀ j ∉ erased, scale j ≠ 0)
    (hkept : ∀ j ∉ erased, A (place j) = scale j • namedAmbient e P (fundedSquares layout enabled c name) j)
    (U : Submodule ℂ (Fin n → ℂ)) :
    let C := materialRows P (namedDecode e (fundedSquares layout enabled c name) (initial (ordinarySlot name) reserve erased))
    held U A ≤ directional U C (remainingFirsts pos name e P reserve erased) := by
  intro C
  let slot := ordinarySlot name
  let first := initial slot reserve erased
  let last := ordered (remaining slot reserve erased)
  apply held_le_retained U A C (remainingFirsts pos name e P reserve erased)
    (fun i => place (first i)) (fun i => place (last i))
    (fun i => scale (first i)) (fun i => scale (last i))
  · exact fun i => hscale _ (initial_not_erased slot reserve erased i)
  · exact fun i => hscale _ (remaining_not_erased slot reserve erased i)
  · intro i
    have h := hkept _ (initial_not_erased slot reserve erased i)
    have he := congrFun (materialRows_named e P (fundedSquares layout enabled c name) first) i
    exact h.trans (congrArg (fun B => scale (first i) • B) he.symm)
  · intro i
    have h := hkept _ (remaining_not_erased slot reserve erased i)
    have he : namedAmbient e P (fundedSquares layout enabled c name) (last i) =
        ordinaryRow (remainingFirsts pos name e P reserve erased i) := by
      change namedAmbient e P (fundedSquares layout enabled c name) (ordered (remaining slot reserve erased) i) = _
      rw [← remainingNames_slot slot reserve erased i]
      exact namedAmbient_ordinary pos layout enabled c name e P _
    exact h.trans (congrArg (fun B => scale (last i) • B) he)

/-- The C04 bounds on the actual finished held equations. Geometric
inputs are the elected initial integer graph window and the elected
chronological counts, not an assumed conclusion about held stresses. -/
theorem held_one_two (hn : 9 ≤ n) (hq : q=(n-1).choose 2)
    (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ i j, l i j ≠ 0) (hr : ∀ i j, r i j ≠ 0)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (erased : Finset (Fin q))
    (hdrop : erased.card ≤ 35*(Nat.sqrt n+1)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n (show 0<n by omega)) → ℝ)
    (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n (show 0<n by omega) W)
    (P : Matrix (Fin n) (Fin v) ℂ)
    (hwin : ∀ g : SparseStarMenu n v (6000000000+2) (extendedDegree (oldDegree n)+1),
      ∀ a₁ ≥ n-2, ∀ T : Matrix (Fin a₁) (Fin n) ℂ, T.rank=a₁ →
        sampledGraphNullity g.val (T*P) ≤ 16*((extendedDegree (oldDegree n)+1)+1))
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
  obtain ⟨hone,htwo⟩ := physical_one_two hn hq e l r hl hr reserve erased hdrop enabled c hc name P hwin hcount
  have hle (U : Submodule ℂ (Fin n → ℂ)) :=
    held_le_original (by omega) layout enabled c name e P reserve erased A place scale hscale hkept U
  exact ⟨fun u hu => (Submodule.finrank_mono (hle _)).trans (hone u hu),
    fun u hu => (Submodule.finrank_mono (hle _)).trans (htwo u hu)⟩

end PhysicalRows

section SameAffineParameter

variable {W L R U N Z E H M : Type*} [Fintype W] [Fintype L] [Fintype R] [Fintype U] [Fintype N]
  [Countable Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {p : ℕ}

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

/-- The ordinary columns in the dimension estimate are precisely the
unrelated firsts read by the affine election. -/
theorem remainingFirsts_actual (pos : 0<n) (name : Fin q ≃ FullPositions n pos W)
    (e : Fin v ≃ PhysicalVertices n W) (numbers : Num n U L R)
    (α : PhysicalRegister.RawNames n W L R U → Fin n → ℝ)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (erased : Finset (Fin q)) :
    remainingFirsts pos name e (actualSparseColumns (e.trans PhysicalRegister.channel) numbers α) reserve erased =
      fun i => realCoefficientSlice n (α (rawIsolate (remainingNames (ordinarySlot name) reserve erased i))) := by
  funext i
  exact physical_free_column e numbers (Equiv.refl _).toEmbedding α
    (remainingNames (ordinarySlot name) reserve erased i)

/-- One conull set of the original affine parameters provides both
codimensions at once. All numerical candidates and their restored real
shifts are already fixed in the countable library before this choice. -/
theorem ae_one_two_prefixes
    (hn : max (absoluteComplexStallRealFee 0).choose 144 ≤ n) (pos : 0<n)
    (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (raw : PhysicalRegister.RawNames n W L R U ↪ N) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (numbers : Z → Num n U L R)
    (layout : Z → Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (enabled : Z → Fin 2 → Prop)
    (shift : Z → RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → ℝ)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (basis : Module.Basis (Fin n) ℝ E) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (z : Z) (center : atlas.centers)
      (erased : Finset (Fin q)), erased.card ≤ 35*(Nat.sqrt n+1) →
      ∀ x ∈ (extChartAt I (center : M)).target, ∀ a ∈ ({n-1,n-2} : Finset ℕ),
      ∀ j : Fin a ↪ Fin n, ∀ G : Matrix (Fin a) (Fin (n-a)) ℂ,
      let P := actualSparseColumns (e.trans PhysicalRegister.channel) (numbers z)
        (affineRestrictedElementaryReadings atlas f₀ basis raw (Equiv.refl (Fin n)).toEmbedding center (coords t,x))
      let T := materialGraphPlane (completeFirstPivot j).choose G
      let F := namedDecode e (fundedSquares (layout z) (enabled z) (shift z) name)
        (initial (ordinarySlot name) reserve erased)
      largePrefixStalls ((Nat.sqrt n+1)/4) (Matrix.of (restrictedInitial T (materialRows P F))).mulVecLin.ker
        (List.ofFn fun i => reading T (remainingFirsts pos name e P reserve erased i)) < 32*(Nat.sqrt n+1) := by
  have hn₀ : (absoluteComplexStallRealFee 0).choose ≤ n := (le_max_left _ _).trans hn
  have hn₁ : 144 ≤ n := (le_max_right _ _).trans hn
  have hr : max 36 (4*35+4) ≤ n := by norm_num; exact hn₁
  have one := ae_integer_funded_stalls (a := n-1) (d := n-(n-1)) 35 hn₀ hr pos
    (by omega) (by omega) name e raw reserve numbers layout enabled shift atlas coords f₀ hf basis
  have two := ae_integer_funded_stalls (a := n-2) (d := n-(n-2)) 35 hn₀ hr pos
    (by omega) (by omega) name e raw reserve numbers layout enabled shift atlas coords f₀ hf basis
  filter_upwards [one,two] with t h₁ h₂
  intro z center erased he x hx a ha j G
  have halts : a=n-1 ∨ a=n-2 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using ha
  rcases halts with rfl | rfl
  · have h := h₁ z center erased he (completeFirstPivot j).choose x hx (fun i l => G i l)
    dsimp only at h ⊢
    rw [remainingFirsts_actual]
    exact h
  · have h := h₂ z center erased he (completeFirstPivot j).choose x hx (fun i l => G i l)
    dsimp only at h ⊢
    rw [remainingFirsts_actual]
    exact h

/-- Direct consumer of the actual arithmetic election. The prefix
certificate is global in the original affine tuple; the graph window
is read in the same material chart and at the same integer numbers.
No directional stress bound is supplied as an input. -/
theorem held_one_two_of_pass (hn : 9 ≤ n) (hq : q=(n-1).choose 2) (pos : 0<n)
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
      ∀ g : SparseStarMenu n v (6000000000+2) (extendedDegree (oldDegree n)+1),
        ∀ a ≥ n-2, ∀ T : Matrix (Fin a) (Fin n) ℂ, T.rank=a →
          sampledGraphNullity g.val (T*P) ≤ 16*((extendedDegree (oldDegree n)+1)+1))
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
  apply held_one_two hn hq e l r hl hr reserve erased hdrop (fun i => enabled i = true)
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

end SameAffineParameter

#print axioms physical_one_two
#print axioms integer_directional_bound
#print axioms held_one_two
#print axioms ae_one_two_prefixes
#print axioms held_one_two_of_pass

end CriticalEmbedding.Coefficients.FundedDirection
