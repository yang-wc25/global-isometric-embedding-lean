import CriticalEmbedding.Coefficients.RewrittenInitialKernelWindow

/-!
# C04 on the actual restored scalar firsts

The initial relation bound and the chronological count use the same
scalar list. No factorization through the original unmodified material
matrix is required. The resulting direction bounds also hold for a
finished tensor stack retaining the undeleted scalar squares with
individual nonzero factors.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.RewrittenPrefix

open Matrix Set Function Manifold ComplexPrefix PhysicalPrefix MaterialDirection FundedDirection
  FundedPrefixInventory Continuation Incidence FlagStarRows
  Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph Incidence.OldRows
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section Firsts

variable {n q r k : ℕ} {W : Type*} [Fintype W]

def firstsInitial (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (α : Fin q → Fin n → ℝ) :=
  fun i => ordinaryRow (realCoefficientSlice n (α (initial slot reserve erased i)))

def firstsRemaining (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (α : Fin q → Fin n → ℝ) :=
  fun i => realCoefficientSlice n (α (slot (remainingNames slot reserve erased i)))

/-- The absolute quotient counts are applied directly to the actual
scalar firsts. The constant comes from 35 erased rows, closed-star
coefficient 846 and fewer than 32 times sqrt(n)+1 large stalls. -/
theorem firsts_directional_one_two (hn : 9 ≤ n) (hq : q=(n-1).choose 2)
    (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (hdrop : erased.card ≤ 35*(Nat.sqrt n+1)) (α : Fin q → Fin n → ℝ)
    (hinit : ∀ a ≥ n-2, ∀ T : Matrix (Fin a) (Fin n) ℂ, T.rank=a →
      Module.finrank ℂ (firstTable T (fun i => α (initial slot reserve erased i))).transpose.mulVecLin.ker ≤
        16*(extendedDegree (oldDegree n)+1))
    (hcount : ∀ a ∈ ({n-1,n-2} : Finset ℕ), ∀ j : Fin a ↪ Fin n,
      ∀ G : Matrix (Fin a) (Fin (n-a)) ℂ,
      let T := materialGraphPlane (completeFirstPivot j).choose G
      largePrefixStalls ((Nat.sqrt n+1)/4)
        (Matrix.of (restrictedInitial T (firstsInitial slot reserve erased α))).mulVecLin.ker
        (List.ofFn fun i => reading T (firstsRemaining slot reserve erased α i)) < 32*(Nat.sqrt n+1)) :
    (∀ u : Fin n → ℂ, u ≠ 0 →
      Module.finrank ℂ (directional (Submodule.span ℂ ({u} : Set (Fin n → ℂ)))
        (firstsInitial slot reserve erased α) (firstsRemaining slot reserve erased α)) ≤
          (n-1)+13603*(Nat.sqrt n+1)) ∧
    (∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
      Module.finrank ℂ (directional (Submodule.span ℂ (range u))
        (firstsInitial slot reserve erased α) (firstsRemaining slot reserve erased α)) ≤
          13603*(Nat.sqrt n+1)) := by
  let C := firstsInitial slot reserve erased α
  let x := firstsRemaining slot reserve erased α
  have hdegree : extendedDegree (oldDegree n)+1 ≤ 846*(Nat.sqrt n+1) := by
    have hh := reserve_closed_star_846 hn
    omega
  obtain ⟨hone,htwo⟩ := one_two_inventory (by omega : 2 ≤ n) hq slot reserve erased
  have count (a extra : ℕ) (ha : n-2 ≤ a)
      (inventory : slots a ≤ (specials slot erased).card+(isolates slot reserve erased).card+
        (remaining slot reserve erased).card+erased.card+extra)
      (j : Fin a ↪ Fin n) (G : Matrix (Fin a) (Fin (n-a)) ℂ) (ha' : a ∈ ({n-1,n-2} : Finset ℕ)) :
      let T := materialGraphPlane (completeFirstPivot j).choose G
      Module.finrank ℂ (Matrix.of (appendOrdinary (restrictedInitial T C) T x)).mulVecLin.ker ≤
        extra+13603*(Nat.sqrt n+1) := by
    intro T
    have hi : Module.finrank ℂ (Matrix.of (restrictedInitial T C)).transpose.mulVecLin.ker ≤
        16*(extendedDegree (oldDegree n)+1) :=
      hinit a ha T (materialGraphPlane_fullRank _ _)
    exact prefix_count_bound (restrictedInitial T C) T x hi inventory hdegree hdrop (hcount a ha' j G)
  constructor
  · intro u hu
    apply one_direction_bound u hu C x
    intro j G
    exact count (n-1) (n-1) (by omega) (le_of_eq hone) j G (by simp)
  · intro u hu
    apply two_direction_bound u hu C x
    intro j G
    have hi : slots (n-2) ≤ (specials slot erased).card+(isolates slot reserve erased).card+
        (remaining slot reserve erased).card+erased.card+0 := by omega
    simpa only [zero_add] using count (n-2) 0 (by omega) hi j G (by simp)

/-- Transfer from the retained scalar squares to a finished tensor
stack, without requiring the changed rows to have any special form. -/
theorem firsts_held_le (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (α : Fin q → Fin n → ℝ) (A : Fin k → Ambient n) (place : Fin q → Fin k) (scale : Fin q → ℂ)
    (hscale : ∀ i ∉ erased, scale i ≠ 0)
    (hkept : ∀ i ∉ erased, A (place i) = scale i • ordinaryRow (realCoefficientSlice n (α i)))
    (U : Submodule ℂ (Fin n → ℂ)) :
    held U A ≤ directional U (firstsInitial slot reserve erased α) (firstsRemaining slot reserve erased α) := by
  let first := initial slot reserve erased
  let last := fun i => slot (remainingNames slot reserve erased i)
  have hlast (i) : last i ∉ erased := by
    dsimp only [last]
    rw [remainingNames_slot]
    exact remaining_not_erased slot reserve erased i
  apply held_le_retained U A (firstsInitial slot reserve erased α) (firstsRemaining slot reserve erased α)
    (fun i => place (first i)) (fun i => place (last i))
    (fun i => scale (first i)) (fun i => scale (last i))
  · exact fun i => hscale _ (initial_not_erased slot reserve erased i)
  · exact fun i => hscale _ (hlast i)
  · exact fun i => hkept _ (initial_not_erased slot reserve erased i)
  · exact fun i => hkept _ (hlast i)

/-- The true held tensor rows inherit both absolute C04 bounds. -/
theorem firsts_held_one_two (hn : 9 ≤ n) (hq : q=(n-1).choose 2)
    (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (hdrop : erased.card ≤ 35*(Nat.sqrt n+1)) (α : Fin q → Fin n → ℝ)
    (hinit : ∀ a ≥ n-2, ∀ T : Matrix (Fin a) (Fin n) ℂ, T.rank=a →
      Module.finrank ℂ (firstTable T (fun i => α (initial slot reserve erased i))).transpose.mulVecLin.ker ≤
        16*(extendedDegree (oldDegree n)+1))
    (hcount : ∀ a ∈ ({n-1,n-2} : Finset ℕ), ∀ j : Fin a ↪ Fin n,
      ∀ G : Matrix (Fin a) (Fin (n-a)) ℂ,
      let T := materialGraphPlane (completeFirstPivot j).choose G
      largePrefixStalls ((Nat.sqrt n+1)/4)
        (Matrix.of (restrictedInitial T (firstsInitial slot reserve erased α))).mulVecLin.ker
        (List.ofFn fun i => reading T (firstsRemaining slot reserve erased α i)) < 32*(Nat.sqrt n+1))
    (A : Fin k → Ambient n) (place : Fin q → Fin k) (scale : Fin q → ℂ)
    (hscale : ∀ i ∉ erased, scale i ≠ 0)
    (hkept : ∀ i ∉ erased, A (place i) = scale i • ordinaryRow (realCoefficientSlice n (α i))) :
    (∀ u : Fin n → ℂ, u ≠ 0 →
      Module.finrank ℂ (held (Submodule.span ℂ ({u} : Set (Fin n → ℂ))) A) ≤ (n-1)+13603*(Nat.sqrt n+1)) ∧
    (∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
      Module.finrank ℂ (held (Submodule.span ℂ (range u)) A) ≤ 13603*(Nat.sqrt n+1)) := by
  obtain ⟨hone,htwo⟩ := firsts_directional_one_two hn hq slot reserve erased hdrop α hinit hcount
  have hle (U : Submodule ℂ (Fin n → ℂ)) := firsts_held_le slot reserve erased α A place scale hscale hkept U
  exact ⟨fun u hu => (Submodule.finrank_mono (hle _)).trans (hone u hu),
    fun u hu => (Submodule.finrank_mono (hle _)).trans (htwo u hu)⟩

end Firsts

section Plateau

variable {I₀ E H M : Type*} [Fintype I₀] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {n q k : ℕ}

/-- The chart-prefix election and the globally smooth plateau firsts
are the identical rows on a unit plateau. -/
theorem plateau_prefix_counts (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀) (A : FiniteJetAtlas I M)
    (b : Module.Basis (Fin n) ℝ E) (F : Fin q → M → ℝ)
    (pass : RestoredPrefixPass 35 pos name reserve A b F)
    (c : A.centers) (x : M) (hx : x ∈ (extChartAt I (c : M)).source) (hplateau : A.bump c x=1)
    (erased : Finset (Fin q)) (hdrop : erased.card ≤ 35*(Nat.sqrt n+1)) :
    let α := fun i j => atlasScalarFirst A b (F i) x (c,j)
    ∀ a ∈ ({n-1,n-2} : Finset ℕ), ∀ j : Fin a ↪ Fin n,
      ∀ G : Matrix (Fin a) (Fin (n-a)) ℂ,
      let T := materialGraphPlane (completeFirstPivot j).choose G
      largePrefixStalls ((Nat.sqrt n+1)/4)
        (Matrix.of (restrictedInitial T (firstsInitial (ordinarySlot name) reserve erased α))).mulVecLin.ker
        (List.ofFn fun i => reading T (firstsRemaining (ordinarySlot name) reserve erased α i)) < 32*(Nat.sqrt n+1) := by
  intro α a ha j G
  have hdim : a ≤ n := by simp only [Finset.mem_insert,Finset.mem_singleton] at ha; omega
  have hcodim : n-a ≤ 2 := by simp only [Finset.mem_insert,Finset.mem_singleton] at ha; omega
  have hp := pass c erased hdrop a (n-a) hdim hcodim (completeFirstPivot j).choose
    (extChartAt I (c : M) x) ((extChartAt I (c : M)).map_source hx) G
  let jet (i : Fin q) (l : Fin n) :=
    fderiv ℝ (F i ∘ (extChartAt I (c : M)).symm) (extChartAt I (c : M) x) (b l)
  have hα : α = jet := by
    funext i l
    simp only [α, jet, atlasScalarFirst, hplateau, one_mul]
  rw [hα]
  exact hp

/-- An actual installed tensor stack on a plateau chart inherits C04
from the elected initial relation window and chronological counts. -/
theorem plateau_held_one_two (hn : 9 ≤ n) (hq : q=(n-1).choose 2) (pos : 0<n)
    (name : Fin q ≃ FullPositions n pos I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (F : Fin q → M → ℝ)
    (initialBound : plateauInitialBound pos name reserve A b F)
    («prefix» : RestoredPrefixPass 35 pos name reserve A b F)
    (c : A.centers) (x : M) (hx : x ∈ (extChartAt I (c : M)).source) (hplateau : A.bump c x=1)
    (erased : Finset (Fin q)) (hdrop : erased.card ≤ 35*(Nat.sqrt n+1))
    (rows : Fin k → Ambient n) (place : Fin q → Fin k) (scale : Fin q → ℂ)
    (hscale : ∀ i ∉ erased, scale i ≠ 0)
    (hkept : ∀ i ∉ erased, rows (place i) = scale i •
      ordinaryRow (realCoefficientSlice n (fun j => atlasScalarFirst A b (F i) x (c,j)))) :
    (∀ u : Fin n → ℂ, u ≠ 0 →
      Module.finrank ℂ (held (Submodule.span ℂ ({u} : Set (Fin n → ℂ))) rows) ≤ (n-1)+13603*(Nat.sqrt n+1)) ∧
    (∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
      Module.finrank ℂ (held (Submodule.span ℂ (range u)) rows) ≤ 13603*(Nat.sqrt n+1)) := by
  let α := fun i j => atlasScalarFirst A b (F i) x (c,j)
  exact firsts_held_one_two hn hq (ordinarySlot name) reserve erased hdrop α
    (fun a ha T hT => initialBound c x hplateau erased a ha T hT)
    (plateau_prefix_counts pos name reserve A b F «prefix» c x hx hplateau erased hdrop)
    rows place scale hscale hkept

end Plateau

#print axioms firsts_held_one_two
#print axioms plateau_held_one_two

end CriticalEmbedding.Coefficients.RewrittenPrefix
