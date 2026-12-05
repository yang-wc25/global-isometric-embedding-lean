import Mathlib.Topology.UnitInterval
import Mathlib.Topology.VectorBundle.Riemannian

/-! # A common subdivision for a unit section homotopy

The small rotations in the cancellation of a trivial line use two sections
of the same fiber. Compactness gives a single list of times for the entire
base, even for a bundle without a global orthonormal frame.
-/

open Bundle Filter Set
open scoped Topology unitInterval

namespace CriticalEmbedding.NewBatch05

variable {B : Type*} [TopologicalSpace B] [CompactSpace B]

/-- Subdivide time so that any pair of times in the same piece belongs to
the prescribed open relation, simultaneously for every base point. -/
theorem exists_uniform_relation_subdivision
    (G : Set ((I × I) × B)) (hG : IsOpen G) (hdiag : ∀ t b, ((t, t), b) ∈ G) :
    ∃ (m : ℕ) (t : ℕ → I), t 0 = 0 ∧ t m = 1 ∧ Monotone t ∧
      ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ r ∈ Icc (t j) (t (j + 1)),
        ∀ b, ((s, r), b) ∈ G := by
  classical
  have hlocal (a : I) : ∃ U : Set I, IsOpen U ∧ a ∈ U ∧
      ∀ s ∈ U, ∀ r ∈ U, ∀ b, ((s, r), b) ∈ G := by
    have hcompact : ∀ᶠ p : I × I in 𝓝 (a, a),
        ∀ b ∈ (univ : Set B), (p, b) ∈ G := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro b _
      exact hG.mem_nhds (hdiag a b)
    have hpair : {p : I × I | ∀ b : B, (p, b) ∈ G} ∈ 𝓝 (a, a) :=
      hcompact.mono fun p hp b => hp b (mem_univ b)
    obtain ⟨U, V, hU, haU, hV, haV, hUV⟩ := mem_nhds_prod_iff'.mp hpair
    refine ⟨U ∩ V, hU.inter hV, ⟨haU, haV⟩, ?_⟩
    intro s hs r hr
    exact hUV (show (s, r) ∈ U ×ˢ V from ⟨hs.1, hr.2⟩)
  choose U hU hmem hsub using hlocal
  have hcover : univ ⊆ ⋃ a, U a := fun a _ => mem_iUnion.mpr ⟨a, hmem a⟩
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, hpiece⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hU hcover
  refine ⟨m, t, ht0, hm m le_rfl, hmono, ?_⟩
  intro j s hs r hr
  obtain ⟨a, ha⟩ := hpiece j
  exact hsub a s (ha hs) r (ha hr)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

/-- All unit vectors at times in a common subinterval have positive
fiberwise inner product. Only the homotopy into the actual total space
is assumed continuous. -/
theorem exists_positive_inner_subdivision
    (H : I → (b : B) → E b)
    (hH : Continuous (fun p : I × B => TotalSpace.mk' F p.2 (H p.1 p.2)))
    (hunit : ∀ t b, ‖H t b‖ = 1) :
    ∃ (m : ℕ) (t : ℕ → I), t 0 = 0 ∧ t m = 1 ∧ Monotone t ∧
      ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ r ∈ Icc (t j) (t (j + 1)),
        ∀ b, 0 < inner ℝ (H s b) (H r b) := by
  let G : Set ((I × I) × B) := {p | 0 < inner ℝ (H p.1.1 p.2) (H p.1.2 p.2)}
  have hleft : Continuous (fun p : (I × I) × B =>
      TotalSpace.mk' F p.2 (H p.1.1 p.2)) :=
    hH.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hright : Continuous (fun p : (I × I) × B =>
      TotalSpace.mk' F p.2 (H p.1.2 p.2)) :=
    hH.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hG : IsOpen G := isOpen_lt continuous_const (hleft.inner_bundle hright)
  have hdiag (a : I) (b : B) : ((a, a), b) ∈ G := by
    change 0 < inner ℝ (H a b) (H a b)
    rw [inner_self_eq_one_of_norm_eq_one (hunit a b)]
    exact zero_lt_one
  exact exists_uniform_relation_subdivision G hG hdiag

/-- One finite mesh for which every denominator in the time-ordered
product of rotations is positive in every fiber. -/
theorem exists_unit_rotation_subdivision
    (H : I → (b : B) → E b)
    (hH : Continuous (fun p : I × B => TotalSpace.mk' F p.2 (H p.1 p.2)))
    (hunit : ∀ t b, ‖H t b‖ = 1) :
    ∃ (m : ℕ) (t : ℕ → I), t 0 = 0 ∧ t m = 1 ∧ Monotone t ∧
      ∀ j < m, ∀ b, 0 < 1 + inner ℝ (H (t j) b) (H (t (j + 1)) b) := by
  obtain ⟨m, t, ht0, htm, hmono, hpos⟩ := exists_positive_inner_subdivision H hH hunit
  refine ⟨m, t, ht0, htm, hmono, ?_⟩
  intro j _ b
  have hle := hmono (Nat.le_succ j)
  exact add_pos zero_lt_one (hpos j _ ⟨le_rfl, hle⟩ _ ⟨hle, le_rfl⟩ b)

end CriticalEmbedding.NewBatch05
