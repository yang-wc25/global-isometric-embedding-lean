import CriticalEmbedding.Foundations.Phase1.KernelAtlas

/-!
# Readings in one actual kernel frame

TeX 2527–2535 takes all its readings in a single frame at the base point.
For an actual kernel graph, the frame reading of a kernel covector is its
pullback along the graph equivalence. The fixed inverse coordinate operator
bounds the inverse reading, and compactness bounds the forward graph.
-/

noncomputable section
open Set
open scoped ContDiff

namespace CriticalEmbedding.Phase1.KernelAtlasChart

variable {X S W F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : X → S →L[ℝ] W} {i : X} (c : KernelAtlasChart B F i)

/-- The reading of a kernel covector on the same local frame for every input. -/
def reading (x : X) (hx : x ∈ c.domain) : StrongDual ℝ (B x).ker →L[ℝ] StrongDual ℝ F :=
  ContinuousLinearMap.precomp ℝ (c.fiberEquiv x hx).toContinuousLinearMap

@[simp] theorem reading_apply (x : X) (hx : x ∈ c.domain) (l : StrongDual ℝ (B x).ker) (u : F) :
    c.reading x hx l u = l (c.fiberEquiv x hx u) := rfl

/-- Restricting an ambient covector and reading it gives precisely its
composition with the ambient graph operator. -/
theorem reading_restrict (x : X) (hx : x ∈ c.domain) (l : StrongDual ℝ S) :
    c.reading x hx (l.comp (B x).ker.subtypeL) = l.comp (c.inclusion x) := by
  ext u
  exact congrArg l (c.inclusion_eq x hx u).symm

theorem reading_norm_le (x : X) (hx : x ∈ c.domain) (l : StrongDual ℝ (B x).ker) :
    ‖c.reading x hx l‖ ≤ ‖l‖ * ‖c.inclusion x‖ := by
  apply (c.reading x hx l).opNorm_le_bound (mul_nonneg l.opNorm_nonneg (c.inclusion x).opNorm_nonneg)
  intro u
  calc ‖c.reading x hx l u‖ ≤ ‖l‖ * ‖c.fiberEquiv x hx u‖ := l.le_opNorm _
       _ = ‖l‖ * ‖c.inclusion x u‖ := by
         change ‖l‖ * ‖(c.fiberEquiv x hx u : S)‖ = _
         rw [c.inclusion_eq x hx u]
       _ ≤ ‖l‖ * (‖c.inclusion x‖ * ‖u‖) :=
         mul_le_mul_of_nonneg_left ((c.inclusion x).le_opNorm u) l.opNorm_nonneg
       _ = _ := (mul_assoc _ _ _).symm

/-- A bound for the fixed inverse coordinates controls all covectors on each
actual kernel in this chart, including the zero-dimensional kernel. -/
theorem le_reading_norm (x : X) (hx : x ∈ c.domain) (l : StrongDual ℝ (B x).ker) :
    ‖l‖ ≤ ‖c.reading x hx l‖ * ‖c.coordinates‖ := by
  apply l.opNorm_le_bound (mul_nonneg (c.reading x hx l).opNorm_nonneg c.coordinates.opNorm_nonneg)
  intro v
  have he : c.reading x hx l (c.coordinates (v : S)) = l v := by
    rw [reading_apply, c.coordinates_eq x hx v, ContinuousLinearEquiv.apply_symm_apply]
  calc ‖l v‖ = ‖c.reading x hx l (c.coordinates (v : S))‖ := congrArg norm he.symm
       _ ≤ ‖c.reading x hx l‖ * ‖c.coordinates (v : S)‖ := (c.reading x hx l).le_opNorm _
       _ ≤ ‖c.reading x hx l‖ * (‖c.coordinates‖ * ‖(v : S)‖) :=
         mul_le_mul_of_nonneg_left (c.coordinates.le_opNorm _) (c.reading x hx l).opNorm_nonneg
       _ = _ := (mul_assoc _ _ _).symm

/-- On any compact subset of the chosen chart the reading and its inverse
are bounded using one positive constant for every parameter and covector. -/
theorem compact_reading_bounds {K : Set X} (hK : IsCompact K) (hsub : K ⊆ c.domain) :
    ∃ C : ℝ, 0 < C ∧ ∀ x (hx : x ∈ K) (l : StrongDual ℝ (B x).ker),
      ‖c.reading x (hsub hx) l‖ ≤ C * ‖l‖ ∧ ‖l‖ ≤ C * ‖c.reading x (hsub hx) l‖ := by
  obtain ⟨D, hD⟩ := hK.bddAbove_image ((c.smooth_inclusion.continuousOn.mono hsub).norm)
  let C := max 1 (max D ‖c.coordinates‖)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx l
  have hJ : ‖c.inclusion x‖ ≤ C :=
    (hD ⟨x, hx, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hQ : ‖c.coordinates‖ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · calc ‖c.reading x (hsub hx) l‖ ≤ ‖l‖ * ‖c.inclusion x‖ := c.reading_norm_le x (hsub hx) l
         _ ≤ ‖l‖ * C := mul_le_mul_of_nonneg_left hJ l.opNorm_nonneg
         _ = C * ‖l‖ := mul_comm _ _
  · calc ‖l‖ ≤ ‖c.reading x (hsub hx) l‖ * ‖c.coordinates‖ := c.le_reading_norm x (hsub hx) l
         _ ≤ ‖c.reading x (hsub hx) l‖ * C := mul_le_mul_of_nonneg_left hQ (c.reading x (hsub hx) l).opNorm_nonneg
         _ = _ := mul_comm _ _

/-- Ambient covector data that are smooth in the same chart have smooth
readings on the kernel graph. -/
theorem contDiffOn_ambient_reading (l : X → StrongDual ℝ S) (hl : ContDiffOn ℝ ∞ l c.domain) :
    ContDiffOn ℝ ∞ (fun x ↦ (l x).comp (c.inclusion x)) c.domain :=
  hl.clm_comp c.smooth_inclusion

end CriticalEmbedding.Phase1.KernelAtlasChart
