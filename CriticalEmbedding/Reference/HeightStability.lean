import CriticalEmbedding.Reference.InterfaceDraft
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Separation of the actual map by its retained height

At lines 327–336 and 3688–3715 the paper spends part of a componentwise lower
chord constant and part of a cross-component separation. The remaining margins
belong to the original height plus the actual perturbation, and to every
Euclidean map for which it is a nonexpansive readout.
-/

open Topology

namespace CriticalEmbedding.Reference

variable {M : Type*} [TopologicalSpace M] {a N : ℕ}
variable {d : M → M → ℝ} {cb db L η : ℝ}

private theorem norm_chord_le_add_error {V : Type*} [NormedAddCommGroup V]
    (b₁ b₂ e₁ e₂ : V) :
    ‖b₁ - b₂‖ ≤ ‖(b₁ + e₁) - (b₂ + e₂)‖ + ‖e₁ - e₂‖ := by
  have h : (b₁ + e₁) - (b₂ + e₂) - (e₁ - e₂) = b₁ - b₂ := by abel
  calc
    ‖b₁ - b₂‖ = ‖(b₁ + e₁) - (b₂ + e₂) - (e₁ - e₂)‖ := congrArg norm h.symm
    _ ≤ _ := norm_sub_le _ _

/-- The residual chord and separation are exactly the original bounds minus the
amount spent on the perturbation. A cross-component chord has two endpoints. -/
theorem heightMargins_add {b e : M → E a}
    (hb : Draft.heightMargins b d cb db) (hL : L < cb) (hη : 2 * η < db)
    (hLip : ∀ x y, y ∈ connectedComponent x → ‖e x - e y‖ ≤ L * d x y)
    (hval : ∀ x, ‖e x‖ ≤ η) :
    Draft.heightMargins (fun x => b x + e x) d (cb - L) (db - 2 * η) := by
  obtain ⟨_, _, hd, hchord, hsep⟩ := hb
  refine ⟨sub_pos.mpr hL, sub_pos.mpr hη, hd, ?_, ?_⟩
  · intro x y hs
    rw [sub_mul]
    linarith only [hchord x y hs, hLip x y hs, norm_chord_le_add_error (b x) (b y) (e x) (e y)]
  · intro x y hs
    linarith only [hsep x y hs, norm_chord_le_add_error (b x) (b y) (e x) (e y),
      norm_sub_le (e x) (e y), hval x, hval y]

/-- Both positive margins together separate every pair of distinct points. -/
theorem injective_of_heightMargins {b : M → E a} (hb : Draft.heightMargins b d cb db) :
    Function.Injective b := by
  obtain ⟨hcb, hdb, hd, hchord, hsep⟩ := hb
  intro x y hxy
  by_contra hne
  by_cases hs : y ∈ connectedComponent x
  · have h := hchord x y hs
    rw [hxy, sub_self, norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos hcb (hd x y hs hne))
  · have h := hsep x y hs
    rw [hxy, sub_self, norm_zero] at h
    exact (not_lt_of_ge h) hdb

/-- Separation of a single readout proves injectivity of the same full map. -/
theorem injective_of_projected_heightMargins {Y : Type*} {F : M → Y} (π : Y → E a)
    (hb : Draft.heightMargins (fun x => π (F x)) d cb db) : Function.Injective F := by
  intro x y hxy
  exact (injective_of_heightMargins hb) (congrArg π hxy)

/-- A continuous full map on a compact source is a closed embedding as soon as
its retained height has both positive separation margins. -/
theorem isClosedEmbedding_of_projected_heightMargins {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace M] {F : M → Y} (hF : Continuous F) (π : Y → E a)
    (hb : Draft.heightMargins (fun x => π (F x)) d cb db) : IsClosedEmbedding F :=
  hF.isClosedEmbedding (injective_of_projected_heightMargins π hb)

/-- Apply the remaining margins directly to a physical map whose actual readout
is the reference height plus its perturbation. -/
theorem isClosedEmbedding_of_retained_height {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace M] {F : M → Y} (hF : Continuous F) (π : Y → E a)
    {b e : M → E a} (hread : ∀ x, π (F x) = b x + e x)
    (hb : Draft.heightMargins b d cb db) (hL : L < cb) (hη : 2 * η < db)
    (hLip : ∀ x y, y ∈ connectedComponent x → ‖e x - e y‖ ≤ L * d x y)
    (hval : ∀ x, ‖e x‖ ≤ η) : IsClosedEmbedding F := by
  apply isClosedEmbedding_of_projected_heightMargins hF π
      (d := d) (cb := cb - L) (db := db - 2 * η)
  simpa only [hread] using heightMargins_add hb hL hη hLip hval

/-- A Euclidean readout of operator norm at most one transfers both quantitative
bounds back to chords of the original ambient map. -/
theorem heightMargins_of_linear_projection {F : M → E N} (π : E N →L[ℝ] E a)
    (hπ : ‖π‖ ≤ 1) (hb : Draft.heightMargins (fun x => π (F x)) d cb db) :
    Draft.heightMargins F d cb db := by
  obtain ⟨hcb, hdb, hd, hchord, hsep⟩ := hb
  have hcontract (x y : M) : ‖π (F x) - π (F y)‖ ≤ ‖F x - F y‖ := by
    rw [← map_sub]
    calc
      ‖π (F x - F y)‖ ≤ ‖π‖ * ‖F x - F y‖ := π.le_opNorm _
      _ ≤ 1 * ‖F x - F y‖ := mul_le_mul_of_nonneg_right hπ (norm_nonneg _)
      _ = _ := one_mul _
  exact ⟨hcb, hdb, hd, fun x y hs => (hchord x y hs).trans (hcontract x y),
    fun x y hs => (hsep x y hs).trans (hcontract x y)⟩

/-- In the original Euclidean target an orthogonal projection onto any
subspace is a norm-one-or-less readout, including the zero subspace. -/
theorem heightMargins_of_orthogonalProjection {F : M → E N} (K : Submodule ℝ (E N))
    (hb : Draft.heightMargins (fun x => K.starProjection (F x)) d cb db) :
    Draft.heightMargins F d cb db :=
  heightMargins_of_linear_projection K.starProjection K.starProjection_norm_le hb

/-- For a retained orthogonal height on a physical Euclidean map, the same
map has the residual ambient chord bounds and is a closed embedding. -/
theorem retained_orthogonal_height [CompactSpace M] {F : M → E N} (hF : Continuous F)
    (K : Submodule ℝ (E N)) {b e : M → E N} (hread : ∀ x, K.starProjection (F x) = b x + e x)
    (hb : Draft.heightMargins b d cb db) (hL : L < cb) (hη : 2 * η < db)
    (hLip : ∀ x y, y ∈ connectedComponent x → ‖e x - e y‖ ≤ L * d x y)
    (hval : ∀ x, ‖e x‖ ≤ η) :
    Draft.heightMargins F d (cb - L) (db - 2 * η) ∧ IsClosedEmbedding F := by
  have hproj : Draft.heightMargins (fun x => K.starProjection (F x)) d
      (cb - L) (db - 2 * η) := by
    simpa only [hread] using heightMargins_add hb hL hη hLip hval
  have hfull := heightMargins_of_orthogonalProjection K hproj
  exact ⟨hfull, hF.isClosedEmbedding (injective_of_heightMargins hfull)⟩

/-- A common positive margin on one sequence survives pointwise convergence of
that sequence. No positive lower bound on the distance between arbitrary
distinct points of a component is needed. -/
theorem heightMargins_of_pointwise_limit {u : ℕ → M → E a} {f : M → E a}
    (hu : ∀ x, Filter.Tendsto (fun j => u j x) Filter.atTop (𝓝 (f x)))
    (hb : ∀ j, Draft.heightMargins (u j) d cb db) :
    Draft.heightMargins f d cb db := by
  obtain ⟨hcb, hdb, hd, _, _⟩ := hb 0
  refine ⟨hcb, hdb, hd, ?_, ?_⟩
  · intro x y hs
    exact ge_of_tendsto' ((hu x).sub (hu y)).norm fun j => (hb j).2.2.2.1 x y hs
  · intro x y hs
    exact ge_of_tendsto' ((hu x).sub (hu y)).norm fun j => (hb j).2.2.2.2 x y hs

/-- Sum the Lipschitz and value prices of increments representing the actual
terminal height difference. The two real sums need not have the same budget. -/
theorem heightMargins_of_hasSum_increments {b f : M → E a} {v : ℕ → M → E a}
    {lip val : ℕ → ℝ} (hb : Draft.heightMargins b d cb db)
    (hseries : ∀ x, HasSum (fun j => v j x) (f x - b x))
    (hlipSum : HasSum lip L) (hvalSum : HasSum val η) (hL : L < cb) (hη : 2 * η < db)
    (hLip : ∀ j x y, y ∈ connectedComponent x → ‖v j x - v j y‖ ≤ lip j * d x y)
    (hval : ∀ j x, ‖v j x‖ ≤ val j) :
    Draft.heightMargins f d (cb - L) (db - 2 * η) := by
  have heq : (fun x => b x + (f x - b x)) = f := by
    funext x
    abel
  rw [← heq]
  apply heightMargins_add hb hL hη
  · intro x y hs
    exact ((hseries x).sub (hseries y)).norm_le_of_bounded
      (hlipSum.mul_right (d x y)) (fun j => hLip j x y hs)
  · intro x
    exact (hseries x).norm_le_of_bounded hvalSum (fun j => hval j x)

/-- Apply summed prices to differences of consecutive members of one convergent
sequence. Telescoping identifies the sum with the very specified endpoint. -/
theorem heightMargins_of_tendsto_increments {u : ℕ → M → E a} {f : M → E a}
    {lip val : ℕ → ℝ} (hb : Draft.heightMargins (u 0) d cb db)
    (hu : ∀ x, Filter.Tendsto (fun j => u j x) Filter.atTop (𝓝 (f x)))
    (hlipSum : HasSum lip L) (hvalSum : HasSum val η) (hL : L < cb) (hη : 2 * η < db)
    (hLip : ∀ j x y, y ∈ connectedComponent x →
      ‖(u (j+1) x - u j x) - (u (j+1) y - u j y)‖ ≤ lip j * d x y)
    (hval : ∀ j x, ‖u (j+1) x - u j x‖ ≤ val j) :
    Draft.heightMargins f d (cb - L) (db - 2 * η) := by
  apply heightMargins_of_hasSum_increments hb (v := fun j x => u (j+1) x - u j x) ?_
    hlipSum hvalSum hL hη hLip hval
  intro x
  have hnorm : Summable (fun j => ‖u (j+1) x - u j x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hval j x) hvalSum.summable
  apply (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr
  simpa only [Finset.sum_range_sub (fun j => u j x)] using (hu x).sub_const (u 0 x)

/-- Separation for the actual physical limit using only the increments of its
retained height. The full maps themselves converge to the same `F` that is
proved to be a closed embedding. -/
theorem retained_height_of_converging_maps {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace M] {P : ℕ → M → Y} {F : M → Y} (hF : Continuous F)
    (π : Y → E a) (hπ : Continuous π)
    (hu : ∀ x, Filter.Tendsto (fun j => P j x) Filter.atTop (𝓝 (F x)))
    (hb : Draft.heightMargins (fun x => π (P 0 x)) d cb db)
    {lip val : ℕ → ℝ} (hlipSum : HasSum lip L) (hvalSum : HasSum val η)
    (hL : L < cb) (hη : 2 * η < db)
    (hLip : ∀ j x y, y ∈ connectedComponent x →
      ‖(π (P (j+1) x) - π (P j x)) - (π (P (j+1) y) - π (P j y))‖ ≤ lip j * d x y)
    (hval : ∀ j x, ‖π (P (j+1) x) - π (P j x)‖ ≤ val j) :
    Draft.heightMargins (fun x => π (F x)) d (cb - L) (db - 2 * η) ∧
      IsClosedEmbedding F := by
  have hheight := heightMargins_of_tendsto_increments (u := fun j x => π (P j x))
    (f := fun x => π (F x)) hb (fun x => (hπ.tendsto _).comp (hu x))
    hlipSum hvalSum hL hη hLip hval
  exact ⟨hheight, isClosedEmbedding_of_projected_heightMargins hF π hheight⟩

end CriticalEmbedding.Reference
