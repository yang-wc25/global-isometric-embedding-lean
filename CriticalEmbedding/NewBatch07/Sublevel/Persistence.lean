import CriticalEmbedding.Installation.UniformMargins
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Directional floors on compact guards and radial normalization

The real variable of `ray` is a line in an angular chart. Its data parameter
is held fixed through every derivative. Each index may use its own direction,
derivative order, parameter guard and compact mark space. In the geometric
application the mark includes the angular base point and the quadratic.
-/

open Set

namespace CriticalEmbedding.NewBatch07.Sublevel

universe u v w

/-- Joint continuity of the actual angular readings and their nonvanishing on
the elected compact guards give a single data-space radius and a positive
floor, shared by the finite family. The index and its angular order stay fixed
when perturbing the data. Order zero and empty guards are allowed. -/
theorem finite_angular_ray_floor
    {ι : Type w} [Finite ι] {P : ι → Type u} {K : ι → Type v}
    [∀ i, PseudoMetricSpace (P i)] [∀ i, TopologicalSpace (K i)] [∀ i, CompactSpace (K i)]
    (guard host : ∀ i, Set (P i)) (order : ι → ℕ)
    (ray : ∀ i, P i → K i → ℝ → ℝ)
    (hguard : ∀ i, IsCompact (guard i)) (hhost : ∀ i, IsOpen (host i))
    (hsub : ∀ i, guard i ⊆ host i)
    (hcont : ∀ i, ContinuousOn
      (fun z : P i × K i => iteratedDeriv (order i) (ray i z.1 z.2) 0)
      (host i ×ˢ univ))
    (hne : ∀ i, ∀ x ∈ guard i, ∀ k, iteratedDeriv (order i) (ray i x k) 0 ≠ 0) :
    ∃ c > 0, ∃ r > 0, ∀ i, ∀ x ∈ guard i, ∀ y : P i, dist y x ≤ r →
      y ∈ host i ∧ ∀ k, c < |iteratedDeriv (order i) (ray i y k) 0| := by
  let windows : ∀ i, Installation.UniformMargins.Window (P i) (K i) := fun i =>
    { guard := guard i
      host := host i
      compact_guard := hguard i
      open_host := hhost i
      guard_subset := hsub i
      reading := fun z => |iteratedDeriv (order i) (ray i z.1 z.2) 0|
      continuousOn := (hcont i).abs
      positive := fun x hx k => abs_pos.mpr (hne i x hx k) }
  exact Installation.UniformMargins.finiteWindowReserve windows

/-- If every lower derivative of `f` vanishes, the order-`n` derivative of
the product reads the multiplier at the point. The formula includes `n = 0`. -/
theorem iteratedDeriv_mul_at_first_order {n : ℕ} {x : ℝ} {f ρ : ℝ → ℝ}
    (hf : ContDiffAt ℝ n f x) (hρ : ContDiffAt ℝ n ρ x)
    (hlower : ∀ j < n, iteratedDeriv j f x = 0) :
    iteratedDeriv n (ρ * f) x = ρ x * iteratedDeriv n f x := by
  rw [iteratedDeriv_mul hρ hf, Finset.sum_eq_single 0]
  · simp
  · intro j hj hjzero
    have hjpos : 0 < j := Nat.pos_of_ne_zero hjzero
    have hjle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [hlower (n - j) (by omega), mul_zero]
  · simp

/-- A positive smooth radial multiplier preserves the first nonzero order of
an angular ray, including at a point where its value is already nonzero. -/
theorem positive_mul_preserves_first_order {n : ℕ} {x : ℝ} {f ρ : ℝ → ℝ}
    (hf : ContDiffAt ℝ n f x) (hρ : ContDiffAt ℝ n ρ x) (hpos : 0 < ρ x)
    (hlower : ∀ j < n, iteratedDeriv j f x = 0) (hfirst : iteratedDeriv n f x ≠ 0) :
    (∀ j < n, iteratedDeriv j (ρ * f) x = 0) ∧ iteratedDeriv n (ρ * f) x ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro j hj
    have hle : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hj.le
    rw [iteratedDeriv_mul_at_first_order (hf.of_le hle) (hρ.of_le hle)
      (fun i hi => hlower i (hi.trans hj)), hlower j hj, mul_zero]
  · rw [iteratedDeriv_mul_at_first_order hf hρ hlower]
    exact mul_ne_zero hpos.ne' hfirst

/-- A continuous positive multiplier on a compact guard has a common floor
`m`. A threshold `t` on the normalized reading then uses threshold `t / m`
on the original reading, uniformly over every tested function. -/
theorem compact_radial_sublevel_subset {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {ρ : X → ℝ} (hρ : ContinuousOn ρ K)
    (hpos : ∀ x ∈ K, 0 < ρ x) :
    ∃ m > 0, (∀ x ∈ K, m ≤ ρ x) ∧ ∀ (f : X → ℝ) (t : ℝ),
      {x ∈ K | |ρ x * f x| ≤ t} ⊆ {x ∈ K | |f x| ≤ t / m} := by
  obtain ⟨m, hm, hfloor⟩ := hK.exists_forall_le' (a := (0 : ℝ)) hρ hpos
  refine ⟨m, hm, hfloor, ?_⟩
  intro f t x hx
  refine ⟨hx.1, (le_div_iff₀ hm).mpr ?_⟩
  calc
    |f x| * m ≤ |f x| * ρ x := mul_le_mul_of_nonneg_left (hfloor x hx.1) (abs_nonneg _)
    _ = |ρ x * f x| := by rw [abs_mul, abs_of_pos (hpos x hx.1), mul_comm]
    _ ≤ t := hx.2

end CriticalEmbedding.NewBatch07.Sublevel
