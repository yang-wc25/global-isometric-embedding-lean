import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Compactness.Compact

/-! Strict lower bounds for the actual signed derivative in a fixed real slice. -/

open Filter Set
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch06

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem continuousAt_partial_deriv (f : P × ℝ → ℝ) {z : P × ℝ}
    (hf : ContDiffAt ℝ 1 f z) :
    ContinuousAt (fun q : P × ℝ => deriv (fun s => f (q.1, s)) q.2) z := by
  let F (q : P × ℝ) (s : ℝ) := f (q.1, s)
  have hproj : ContDiffAt ℝ 1 (fun w : (P × ℝ) × ℝ => (w.1.1, w.2)) (z, z.2) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have hj : ContDiffAt ℝ 1 (Function.uncurry F) (z, z.2) := hf.comp (z, z.2) hproj
  have hd : ContDiffAt ℝ 0 (fun q : P × ℝ => fderiv ℝ (F q) q.2) z :=
    ContDiffAt.fderiv_succ (f := F) (g := Prod.snd) (m := 0)
      (by simpa only [zero_add] using hj) contDiffAt_snd
  exact hd.continuousAt.clm_apply (continuousAt_const (y := (1 : ℝ)))

/-- The signed derivative with respect to the real variable stays above half
its positive value on a neighborhood in the joint parameter space. -/
theorem eventually_partial_deriv_gt_half (f : P × ℝ → ℝ) (p₀ : P) (t₀ : ℝ)
    (hf : ContDiffAt ℝ 1 f (p₀, t₀)) (hpos : 0 < deriv (fun s => f (p₀, s)) t₀) :
    ∀ᶠ z : P × ℝ in 𝓝 (p₀, t₀),
      deriv (fun s => f (p₀, s)) t₀ / 2 < deriv (fun s => f (z.1, s)) z.2 :=
  (continuousAt_partial_deriv f hf).eventually (Ioi_mem_nhds (half_lt_self hpos))

/-- A prescribed strict lower bound along a compact set of times persists
for all those times on one parameter neighborhood. -/
theorem eventually_uniform_partial_deriv_gt_on_compact (f : P × ℝ → ℝ) (p₀ : P)
    {K : Set ℝ} (hK : IsCompact K) {μ : ℝ}
    (hf : ∀ t ∈ K, ContDiffAt ℝ 1 f (p₀, t))
    (hfloor : ∀ t ∈ K, μ < deriv (fun s => f (p₀, s)) t) :
    ∀ᶠ p in 𝓝 p₀, ∀ t ∈ K, μ < deriv (fun s => f (p, s)) t := by
  let good := {z : P × ℝ | μ < deriv (fun s => f (z.1, s)) z.2}
  have hgood : good ∈ 𝓝ˢ (({p₀} : Set P) ×ˢ K) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨p, t⟩ ⟨(rfl : p = p₀), ht⟩
    exact (continuousAt_partial_deriv f (hf t ht)).eventually (Ioi_mem_nhds (hfloor t ht))
  rw [isCompact_singleton.nhdsSet_prod_eq hK, nhdsSet_singleton] at hgood
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hgood
  exact Filter.eventually_of_mem hA fun _ hp _ ht =>
    hAB (mk_mem_prod hp (subset_of_mem_nhdsSet hB ht))

end CriticalEmbedding.NewBatch06
