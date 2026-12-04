import CriticalEmbedding.Stress.Phase1.TopologyChecks
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict bounds on the actual moving held kernel

The two operator families below use the same complete mark. A fixed positive
bound for D on ker B persists for nearby coupling parameters over a compact
mark space. Kernel rank constancy is not assumed. For a sum of squared named
readings the target of D must carry the Euclidean norm, rather than the
default supremum norm on a function space.
-/

open Set Filter
open scoped Topology

namespace CriticalEmbedding.Stress

variable {P K S T E : Type*}
  [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A strict unit-kernel bound holds at all nearby parameters and all marks.
The actual B and D are jointly continuous on parameter times mark. -/
theorem kernel_unit_floor_persists
    (B : P × K → S →L[ℝ] T) (D : P × K → S →L[ℝ] E)
    (hB : Continuous B) (hD : Continuous D) (p₀ : P)
    (κ : ℝ) (hκ : 0 < κ)
    (h₀ : ∀ k v, B (p₀, k) v = 0 → κ * ‖v‖ ^ 2 ≤ ‖D (p₀, k) v‖ ^ 2) :
    ∀ᶠ p in 𝓝 p₀, ∀ k v, ‖v‖ = 1 → B (p, k) v = 0 →
      κ / 2 < ‖D (p, k) v‖ ^ 2 := by
  let : CompactSpace ↥(Metric.sphere (0 : S) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let O : Set (P × (K × ↥(Metric.sphere (0 : S) 1))) :=
    {a | B (a.1, a.2.1) a.2.2.val ≠ 0 ∨ κ / 2 < ‖D (a.1, a.2.1) a.2.2.val‖ ^ 2}
  have hmark : Continuous (fun a : P × (K × ↥(Metric.sphere (0 : S) 1)) =>
      (a.1, a.2.1)) := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hvec : Continuous (fun a : P × (K × ↥(Metric.sphere (0 : S) 1)) =>
      a.2.2.val) := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hBeval := (hB.comp hmark).clm_apply hvec
  have hDeval := (hD.comp hmark).clm_apply hvec
  have hO : IsOpen O :=
    (isClosed_eq hBeval continuous_const).isOpen_compl.union
      (isOpen_lt continuous_const (hDeval.norm.pow 2))
  have hopen := Phase1.compactMarkedConditionOpen hO
  have hbase : p₀ ∈ {p | ∀ z : K × ↥(Metric.sphere (0 : S) 1), (p, z) ∈ O} := by
    rintro ⟨k, v⟩
    change B (p₀, k) (v : S) ≠ 0 ∨ κ / 2 < ‖D (p₀, k) (v : S)‖ ^ 2
    by_cases hz : B (p₀, k) (v : S) = 0
    · right
      have hv : ‖(v : S)‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using v.property
      have h := h₀ k (v : S) hz
      rw [hv, one_pow, mul_one] at h
      linarith
    · exact Or.inl hz
  refine Filter.Eventually.mono (hopen.mem_nhds hbase) ?_
  intro p hp k v hv hker
  have hsphere : v ∈ Metric.sphere (0 : S) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hv
  have h := hp (k, ⟨v, hsphere⟩)
  change B (p, k) v ≠ 0 ∨ κ / 2 < ‖D (p, k) v‖ ^ 2 at h
  exact h.resolve_left (not_not_intro hker)

/-- The same quadratic estimate persists on every vector of the actual
nearby kernel. Empty mark spaces and zero-dimensional sources are included. -/
theorem kernel_norm_floor_persists
    (B : P × K → S →L[ℝ] T) (D : P × K → S →L[ℝ] E)
    (hB : Continuous B) (hD : Continuous D) (p₀ : P)
    (κ : ℝ) (hκ : 0 < κ)
    (h₀ : ∀ k v, B (p₀, k) v = 0 → κ * ‖v‖ ^ 2 ≤ ‖D (p₀, k) v‖ ^ 2) :
    ∀ᶠ p in 𝓝 p₀, ∀ k v, B (p, k) v = 0 →
      (κ / 2) * ‖v‖ ^ 2 ≤ ‖D (p, k) v‖ ^ 2 := by
  refine (kernel_unit_floor_persists B D hB hD p₀ κ hκ h₀).mono ?_
  intro p hp k v hker
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hn]
  have hBu : B (p, k) u = 0 := by
    simp only [u, map_smul, hker, smul_zero]
  have hscale : ‖v‖ • u = v := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hunit := (hp k u hu hBu).le
  calc
    (κ / 2) * ‖v‖ ^ 2 ≤ ‖D (p, k) u‖ ^ 2 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hunit (sq_nonneg ‖v‖)
    _ = ‖D (p, k) (‖v‖ • u)‖ ^ 2 := by
      rw [(D (p, k)).map_smul ‖v‖ u, norm_smul, norm_norm]
      ring
    _ = ‖D (p, k) v‖ ^ 2 := by rw [hscale]

/-- For a real coupling parameter based at zero, one common positive radius
works for all marks and every coupling in its two-sided interval. -/
theorem exists_kernel_floor_interval
    (B : ℝ × K → S →L[ℝ] T) (D : ℝ × K → S →L[ℝ] E)
    (hB : Continuous B) (hD : Continuous D)
    (κ : ℝ) (hκ : 0 < κ)
    (h₀ : ∀ k v, B (0, k) v = 0 → κ * ‖v‖ ^ 2 ≤ ‖D (0, k) v‖ ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ →
      ∀ k v, B (ε, k) v = 0 → (κ / 2) * ‖v‖ ^ 2 ≤ ‖D (ε, k) v‖ ^ 2 := by
  have h := kernel_norm_floor_persists B D hB hD 0 κ hκ h₀
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ, hδ, fun ε hε => hgood ?_⟩
  simpa only [Real.dist_eq, sub_zero] using hε

#print axioms kernel_unit_floor_persists
#print axioms kernel_norm_floor_persists
#print axioms exists_kernel_floor_interval

end CriticalEmbedding.Stress
