import CriticalEmbedding.Convergence.Smoothing.ChartBounds
import CriticalEmbedding.Convergence.Smoothing.BufferedApproximation

/-!
# The discrepancy of the actual manifold smoothing

The local Taylor discrepancies must be subtracted before differentiating the
partition. In particular their zeroth order is needed when derivatives fall
on the partition. Every term here uses the original input, the actual chart
convolution and the actual observing transition (TeX 3541--3556).
-/

noncomputable section
open Function Set MeasureTheory Manifold IsManifold Filter GlobalEmbedding.Offline
open scoped ContDiff Topology Convolution BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

variable {E F M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace E M] [MeasurableSpace E]

/-- The finite set of active terms is fixed at the observation center. The
partition reconstruction is subtracted on the entire germ. -/
theorem chartSmoothing_error_eventuallyEq_activeSum
    (μ : Measure E) (kernel : E → ℝ)
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ)
    (e : ι → OpenPartialHomeomorph M E) (θ : ι → E → ℝ) (u : M → F) (x : M) :
    (fun y => chartSmoothing μ kernel π e θ u y - u y) =ᶠ[𝓝 x] fun y =>
      ∑ i ∈ π.fintsupport x,
        π i y • (chartConvolution μ kernel (e i) (θ i) u y - u y) := by
  classical
  filter_upwards [chartSmoothing_eventuallyEq_activeSum μ kernel π e θ u x,
    π.eventually_finsupport_subset x] with y hy hsubset
  have hsum : ∑ i ∈ π.fintsupport x, π i y = 1 :=
    π.sum_finsupport' y (mem_univ y) hsubset
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  exact congrArg (fun a => a - u y) hy

omit [MeasurableSpace E] in
/-- The outer discrepancy is smooth only on its genuine coordinate domain.
No artificial globally smooth representative of the unmodified input is
assumed. -/
theorem partition_transition_jet_le_on {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) {x : E} (hx : x ∈ U)
    {p : E → ℝ} {T : E → E} {g : E → F}
    (hp : ContDiffOn ℝ ∞ p U) (hT : ContDiffOn ℝ ∞ T U)
    (hg : ContDiffOn ℝ ∞ g V) (hTV : MapsTo T U V)
    (n : ℕ) {P C D : ℝ}
    (hP : ∀ a ≤ n, ‖iteratedFDeriv ℝ a p x‖ ≤ P)
    (hC : ∀ k ≤ n, ‖iteratedFDeriv ℝ k g (T x)‖ ≤ C)
    (hD : ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k T x‖ ≤ D ^ k) :
    ‖iteratedFDeriv ℝ n (fun z => p z • g (T z)) x‖ ≤
      ∑ a ∈ Finset.range (n+1), (n.choose a : ℝ) * P *
        (((n-a).factorial : ℝ) * C * D ^ (n-a)) := by
  have hcomp : ContDiffOn ℝ ∞ (g ∘ T) U := hg.comp hT hTV
  rw [← iteratedFDerivWithin_of_isOpen n hU hx]
  apply (norm_iteratedFDerivWithin_smul_le hp hcomp hU.uniqueDiffOn hx
    (n := n) (by simp)).trans
  apply Finset.sum_le_sum
  intro a ha
  have han : a ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  have hpa := hP a han
  rw [← iteratedFDerivWithin_of_isOpen a hU hx] at hpa
  have hb := norm_iteratedFDerivWithin_comp_le
    (n := n-a) hg hT (by simp) hV.uniqueDiffOn hU.uniqueDiffOn hTV hx
    (C := C) (D := D)
    (fun k hk => by
      rw [iteratedFDerivWithin_of_isOpen k hV (hTV hx)]
      exact hC k (hk.trans (Nat.sub_le _ _)))
    (fun k h1 hk => by
      rw [iteratedFDerivWithin_of_isOpen k hU hx]
      exact hD k h1 (hk.trans (Nat.sub_le _ _)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpa (by positivity)) hb (norm_nonneg _)
    (mul_nonneg (by positivity) ((norm_nonneg _).trans hpa))

/-- The actual global discrepancy is bounded by the local discrepancies in
one observing chart. The only chart count is the local overlap. -/
theorem chartSmoothing_error_observed_jet_le [BorelSpace E]
    (μ : Measure E) {kernel : E → ℝ} (hK : LocallyIntegrable kernel μ)
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ)
    (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hπ : π.IsSubordinate (fun i => (e i).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i)) (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (u : M → F) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ u)
    (d : OpenPartialHomeomorph M E) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {z : E} (hz : z ∈ d.target) (n : ℕ) {P C D : ℝ}
    (hP : ∀ i ∈ π.fintsupport (d.symm z), ∀ a ≤ n,
      ‖iteratedFDeriv ℝ a ((π i) ∘ d.symm) z‖ ≤ P)
    (hD : ∀ i ∈ π.fintsupport (d.symm z), ∀ k, 1 ≤ k → k ≤ n →
      ‖iteratedFDeriv ℝ k ((e i) ∘ d.symm) z‖ ≤ D ^ k)
    (hC : ∀ i ∈ π.fintsupport (d.symm z), ∀ k ≤ n,
      ‖iteratedFDeriv ℝ k
        (fun t => (kernel ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
          cutoffCoordinateInput (e i) (θ i) u) t - u ((e i).symm t))
        (e i (d.symm z))‖ ≤ C) :
    ‖iteratedFDeriv ℝ n
      (fun t => chartSmoothing μ kernel π e θ u (d.symm t) - u (d.symm t)) z‖ ≤
      ((π.fintsupport (d.symm z)).card : ℝ) *
        ∑ a ∈ Finset.range (n+1), (n.choose a : ℝ) * P *
          (((n-a).factorial : ℝ) * C * D ^ (n-a)) := by
  classical
  let active := π.fintsupport (d.symm z)
  let piece (i : ι) (w : E) := π i (d.symm w) •
    (chartConvolution μ kernel (e i) (θ i) u (d.symm w) - u (d.symm w))
  have hgerm : (fun t => chartSmoothing μ kernel π e θ u (d.symm t) - u (d.symm t))
      =ᶠ[𝓝 z] fun w => ∑ i ∈ active, piece i w :=
    (chartSmoothing_error_eventuallyEq_activeSum μ kernel π e θ u (d.symm z)).comp_tendsto
      (d.continuousAt_symm hz)
  have hpiece (i : ι) : ContDiffAt ℝ n (piece i) z := by
    have hfirst := (chartConvolution_term_contMDiff μ hK π he hπ hθ hc hs hu i).contMDiffAt (x := d.symm z)
    have hsecond := ((π i).contMDiff.smul hu).contMDiffAt (x := d.symm z)
    have h := (hfirst.sub hsecond).comp z (contMDiffAt_symm_of_mem_maximalAtlas hd hz)
    simpa only [piece, smul_sub, Function.comp_def, Pi.smul_apply'] using h.contDiffAt.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)
  rw [(hgerm.iteratedFDeriv ℝ n).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply (fun i _ => hpiece i)]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i hi
  let U := d.target ∩ d.symm ⁻¹' (e i).source
  have hU : IsOpen U := d.isOpen_inter_preimage_symm (e i).open_source
  have hzU : z ∈ U := ⟨hz, hπ i ((π.mem_fintsupport_iff _ i).mp hi)⟩
  have hp : ContDiffOn ℝ ∞ ((π i) ∘ d.symm) U := by
    intro w hw
    exact (((π i).contMDiff.contMDiffAt.comp w
      (contMDiffAt_symm_of_mem_maximalAtlas hd hw.1)).contDiffAt).contDiffWithinAt
  have ht : ContDiffOn ℝ ∞ ((e i) ∘ d.symm) U := by
    intro w hw
    exact (((contMDiffAt_of_mem_maximalAtlas (he i) hw.2).comp w
      (contMDiffAt_symm_of_mem_maximalAtlas hd hw.1)).contDiffAt).contDiffWithinAt
  have hTV : MapsTo ((e i) ∘ d.symm) U (e i).target :=
    fun w hw => (e i).map_source hw.2
  let g : E → F := fun t => (kernel ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
    cutoffCoordinateInput (e i) (θ i) u) t - u ((e i).symm t)
  have hg : ContDiffOn ℝ ∞ g (e i).target := by
    have hconv := (cutoffCoordinateInput_hasCompactSupport (e i) (hc i) u).contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hK
      (cutoffCoordinateInput_contDiff (he i) (hθ i) (hs i) hu)
    apply hconv.contDiffOn.sub
    intro w hw
    exact ((hu.contMDiffAt.comp w
      (contMDiffAt_symm_of_mem_maximalAtlas (he i) hw)).contDiffAt).contDiffWithinAt
  have heq : piece i =ᶠ[𝓝 z] fun w => π i (d.symm w) • g (e i (d.symm w)) := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    simp only [piece, g, chartConvolution, (e i).left_inv hw.2]
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
  exact partition_transition_jet_le_on hU (e i).open_target hzU hp ht hg hTV n
    (hP i hi) (hC i hi) (hD i hi)

/-- The missing zeroth-order displacement discrepancy is included, since
partition derivatives multiply it in the manifold approximation error. -/
theorem buffered_displacement_full_jet_error [CompleteSpace F]
    (d m k : ℕ) (hk : k ≤ m + 2) {b : ℝ} (hb : 0 < b)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → F} {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V) (hθ : ∀ z ∈ V, θ z = 1)
    (hf : ContDiffOn ℝ ∞ f V)
    (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport (smoothingKernel d m),
      ∀ t ∈ Icc (0 : ℝ) 1, x - t • (b • y) ∈ V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ V, ‖iteratedFDeriv ℝ (m + 3) f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ k
        (nativeConvolution volume (smoothingKernel d m) b (fun z => θ z • f z)) x -
      iteratedFDeriv ℝ k f x‖ ≤ 2 * B * b ^ (m + 3 - k) := by
  rw [nativeConvolution_cutoff_jet_eq volume _ hb θ f hU hθ
    (by
      intro z hz y hy
      simpa only [one_smul] using hbuffer z hz y hy 1 (by simp)) k hx]
  let n := m + 2 - k
  have hn : n ≤ m + 2 := by dsimp [n]; omega
  have hq : n + 1 = m + 3 - k := by dsimp [n]; omega
  have htotal : n + 1 + k = m + 3 := by dsimp [n]; omega
  have h := smoothingKernel_jet_error_bound d m n k hn hb hU hV hf hbuffer hx hB0
    (fun z hz => (congrArg (fun j : ℕ => ‖iteratedFDeriv ℝ j f z‖ ≤ B) htotal).mpr (hB z hz))
  simpa only [hq] using h

#print axioms chartSmoothing_error_eventuallyEq_activeSum
#print axioms partition_transition_jet_le_on
#print axioms chartSmoothing_error_observed_jet_le
#print axioms buffered_displacement_full_jet_error

end CriticalEmbedding.Convergence.Smoothing
