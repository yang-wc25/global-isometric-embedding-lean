import CriticalEmbedding.Coefficients.NativeBufferedGraphEntry

/-! The metric error cap and the raw chart tolerance are payable by a
single responding placement. Small positive amplitudes also pay the
initial ellipticity reserve uniformly in the later absolute radius. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold Topology Bundle GlobalEmbedding.Paper CriticalEmbedding.Reference
  Installation Installation.FiniteInstallationFamily Convergence Convergence.Smoothing
open scoped Classical ContDiff
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {«ι» : Type*} [Fintype «ι»]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)

variable {g g₀ : Draft.Metric n M} {h₇ : 7≤n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)}
  {s cb db : ℝ} {dist : M → M → ℝ} {f P u : M → ReferenceAmbient n} {A charge η μ h : ℝ}
  {H : Phase1.CovariantTwoTensorField n M}
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db f P H A charge η u
local notation "blocks" atlas:arg => (fun i => tsupport (BufferedScalarAtlas.cutoff atlas i))

/-- Ask the H2 response for the smaller of the absolute reserve and
the allowance for the bilinear reading in the buffered charts. -/
theorem capped_horizontal_response (atlas : BufferedScalarAtlas «ι» n M)
    (debit : ℝ → Phase1.CovariantTwoTensorField n M)
    (smooth : Phase1.IsSmoothSymmetricTensor (debit A))
    (buy : ∀ η> (0:ℝ),metricJetResponse g₀ g h₇ height s dist cb db f P debit A η charge)
    (hμ : 0<μ) (hh : 0<h) (cap : ℝ) (hc : 0<cap) :
    ∃ η∈Ioc 0 cap,∃ u : M → Amb,OriginalGraphAt g₀ g h₇ height s dist cb db f P (debit A) A charge η u ∧
      ∀ (J : ℕ) (bound : ℝ),0<bound → ∃ r : Installation.FiniteInstallationFamily.Scale,
        (r:ℝ)≤bound ∧ (r:ℝ)≤1 ∧ RawHorizontalNativeTables atlas g₀ (debit A) u μ h J r := by
  obtain ⟨B,hB,ceil⟩ := exists_original_chart_ceiling g₀ atlas.chart atlas.smoothChart
    (blocks atlas) atlas.compactCutoff atlas.supportCutoff
  let tol := h/2
  let η := min cap (tol*μ^2/B^2)
  have pos : 0<η := lt_min hc (div_pos (mul_pos (half_pos hh) (sq_pos_of_pos hμ)) (sq_pos_of_pos hB))
  have payment : η*B^2/μ^2≤tol := calc
    _ ≤ (tol*μ^2/B^2)*B^2/μ^2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg B)) (sq_nonneg μ)
    _ = tol := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hB.ne'),mul_div_cancel_right₀ _ (pow_ne_zero _ hμ.ne')]
  obtain ⟨u,place⟩ := RespondingGraph.placement (buy η pos)
  have jets := OriginalGraphAt.metric_jets (chart := atlas.chart) (maximal := atlas.smoothChart)
    (K := blocks atlas) (compact := atlas.compactCutoff) (within := atlas.supportCutoff)
    (μ := μ) (tol := tol) place smooth pos.le hμ (half_pos hh) B ceil payment
  refine ⟨η,⟨pos,min_le_left _ _⟩,u,place,?_⟩
  intro J bound hbound
  obtain ⟨r,hcap,unit,raw,_⟩ := place.buffered_tables atlas jets J bound hbound
  exact ⟨r,hcap,unit,raw⟩

/-- Shrink the positive amplitude ceiling before the horizontal
response and the absolute radius. The result pays both the material
debit and the actual H2 error from one half of the original metric. -/
theorem capped_metric_start_amplitude (L a : ℝ) (hL : 0<L) (ha : 0<a) :
    ∃ b∈Ioc (0:ℝ) a,∀ A∈Ioo 0 b,
      A≤1 ∧ 0≤L*A^2 ∧ ∀ η∈Ioc (0:ℝ) (1/4),L*A^2+η≤1/2 := by
  let b := min a (min 1 ((1/4)/L))
  have hb : 0<b := lt_min ha (lt_min zero_lt_one (div_pos (by norm_num) hL))
  refine ⟨b,⟨hb,min_le_left _ _⟩,?_⟩
  intro A hA
  have up : A≤min 1 ((1/4)/L) := hA.2.le.trans (min_le_right _ _)
  have unit := up.trans (min_le_left _ _)
  have small := (le_div_iff₀ hL).mp (up.trans (min_le_right _ _))
  have sq : A^2≤A := by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left unit hA.1.le
  refine ⟨unit,mul_nonneg hL.le (sq_nonneg A),?_⟩
  intro η hη
  linarith only [mul_le_mul_of_nonneg_left sq hL.le,small,hη.2,mul_comm A L]

#print axioms capped_horizontal_response
#print axioms capped_metric_start_amplitude
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
