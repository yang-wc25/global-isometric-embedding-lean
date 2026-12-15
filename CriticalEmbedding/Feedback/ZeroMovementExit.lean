import CriticalEmbedding.Feedback.ZeroMovementStep

/-!
# Exit tests at an unchanged installed position

The finer installation may supply rows through the next output grade.
The exact ratio of consecutive amplitudes pays both scalar tests at the
same physical position. Admission to the next stage still requires its
own cap.
-/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) zeroExitFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

variable {n r : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

variable {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {b : ℕ → TransferBlock}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ : ℝ} {β cap : ℕ → ℝ} {guard : ℝ}

/-- The powers 33/32 and 65/32 refer to the same amplitude. The
estimate is read on the entire cutoff, including its boundary. -/
theorem zero_position_exit_of_jets
    {p q : State} (smooth : ContMDiff IM IY ∞ Fstar)
    (fine : 2 * β r ≤ blockExponent r / 4096)
    (step : PhysicalFiniteStep ag c s hs b g Fstar σ β cap guard r p q)
    (zero : q.position = 0)
    (jets : ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ j ≤ (b (r+1)).grade,
      ‖iteratedFDeriv ℝ j (chartTensorField (ag.nativeCharts c s i)
        (originalTransferDemand g Fstar σ p.amplitude).val) z‖ ≤ p.amplitude^(33/32:ℝ)) :
    physicalIterationResidual ag c s hs b g Fstar σ r q ≤ 1 ∧
    physicalIterationPlacement ag c s hs b r q ≤ 1 ∧
    PhysicalIterationStandard ag c s hs b g Fstar σ (r+1) q := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  have same : installedPosition Fstar q.position σ = Fstar := by
    rw [zero]
    simp only [installedPosition,smul_zero,add_zero]
  have ratio : p.amplitude^(33/32:ℝ) * p.amplitude = q.amplitude := by
    rw [step.amplitude,show (65/32:ℝ) = 33/32 + 1 by norm_num,Real.rpow_add p.positive,
      Real.rpow_one]
  have residual : physicalIterationResidual ag c s hs b g Fstar σ r q ≤ 1 := by
    unfold physicalIterationResidual physicalResidualMeasurement
    rw [same]
    apply observedTableMaximum_le zero_le_one
    intro i j z hz _ high
    let e := atlas.chart i
    have target : z ∈ e.target := (atlas.regular i).2.2 hz
    have first := normalizedTransferDemand_jet_eq g Fstar σ smooth e (atlas.maximal i)
      z target j 1 p.positive
    rw [one_pow,one_mul,one_mul] at first
    have reserved : ‖iteratedFDeriv ℝ j (chartHistoryTensor g σ Fstar e) z‖ ≤ q.amplitude :=
      ((div_le_iff₀ p.positive).mp (first.symm.le.trans (jets i z hz j high))).trans_eq ratio
    rw [normalizedTransferDemand_jet_eq g Fstar σ smooth e (atlas.maximal i)
      z target j q.width q.positive]
    apply (div_le_iff₀ q.positive).mpr
    rw [one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ q.width_pos.le q.width_le_one)).trans reserved
  have placement : physicalIterationPlacement ag c s hs b r q ≤ 1 := by
    unfold physicalIterationPlacement physicalPositionMeasurement
    rw [zero]
    apply observedTableMaximum_le zero_le_one
    intro i j z _ _ _
    change q.width^j * ‖iteratedFDeriv ℝ (3+j)
      (fun _ : CriticalEmbedding.E n ↦ (0 : CriticalEmbedding.E (criticalDim n))) z‖ ≤ 1
    rw [iteratedFDeriv_const_of_ne (by omega : 3+j ≠ 0) (0 : CriticalEmbedding.E (criticalDim n))]
    simp only [Pi.zero_apply,norm_zero,mul_zero,zero_le_one]
  refine ⟨residual,placement,standardPhysicalClass_of_cutoff_measurements atlas (b (r+1)) g
    Fstar q.position smooth q.smooth σ q.amplitude q.width q.positive residual placement,?_⟩
  rw [step.exponent]
  exact previousExponentBound (Or.inr rfl) fine

/-- Execute one of the actual purchased families, observe the resulting
state at the next grade, and reduce the transition to its remaining
amplitude test. -/
theorem exists_zero_movement_exit
    (smooth : ContMDiff IM IY ∞ Fstar) (scale : σ ≠ 0)
    (r : ℕ) (p : State) (zero : p.position = 0)
    (hβ : 0 ≤ β r) (fine : 2 * β r ≤ blockExponent r / 4096)
    (grow : (b r).grade ≤ (b (r+1)).grade)
    (fee : Fin 4 → ℝ≥0) (comparison : 4 * (∑ i, fee i) ≤ (b r).comparisonPrice)
    (standard : PhysicalIterationStandard ag c s hs b g Fstar σ r p)
    (entry : p.amplitude ≤ cap r) (near : ‖p.low ag c s‖ < guard)
    {W : Fin 4 → QuarticWeight n M}
    (prices : PricedQuarticWeights ag c s hs b g Fstar σ r (β r) p (fun _ => 0) fee W)
    (jets : ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ j ≤ (b (r+1)).grade,
      ‖iteratedFDeriv ℝ j (chartTensorField (ag.nativeCharts c s i)
        (originalTransferDemand g Fstar σ p.amplitude).val) z‖ ≤ p.amplitude^(33/32:ℝ)) :
    let residual := physicalIterationResidual ag c s hs b g Fstar σ r
    let placement := physicalIterationPlacement ag c s hs b r
    ∃ q : State, PhysicalFiniteStep ag c s hs b g Fstar σ β cap guard r p q ∧
      p.move q = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt p.amplitude) ∧
      q.position = 0 ∧ q.amplitude = p.amplitude^(65/32:ℝ) ∧
      residual q ≤ 1 ∧ placement q ≤ 1 ∧
      PhysicalIterationStandard ag c s hs b g Fstar σ (r+1) q ∧
      (passesNextGrade residual placement PhysicalIterationState.amplitude (cap (r+1)) q ↔
        p.amplitude^(65/32:ℝ) ≤ cap (r+1)) := by
  intro residual placement
  obtain ⟨q,step,move,same,amp⟩ := exists_zero_movement_step smooth scale β cap guard
    r p hβ fine grow fee comparison standard entry near prices
  have zeroQ := same.trans zero
  obtain ⟨tensor,position,after⟩ := zero_position_exit_of_jets smooth fine step zeroQ jets
  refine ⟨q,step,move,zeroQ,amp,tensor,position,after,?_⟩
  exact ⟨fun test => amp.ge.trans test.2.2,fun paid => ⟨tensor,position,amp.le.trans paid⟩⟩

end CriticalEmbedding.Endpoint
end
