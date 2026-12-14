import CriticalEmbedding.Feedback.FirstDemandJets
import CriticalEmbedding.Feedback.FirstAdvanceBudget
import CriticalEmbedding.Feedback.RecordedPacketContinuation
import CriticalEmbedding.Feedback.ZeroMovementExit

/-!
# First execution on the original installed tensor

The higher demand receipt pays both the smoothing budget and the exit
table.  The first actual step is recorded with the same weights under
the chosen four individual tariffs and under the aggregate packet tariff.
The last inequality uses the cap of this same system at stage one.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance firstExecutionFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance firstExecutionFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M]

local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

variable {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}
  {comparison velocity : ℕ → ℝ≥0}

/-- The bounds are read on the original cutoff. The lower of the two
prices is requested before the terminal map is produced. -/
theorem first_execution_of_installed_demand
    (cut : ∀ i y, |ag.cutoff i y| ≤ 1)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (h : Pos) (small : (h:ℝ) < 1)
    (valid : ∀ r, 0 < budget r)
    (installed : (h:ℝ) = installedQuarticAmplitude ag blocks
      (firstAdvanceBudget ag blocks budget guard hg) guard hg)
    (β : ℕ → ℝ) (positive : 0 ≤ β 0) (fine : 2*β 0 ≤ blockExponent 0/4096)
    (windows : FeedbackMaterialWindows ag Key)
    (G : ℕ) (high : (blocks.block 1).grade ≤ G) (ε : Pos)
    (raw : ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartTensorField (ag.nativeCharts c s i)
        (originalTransferDemand g Fstar ((s:ℝ)*μ) (h:ℝ)).val) z‖ ≤
        min (firstDemandPrice ag (blocks.block 1).grade ε h:ℝ) ((h:ℝ)^(33/32:ℝ)))
    (K L : ℕ → Fin 4 → ℝ≥0) (second : (ε:ℝ) ≤ (L 0 1:ℝ))
    (paid : 4*(ε:ℝ) ≤ ((blocks.block 0).comparisonPrice:ℝ))
    (initial : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) 0
      (PhysicalIterationState.first (h:ℝ) h.2 small)) :
    let cap := finiteExitCap ag blocks (firstAdvanceBudget ag blocks budget guard hg) guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) (h:ℝ) h.2 small
    let sys := finiteExitSystem ag c s hs blocks.block g Fstar ((s:ℝ)*μ) β cap guard
    let packets := ExecutedPacketFamily ag c s hs blocks.block g Fstar ((s:ℝ)*μ) β
    let records := ExecutedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) K L β
    ∃ q : PhysicalIterationState (n:=n) (M:=M),
      sys.raw 0 start q ∧
      (∃ W : Fin 4 → QuarticWeight n M,
        PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) 0 (β 0) start (K 0) (L 0) W ∧
        PricedPacketFamily ag c s hs blocks.block g Fstar ((s:ℝ)*μ) 0 (β 0) start
          (QuarticPacketFamily.ofWeights W) ∧
        start.move q = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt start.amplitude)) ∧
      q.position = 0 ∧ q.amplitude = (h:ℝ)^(65/32:ℝ) ∧
      passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) q ∧
      sys.standard 1 q ∧ sys.Reached packets start 1 q ∧ sys.Reached records start 1 q := by
  intro cap start sys packets records
  let funded := firstAdvanceBudget ag blocks budget guard hg
  have entry : (h:ℝ) ≤ cap 0 :=
    installed.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  let m := (blocks.block 1).grade
  have values (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i) :
      ‖chartTensorField (ag.nativeCharts c s i)
        (originalTransferDemand g Fstar ((s:ℝ)*μ) (h:ℝ)).val z‖ ≤
      (firstDemandPrice ag m ε h:ℝ) := by
    have value := (raw i z hz 0 (Nat.zero_le _)).trans (min_le_left _ _)
    rwa [norm_iteratedFDeriv_zero] at value
  let empty : Fin 4 → ℝ≥0 := fun _ => 0
  let debit : ℝ≥0 := ⟨ε.val,ε.property.le⟩
  let fee : Fin 4 → ℝ≥0 := fun i => if i = 1 then debit else 0
  have one : (ε:ℝ) ≤ (fee 1:ℝ) := by
    have same : fee 1 = debit := if_pos rfl
    exact (congrArg (fun a : ℝ≥0 => (a:ℝ)) same).symm.le
  obtain ⟨parts,priced⟩ :=
    first_components_of_installed_demand (budget:=funded) (hg:=hg) (hs:=hs) (g:=g)
      cut prices smooth hμ hμ₁ h small entry (β 0) positive fine windows m le_rfl ε values empty fee one
  have charge : 4*(∑ i, fee i) ≤ (blocks.block 0).comparisonPrice := by
    have sum : ∑ i, fee i = debit := by
      simp only [fee,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [sum]
    have bill : (4:ℝ)*(debit:ℝ) ≤ ((blocks.block 0).comparisonPrice:ℝ) := paid
    exact_mod_cast bill
  have grow : (blocks.block 0).grade ≤ (blocks.block 1).grade := by
    rw [(prices 0).1,(prices 1).1]
    exact physicalOutputGrade_mono 0
  have low : ‖start.low ag c s‖ < guard := by
    rw [show start.low ag c s = 0 from PhysicalIterationState.first_low ag c s _ _ _]
    have vanish : ‖(0 : ag.JetSpace c s 0 3 (CriticalEmbedding.E (criticalDim n)))‖ = 0 :=
      (dist_zero_left (0 : ag.JetSpace c s 0 3 (CriticalEmbedding.E (criticalDim n)))).symm.trans (dist_self _)
    exact vanish.trans_lt hg
  obtain ⟨q,step,move,zero,ratio,residual,placement,after,_⟩ :=
    exists_zero_movement_exit (β:=β) (cap:=cap) smooth (mul_pos s.2 hμ).ne'
      0 start rfl positive fine grow fee charge initial entry low (W:=parts.weights) priced
        (fun i z hz k hk => (raw i z hz k (hk.trans high)).trans (min_le_right _ _))
  have none : ∑ i, empty i = 0 := by simp only [empty,Finset.sum_const_zero]
  have motion : quarticBlockVelocityPrice empty ≤ (blocks.block 0).velocityPrice := by
    rw [quarticBlockVelocityPrice,none,mul_zero]
    positivity
  have bill : quarticBlockComparisonPrice m empty fee ≤ (blocks.block 0).comparisonPrice := by
    simpa only [quarticBlockComparisonPrice,none,pow_two,mul_zero,add_zero] using charge
  have aggregate : PricedPacketFamily ag c s hs blocks.block g Fstar ((s:ℝ)*μ) 0 (β 0)
      start (QuarticPacketFamily.ofWeights parts.weights) :=
    PricedQuarticWeights.packet ag c s hs blocks.block g Fstar ((s:ℝ)*μ)
      (W:=parts.weights) priced motion bill
  have extra (i : Fin 4) : (fee i:ℝ) ≤ (L 0 i:ℝ) := by
    by_cases eq : i = 1
    · subst i
      have same : fee 1 = debit := if_pos rfl
      rw [same]
      exact second
    · rw [show fee i = 0 from if_neg eq,NNReal.coe_zero]
      exact (L 0 i).2
  have zeroPrice (i : Fin 4) : (empty i:ℝ) ≤ (K 0 i:ℝ) := by
    rw [show empty i = 0 from rfl,NNReal.coe_zero]
    exact (K 0 i).2
  have separate : PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ)
      0 (β 0) start (K 0) (L 0) parts.weights := by
    intro i a z hz
    exact ⟨(priced i a z hz).some.enlarge h.2.le (Real.rpow_nonneg h.2.le _)
      (zeroPrice i) (extra i)⟩
  have packet : packets 0 start q := ⟨_,aggregate,move⟩
  have record : records 0 start q := ⟨_,separate,move⟩
  have passed := first_advance_passes (A:=ag) (B:=blocks) (hρ:=hg)
    valid step installed residual placement
  refine ⟨q,step,⟨_,separate,aggregate,move⟩,zero,ratio,passed,after,?_,?_⟩
  · exact LocalCorrectionSystem.Reached.exit .initial step packet residual placement
  · exact LocalCorrectionSystem.Reached.exit .initial step record residual placement

end CriticalEmbedding.Convergence
end
