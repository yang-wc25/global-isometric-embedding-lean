import CriticalEmbedding.Feedback.InstalledDemand

/-! # Demand on the actual installed scale

The correction source is quoted at the original normal scale `μ`.
The physical standard class uses the installed displacement scale `s * μ`.
Read its numerical window directly, without identifying the two classes.
The actual smoothing pair and its high-order exit price remain unchanged.
-/

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths Correction.IntegerCarriers

variable {n stage : ℕ} {idx M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

/-- Consume the real failed state's standard class. Only the numerical
width estimate is read from it; the demand comes from the same actual
correction source, at its originally purchased derivative order. -/
theorem scaled_installed_demand
    (A : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry A)
    (c : idx → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
    (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1)
    (p : PhysicalIterationState (n:=n) (M:=M))
    (par : PhysicalFeedbackParameters n stage)
    (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ)
    (order : ℕ) (source : PhysicalCorrectionOrderAt A c s B g F μ L α ρ stage order p)
    (std : PhysicalIterationStandard A c s hs B g F ((s:ℝ)*μ) stage p)
    (exp : (B stage).ε = blockExponent stage/2048) :
    let site := physicalMixedSite A win c s hs (B stage) g F sm μ positive unit stage
      par.β par.beta_pos.le par.fine_width p phase tune
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    Priced site site.demand order v (max 0 (exitGainPrice (n:=n) (B stage) order ρ)) := by
  intro site v
  let w := p.width*p.amplitude^(B stage).ε
  let σ := (s:ℝ)*μ
  let H := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  have actual : ContMDiff IM 𝓘(ℝ,Y) ∞ (installedPosition F p.position σ) :=
    sm.add (contMDiff_const_rescale _ p.smooth σ)
  have tensor := incoming_tensor_total_contMDiff g (installedPosition F p.position σ)
    actual p.positive.ne' H (originalTransferDemand_spec g _ σ p.amplitude p.positive)
  have paired := smoothedCorrectionPair_spec (B stage).grade w
    atlas.part atlas.chart atlas.maximal atlas.subordinate atlas.cutoff (fun a => (atlas.regular a).1)
    (fun a => (atlas.regular a).2.1) (fun a => (atlas.regular a).2.2) p.position p.smooth H tensor
  have widths := std.feedback_windows exp par (C:=1) (Δ:=p.amplitude^par.detLoss)
    (x:=blockExponent stage) zero_lt_one (by rw [one_mul]) (Or.inl rfl)
  have within : (v:ℝ) ≤ w := widths.2.2.1
  intro i
  have smooth := chartTensorField_contDiffOn (site.chart i)
    (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s) site.demand.val paired.2.2.2
  exact demand_from_scaled (site:=site) v within i smooth
    (fun z hz => ((source.native_source hs).2.2 i z hz).2.2.2.2)

#print axioms scaled_installed_demand

end CriticalEmbedding.Feedback.PhysicalBand
