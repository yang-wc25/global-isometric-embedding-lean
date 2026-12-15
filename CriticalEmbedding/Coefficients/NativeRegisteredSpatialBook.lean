import CriticalEmbedding.Coefficients.NativeRegisteredMenuReceiver
import CriticalEmbedding.Coefficients.NativePolarAxisInstallation

/-!
# Spatial prices paid on the installed transfer blocks

The history fixes all four coefficients before the blocks are bought.
Each observation and each source test uses that same block family.
A physical state is read at its issued amplitude and actual smoothing
width. The registered weights then pay the original packet on that state.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff NNReal BigOperators
open _root_.CriticalEmbedding.Endpoint Installation Convergence Convergence.Smoothing
  Correction.Phase1 Correction.IntegerCarriers Convergence.RegisteredGridSpectrum
  SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {L S J V M : Type*}
  [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

def registeredBlockComparison (book : SpatialGridPriceBook) (r : ℕ) : ℝ≥0 :=
  quarticBlockComparisonPrice (samplingGrade r) (registeredMenuMove book r)
    (registeredMenuError book r)

def registeredBlockVelocity (book : SpatialGridPriceBook) (r : ℕ) : ℝ≥0 :=
  quarticBlockVelocityPrice (registeredMenuMove book r)

/-- The observation at the next output grade and the larger source
observation come from one choice of exit block at each index. -/
theorem registered_physical_blocks (atlas : BufferedScalarAtlas L n M)
    (book : SpatialGridPriceBook) :
    ∃ chosen : PhysicalTransferBlocks atlas,
      ObservedQuarticBlockPrices chosen (registeredBlockComparison book)
        (registeredBlockVelocity book) ∧
      ∀ r, CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) := by
  let comparison := registeredBlockComparison book
  let velocity := registeredBlockVelocity book
  choose family grades exps comps vels paid using fun r:ℕ=>exists_correctionOrder_block atlas r
    (physicalQuarticFeedbackOrder r (nativeGridFeedbackDepth n r)) (comparison r) (velocity r)
  have source (r:ℕ):CorrectionSourceObservation atlas (family r)
      (quarticFeedbackOrder (family (r+1)).grade (nativeGridFeedbackDepth n r)):=by
    rw [grades (r+1)]
    exact paid r
  have observe (c:L→X) (e:Installation.FiniteInstallationFamily.Scale) (hs:(e:ℝ)≤1) (r:ℕ) (i:L) (y:X)
      (hy:y∈atlas.observationSet c e i) := (source r c e hs i y hy).lower_grade
        (show (family (r+1)).grade≤quarticFeedbackOrder (family (r+1)).grade (nativeGridFeedbackDepth n r) by
          dsimp only [quarticFeedbackOrder]; omega)
  let chosen:=physicalTransferBlocksOfExitFamily atlas family grades observe
  have priced:QuarticBlockPrices chosen comparison velocity:=fun r=>⟨grades r,exps r,comps r,vels r⟩
  exact ⟨chosen, ⟨priced, observe⟩, source⟩

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ V)
  (ag : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry ag)

section Installed

variable (book : SpatialGridPriceBook) (B : PhysicalTransferBlocks ag)
    (c : L → CriticalEmbedding.E n) (s : {t : ℝ // 0 < t}) (hs : (s:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (F : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1) (r : ℕ)
    (p : PhysicalIterationState (n:=n) (M:=M))

/-- Site of the installed pair before any phase names are attached. -/
def registeredBookSite : MixedPhysicalSite (ℕ ⊕ ℕ) L n M :=
  let par := samplingAt (q:=q) j dual basis ag geo book r
  physicalMixedSite ag geo c s hs (B.block r) g F smooth μ hμ unit
    r par.β par.beta_pos.le par.fine_width p
    (fun (_ : L) (_ : ℕ ⊕ ℕ) (_ : X) ↦ 0) (fun _ _ ↦ 1)

local notation "baseₘ" => registeredBookSite (q:=q) j dual basis ag geo book B c s hs g F
  smooth μ hμ unit r p

/-- No reconstruction from a bound on the sum of the weights is needed.
Each of the four prices is read on the same original chart and forcing. -/
theorem registered_priced_on_site
    (ticket : ObservedQuarticBlockPrices B (registeredBlockComparison book)
      (registeredBlockVelocity book))
    (parts : FeedbackComponentWeights baseₘ (samplingGrade r)
      (registeredMenuMove book r) (registeredMenuError book r)) :
    PricedQuarticWeights ag c s hs B.block g F ((s:ℝ)*μ) r
      (samplingAt (q:=q) j dual basis ag geo book r).β p
      (registeredMenuMove book r) (registeredMenuError book r) parts.weights := by
  intro i a z hz
  rw [(ticket.prices (r+1)).1]
  exact parts.prices i a z hz

/-- The ticket actually pays for the packet on this state. -/
theorem registered_packet_on_site
    (ticket : ObservedQuarticBlockPrices B (registeredBlockComparison book)
      (registeredBlockVelocity book))
    (parts : FeedbackComponentWeights baseₘ (samplingGrade r)
      (registeredMenuMove book r) (registeredMenuError book r)) :
    PhysicalQuarticPacketSolve ag c s hs B.block g F ((s:ℝ)*μ) r
      (samplingAt (q:=q) j dual basis ag geo book r).β p := by
  have paid := registered_priced_on_site (q:=q) j dual basis ag geo book B c s hs
    g F smooth μ hμ unit r p ticket parts
  have velocity : quarticBlockVelocityPrice (registeredMenuMove book r) ≤
      (B.block r).velocityPrice := (ticket.prices r).2.2.2.ge
  have comparison : quarticBlockComparisonPrice (B.block (r+1)).grade
      (registeredMenuMove book r) (registeredMenuError book r) ≤ (B.block r).comparisonPrice := by
    rw [(ticket.prices (r+1)).1]
    exact (ticket.prices r).2.2.1.ge
  exact ⟨QuarticPacketFamily.ofWeights parts.weights,
    PricedQuarticWeights.packet ag c s hs B.block g F ((s:ℝ)*μ) paid velocity comparison⟩

end Installed

#print axioms registeredBlockComparison
#print axioms registeredBlockVelocity
#print axioms registered_physical_blocks
#print axioms registeredBookSite
#print axioms registered_priced_on_site
#print axioms registered_packet_on_site

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
