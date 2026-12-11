import CriticalEmbedding.SignedPencils.P03.NativeFiniteNormalReadings

/-! # Pullback of the physical weak-frame polar chart to the native marks -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

open CriticalEmbedding.Stress SignedPencilScratch

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (h : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n h)) :=
  Fintype.ofFinite _


open CriticalEmbedding.NewBatch01

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
local notation "Marks" => HeldChartMark E (n/20)
local notation "IMark" => 𝓘(ℝ,Marks)
local notation "ISlow" => I.prod 𝓘(ℝ,ℝ)


variable {N : ℕ} (f : M → Eu N)

def nativePhysicalFrameWindow (x₀ : M) : Set M :=
  {x | ‖(normalSpace (I := I) f x).starProjection-(normalSpace (I := I) f x₀).starProjection‖<1}

/-- Pull back the actual polar chart of the carried weak frame, with the
pulse left free. The smooth projection of the immersion makes this a
genuine open set through the original marked point. -/
theorem native_physical_frame_mark_patch
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (c : M) (a₀ : Marks) (ha₀ : a₀∈nativeOpenMarkDomain (I := I) (n := n) c) :
    let foot := fun a : Marks => (nativeOpenSlowPoint (I := I) (n := n) c a).1
    let W := nativePhysicalFrameWindow (I := I) f (foot a₀)
    let U := nativeOpenMarkDomain (I := I) (n := n) c∩foot ⁻¹' W
    IsOpen U ∧ a₀∈U ∧ ∀ a∈U, foot a∈W := by
  intro foot W U
  let P := fun x : M => (normalSpace (I := I) f x).starProjection
  have hproj : Continuous P :=
    (smooth_immersion_normal_projection (I := I) f hf hi).continuous
  have hW : IsOpen W := by
    change IsOpen {x : M | ‖P x - P (foot a₀)‖ < 1}
    exact isOpen_lt (hproj.sub continuous_const).norm continuous_const
  have hfoot : ContMDiffOn IMark I ∞ foot (nativeOpenMarkDomain (I := I) (n := n) c) :=
    contMDiff_fst.comp_contMDiffOn (nativeOpenSlowPoint_smooth (I := I) (n := n) c)
  refine ⟨hfoot.continuousOn.isOpen_inter_preimage
    (nativeOpenMarkDomain_open (I := I) (n := n) c) hW, ⟨ha₀, ?_⟩, fun _ h => h.2⟩
  change ‖(normalSpace (I := I) f (foot a₀)).starProjection -
    (normalSpace (I := I) f (foot a₀)).starProjection‖<1
  simp

end CriticalEmbedding.SignedPencils.P03
