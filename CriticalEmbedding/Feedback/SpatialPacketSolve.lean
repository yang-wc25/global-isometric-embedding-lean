import CriticalEmbedding.Coefficients.NativeReachedPacketObservation
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Endpoint.NativeOriginalCubature

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Reference Endpoint Convergence Convergence.Smoothing Correction.Phase1 Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped ContDiff Topology NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {L : Type*} [Fintype L]

/-- The window purchased for the preferred chart contains the entire
support of its partition row, with the original chart and atlas. -/
theorem registered_geometry_carries
    (atlas : BufferedScalarAtlas L n M) (chart : L → M)
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i))
    (geometry : MixedPriceGeometry atlas)
    (cover : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) (i : L) :
    tsupport (atlas.part i) ⊆ geometry.window i := by
  intro x hx
  have inside := atlas.subordinate i hx
  have one : atlas.cutoff i (atlas.chart i x) = 1 :=
    atlas.plateau i x hx (Metric.mem_ball_self atlas.radius_pos)
  apply interior_subset
  apply cover i
  refine ⟨atlas.chart i x,subset_tsupport _ (one.trans_ne one_ne_zero),?_⟩
  change (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)).symm (atlas.chart i x) = x
  exact (congrArg (fun e : PartialEquiv M (CriticalEmbedding.E n) => e.symm (atlas.chart i x))
    (charts i)).symm.trans ((atlas.chart i).left_inv inside)

#print axioms registered_geometry_carries

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
