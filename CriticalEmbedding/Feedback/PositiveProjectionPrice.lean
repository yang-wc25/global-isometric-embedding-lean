import CriticalEmbedding.Coefficients.PhysicalCoefficientWindow
import CriticalEmbedding.Convergence.PhysicalReachedFoldedEnvelope

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Module Manifold IsManifold MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
open scoped BigOperators ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

/-- Riesz identification on the fixed Euclidean space of registered
stress coordinates used by the finite-dimensional spectral reader. -/
def registeredStressCoordinateMetric (n : ℕ) :
    StressCoordinateModel n≃L[ℝ]StrongDual ℝ (StressCoordinateModel n) :=
  (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv

theorem registeredStressCoordinateMetric_positive (n : ℕ) (v : StressCoordinateModel n) (nz : v≠0) :
    0<registeredStressCoordinateMetric n v v :=
  real_inner_self_pos.mpr nz

#print axioms registeredStressCoordinateMetric_positive

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
