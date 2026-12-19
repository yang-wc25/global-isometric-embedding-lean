import CriticalEmbedding.Endpoint.NativeMeanColumnMaterial
import CriticalEmbedding.Endpoint.SpatialMaterialRows
import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling

/-!
# Collision-Free `MaterialHaarRoom` in `Feedback` (`Neon2MaterialHaarRoom`)

Field-for-field copy of `SmallPaths.MaterialHaarField` and `SmallPaths.MaterialHaarRoom` placed in
its own namespace `CriticalEmbedding.Feedback.Neon2MaterialHaarRoom`, so W3's zero-`Coefficients/`
Hermite solver stack (`Neon2OrdinaryHermiteRows` → `Neon2HermiteStepSolver` →
`Neon2DelayedHermiteSlotSolver` → `Neon2WeightedHermiteClosure`) can be imported alongside
`CriticalEmbedding.Coefficients.NativeMeasuredSmoothedShape` with **ZERO name collisions** and
**ZERO edits to `CriticalEmbedding/Coefficients/`** (preserving 100% `.olean` cache hits!).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace CriticalEmbedding.Feedback.Neon2MaterialHaarRoom

open Set Function Filter Module Manifold IsManifold MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
open CriticalEmbedding.SignedPencils.P04
open scoped BigOperators ContDiff Topology Classical

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M]
  {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)}
  {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}

local notation "Model" => CriticalEmbedding.E n

/-- Retain the original phase chart, complex Hessian, both ground polarizations,
and the translated angular support which produced one physical Haar column. -/
structure MaterialHaarField (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
    (eb : Basis (Fin n) ℝ Model) (k : ℕ) (body : Set (NativeMarkSource 96 k))
    (O : Set Model) (r : ℝ) (mark : Model → body → MeanAngularMark n) where
  anchor : Model × NativeMarkSource 96 k
  frequency : Model × NativeMarkSource 96 k → StrongDual ℝ Model
  angular : NativeAngularField N eb (fderiv ℝ N.row) frequency anchor
  offset : Model → NativeMarkSource 96 k
  offsetSmooth : ContDiffOn ℝ ∞ offset O
  inside : ∀ z ∈ O, ∀ t : body, (z, offset z + r • t.val) ∈ angular.guard
  realizes : ∀ z ∈ O, ∀ t : body, let p := (z, offset z + r • t.val)
    mark z t = N.complexColumnMark z (frequency p) (angular.right p 0) (angular.right p 1) (angular.gaussianMass p)

/-- A common domain of whole covector columns from actual selected Haar sheets. -/
structure MaterialHaarRoom {H : Type*} (μ : H → ∀ k, Measure (NativeMarkSource 96 k))
    (body : H → ∀ k, Set (NativeMarkSource 96 k)) (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
    (y : Model) where
  count : ℕ
  positiveCount : 0 < count
  sheet : Fin count → H
  arity : Fin count → ℕ
  mark : ∀ j, Model → body (sheet j) (arity j) → MeanAngularMark n
  graph : KernelAtlasChart N.row (N.row y).ker y
  coordinates : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E n
  window : Set Model
  openWindow : IsOpen window
  atCenter : y ∈ window
  basis : Basis (Fin n) ℝ Model
  samplingRadius : ℝ
  radius_pos : 0 < samplingRadius
  original : ∀ j, MaterialHaarField N basis (arity j) (body (sheet j) (arity j))
    window samplingRadius (mark j)
  inGraph : window ⊆ graph.domain
  inDomain : window ⊆ N.domain
  mass : ∀ j, 0 < compactMaterialHaar (body (sheet j) (arity j)) (μ (sheet j) (arity j)) univ
  integrable : ∀ z ∈ window, ∀ j, Integrable (fun t => N.primaryIntegrand z (mark j z t))
    (compactMaterialHaar (body (sheet j) (arity j)) (μ (sheet j) (arity j)))
  regular : ∀ j, ContDiffOn ℝ ∞ (fun z => N.primaryColumn z
    (compactMaterialHaar (body (sheet j) (arity j)) (μ (sheet j) (arity j))) (mark j z)) window

#print axioms MaterialHaarField
#print axioms MaterialHaarRoom

end CriticalEmbedding.Feedback.Neon2MaterialHaarRoom
