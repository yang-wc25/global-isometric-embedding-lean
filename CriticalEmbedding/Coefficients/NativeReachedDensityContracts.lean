import CriticalEmbedding.Coefficients.NativeReachedGaussianTables
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-!
# Shared elected density readout contracts

All rows refer to the same finite partition, native target sequence, and
actual order. Elaborate this dependent density expression once, with the
room and its occupied slot explicitly typed, rather than re-infer it
inside each entire installed history.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

universe uM

variable {n : ℕ} {M : Type uM} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)


section GlobalReachedGaussianTables

open _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence Convergence.Smoothing
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)}
  {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- The exact paid Taylor jets, before any later correction stage is selected. -/
abbrev ReachedDensityPaidJetsAt
    (target : ℕ → ReachedGaussianTarget R E₀)
    (order J : ℕ) (scalar : ℝ) (w : {s : ℝ // 0 < s}) (fee : ℕ → ℝ × ℝ) : Prop :=
  ∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
    WeightedJetBound (J - k) w O (fun z => (w : ℝ) ^ k • (target k).chartRead i z) (fee k).1 ∧
    ∀ a : Fin (R i.val).packet.count,
      WeightedJetBound (J - k) w O
        (fun z => (w : ℝ) ^ k • (target k).densityRead R E₀ order k scalar i a z) (fee k).2

/-- The actual selected density has one common lower bound at both bands,
for each width in the full closed interval. This is the original floor,
not a separately sampled set of tests. -/
abbrev ReachedDensityHalfFloorAt
    (target : ℕ → ReachedGaussianTarget R E₀)
    (order stage J : ℕ) (par : PhysicalFeedbackParameters n stage)
    (amp scalar : ℝ) : Prop :=
  let G := E₀.gaussian R order
  ∀ p ≤ J, ∀ x : ℝ, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
    ∀ d ∈ Icc (0 : ℝ) (Real.sqrt (amp ^ x)),
      ∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : (E₀.equation R i).domain),
      (1 / 2 : ℝ) ≤ ∑ k : Fin (p + 1), d ^ k.val * (target k.val).intensities R E₀ k.val scalar i z
        ((G i).labels z a).1 ((G i).labels z a).2

end GlobalReachedGaussianTables

/-- A single purchased spatial budget pays its actual two errors. The
angular error is charged once on the left and is not used again to
enlarge the continuous right-hand cost. -/
theorem paid_shared_grid_exits {material mesh grid cont angular : ℝ}
    (matNN : 0 ≤ material) (meshNN : 0 ≤ mesh) (gridNN : 0 ≤ grid) (contNN : 0 ≤ cont)
    (paid : material * cont + (material + mesh) * grid ≤ angular) :
    (material + mesh) * grid + angular ≤ 2 * angular ∧ cont * material ≤ angular := by
  constructor
  · nlinarith only [paid, mul_nonneg matNN contNN]
  · nlinarith only [paid, mul_nonneg (add_nonneg matNN meshNN) gridNN]

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
