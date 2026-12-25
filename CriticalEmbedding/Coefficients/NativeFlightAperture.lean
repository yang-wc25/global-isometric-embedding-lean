import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder

/-!
# Physical flight radius and paid aperture

The room carries its own labels, actual selected template, mean row, and
source collar. It is chosen once, before the square partition and its
positive-density readout. This layer is independent of the large installed
map and of the first-quote and spatial-flight election theorems.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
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
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open IsManifold
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _


private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

/-- The native finite menu already supplies the correct cardinality.
No reduction of the installed template-label type is required. -/
theorem flight_slot_card {I : Type*} [Fintype I] {m : ℕ} (index : Fin m ≃ I) :
    Fintype.card I = m :=
  (Fintype.card_congr index.symm).trans (Fintype.card_fin m)

/-- The paid angle threshold controls *both* band radii (indeed every larger
band exponent), without reselecting the physical source. -/
theorem paid_flight_radius {amplitude coarse x β loss flight : ℝ}
    (hp : 0 < amplitude) (hOne : amplitude ≤ 1) (hx : coarse ≤ x)
    (cash : amplitude ^ loss * 32 ≤ flight) :
    8 * amplitude ^ (x / 2 - β) ≤
      (1 + flight) * amplitude ^ (coarse / 2 - β - loss) / 4 := by
  have smaller := Real.rpow_le_rpow_of_exponent_ge hp hOne
    (show coarse / 2 - β ≤ x / 2 - β by linarith only [hx])
  have prod : amplitude ^ (coarse / 2 - β - loss) * amplitude ^ loss =
      amplitude ^ (coarse / 2 - β) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have scaled := mul_le_mul_of_nonneg_left cash
    (Real.rpow_nonneg hp.le (coarse / 2 - β - loss))
  rw [← mul_assoc, prod] at scaled
  nlinarith only [scaled, smaller, Real.rpow_nonneg hp.le (coarse / 2 - β - loss)]

/-- The true first-quote radius uses its surplus of one in the coefficient
33, even if no loss is needed. -/
theorem quoted_flight_radius {amplitude coarse x β loss : ℝ}
    (hp : 0 < amplitude) (hOne : amplitude ≤ 1) (hx : coarse ≤ x) (hloss : 0 ≤ loss) :
    8 * amplitude ^ (x / 2 - β) ≤
      (1 + 32 : ℝ) * amplitude ^ (coarse / 2 - β - loss) / 4 := by
  have smaller := Real.rpow_le_rpow_of_exponent_ge hp hOne
    (show coarse / 2 - β - loss ≤ x / 2 - β by linarith only [hx, hloss])
  linarith only [smaller, Real.rpow_nonneg hp.le (coarse / 2 - β - loss)]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- No Taylor calculation is unfolded in deriving the four physical
admissions from a real radius receipt on the same partition. -/
theorem ReachedGaussianPartition.admitsBand_of_flight_radius (order : ℕ) {stage : ℕ}
    (P : PhysicalFeedbackParameters n stage) {x amp : ℝ} (hx : 0 ≤ x)
    (hp : 0 < amp) (hOne : amp ≤ 1)
    (kept : E₀.width = (fun y => (R y).radius / 2))
    (collars : ∀ i : ↥E₀.labels, closedBall (R i.val).center (2 * (R i.val).radius)
      ⊆ CenteredGaussianMenu.sourceInterior site (owner i.val))
    (radius : ∀ i : ↥E₀.labels, 8 * amp ^ (x / 2 - P.β) ≤ (R i.val).radius) :
    Real.sqrt (amp ^ x) ≤ 1 ∧ ∀ i a, E₀.admitsBand R order P x amp i a := by
  have small : Real.sqrt (amp ^ x) ≤ 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    exact Real.rpow_le_one hp.le hOne (by positivity)
  have roots : Real.sqrt (amp ^ x) ≤ amp ^ (x / 2 - P.β) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp hOne (by linarith only [P.beta_pos])
  refine ⟨small, ?_⟩
  intro i a
  obtain ⟨capEq, cutoff, _⟩ := E₀.band_geometry_on_original_balls R order kept collars i a
  have capOk : amp ^ (x / 2 - P.β) ≤ ((E₀.gaussian R order i).plan a).tube.cap := by
    rw [capEq]
    linarith only [radius i]
  have offset := mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg hp.le (x / 2 - P.β))
  refine ⟨small, roots.trans capOk, capOk, ?_⟩
  rw [congrFun kept i.val]
  nlinarith only [offset, radius i]


end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
