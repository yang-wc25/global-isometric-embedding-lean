import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder

/-!
# Admission on the reached flight balls

The purchased source radius at the first bandwidth is large enough for the
true cap and cutoff inequalities at both bands of the same reached state.
This lemma does not inspect how the occupied coefficients were elected.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000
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


/-- Carry the full material admission row from the *same* reached flight
collar, simultaneously for either target exponent. The arithmetic retains
the actual coefficient `33/32`: even when `loss = 0` at the first band,
the purchased collar strictly exceeds the required cutoff radius. -/
theorem ReachedGaussianPartition.admitsBand_on_reached_flight_balls (order : ℕ) {stage : ℕ}
    (P : PhysicalFeedbackParameters n stage) {x h₀ loss : ℝ}
    (hx : blockExponent stage ≤ x)
    (hh : 0 < h₀) (hOne : h₀ ≤ 1) (hLoss : 0 ≤ loss)
    (kept : E₀.width = (fun y => (R y).radius / 2))
    (collars : ∀ i : ↥E₀.labels, closedBall (R i.val).center (2 * (R i.val).radius)
      ⊆ CenteredGaussianMenu.sourceInterior site (owner i.val))
    (roomFloor : ∀ i : ↥E₀.labels,
      (1 + 32 : ℝ) * h₀ ^ (blockExponent stage / 2 - P.β - loss) / 4 ≤ (R i.val).radius) :
    ∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count), E₀.admitsBand R order P x h₀ i a := by
  have xpos : 0 < x := (blockExponent_pos stage).trans_le hx
  have base : h₀ ^ (x / 2 - P.β) ≤ h₀ ^ (blockExponent stage / 2 - P.β - loss) :=
    Real.rpow_le_rpow_of_exponent_ge hh hOne (by linarith only [hx, hLoss])
  have scale_nonneg : 0 ≤ h₀ ^ (blockExponent stage / 2 - P.β - loss) :=
    Real.rpow_nonneg hh.le _
  have small : Real.sqrt (h₀ ^ x) ≤ 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    exact Real.rpow_le_one hh.le hOne (by positivity)
  have roots : Real.sqrt (h₀ ^ x) ≤ h₀ ^ (x / 2 - P.β) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    exact Real.rpow_le_rpow_of_exponent_ge hh hOne (by linarith only [P.beta_pos])
  intro i a
  have price : 8 * h₀ ^ (x / 2 - P.β) ≤ (R i.val).radius := by
    linarith only [base, scale_nonneg, roomFloor i]
  obtain ⟨capEq, cutoff, _⟩ := E₀.band_geometry_on_original_balls R order kept collars i a
  have capOk : h₀ ^ (x / 2 - P.β) ≤ ((E₀.gaussian R order i).plan a).tube.cap := by
    rw [capEq]
    linarith only [price]
  have offset := mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg hh.le (x / 2 - P.β))
  refine ⟨small, roots.trans capOk, capOk, ?_⟩
  rw [congrFun kept i.val]
  nlinarith only [offset, price]

end ReachedPhysicalCoefficients


/-- Lower the installed cap only at successor stages. In particular, neither
the first density charge nor any later requested source radius can be
substituted retroactively at the original stage. The successor inequality
with the entry is kept separate from the inequality with the outer ceiling. -/
theorem reached_flight_caps
    (old entry ceiling request : ℕ → ℝ)
    (oldPaid : ∀ k, 0 < old k ∧ old k ≤ request k)
    (oldZero : old 0 = request 0)
    (entryPos : ∀ k, 0 < entry k) (ceilingPos : ∀ k, 0 < ceiling k) :
    let caps := fun k : ℕ => if k = 0 then old k else min (old k) (min (entry k) (ceiling k))
    (∀ k, caps k ≤ old k) ∧ (∀ k, 0 < caps k ∧ caps k ≤ request k) ∧
      caps 0 = request 0 ∧ (∀ k, k ≠ 0 → caps k ≤ entry k) ∧
      (∀ k, k ≠ 0 → caps k ≤ ceiling k) := by
  intro caps
  have below (k : ℕ) : caps k ≤ old k := by
    by_cases z : k = 0
    · simpa only [caps, if_pos z] using le_refl (old k)
    · simpa only [caps, if_neg z] using min_le_left (old k) (min (entry k) (ceiling k))
  have paid (k : ℕ) : 0 < caps k ∧ caps k ≤ request k := by
    refine ⟨?_, (below k).trans (oldPaid k).2⟩
    by_cases z : k = 0
    · simpa only [caps, if_pos z] using (oldPaid k).1
    · simpa only [caps, if_neg z] using lt_min (oldPaid k).1 (lt_min (entryPos k) (ceilingPos k))
  refine ⟨below, paid, ?_, ?_, ?_⟩
  · simpa only [caps, if_pos rfl] using oldZero
  · intro k nz
    simpa only [caps, if_neg nz] using
      (min_le_right (old k) (min (entry k) (ceiling k))).trans (min_le_left (entry k) (ceiling k))
  · intro k nz
    simpa only [caps, if_neg nz] using
      (min_le_right (old k) (min (entry k) (ceiling k))).trans (min_le_right (entry k) (ceiling k))


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
