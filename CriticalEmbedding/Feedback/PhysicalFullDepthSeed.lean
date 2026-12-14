import CriticalEmbedding.Feedback.PhysicalRateTransfer
import CriticalEmbedding.Feedback.PhysicalCompactBook

/-! # Pay the full-depth mean loss before choosing the common grid

The second mean must cover the original full feedback depth. Increase
its early loss by an explicit maximum before selecting any parameter,
moment order or nodes. Every old payment remains valid. Later physical
sampling and the compact movement book retain this exact loss and the
actual primary-count identity.
-/

noncomputable section
open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation Endpoint Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false

def physicalFullDepthLoss (n stage m : ℕ) : ℕ :=
  8*(quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc+3)

def physicalFullDepthSeed (n stage m : ℕ) (seed : NativeGridSeedCosts) : NativeGridSeedCosts :=
  { seed with mean := fun i => if i = 1 then
      { seed.mean i with loss := max (seed.mean i).loss (physicalFullDepthLoss n stage m : ℝ≥0) }
    else seed.mean i }

theorem physical_full_depth_seed (n stage m : ℕ) (seed : NativeGridSeedCosts) :
    let early := physicalFullDepthSeed n stage m seed
    early.mean 0 = seed.mean 0 ∧
    (early.mean 1).loss = max (seed.mean 1).loss (physicalFullDepthLoss n stage m : ℝ≥0) ∧
    (∀ i, (early.mean i).coefficient = (seed.mean i).coefficient ∧
      (seed.mean i).loss ≤ (early.mean i).loss) ∧
    early.mask = seed.mask ∧ early.primary = seed.primary ∧
    early.primaryCount = seed.primaryCount ∧ early.chart = seed.chart ∧
    early.determinant = seed.determinant ∧ early.meanMovement = seed.meanMovement ∧
    early.meanError = seed.meanError := by
  intro early
  refine ⟨?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · simp [early,physicalFullDepthSeed]
  · simp [early,physicalFullDepthSeed]
  intro i
  by_cases last : i = 1
  · subst i
    change (seed.mean 1).coefficient = (seed.mean 1).coefficient ∧
      (seed.mean 1).loss ≤ max (seed.mean 1).loss (physicalFullDepthLoss n stage m : ℝ≥0)
    exact ⟨rfl,le_max_left _ _⟩
  · simp [early,physicalFullDepthSeed,last]

theorem physical_full_depth_value (n stage m : ℕ) (seed : NativeGridSeedCosts)
    (i : Fin 2) (h δ τ : ℝ) (degree : ℕ)
    (positive : 0 < h) (small : h ≤ 1) (width : 0 ≤ δ) (rate : 0 ≤ τ) :
    (seed.mean i).value h δ τ degree ≤
      ((physicalFullDepthSeed n stage m seed).mean i).value h δ τ degree := by
  have fields := (physical_full_depth_seed n stage m seed).2.2.1 i
  have loss : ((seed.mean i).loss:ℝ) ≤
      ((physicalFullDepthSeed n stage m seed).mean i).loss := fields.2
  have exponent : -(((physicalFullDepthSeed n stage m seed).mean i).loss:ℝ)*τ ≤
      -((seed.mean i).loss:ℝ)*τ := by
    nlinarith only [mul_le_mul_of_nonneg_right loss rate]
  have power := Real.rpow_le_rpow_of_exponent_ge positive small exponent
  simp only [ForcingSeedRate.value,fields.1]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left power (seed.mean i).coefficient.property)
    (Real.rpow_nonneg width _)

theorem physical_full_depth_pays (n stage m : ℕ) (seed : NativeGridSeedCosts)
    (i : Fin 2) (h δ τ amount : ℝ) (degree : ℕ)
    (positive : 0 < h) (small : h ≤ 1) (width : 0 ≤ δ) (rate : 0 ≤ τ)
    (paid : (seed.mean i).Pays h δ τ degree amount) :
    ((physicalFullDepthSeed n stage m seed).mean i).Pays h δ τ degree amount :=
  ⟨paid.nonneg,paid.bound.trans
    (physical_full_depth_value n stage m seed i h δ τ degree positive small width rate)⟩

variable {n : ℕ} {M Idx Test : Type*} [Fintype Idx] [DecidableEq Idx] [Fintype Test]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Pos" => {s : ℝ // 0 < s}

theorem physical_full_depth_paid_losses
    (atlas : BufferedScalarAtlas Idx n M) (win : MixedPriceGeometry atlas)
    (stage m : ℕ) (seed : NativeGridSeedCosts) (det : Fin 3 → Pos)
    (dimension : Test → ℕ) (power : Test → Pos) (rooms nodes : ℕ)
    (source position velocity mass intensity shape frequency : ℝ≥0) :
    let early := physicalFullDepthSeed n stage m seed
    let cost := compactPhysicalBook (physicalPaidBook atlas win stage m early det dimension power
      rooms nodes source position velocity mass intensity shape frequency)
    (cost.mean 0).loss = 0 ∧
    cost.primary.loss = cost.primaryCount.loss +
      (quarticFeedbackOrder m (nativeGridFeedbackDepth n stage) : ℝ≥0) ∧
    (physicalFullDepthLoss n stage m : ℝ≥0) ≤ (cost.mean 1).loss ∧
    (cost.mean 1).coefficient = (seed.mean 1).coefficient ∧
    (seed.mean 1).loss ≤ (cost.mean 1).loss := by
  intro early cost
  refine ⟨rfl,rfl,?_,rfl,?_⟩
  · change (physicalFullDepthLoss n stage m : ℝ≥0) ≤
      max (seed.mean 1).loss (physicalFullDepthLoss n stage m : ℝ≥0)
    exact le_max_right _ _
  · change (seed.mean 1).loss ≤ max (seed.mean 1).loss (physicalFullDepthLoss n stage m : ℝ≥0)
    exact le_max_left _ _

#print axioms physical_full_depth_seed
#print axioms physical_full_depth_value
#print axioms physical_full_depth_pays
#print axioms physical_full_depth_paid_losses
end CriticalEmbedding.Feedback.PhysicalBand
