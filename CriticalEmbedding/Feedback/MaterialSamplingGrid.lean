import CriticalEmbedding.Feedback.SpatialAdaptiveQuote
import CriticalEmbedding.Feedback.MaterialRadialGridEntry

/-!
# Payment of the primary material grid in the existing sampling book

A preliminary entry fixes the two orders and exponents. The proposed
price raises the first source price and decreases the entry allowance
before a continuation is selected. The exact same orders and exponents
then pay the angular and lattice rules of every accepted continuation.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook

open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1

local notation "Pos" => {v : ℝ // 0 < v}

variable {Test : Type*} [Fintype Test] {n q : ℕ}
  {M idx S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

variable {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
  {minimum : ℕ → ℝ} {raw : ℕ → Pos} {metric : Pos} {r : ℕ}

/-- The order pair in the existing book already covers both fine errors.
In particular, the angular degree need not be raised after setting the
price of the radial atoms. -/
theorem ModeEntry.material_orders
    {prices : ℕ → SamplingPrices Test} {plan : SpatialGridPriceBook}
    (ready : ModeEntry (q:=q) j dual basis ag geometry collar
      orders loss prices minimum raw metric r plan) :
    let P := earlySampling (q:=q) j dual basis ag geometry r (loss r)
    (9/8:ℝ) < ((orders r).space:ℝ)*P.β ∧
    (9/8:ℝ) < (((orders r).angle+1:ℕ):ℝ)*P.β := by
  intro P
  have same := (ModeEntry.elected_prices (q:=q) j dual basis ag geometry collar ready).2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,high,_,_⟩ := ready.1
  have cover : (orders r).Covers (loss r) (samplingAt (q:=q) j dual basis ag geometry plan r) := high
  rw [same] at cover
  obtain ⟨_,_,_,_,angle,space,_⟩ := cover
  have prior : (9/8:ℝ) ≤ 1+1/8 := by norm_num
  exact ⟨prior.trans_lt ((le_max_left _ _).trans_lt space),
    prior.trans_lt ((le_max_left _ _).trans_lt angle)⟩

/-- The auxiliary allowance can include the room, positive-density
and executed-demand thresholds. The source can use the full purchased
normal-row price. Neither depends on the charged continuation. -/
theorem ModeEntry.prepay_material_grid
    {prices : ℕ → SamplingPrices Test} {preliminary : SpatialGridPriceBook}
    (ready : ModeEntry (q:=q) j dual basis ag geometry collar
      orders loss prices minimum raw metric r preliminary)
    (base : SamplingPrices Test) (aux : Pos)
    (source grid cont angular radius ε : ℝ) (gridNN : 0 ≤ grid)
    (angleNN : 0 ≤ angular) (radiusNN : 0 ≤ radius) (tol : 0 < ε) (unit : ε ≤ 1) :
    let P := earlySampling (q:=q) j dual basis ag geometry r (loss r)
    let gate := materialRadialGridEntry P (orders r).space (orders r).angle
      grid cont angular radius ε
    ∃ price : SamplingPrices Test,
      price = {base with source := max base.source source.toNNReal, allowance := price.allowance} ∧
      (price.allowance:ℝ) = min (base.allowance:ℝ) (min (aux:ℝ) gate) ∧
      ∀ plan : SpatialGridPriceBook,
        ModeEntry (q:=q) j dual basis ag geometry collar orders loss
          (fun _ ↦ price) minimum raw metric r plan →
        let cost := plan.seed r
        samplingAt (q:=q) j dual basis ag geometry plan r = P ∧
        (cost.mean 0).loss = 0 ∧ source ≤ ((cost.mean 0).coefficient:ℝ) ∧
        ((firstMeanOrder n r+3:ℕ):ℝ≥0)*(cost.mean 0).coefficient ≤ cost.meanMovement 0 ∧
        2*ε+ε ≤ (cost.meanError 0:ℝ) ∧
        ∀ a : ℝ, 0 < a → a ≤ fundedCap (q:=q) j dual basis ag geometry collar plan r →
          a ≤ (base.allowance:ℝ) ∧ a ≤ (aux:ℝ) ∧ a ≤ gate := by
  intro P gate
  obtain ⟨mesh,degree⟩ := ModeEntry.material_orders (q:=q) j dual basis ag geometry collar ready
  have positive : 0 < gate :=
    (materialRadialGridEntry_spec (cont:=cont) P gridNN angleNN radiusNN tol mesh degree).1
  let limit : Pos := ⟨min (base.allowance:ℝ) (min (aux:ℝ) gate),
    lt_min base.allowance.2 (lt_min aux.2 positive)⟩
  let price := {base with source := max base.source source.toNNReal, allowance := limit}
  refine ⟨price,rfl,rfl,?_⟩
  intro plan actual cost
  have same := (ModeEntry.elected_prices (q:=q) j dual basis ag geometry collar actual).2.2.2
  obtain ⟨k,_,reserve,_,_,seed,_,_,_,_,paid⟩ := actual.1
  let offer := price.reserve n r k (raw r) metric
  have installed : cost = sampledSeed ag geometry r (loss r) offer := seed
  obtain ⟨zero,_,coefficient,_,_,_,_,_,_,error,_⟩ := normalPurchase_paid n r (loss r) offer
  have floor : source.toNNReal ≤ offer.source :=
    (le_max_right base.source source.toNNReal).trans (le_max_left price.source (k:ℝ≥0))
  refine ⟨same,?_,?_,reserve.2.2.1,?_,?_⟩
  · rw [installed]
    exact zero
  · rw [installed]
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (floor.trans coefficient))
  · rw [installed]
    exact error ε unit
  intro a hp fits
  have charged : a ≤ (limit:ℝ) := (paid a hp fits).1.1
  have both : a ≤ min (aux:ℝ) gate := charged.trans (min_le_right _ _)
  exact ⟨charged.trans (min_le_left _ _),le_min_iff.mp both⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
