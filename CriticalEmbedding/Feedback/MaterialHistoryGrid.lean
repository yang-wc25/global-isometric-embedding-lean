import CriticalEmbedding.Feedback.SpatialHistoryQuote
import CriticalEmbedding.Feedback.MaterialSamplingGrid

/-!
# A causal grid price at every stage of the obstruction

Choose the orders once. The proposed source and all three comparison
costs may then use the five actual tables at strictly smaller indices
and the current requested reserve. All entries through the obstruction
are paid under this very same rule, including when the failure test
reads the entire continuation.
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

/-- A finite prefix and a reserve index are the only varying inputs. -/
abbrev HistoryCharge (Z : Type*) := (r : ℕ) → (Fin r → StageQuote) → ℕ → Z

/-- The new tariff is selected before the failure test. Every actual
entry under the tariff receives the quoted source, the original allowance
and the fixed radial estimates at the selected orders. -/
theorem exists_material_grid_history (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) (sample : SamplingPrices Test) :
    ∃ orders : ℕ → SamplingOrders,
    let P := fun r ↦ earlySampling (q:=q) j dual basis ag geometry r (loss r)
    (∀ r, (9/8:ℝ) < ((orders r).space:ℝ)*(P r).β ∧
      (9/8:ℝ) < (((orders r).angle+1:ℕ):ℝ)*(P r).β) ∧
    ∀ (base : HistoryTariff Test) (aux : HistoryCharge Pos)
      (source cont : HistoryCharge ℝ) (grid angular radius : HistoryCharge ℝ≥0),
    let gate := fun (r : ℕ) (past : Fin r → StageQuote) (k : ℕ) ↦
      materialRadialGridEntry (P r) (orders r).space (orders r).angle
        (grid r past k) (cont r past k) (angular r past k) (radius r past k) 1
    ∃ rule : HistoryTariff Test,
      (∀ r past k,
        let b := base r past k
        let p := rule r past k
        p = {b with source := max b.source (source r past k).toNNReal, allowance := p.allowance} ∧
        (p.allowance:ℝ) = min (b.allowance:ℝ) (min (aux r past k:ℝ) (gate r past k))) ∧
      (∀ r past k plan,
        ModeEntry (q:=q) j dual basis ag geometry collar orders loss
          (fun _ ↦ rule r past k) minimum raw metric r plan →
        let cost := plan.seed r
        samplingAt (q:=q) j dual basis ag geometry plan r = P r ∧
        (cost.mean 0).loss = 0 ∧ source r past k ≤ ((cost.mean 0).coefficient:ℝ) ∧
        ((firstMeanOrder n r+3:ℕ):ℝ≥0)*(cost.mean 0).coefficient ≤ cost.meanMovement 0 ∧
        2*(1:ℝ)+1 ≤ (cost.meanError 0:ℝ) ∧
        ∀ a : ℝ, 0 < a → a ≤ fundedCap (q:=q) j dual basis ag geometry collar plan r →
          a ≤ ((base r past k).allowance:ℝ) ∧ a ≤ (aux r past k:ℝ) ∧ a ≤ gate r past k) ∧
      ∀ (required : HistoryFloor) (bad : SpatialGridPriceBook → ℕ → Prop),
        let allowed := QuotedModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
        let paid := HistoryModeEntry (q:=q) j dual basis ag geometry collar
          orders loss minimum raw metric rule required
        (∀ plan : SpatialGridPriceBook, (∀ i, allowed i plan) → (∀ i, paid i plan) → ∃ i, bad plan i) →
        HistoryModePrefix (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
          rule required bad := by
  classical
  obtain ⟨orders,chooseStage⟩ :=
    exists_history_mode_prefix (q:=q) j dual basis ag geometry collar loss minimum raw metric
  -- Read a preliminary admissible entry at every index. The provisional
  -- test is never used for the subsequent obstruction.
  obtain ⟨_,preliminary,every,_⟩ := chooseStage (fun _ _ _ ↦ sample) (fun _ _ ↦ 0)
    (fun _ _ ↦ True) (fun _ _ _ ↦ ⟨0,trivial⟩)
  have available (r : ℕ) : ∃ p : SamplingPrices Test,
      ModeEntry (q:=q) j dual basis ag geometry collar orders loss
        (fun _ ↦ p) minimum raw metric r preliminary := every r
  choose initial ready using available
  refine ⟨orders,?_⟩
  intro P
  refine ⟨fun r ↦ ModeEntry.material_orders (q:=q) j dual basis ag geometry collar (ready r),?_⟩
  intro base aux source cont grid angular radius gate
  choose rule keep charges activate using fun (r : ℕ) (past : Fin r → StageQuote) (k : ℕ) ↦
    ModeEntry.prepay_material_grid (q:=q) j dual basis ag geometry collar (ready r)
      (base r past k) (aux r past k) (source r past k) (grid r past k) (cont r past k)
      (angular r past k) (radius r past k) 1 (grid r past k).2 (angular r past k).2
      (radius r past k).2 one_pos le_rfl
  exact ⟨rule,fun r past k ↦ ⟨keep r past k,charges r past k⟩,activate,chooseStage rule⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
