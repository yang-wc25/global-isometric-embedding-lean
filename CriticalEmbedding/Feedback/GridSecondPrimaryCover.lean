import CriticalEmbedding.Feedback.GridSecondPrimaryMenu
import CriticalEmbedding.Feedback.HistoryObservedPrimary
import CriticalEmbedding.Feedback.PhysicalRegionMultiplicity

/-!
# Purchasing the measured cover and its three velocity windows

The four natural numbers are quoted on the strict prefix. The inner
extra tag counts all layers, rooms, sheets and slots. The outer tag
pays the unit profile factors. The one menu enters the history plan
once, with both tags already present and every old request retained.
-/

noncomputable section
open Set Metric Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Reg" => (ℕ ⊕ ℕ)

structure PrimaryGridSize where
  levels : ℕ
  overlap : ℕ
  maxSheet : ℕ
  maxSlot : ℕ

/-- Feed this menu to `exists_primary_menu_history_plan`. The count tag
contributes no further mass, intensity, shape or frequency. -/
def HistoryMenu.withGridCount {Tag Test : Type*} (menu : HistoryMenu Tag Test)
    (n charts : ℕ) (sizes : (r : ℕ) → (Fin r → StageQuote) → ℕ → PrimaryGridSize) :
    HistoryMenu (Option Tag) Test :=
  fun r past k tag ↦ match tag with
    | none =>
      let s := sizes r past k
      let roomCap := normalRegionCount n charts s.overlap
      let unit := HistoryMenu.withPrimaryUnit menu r past k none
      {unit with
        multiplicity := (s.levels*roomCap)*s.maxSheet
        nodes := s.maxSlot
        mass := 0
        intensity := 0
        shape := 0}
    | some t => menu r past k t

variable {Tag Test : Type*} [Fintype Tag] [Fintype Test] {n q : ℕ}
  {M idx S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
  {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
  {sizes : (r : ℕ) → (Fin r → StageQuote) → ℕ → PrimaryGridSize}
  {r k : ℕ} {plan : SpatialGridPriceBook}

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- The coefficient covers the full original count and the calibrated
loss is unchanged. In particular no bound on the actual mesh size is
needed. Every old tag has a receipt for the same plan and index. -/
theorem MenuReceipt.primary_count
    (receipt : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit (HistoryMenu.withGridCount menu n (Fintype.card idx) sizes))
      required r k plan) :
    let history := plan.quoteHistory r
    let s := sizes r history k
    let roomCap := normalRegionCount n (Fintype.card idx) s.overlap
    let count := samplingGridCountRate n ((s.levels*roomCap)*s.maxSheet*s.maxSlot)
      2 (loss r).dimension (loss r).exponent
    count.coefficient ≤ (plan.seed r).primaryCount.coefficient ∧
      count.loss = (plan.seed r).primaryCount.loss ∧
      ∀ t, ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
        (orders r) (loss r) r plan (menu r history k t) := by
  intro history s roomCap count
  let inner := HistoryMenu.withGridCount menu n (Fintype.card idx) sizes
  let full := HistoryMenu.withPrimaryUnit inner
  let common := HistoryMenu.tariff full r history k
  have price := HistoryMenu.pays full r history k (some none)
  have tags : (s.levels*roomCap)*s.maxSheet*s.maxSlot ≤ common.multiplicity*common.nodes :=
    Nat.mul_le_mul price.multiplicity price.nodes
  obtain ⟨_,_,_,written,_,_,charged⟩ := MenuReceipt.primary_grid (q:=q)
    j dual basis ag geometry collar (menu:=inner) receipt
  refine ⟨?_,?_,fun t ↦ charged (some t)⟩
  · rw [written]
    change ((↑((s.levels*roomCap)*s.maxSheet*s.maxSlot) : ℝ≥0) * (2*2+5)^n) ≤
      ((↑(common.multiplicity*common.nodes) : ℝ≥0) * (2*2+5)^n)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr tags) (by positivity)
  rw [written] <;> rfl

/-- Purchase all three observation orders on the very cover of
`primary_draw_cover`, with both square-root weights retained. The collar
is transported from the book along the two physical identifications.
The threshold precedes the site, the family and all its occupied points. -/
theorem MenuReceipt.primary_windows
    (receipt : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit (HistoryMenu.withGridCount menu n (Fintype.card idx) sizes))
      required r k plan) :
    let size := sizes r (plan.quoteHistory r) k
    let levels := size.levels
    let roomCap := normalRegionCount n (Fintype.card idx) size.overlap
    let count := samplingGridCountRate n ((levels*roomCap)*size.maxSheet*size.maxSlot)
      2 (loss r).dimension (loss r).exponent
    let par := samplingAt (q:=q) j dual basis ag geometry plan r
    let τ := par.β+par.η
    let e := blockExponent r
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let order := quarticFeedbackOrder m depth
    let R := fun i ↦ (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ:=Reg) («ι»:=idx) (q:=q) (M:=M)
      j dual basis m depth R cost (nativeGridCountRate idx n)
    let cap := fundedCap (q:=q) j dual basis ag geometry collar plan r
    0 < levels → ∀ (freq : ℝ) (base atom : Fin levels → ℝ), (∀ t, 0 ≤ atom t) →
    ∃ limit : Pos, (limit:ℝ) ≤ cap ∧
      PaidModes (q:=q) j dual basis ag geometry r m (plan.inverse r) (plan.seed r) cap ∧
    ∀ (site : MixedPhysicalSite Reg idx n M) (atlas : site.atlas = ag)
      (window : site.window = geometry.window), site.amplitude ≤ (limit:ℝ) →
    let own : MaterialPhaseCollar site.atlas site.window := by
      rw [atlas,window]
      exact collar
    ∀ family : Fin levels → PhysicalBand n M,
    let h := site.amplitude
    let u := 33*h^(e/2-e/640)/128
    let s := fun t : Fin levels ↦ (h^(e/4096))^t.val
    let width := fun t : Fin levels ↦ (⟨bandWidth par levels h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let U := total family s
    (∀ t p, (family t).wavelength p = (width t:ℝ)^2) →
    ∀ cover : MixedPrimaryCover site U,
      cover.countRate = count.coefficient → (cover.loss:ℝ) = (count.loss:ℝ)*τ →
    ∀ (center point : Fin (Fintype.card (Label family)) → X)
      (ξ : Fin (Fintype.card (Label family)) → StrongDual ℝ X),
    let owner := cover.source
    let offset := fun a ↦ -(ξ a (point a))
    let φ := historyPad (fun a ↦
      (own.affine site.center site.scale (owner a) (ξ a) (offset a)).phase) 0
    let tune := historyPad (wave family) 1
    let live := site.withMaterialPhases φ tune
    let placed := historyInstalledCover φ tune cover
    (∀ a : Fin (Fintype.card (Label family)),
      let t := (read family a).1
      let d := width t
      let ob := site.chart (owner a)
      let O := ball (center a) (8*u)
      point a ∈ closedBall (center a) (4*u) ∧
      (∀ x ∈ ob.symm '' cover.body a, x ∈ site.window (owner a) ∧
        ‖ob x-point a‖ ≤ (d:ℝ)*(2/h^par.β)) ∧
      O ⊆ ob.target ∧ 0 ≤ base t ∧ ‖ξ a‖ ≤ freq ∧
      ∃ (weight : ℝ) (f g : M → Y),
        weight ≤ (((d:ℝ)*h^par.β)/(d:ℝ))^n*atom t ∧
        U.weight.realField a = Real.sqrt (s t) • Real.sqrt weight • f ∧
        U.weight.imagField a = Real.sqrt (s t) • Real.sqrt weight • g ∧
        SlowPair order (registeredPrimaryWidth d) (point a) (ξ a) O
          (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t*h^(-par.η))) →
    let v : Pos := ⟨Real.sqrt (h^(e+2*par.β)),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    placed.countRate ≤ (plan.seed r).primaryCount.coefficient ∧
      (placed.loss:ℝ) ≤ ((plan.seed r).primaryCount.loss:ℝ)*τ ∧
      ∀ (i : Fin 3) b z, z ∈ site.obs b →
        live.observedVelocityWindow U b (quarticFeedbackSourceOrder m depth i) v (book.2 0) τ 0 z := by
  intro size levels roomCap count par τ e m depth order R cost book cap pos freq base atom an
  let inner := HistoryMenu.withGridCount menu n (Fintype.card idx) sizes
  let common := HistoryMenu.tariff (HistoryMenu.withPrimaryUnit inner) r (plan.quoteHistory r) k
  obtain ⟨mass,intensity,shape,_,rate,modes,_⟩ := MenuReceipt.primary_grid (q:=q)
    j dual basis ag geometry collar (menu:=inner) receipt
  obtain ⟨enough,lossEq,_⟩ := MenuReceipt.primary_count (q:=q)
    j dual basis ag geometry collar (menu:=menu) (sizes:=sizes) receipt
  obtain ⟨early,observe⟩ := history_observed_primary (L:=idx) (M:=M) par pos m freq base atom an
  have paid : 0 < cap := fundedCap_pos (q:=q) j dual basis ag geometry collar plan r
  refine ⟨⟨min (early:ℝ) cap,lt_min early.property paid⟩,min_le_right _ _,modes,?_⟩
  intro site atlas window small own family h u s width U scheduled cover amount actual
    center point ξ owner offset φ tune live placed retained v
  have many : cover.countRate ≤ (plan.seed r).primaryCount.coefficient := amount.le.trans enough
  have low : (cover.loss:ℝ) ≤ ((plan.seed r).primaryCount.loss:ℝ)*τ := by
    rw [← lossEq]
    exact actual.le
  refine ⟨many,low,?_⟩
  have chart : returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth =
      returnedVelocityAtlasBudget ag geometry.window geometry.closed geometry.inside m depth := by
    simp only [atlas,window]
  have seen := observe site (small.trans (min_le_left _ _)) own family scheduled cover
    center point ξ (plan.seed r).primaryCount common.mass common.intensity common.shape
    common.frequency mass intensity shape many low retained
  have written : book.2 0 = sampledPrimarySeedRate (plan.seed r).primaryCount
      (common.mass*common.intensity) common.shape common.frequency
      (returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth) order := by
    rw [chart]
    exact rate
  rw [written]
  exact seen

#print axioms HistoryMenu.withGridCount
#print axioms MenuReceipt.primary_count
#print axioms MenuReceipt.primary_windows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
