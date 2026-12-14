import CriticalEmbedding.Feedback.SpatialRoomFee
import CriticalEmbedding.Feedback.SpatialFamilyFields

/-! The chart factor, closed overlap and true register are selected
before any return field. The two surviving raw charges are read on
the executed sampling row. An enlarged ball need not have its old
window's overlap or fit inside its original partition support. -/

noncomputable section
open Set Function Metric Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)
variable {Test : Type*} [Fintype Test]

variable {M idx S F J : Type*} {n q : ℕ} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (win : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag win.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
  {price : ℕ → SamplingPrices Test} {minimum : ℕ → ℝ} {raw : ℕ → Pos}
  {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

/-- Use the exact quadratic grade and the chart price of the original
material atlas before the native scale, centers or radius are chosen. -/
def SamplingPrices.roomLimit (p : SamplingPrices Test) (r : ℕ) (K : ℝ≥0) : Pos :=
  let m := quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 0
  let T := ag.integerPacketTransitionCost win.window win.closed win.inside m
  rawPairLimit (expandedCellCount n (Fintype.card idx))
    (primaryGridCountRate n (p.multiplicity*p.nodes) 2 2).coefficient (rawPairTransfer T m*K)

def SamplingPrices.forExpandedRooms (p : SamplingPrices Test) (r : ℕ) (K : ℝ≥0) :
    SamplingPrices Test :=
  {p with allowance := ⟨min (p.allowance:ℝ) (p.roomLimit ag win r K:ℝ),
    lt_min p.allowance.2 (p.roomLimit ag win r K).2⟩}

/-- One purchase is enough even when the subsequent history selector
raises the normal source and lowers the final allowance. -/
theorem SamplingPrices.expanded_allowance (p offer : SamplingPrices Test) (r : ℕ)
    (source : ℝ) (K : ℝ≥0) :
    let base := p.forExpandedRooms ag win r K
    offer = {base with source := max base.source source.toNNReal, allowance := offer.allowance} →
    (offer.allowance:ℝ) ≤ base.allowance →
    offer = {p with source := max p.source source.toNNReal, allowance := offer.allowance} ∧
      (offer.allowance:ℝ) ≤ p.allowance ∧
      (offer.allowance:ℝ) ≤ (offer.roomLimit ag win r K:ℝ) := by
  intro base chosen early
  refine ⟨chosen,early.trans (min_le_left _ _),?_⟩
  have limit : (offer.allowance:ℝ) ≤ (p.roomLimit ag win r K:ℝ) := early.trans (min_le_right _ _)
  rw [chosen]
  exact limit

#print axioms SamplingPrices.roomLimit
#print axioms SamplingPrices.expanded_allowance

variable {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
  (site : MixedPhysicalSite Key idx n M)
  (rim : MaterialPhaseCollar site.atlas site.window)
  (phase : Key → M → ℝ) (wave : Key → ℝ)
  {U : MixedPhysicalWeight Key n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)

/-- Read the same sampling choice, including both exponents and the
count actually paid for by the seed. No invoice after choosing a site
can enlarge the uniform raw constant. -/
theorem SamplingEntry.expanded_room_bill
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (palettes : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (distinct : Injective (fun c ↦ (G.origin c,index c))) (K : ℝ≥0) :
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let P := samplingAt (q:=q) j dual basis site.atlas geometry plan r
    let m := quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 0
    SamplingEntry (q:=q) j dual basis site.atlas geometry rim orders loss price minimum raw metric r plan →
    ((price r).allowance:ℝ) ≤ ((price r).roomLimit site.atlas geometry r K:ℝ) →
    site.amplitude ≤ fundedCap (q:=q) j dual basis site.atlas geometry rim plan r →
    cover.countRate ≤ (plan.seed r).primaryCount.coefficient →
    (cover.loss:ℝ) ≤ ((plan.seed r).primaryCount.loss:ℝ)*(P.β+P.η) →
    ∀ (data : QuarticComponentData n idx G.count) (keep : Fin G.count → Prop) [DecidablePred keep],
    (∀ a, keep a → G.expandedPacketPrice o mesh index m K data a) →
    quarticModeBill (site.withMaterialPhases phase wave) (0:Fin 3).succ m data keep := by
  intro geometry P m entry limit tiny many size data keep dec fees
  have lossPaid := sampled_primary_fourfold (q:=q) j dual basis site.atlas geometry plan r
  obtain ⟨_,_,_,_,_,seed,_,_,_,_,paid⟩ := entry
  have early : site.amplitude ≤ ((price r).allowance:ℝ) := (paid _ site.positive tiny).1.1
  have count : (plan.seed r).primaryCount.coefficient =
      (primaryGridCountRate n ((price r).multiplicity*(price r).nodes) 2 2).coefficient :=
    congrArg (fun s : NativeGridSeedCosts ↦ s.primaryCount.coefficient) seed
  exact G.expanded_quadratic_bill cover zero named palettes o mesh index distinct m _ K
    (many.trans_eq count) (size.trans lossPaid) (early.trans limit) data keep fees

#print axioms SamplingEntry.expanded_room_bill
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
