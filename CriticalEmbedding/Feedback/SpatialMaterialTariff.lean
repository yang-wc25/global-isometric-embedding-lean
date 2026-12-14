import CriticalEmbedding.Feedback.SpatialFamilyReserve
import CriticalEmbedding.Feedback.SpatialRadialMesh
import CriticalEmbedding.Feedback.SpatialObserverTariff

/-! A numerical base price for a material response. The observer costs
and the actual normal row are priced before the family split, the
original metric reserve and both radial mesh comparisons. The final
selector may raise the normal source and reduce the allowance. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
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

def SamplingPrices.materialRequest (p : SamplingPrices Test) (r : ℕ) (source : ℝ) :
    SamplingPrices Test :=
  {p.observerPrimary ag win collar r with source := max p.source source.toNNReal}

/-- There is one slot for each of the three alternatives at the
quadratic stage. The other two stages retain their requested sizes. -/
def materialFamilyCount (cubic fourth : ℕ) : Fin 3 → ℕ :=
  ![3,cubic,fourth]

def SamplingPrices.materialBase (p : SamplingPrices Test)
    (r k : ℕ) (loss : SamplingLosses Test) (raw metric : Pos)
    (source : ℝ) (B : ℝ≥0) (cubic fourth : ℕ) : SamplingPrices Test :=
  let request := p.materialRequest ag win collar r source
  let families := materialFamilyCount cubic fourth
  (request.forFamilies n r k loss raw metric families).forRadialMesh n r B

/-- A tighter allowance and a higher normal coefficient preserve both
the mode payment and the mesh requested at this same reserve index. -/
theorem SamplingPrices.material_covers
    (p offer : SamplingPrices Test) (r k : ℕ) (loss : SamplingLosses Test)
    (raw metric : Pos) (source : ℝ) (B : ℝ≥0) (cubic fourth : ℕ) :
    let request := p.materialRequest ag win collar r source
    let split := request.forFamilies n r k loss raw metric (materialFamilyCount cubic fourth)
    let base := p.materialBase ag win collar r k loss raw metric source B cubic fourth
    offer = {base with source := max base.source source.toNNReal, allowance := offer.allowance} →
    (offer.allowance:ℝ) ≤ base.allowance →
    split.CoveredBy offer ∧ (split.forRadialMesh n r B).CoveredBy offer := by
  intro request split base chosen early
  have inner : (offer.allowance:ℝ) ≤ (split.allowance:ℝ) := early.trans (min_le_left _ _)
  rw [chosen]
  constructor
  · exact ⟨fun _ ↦ ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩,
      fun _ ↦ le_rfl,fun _ ↦ le_rfl,fun _ ↦ le_rfl,fun _ ↦ le_rfl,
      le_max_left _ _,le_rfl,le_rfl,le_rfl,fun _ ↦ le_rfl,fun _ ↦ le_rfl,
      le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,
      fun _ ↦ le_rfl,fun _ ↦ le_rfl,fun _ ↦ le_rfl,min_le_left _ _,inner⟩
  · exact ⟨fun _ ↦ ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩,
      fun _ ↦ le_rfl,fun _ ↦ le_rfl,fun _ ↦ le_rfl,fun _ ↦ le_rfl,
      le_max_left _ _,le_rfl,le_rfl,le_rfl,fun _ ↦ le_rfl,fun _ ↦ le_rfl,
      le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,
      fun _ ↦ le_rfl,fun _ ↦ le_rfl,fun _ ↦ le_rfl,le_rfl,early⟩

#print axioms SamplingPrices.materialRequest
#print axioms materialFamilyCount
#print axioms SamplingPrices.materialBase
#print axioms SamplingPrices.material_covers

/-- The actual first mean, expressed at the prices used for the
split response. The component solver retains this full mean. -/
theorem SamplingPrices.material_source
    (p : SamplingPrices Test) (r k : ℕ) (loss : SamplingLosses Test)
    (raw metric : Pos) (source : ℝ) :
    let request := p.materialRequest ag win collar r source
    let cost := sampledSeed ag win r loss (request.reserve n r k raw metric)
    (cost.mean 0).loss = 0 ∧ source ≤ ((cost.mean 0).coefficient:ℝ) ∧
    ((firstMeanOrder n r+3:ℕ):ℝ≥0)*(cost.mean 0).coefficient ≤ cost.meanMovement 0 ∧
    2*(1:ℝ)+1 ≤ (cost.meanError 0:ℝ) := by
  intro request cost
  let actual := request.reserve n r k raw metric
  obtain ⟨zero,_,lo,_,_,move,_,_,_,error,_⟩ := normalPurchase_paid n r loss actual
  have sourceBound : source.toNNReal ≤ actual.source :=
    (le_max_right p.source source.toNNReal).trans (le_max_left request.source (k:ℝ≥0))
  exact ⟨zero,(Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (sourceBound.trans lo)),
    move,error 1 le_rfl⟩

#print axioms SamplingPrices.material_source

/-- From the selected row, pay the enlarged observer, both mesh
comparisons and all mode families on one and the same book. -/
theorem SamplingEntry.material_payments
    (entry : SamplingEntry (q:=q) j dual basis ag win collar orders loss price minimum raw metric r plan)
    (p : SamplingPrices Test) (k : ℕ) (source : ℝ) (B : ℝ≥0) (cubic fourth : ℕ) :
    let request := p.materialRequest ag win collar r source
    let families := materialFamilyCount cubic fourth
    let split := request.forFamilies n r k (loss r) (raw r) metric families
    let base := p.materialBase ag win collar r k (loss r) (raw r) metric source B cubic fourth
    let offer := price r
    let cost := sampledSeed ag win r (loss r) (request.reserve n r k (raw r) metric)
    let P := samplingAt (q:=q) j dual basis ag win plan r
    let R := fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let table := spatialFeedbackPrices (q:=q) j dual basis ag win r (samplingGrade r)
      (plan.inverse r) (plan.seed r)
    offer = {base with source := max base.source source.toNNReal, allowance := offer.allowance} →
    (offer.allowance:ℝ) ≤ base.allowance →
    split.CoveredBy offer ∧
    ChargedSamplingPrice (q:=q) j dual basis ag win collar (orders r) (loss r) r plan base ∧
    (quotedPrimary ag collar.observerGeometry r p).1 ≤ (plan.primaryK r:ℝ) ∧
    (quotedPrimary ag collar.observerGeometry r p).2 ≤ (plan.primaryFee r:ℝ) ∧
    MeanReserve n r k (raw r) metric cost ∧
    pricedGridParameters (κ:=Key) (q:=q) j dual basis ag win r (samplingGrade r) R cost = P ∧
    (∀ i : Fin 3, (cost.meanMovement i:ℝ)+(families i:ℝ) ≤ ((table i).1.toNNReal:ℝ) ∧
      (cost.meanError i:ℝ)+(families i:ℝ) ≤ ((table i).2.toNNReal:ℝ)) ∧
    ∀ h : ℝ, 0 < h → h ≤ fundedCap (q:=q) j dual basis ag win collar plan r →
      h ≤ commonMaterialGridCap (κ:=Key) (q:=q) j dual basis (plan.inverse r)
        (plan.kernel r) (plan.seed r) ag win r (samplingGrade r) ∧
      ∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r+2*P.β →
        Real.sqrt (h^y) ≤ Real.sqrt (h^blockExponent r) ∧
        (B:ℝ)*2*((n:ℝ)+1)*Real.sqrt (h^blockExponent r) ≤ 4*(33*h^(y/2-y/640)/128) := by
  intro request families split base offer cost P R table chosen early
  obtain ⟨localPrice,mesh⟩ := SamplingPrices.material_covers ag win collar p offer r k (loss r)
    (raw r) metric source B cubic fourth chosen early
  have paid := SamplingEntry.pays_covered (q:=q) j dual basis ag win collar entry mesh
  have outer := SamplingPrices.observer_quoted ag win collar p r
  obtain ⟨actual,same,all⟩ := SamplingEntry.family_prices (q:=q) j dual basis ag win collar entry
    request k families localPrice
  refine ⟨localPrice,paid,outer.1.trans paid.2.2.1,outer.2.trans paid.2.2.2.1,actual,same,all,?_⟩
  intro h hp tiny
  exact ChargedSamplingPrice.radial_limits (q:=q) j dual basis ag win collar
    (price:=split) (B:=B) paid hp tiny

#print axioms SamplingEntry.material_payments

private theorem primary_of_same_fields (r : ℕ) (loss : SamplingLosses Test)
    (a b : SamplingPrices Test) (mult : a.multiplicity = b.multiplicity)
    (nodes : a.nodes = b.nodes) (mass : a.mass = b.mass)
    (intensity : a.intensity = b.intensity) (shape : a.shape = b.shape)
    (frequency : a.frequency = b.frequency) :
    (sampledSeed ag win r loss a).primary = (sampledSeed ag win r loss b).primary ∧
    (sampledSeed ag win r loss a).primaryCount = (sampledSeed ag win r loss b).primaryCount := by
  let count := fun t ↦ samplingGridCountRate n t 2 loss.dimension loss.exponent
  let m := samplingGrade r
  let d := nativeGridFeedbackDepth n r
  let chart := returnedVelocityAtlasBudget ag win.window win.closed win.inside m d
  let rate := fun t x y z ↦ sampledPrimarySeedRate (count t) x y z chart (quarticFeedbackOrder m d)
  change rate (a.multiplicity*a.nodes) (a.mass*a.intensity) a.shape a.frequency =
        rate (b.multiplicity*b.nodes) (b.mass*b.intensity) b.shape b.frequency ∧
      count (a.multiplicity*a.nodes) = count (b.multiplicity*b.nodes)
  rw [mult,nodes,mass,intensity,shape,frequency]
  exact ⟨rfl,rfl⟩

/-- The final reserve index appearing in an admitted row can differ
from the earlier requested index. Its extra purchases cannot change
the physical velocity budget, the letter growth, or the inverse. -/
theorem SamplingEntry.material_primary
    (entry : SamplingEntry (q:=q) j dual basis ag win collar orders loss price minimum raw metric r plan)
    (p : SamplingPrices Test) (k : ℕ) (source : ℝ) (B : ℝ≥0) (cubic fourth : ℕ) :
    let base := p.materialBase ag win collar r k (loss r) (raw r) metric source B cubic fourth
    let raised := sampledSeed ag win r (loss r) (p.observerPrimary ag win collar r)
    price r = {base with source := max base.source source.toNNReal, allowance := (price r).allowance} →
    (plan.seed r).primary = raised.primary ∧
    (plan.seed r).primaryCount = raised.primaryCount ∧
    plan.inverse r = p.inverse := by
  intro base raised chosen
  obtain ⟨l,_,_,_,_,seed,inverse,_⟩ := entry
  have keepMultiplicity := congrArg SamplingPrices.multiplicity chosen
  have keepNodes := congrArg SamplingPrices.nodes chosen
  have keepMass := congrArg SamplingPrices.mass chosen
  have keepIntensity := congrArg SamplingPrices.intensity chosen
  have keepShape := congrArg SamplingPrices.shape chosen
  have keepFrequency := congrArg SamplingPrices.frequency chosen
  have keepInverse := congrArg SamplingPrices.inverse chosen
  have same := primary_of_same_fields ag win r (loss r)
    ((price r).reserve n r l (raw r) metric) (p.observerPrimary ag win collar r)
    keepMultiplicity keepNodes keepMass keepIntensity keepShape keepFrequency
  exact ⟨(congrArg NativeGridSeedCosts.primary seed).trans same.1,
    (congrArg NativeGridSeedCosts.primaryCount seed).trans same.2,
    inverse.trans keepInverse⟩

#print axioms SamplingEntry.material_primary

/-- The observer estimates recover all three slots of the physical
velocity test on the executing radial grid. The sampling parameters
are those installed in the book, including the actual loss exponent. -/
theorem SamplingEntry.material_velocity
    (site : MixedPhysicalSite Key idx n M)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U : MixedPhysicalWeight Key n M)
    (p : SamplingPrices Test) (k : ℕ) (source : ℝ) (B : ℝ≥0) (cubic fourth : ℕ) :
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let base := p.materialBase site.atlas geometry rim r k (loss r) (raw r) metric source B cubic fourth
    let enlarged := sampledSeed site.atlas rim.observerGeometry r (loss r) p
    let P := samplingAt (q:=q) j dual basis site.atlas geometry plan r
    let m := samplingGrade r
    let d := nativeGridFeedbackDepth n r
    let Q := (plan.seed r).physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let R := fun i ↦ (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered
    let book := prepaidGridBook (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis m d R Q (nativeGridCountRate idx n)
    SamplingEntry (q:=q) j dual basis site.atlas geometry rim orders loss price minimum raw metric r plan →
    price r = {base with source := max base.source source.toNNReal, allowance := (price r).allowance} →
    ∀ (i : Fin 3) (y : ℝ) (a : idx) (z : CriticalEmbedding.E n),
    let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    ((site.onObserverWindow rim).withMaterialPhases phase wave).observedVelocityWindow U a
      (quarticFeedbackSourceOrder m d i) w enlarged.primary (P.β+P.η) 0 z →
    (site.withMaterialPhases phase wave).observedVelocityWindow U a
      (quarticFeedbackSourceOrder m d i) w (book.2 0) (P.β+P.η) 0 z := by
  intro geometry base enlarged P m d Q R book entry chosen i y a z w observed
  have actual := SamplingEntry.material_primary (q:=q) j dual basis site.atlas geometry rim
    entry p k source B cubic fourth chosen
  change (site.withMaterialPhases phase wave).observedVelocityWindow U a
    (quarticFeedbackSourceOrder m d i) w (plan.seed r).primary (P.β+P.η) 0 z
  rw [actual.1]
  exact SamplingPrices.observer_velocity p r (loss r) site rim phase wave U a
    (quarticFeedbackSourceOrder m d i) w (P.β+P.η) z observed

#print axioms SamplingEntry.material_velocity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
