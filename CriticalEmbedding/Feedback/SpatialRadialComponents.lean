import CriticalEmbedding.Feedback.SpatialRadialMesh
import CriticalEmbedding.Feedback.SpatialModeTariff
import CriticalEmbedding.Feedback.SpatialReturnComponents
import CriticalEmbedding.Convergence.NativeRadialGridPurchase

/-! Pass from the purchased radial mesh to the actual three receipts
and all four component fields. Each occurrence of the fourth source
uses the two earlier outputs on the same finite stencil. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

variable {M idx S F J : Type*} {n q : ℕ} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)

/-- Rebuild the three selected stages on the same radial stencil.
The geometric comparison and the three chosen labels concern that
stencil, including its closed boundary. -/
theorem radial_material_receipts
    (site : MixedPhysicalSite Key idx n M) (collar : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (origin : idx → CriticalEmbedding.E n)
    {blocks : ℕ → TransferBlock}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
    {Fstar : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {r : ℕ}
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks g Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048)
    (plan : SpatialGridPriceBook) (U : MixedPhysicalWeight Key n M)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (zero : U.weight.mean = 0)
    {Test : Type*} [Fintype Test] {orders : SamplingOrders} {loss : SamplingLosses Test}
    {price : SamplingPrices Test} {B : ℝ≥0} :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let L := site.withMaterialPhases phase wave
    let m := samplingGrade r
    let d := nativeGridFeedbackDepth n r
    let raw := fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let P := samplingAt (q:=q) j dual basis site.atlas win plan r
    let cap := fundedCap (q:=q) j dual basis site.atlas win collar plan r
    let cost := plan.seed r
    let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let R := fun i ↦ (raw i).buffered
    let count := nativeGridCountRate idx n
    let book := prepaidGridBook (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis m d R Q count
    let rate := prepaidGridRates (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m d R Q count P
    let mesh := site.nativeRadialMesh r
    let box := (exists_gridStencil_truncation site.atlas site.center site.scale origin mesh).choose
    let cuts := (Finset.univ ×ˢ box : Finset (idx × (Fin n → ℤ)))
    let stage := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) ↦
      MixedStageInput (Cut:=cuts) (q:=q) j dual basis L (R i) (rate i)
        (quarticFeedbackBase m d i) d U V Z i cover
    ChargedSamplingPrice (q:=q) j dual basis site.atlas win collar orders loss r plan
      (price.forRadialMesh n r B) →
    site.amplitude ≤ cap →
    site.exponent = blockExponent r+2*P.β →
    (∀ a, tsupport (site.atlas.part a) ⊆ site.window a) →
    cover.countRate ≤ cost.primaryCount.coefficient →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ (i : Fin 3) (y : ℝ), y = blockExponent r ∨ y = blockExponent r+2*P.β →
      ∀ a z, z ∈ site.obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      L.observedVelocityWindow U a (quarticFeedbackSourceOrder m d i) w (book.2 0) (P.β+P.η) 0 z) →
    CommonGridFourthSourceStages (q:=q) j dual basis (plan.inverse r) (plan.kernel r) cost
      site phase wave r m origin mesh box U cover →
    (∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r+2*P.β →
      (B:ℝ)*2*((n:ℝ)+1)*(mesh:ℝ) ≤ 4*(33*site.amplitude^(y/2-y/640)/128)) ∧
    ∃ (s : stage 0 U U) (t : stage 1 (s.output j dual basis) U)
      (v : stage 2 (s.output j dual basis) (t.output j dual basis)),
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s ∧
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover t ∧
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover v ∧
      (t.output j dual basis).weight.mean = 0 ∧
      SelectedGridWordLocations site origin mesh box s.cut s.words ∧
      SelectedGridWordLocations site origin mesh box t.cut t.words ∧
      SelectedGridWordLocations site origin mesh box v.cut v.words := by
  intro win L m d raw P cap cost Q R count book rate mesh box cuts stage
    paid tiny width carry many size velocity data
  obtain ⟨common,fit⟩ := ChargedSamplingPrice.radial_limits (q:=q) j dual basis
    site.atlas win collar (price:=price) (B:=B) paid site.positive tiny
  have stencil := (exists_gridStencil_truncation site.atlas site.center site.scale origin mesh).choose_spec
  obtain ⟨small,bands,purchases⟩ := PhysicalIterationStandard.native_radial_purchases
    (κ:=Key) (q:=q) j dual basis (plan.inverse r) (plan.kernel r) cost L m std same exp common
  obtain ⟨s,t,v,hs,ht,hv,cubic,ls,lt,lv,_⟩ := data.exists_paid_history j dual basis
    (plan.inverse r) (plan.kernel r) cost site phase wave r m origin mesh box U cover
    stencil (purchases origin box stencil) small bands width common many size carry velocity zero
  exact ⟨fun y hy ↦ (fit y hy).2,s,t,v,hs,ht,hv,cubic,ls,lt,lv⟩

#print axioms radial_material_receipts

/-- For the executing plan the occupancy comparison already buys the
full mixed prices. Neither a lower bound for the mode coefficient nor
an additional unit on top of the actual mean is required. -/
theorem radial_components_at_plan
    (site : MixedPhysicalSite Key idx n M) (collar : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (origin : idx → CriticalEmbedding.E n)
    {blocks : ℕ → TransferBlock}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
    {Fstar : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {r : ℕ}
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks g Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048)
    (plan : SpatialGridPriceBook) (U : MixedPhysicalWeight Key n M)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) (samplingGrade r)
      (plan.primaryK r) (plan.primaryFee r))
    (selected : primary.selected = U) (zero : U.weight.mean = 0)
    {Test : Type*} [Fintype Test] {orders : SamplingOrders} {loss : SamplingLosses Test}
    {price : SamplingPrices Test} {B : ℝ≥0} :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let L := site.withMaterialPhases phase wave
    let m := samplingGrade r
    let d := nativeGridFeedbackDepth n r
    let raw := fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let P := samplingAt (q:=q) j dual basis site.atlas win plan r
    let cap := fundedCap (q:=q) j dual basis site.atlas win collar plan r
    let cost := plan.seed r
    let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let R := fun i ↦ (raw i).buffered
    let count := nativeGridCountRate idx n
    let book := prepaidGridBook (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis m d R Q count
    let rate := prepaidGridRates (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m d R Q count P
    let mesh := site.nativeRadialMesh r
    let box := (exists_gridStencil_truncation site.atlas site.center site.scale origin mesh).choose
    let cuts := (Finset.univ ×ˢ box : Finset (idx × (Fin n → ℤ)))
    let stage := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) ↦
      MixedStageInput (Cut:=cuts) (q:=q) j dual basis L (R i) (rate i)
        (quarticFeedbackBase m d i) d U V Z i cover
    ChargedSamplingPrice (q:=q) j dual basis site.atlas win collar orders loss r plan
      (price.forRadialMesh n r B) →
    site.amplitude ≤ cap →
    site.exponent = blockExponent r+2*P.β →
    (∀ a, tsupport (site.atlas.part a) ⊆ site.window a) →
    cover.countRate ≤ cost.primaryCount.coefficient →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ (i : Fin 3) (y : ℝ), y = blockExponent r ∨ y = blockExponent r+2*P.β →
      ∀ a z, z ∈ site.obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      L.observedVelocityWindow U a (quarticFeedbackSourceOrder m d i) w (book.2 0) (P.β+P.η) 0 z) →
    CommonGridFourthSourceStages (q:=q) j dual basis (plan.inverse r) (plan.kernel r) cost
      site phase wave r m origin mesh box U cover →
    (∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r+2*P.β →
      (B:ℝ)*2*((n:ℝ)+1)*(mesh:ℝ) ≤ 4*(33*site.amplitude^(y/2-y/640)/128)) ∧
    ∃ (s : stage 0 U U) (t : stage 1 (s.output j dual basis) U)
      (v : stage 2 (s.output j dual basis) (t.output j dual basis)),
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s ∧
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover t ∧
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover v ∧
      (t.output j dual basis).weight.mean = 0 ∧
      SelectedGridWordLocations site origin mesh box s.cut s.words ∧
      SelectedGridWordLocations site origin mesh box t.cut t.words ∧
      SelectedGridWordLocations site origin mesh box v.cut v.words ∧
      let table := spatialFeedbackPrices (q:=q) j dual basis site.atlas win r m (plan.inverse r) cost
      let K : Fin 4 → ℝ≥0 := Fin.cases (plan.primaryK r) (fun i ↦ (table i).1.toNNReal)
      let fee : Fin 4 → ℝ≥0 := Fin.cases (plan.primaryFee r) (fun i ↦ (table i).2.toNNReal)
      ∃ parts : FeedbackComponentWeights L m K fee,
        parts.weights = ![U.weight,(s.output j dual basis).weight,(t.output j dual basis).weight,
          (v.output j dual basis).weight] := by
  intro win L m d raw P cap cost Q R count book rate mesh box cuts stage
    paid tiny width carry many size velocity data
  obtain ⟨fit,s,t,v,hs,ht,hv,cubic,ls,lt,lv⟩ := radial_material_receipts
    (q:=q) j dual basis site collar phase wave origin std same exp plan U cover zero
    (price:=price) (B:=B) paid tiny width carry many size velocity data
  refine ⟨fit,s,t,v,hs,ht,hv,cubic,ls,lt,lv,?_⟩
  let chosen : SpatialQuarticHistory (q:=q) j dual basis site phase wave r m
      (plan.inverse r) cost box U cover := ⟨s,hs,t,ht,v,hv⟩
  exact SpatialQuarticHistory.componentWeights (q:=q) j dual basis site phase wave r m
    (plan.inverse r) cost box U cover chosen primary selected many

#print axioms radial_components_at_plan

/-- No field is purchased twice. First read the same three material
receipts on the new mesh. Then use those very stage inputs for the
four prices, including both full mean charges and one unit for modes. -/
theorem radial_components_of_material
    (site : MixedPhysicalSite Key idx n M) (collar : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (origin : idx → CriticalEmbedding.E n)
    {blocks : ℕ → TransferBlock}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
    {Fstar : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {r : ℕ}
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks g Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048)
    (plan : SpatialGridPriceBook) (U : MixedPhysicalWeight Key n M)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    {K fee : Fin 4 → ℝ≥0} {K₀ fee₀ : ℝ≥0}
    (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) (samplingGrade r) K₀ fee₀)
    (selected : primary.selected = U) (zero : U.weight.mean = 0)
    (initial : (K₀:ℝ) ≤ (K 0:ℝ) ∧ (fee₀:ℝ) ≤ (fee 0:ℝ))
    (charged : ∀ i : Fin 3, ((plan.seed r).meanMovement i:ℝ)+1 ≤ (K i.succ:ℝ) ∧
      ((plan.seed r).meanError i:ℝ)+1 ≤ (fee i.succ:ℝ))
    {Test : Type*} [Fintype Test] {orders : SamplingOrders} {loss : SamplingLosses Test}
    {price : SamplingPrices Test} {B : ℝ≥0} :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let L := site.withMaterialPhases phase wave
    let m := samplingGrade r
    let d := nativeGridFeedbackDepth n r
    let raw := fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let P := samplingAt (q:=q) j dual basis site.atlas win plan r
    let cap := fundedCap (q:=q) j dual basis site.atlas win collar plan r
    let cost := plan.seed r
    let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let R := fun i ↦ (raw i).buffered
    let count := nativeGridCountRate idx n
    let book := prepaidGridBook (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis m d R Q count
    let rate := prepaidGridRates (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m d R Q count P
    let mesh := site.nativeRadialMesh r
    let box := (exists_gridStencil_truncation site.atlas site.center site.scale origin mesh).choose
    let cuts := (Finset.univ ×ˢ box : Finset (idx × (Fin n → ℤ)))
    let stage := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) ↦
      MixedStageInput (Cut:=cuts) (q:=q) j dual basis L (R i) (rate i)
        (quarticFeedbackBase m d i) d U V Z i cover
    ChargedSamplingPrice (q:=q) j dual basis site.atlas win collar orders loss r plan
      (price.forRadialMesh n r B) →
    PaidModes (q:=q) j dual basis site.atlas win r m (plan.inverse r) cost cap →
    site.amplitude ≤ cap →
    site.exponent = blockExponent r+2*P.β →
    (∀ a, tsupport (site.atlas.part a) ⊆ site.window a) →
    cover.countRate ≤ cost.primaryCount.coefficient →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ (i : Fin 3) (y : ℝ), y = blockExponent r ∨ y = blockExponent r+2*P.β →
      ∀ a z, z ∈ site.obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      L.observedVelocityWindow U a (quarticFeedbackSourceOrder m d i) w (book.2 0) (P.β+P.η) 0 z) →
    CommonGridFourthSourceStages (q:=q) j dual basis (plan.inverse r) (plan.kernel r) cost
      site phase wave r m origin mesh box U cover →
    (∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r+2*P.β →
      (B:ℝ)*2*((n:ℝ)+1)*(mesh:ℝ) ≤ 4*(33*site.amplitude^(y/2-y/640)/128)) ∧
    ∃ (s : stage 0 U U) (t : stage 1 (s.output j dual basis) U)
      (v : stage 2 (s.output j dual basis) (t.output j dual basis)),
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s ∧
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover t ∧
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover v ∧
      (t.output j dual basis).weight.mean = 0 ∧
      SelectedGridWordLocations site origin mesh box s.cut s.words ∧
      SelectedGridWordLocations site origin mesh box t.cut t.words ∧
      SelectedGridWordLocations site origin mesh box v.cut v.words ∧
      ∃ parts : FeedbackComponentWeights L m K fee,
        parts.weights = ![U.weight,(s.output j dual basis).weight,(t.output j dual basis).weight,
          (v.output j dual basis).weight] := by
  intro win L m d raw P cap cost Q R count book rate mesh box cuts stage
    paid modes tiny width carry many size velocity data
  obtain ⟨fit,s,t,v,hs,ht,hv,cubic,ls,lt,lv⟩ := radial_material_receipts
    (q:=q) j dual basis site collar phase wave origin std same exp plan U cover zero
    (price:=price) (B:=B) paid tiny width carry many size velocity data
  refine ⟨fit,s,t,v,hs,ht,hv,cubic,ls,lt,lv,?_⟩
  have pay := fun i : Fin 3 ↦ (modes L rfl rfl tiny i cover.countRate cover.loss many size).1
  exact feedbackComponents_of_paid_modes (q:=q) j dual basis (d:=d) (K:=K) (fee:=fee)
    primary selected s t v (pay 0) (pay 1) (pay 2) initial (charged 0) (charged 1) (charged 2)

#print axioms radial_components_of_material

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
