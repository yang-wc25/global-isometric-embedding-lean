import CriticalEmbedding.Coefficients.NativeChargedVelocityWindow

/-!
# Charged Grid Priced Primary Receivers

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option profiler true
set_option profiler.threshold 500
set_option maxHeartbeats 800000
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
open scoped NativeRadialOperators
open IsManifold

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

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

/-- Evaluate all three feedback receivers using the spatial seed book. The common
parameters are fixed using unit numerical coefficients before the primary layout
is selected. The subsequent slot count, mask tariff, density and frequencies
supply the actual rate in the very same book. -/
theorem ReachedGaussianPartition.charged_grid_priced_primary_receivers_on_buffer {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let raw := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles mass intensity tariff.toNNReal value.toNNReal
    let start := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    actual=fixed ∧ ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*fixed.β,
      let d:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (d:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed x site.amplitude i a) →
      ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
      ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
        (∀i l,(atoms i l).count≤angles) → ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let prim := fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
        let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave := chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let installed:=site.withMaterialPhases (chargedPhaseRegister src other) wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=raw.primaryCount.loss*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  intro depth H₀ geometry mass intensity tariff raw start actual fixed book
  have eqn : actual=fixed := original_spatial_moment_grid_parameters (Key₁:=ℕ⊕ℕ) (codim₁:=codim₁)
    tensor dual normal site.atlas geometry stage m rates costs (physicalMaterialOverlap (n:=n) M L*sheets)
    angles 1 1 mass intensity tariff.toNNReal value.toNNReal 1 1 1 1
  refine ⟨eqn,?_⟩
  intro x band d within admitted step spacing atoms angleBound other later prim U wave
  obtain ⟨src,cover,countEq,lossEq,geom,velocity⟩ := E₀.charged_grid_observed_velocity_window_on_buffer R
    order p H₀ J sheets angles C fixed band site.small step spacing w within bumps siteSmall sheetBound cut
    rate value positive earlyGaussian admitted atoms angleBound other later fees μcap sheetCap lawBound sheetMass paid
  refine ⟨src,cover,countEq,lossEq,geom,?_⟩
  intro j y bandY o z hz
  exact velocity (quarticFeedbackSourceOrder m depth j) (quarticFeedbackSourceOrder_le m depth j)
    (returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth)
    (returnedVelocityAtlasBudget_covers site m depth j) y bandY o z hz

theorem ReachedGaussianPartition.charged_grid_priced_primary_receivers_with_mark {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let raw := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles mass intensity tariff.toNNReal value.toNNReal
    let start := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    actual=fixed ∧ ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*fixed.β,
      let d:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (d:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed x site.amplitude i a) →
      ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
      ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
        (∀i l,(atoms i l).count≤angles) → ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let prim := fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
        let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave := chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let installed:=site.withMaterialPhases (chargedPhaseRegister src other) wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=raw.primaryCount.loss*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            ChargedPhaseLayout cover src (E₀.chargedGridPhaseData R order step d atoms) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  intro depth H₀ geometry mass intensity tariff raw start actual fixed book
  obtain ⟨ident,chooseSource⟩:=E₀.charged_grid_priced_primary_receivers_on_buffer (codim₁:=codim₁) R dual normal stage m order p J sheets angles C rates costs rate value positive
    μcap sheetCap fees w bumps siteSmall sheetBound cut earlyGaussian lawBound sheetMass paid
  refine ⟨ident,?_⟩
  intro x band d within admitted step spacing atoms angleBound other later prim U wave
  obtain ⟨src,cover,hc,hl,geom,vel⟩:=chooseSource x band within admitted step spacing atoms angleBound other later
  exact ⟨src,cover,hc,hl,geom.1,vel⟩

theorem ReachedGaussianPartition.charged_grid_priced_primary_receivers {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let raw := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles mass intensity tariff.toNNReal value.toNNReal
    let start := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    actual=fixed ∧ ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*fixed.β,
      let d:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (d:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed x site.amplitude i a) →
      ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
      ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
        (∀i l,(atoms i l).count≤angles) → ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let prim := fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
        let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave := chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let installed:=site.withMaterialPhases (chargedPhaseRegister src other) wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=raw.primaryCount.loss*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  intro depth H₀ geometry mass intensity tariff raw start actual fixed book
  obtain ⟨eqn,all⟩ := E₀.charged_grid_priced_primary_receivers_with_mark (codim₁:=codim₁) R
    dual normal stage m order p J sheets angles C rates costs rate value positive μcap sheetCap fees
    w bumps siteSmall sheetBound cut earlyGaussian lawBound sheetMass paid
  refine ⟨eqn,?_⟩
  intro x band d within admitted step spacing atoms angleBound other later prim U wave
  obtain ⟨src,cover,hc,hl,_,velocity⟩ := all x band within admitted step spacing atoms angleBound other later
  exact ⟨src,cover,hc,hl,velocity⟩

/-- The first fine-band material mean and all three primary receivers use the same
physical source extensions and wavelengths. The material sampling order and the
quartic feedback order are independent. -/
theorem ReachedGaussianPartition.charged_grid_first_mean_and_receivers_on_buffer {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles ν:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (rowFee frameFee inverseFee leftFee rightFee:ℝ) (inverseNonnegative:0≤ inverseFee)
    (targetFee primaryFee fee:Fin (p+1)→ℝ) (nonnegative:∀j,0≤fee j)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let raw := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles mass intensity tariff.toNNReal value.toNNReal
    let start := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    let grade:=quarticFeedbackBase m depth (0:Fin 2).castSucc
    let Jₘ:=grade+2
    let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    actual=fixed ∧ ∀fine:site.exponent=blockExponent stage+2*fixed.β,
    let band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*fixed.β:=Or.inr fine
    let d:{t:ℝ//0<t}:=⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (v:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed site.exponent site.amplitude i a) →
    (raw.mean 0).loss=0 → ((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient≤raw.meanMovement 0 →
    leftFee+rightFee≤(raw.meanError 0:ℝ) → (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    (∀i:↥E₀.labels,WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (E₀.equation R i).row rowFee) →
    (∀i:↥E₀.labels,WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (E₀.equation R i).frame frameFee) →
    (∀i:↥E₀.labels,∀z∈(E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν inverseFee ((E₀.equation R i).row z)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val • (E₀.sharedTargets R order C j.val).chartRead i z) (targetFee j)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val •
        (E₀.sharedTargets R order C j.val).localPrimary R E₀ order j.val 0 C i z) (primaryFee j)) →
    (let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (Jₘ+2)
      ∀(j:Fin (p+1))(i:↥E₀.labels),
        originalMeanGeometryFee (h:=h) (E₀.equation R i).stress Jₘ rowFee frameFee inverseFee*
          ((2:ℝ)^(Jₘ+1)*(2^(Jₘ+1)*A*A)*targetFee j+
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖*primaryFee j)≤fee j) →
    (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site Jₘ:ℝ)*
      (∑j:Fin (p+1),fee j)≤((raw.mean 0).coefficient:ℝ) →
    ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
    ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
      (∀i l,(atoms i l).count≤angles) →
      let prim:=fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
      (∀o:L,let ob:=site.chart o
        let physical:=fun z=>∑i:↥E₀.labels,
          chartTensorField ob (E₀.integratedRoomTensor R order p C fixed band i d).val z
        let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
        let leading:=chartTensorField ob site.demand.val-chartTensorField ob
          (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
        ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤grade,∀u v:Model,
          Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
            ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
          Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
            ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
      ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave:=chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=raw.primaryCount.loss*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
            Nonempty (MaterialGridMeanData (q:=codim₁) tensor dual normal site phase wave
              stage m rates raw U U U (0:Fin 2).castSucc) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  intro depth H₀ geometry mass intensity tariff raw start actual fixed book grade Jₘ v
  obtain ⟨eqn,select⟩ := E₀.charged_grid_priced_primary_receivers_on_buffer (codim₁:=codim₁) R
    dual normal stage m order p J sheets angles C rates costs rate value positive μcap sheetCap fees
    w bumps siteSmall sheetBound cut earlyGaussian lawBound sheetMass paid
  refine ⟨eqn,?_⟩
  intro fine band d within admitted loss movement budget obs rows frames inverses targets primaries
    charge bought step spacing atoms slots prim components other later U wave
  have expLe : blockExponent stage≤site.exponent := by
    rw [fine]
    linarith only [fixed.beta_pos]
  have fit : (d:ℝ)≤v := Real.sqrt_le_sqrt
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small expLe)
  have small : site.δ≤1 := Real.rpow_le_one site.positive.le site.small ((blockExponent_pos stage).le.trans expLe)
  obtain ⟨src,cover,hc,hl,layout,vel⟩ :=
    select site.exponent band (fit.trans within) admitted step spacing atoms slots other later
  let phase:=chargedPhaseRegister src other
  obtain ⟨sources⟩ := E₀.triangle_normal_sources_of_material_prices (q:=codim₁) R dual normal phase wave
    stage m order p ν C rates raw w bumps siteSmall rowFee frameFee inverseFee inverseNonnegative
    targetFee primaryFee fee nonnegative within fit small loss rows frames inverses targets primaries charge bought
  have realFine : site.exponent=blockExponent stage+2*actual.β :=
    fine.trans (congrArg (fun p : PhysicalFeedbackParameters n stage => blockExponent stage + 2 * p.β) eqn.symm)
  have mean := E₀.charged_grid_sitewise_mean_data_by_room_at_grade (q:=codim₁) R dual normal phase wave
    stage m order p grade C rates raw fixed band step atoms leftFee rightFee realFine loss movement le_rfl
    budget obs sources components (fun _=>(d:ℝ)^2)
  exact ⟨src,cover,hc,hl,layout,mean,vel⟩

theorem ReachedGaussianPartition.charged_grid_first_mean_and_receivers {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles ν:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (rowFee frameFee inverseFee leftFee rightFee:ℝ) (inverseNonnegative:0≤ inverseFee)
    (targetFee primaryFee fee:Fin (p+1)→ℝ) (nonnegative:∀j,0≤fee j)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let raw := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles mass intensity tariff.toNNReal value.toNNReal
    let start := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    let grade:=quarticFeedbackBase m depth (0:Fin 2).castSucc
    let Jₘ:=grade+2
    let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    actual=fixed ∧ ∀fine:site.exponent=blockExponent stage+2*fixed.β,
    let band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*fixed.β:=Or.inr fine
    let d:{t:ℝ//0<t}:=⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (v:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed site.exponent site.amplitude i a) →
    (raw.mean 0).loss=0 → ((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient≤raw.meanMovement 0 →
    leftFee+rightFee≤(raw.meanError 0:ℝ) → (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    (∀i:↥E₀.labels,WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (E₀.equation R i).row rowFee) →
    (∀i:↥E₀.labels,WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (E₀.equation R i).frame frameFee) →
    (∀i:↥E₀.labels,∀z∈(E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν inverseFee ((E₀.equation R i).row z)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val • (E₀.sharedTargets R order C j.val).chartRead i z) (targetFee j)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val •
        (E₀.sharedTargets R order C j.val).localPrimary R E₀ order j.val 0 C i z) (primaryFee j)) →
    (let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (Jₘ+2)
      ∀(j:Fin (p+1))(i:↥E₀.labels),
        originalMeanGeometryFee (h:=h) (E₀.equation R i).stress Jₘ rowFee frameFee inverseFee*
          ((2:ℝ)^(Jₘ+1)*(2^(Jₘ+1)*A*A)*targetFee j+
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖*primaryFee j)≤fee j) →
    (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site Jₘ:ℝ)*
      (∑j:Fin (p+1),fee j)≤((raw.mean 0).coefficient:ℝ) →
    ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
    ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
      (∀i l,(atoms i l).count≤angles) →
      let prim:=fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
      (∀o:L,let ob:=site.chart o
        let physical:=fun z=>∑i:↥E₀.labels,
          chartTensorField ob (E₀.integratedRoomTensor R order p C fixed band i d).val z
        let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
        let leading:=chartTensorField ob site.demand.val-chartTensorField ob
          (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
        ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤grade,∀u v:Model,
          Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
            ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
          Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
            ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
      ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave:=chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=raw.primaryCount.loss*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            ChargedPhaseLayout cover src (E₀.chargedGridPhaseData R order step d atoms) ∧
            Nonempty (MaterialGridMeanData (q:=codim₁) tensor dual normal site phase wave
              stage m rates raw U U U (0:Fin 2).castSucc) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  intro depth H₀ geometry mass intensity tariff raw start actual fixed book grade Jₘ v
  obtain ⟨ident,consumer⟩:=E₀.charged_grid_first_mean_and_receivers_on_buffer (codim₁:=codim₁) R dual normal stage m order p J sheets angles ν C rates costs
    rate value positive μcap sheetCap fees w bumps siteSmall sheetBound cut earlyGaussian lawBound sheetMass
    rowFee frameFee inverseFee leftFee rightFee inverseNonnegative targetFee primaryFee fee nonnegative paid
  refine ⟨ident,?_⟩
  intro fine band d within admitted loss movement budget obs rows frames inverses targets primaries
    charge bought step spacing atoms slots prim components other later U wave
  obtain ⟨src,cover,hc,hl,geom,mean,vel⟩:=consumer fine within admitted loss movement budget obs
    rows frames inverses targets primaries charge bought step spacing atoms slots components other later
  exact ⟨src,cover,hc,hl,geom.1,mean,vel⟩

/-- Select the physical sources for the calibrated spatial and spectral tariff.  The
cover records the true lattice loss, and the same tables pay the larger receiver
loss in the prepaid book on both bands. -/
theorem ReachedGaussianPartition.charged_grid_priced_primary_receivers_calibrated {Test : Type*} [Fintype Test] {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (dimension:Test→ℕ) (exponent:Test→{s:ℝ//0<s})
    (meanSource meanPosition meanVelocity:ℝ≥0)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let meanGrade := quarticFeedbackBase m depth (0:Fin 2).castSucc
    let purchased := originalFirstMeanSeedCosts costs meanGrade meanSource meanPosition meanVelocity
    let raw := calibratedSpatialMomentGaussianSeedCosts purchased site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles dimension exponent mass intensity tariff.toNNReal value.toNNReal
    let start := calibratedSpatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 dimension exponent 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    actual=fixed ∧ ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*fixed.β,
      let d:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (d:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed x site.amplitude i a) →
      ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
      ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
        (∀i l,(atoms i l).count≤angles) → ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let prim := fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
        let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave := chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let installed:=site.withMaterialPhases (chargedPhaseRegister src other) wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=((n:ℝ≥0)*2)*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            (cover.loss:ℝ)≤(raw.primaryCount.loss:ℝ)*(fixed.β+fixed.η) ∧
            E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  intro depth H₀ geometry mass intensity tariff meanGrade purchased raw start actual fixed book
  have eqn : actual=fixed := original_calibrated_spatial_moment_grid_parameters (Key₁:=ℕ⊕ℕ) (codim₁:=codim₁)
    tensor dual normal site.atlas geometry stage m rates purchased costs dimension exponent (fun _=>rfl)
    (physicalMaterialOverlap (n:=n) M L*sheets) angles 1 1 mass intensity tariff.toNNReal value.toNNReal 1 1 1 1
  refine ⟨eqn,?_⟩
  intro x band d within admitted step spacing atoms angleBound other later prim U wave
  obtain ⟨src,cover,countEq,lossEq,geom,velocity⟩ := E₀.charged_grid_observed_velocity_window_on_buffer R
    order p H₀ J sheets angles C fixed band site.small step spacing w within bumps siteSmall sheetBound cut
    rate value positive earlyGaussian admitted atoms angleBound other later fees μcap sheetCap lawBound sheetMass paid
  let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
  let chart := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth
  let spatial := sampledPrimarySeedRate count (mass*intensity) tariff.toNNReal value.toNNReal chart H₀
  have widen : count.loss≤raw.primaryCount.loss := by
    change (n:ℝ≥0)*2≤(n:ℝ≥0)*2+finiteSpectralCalibration n dimension exponent
    exact le_add_of_nonneg_right zero_le
  have primaryLoss : spatial.loss≤raw.primary.loss := add_le_add widen le_rfl
  have tau : 0≤fixed.β+fixed.η := add_nonneg fixed.beta_pos.le fixed.eta_pos.le
  have counted : (cover.loss:ℝ)≤(raw.primaryCount.loss:ℝ)*(fixed.β+fixed.η) := by
    rw [lossEq,NNReal.coe_mul]
    exact mul_le_mul (show (count.loss:ℝ)≤(raw.primaryCount.loss:ℝ) from widen)
      (le_add_of_nonneg_right fixed.eta_pos.le) fixed.beta_pos.le raw.primaryCount.loss.property
  refine ⟨src,cover,countEq,lossEq,counted,geom,?_⟩
  intro j y bandY o z hz
  obtain ⟨O,amount,opened,member,inside,table,spend⟩ := velocity (quarticFeedbackSourceOrder m depth j) (quarticFeedbackSourceOrder_le m depth j)
    (returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth)
    (returnedVelocityAtlasBudget_covers site m depth j) y bandY o z hz
  refine ⟨O,amount,opened,member,inside,table,spend.1,spend.2.trans ?_⟩
  exact ForcingSeedRate.value_mono_loss (A:=spatial) (B:=raw.primary) site.positive site.small
    (Real.rpow_pos_of_pos site.positive _).le tau le_rfl primaryLoss 0

/-- Buy the first mean from the fixed atlas and its charged density bounds.  The
phase register, integer weights and observer tables use the same sources, with the
feedback grade independent of the angular order. -/
theorem ReachedGaussianPartition.charged_grid_first_mean_and_receivers_calibrated {Test : Type*} [Fintype Test] {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles ν:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (dimension:Test→ℕ) (exponent:Test→{s:ℝ//0<s})
    (meanPosition meanVelocity:ℝ≥0)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (rowFee frameFee inverseFee leftFee rightFee:ℝ) (inverseNonnegative:0≤ inverseFee)
    (targetFee primaryFee fee:Fin (p+1)→ℝ) (nonnegative:∀j,0≤fee j)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let meanGrade := quarticFeedbackBase m depth (0:Fin 2).castSucc
    let meanSource := ((physicalMaterialOverlap (n:=n) M L:ℝ)*
      (returnedVelocityChartPrice (site.atlas.returnedVelocityTransition geometry.window geometry.closed
        geometry.inside (meanGrade+2)) (meanGrade+2):ℝ)*(∑j:Fin (p+1),fee j)).toNNReal
    let purchased := originalFirstMeanSeedCosts costs meanGrade meanSource meanPosition meanVelocity
    let raw := calibratedSpatialMomentGaussianSeedCosts purchased site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles dimension exponent mass intensity tariff.toNNReal value.toNNReal
    let start := calibratedSpatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 dimension exponent 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    let grade:=quarticFeedbackBase m depth (0:Fin 2).castSucc
    let Jₘ:=grade+2
    let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    actual=fixed ∧ ∀fine:site.exponent=blockExponent stage+2*fixed.β,
    let band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*fixed.β:=Or.inr fine
    let d:{t:ℝ//0<t}:=⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (v:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed site.exponent site.amplitude i a) →
    (costs.mean 0).loss=0 →
    leftFee+rightFee≤(costs.meanError 0:ℝ) → (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    (∀i:↥E₀.labels,WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (E₀.equation R i).row rowFee) →
    (∀i:↥E₀.labels,WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (E₀.equation R i).frame frameFee) →
    (∀i:↥E₀.labels,∀z∈(E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν inverseFee ((E₀.equation R i).row z)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val • (E₀.sharedTargets R order C j.val).chartRead i z) (targetFee j)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val •
        (E₀.sharedTargets R order C j.val).localPrimary R E₀ order j.val 0 C i z) (primaryFee j)) →
    (let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (Jₘ+2)
      ∀(j:Fin (p+1))(i:↥E₀.labels),
        originalMeanGeometryFee (h:=h) (E₀.equation R i).stress Jₘ rowFee frameFee inverseFee*
          ((2:ℝ)^(Jₘ+1)*(2^(Jₘ+1)*A*A)*targetFee j+
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖*primaryFee j)≤fee j) →
    ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
    ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
      (∀i l,(atoms i l).count≤angles) →
      let prim:=fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
      (∀o:L,let ob:=site.chart o
        let physical:=fun z=>∑i:↥E₀.labels,
          chartTensorField ob (E₀.integratedRoomTensor R order p C fixed band i d).val z
        let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
        let leading:=chartTensorField ob site.demand.val-chartTensorField ob
          (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
        ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤grade,∀u v:Model,
          Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
            ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
          Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
            ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
      ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave:=chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=((n:ℝ≥0)*2)*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            (cover.loss:ℝ)≤(raw.primaryCount.loss:ℝ)*(fixed.β+fixed.η) ∧
            E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
            Nonempty (MaterialGridMeanData (q:=codim₁) tensor dual normal site phase wave
              stage m rates raw U U U (0:Fin 2).castSucc) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  intro depth H₀ geometry mass intensity tariff meanGrade meanSource purchased raw start actual fixed book grade Jₘ v
  obtain ⟨eqn,select⟩ := E₀.charged_grid_priced_primary_receivers_calibrated (codim₁:=codim₁) R
    dual normal stage m order p J sheets angles C rates costs dimension exponent meanSource meanPosition meanVelocity rate value positive μcap sheetCap fees
    w bumps siteSmall sheetBound cut earlyGaussian lawBound sheetMass paid
  refine ⟨eqn,?_⟩
  intro fine band d within admitted loss budget obs rows frames inverses targets primaries
    charge step spacing atoms slots prim components other later U wave
  have meanReceipt := originalFirstMeanSeedCosts_paid costs meanGrade meanSource meanPosition meanVelocity
  have bought : (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site Jₘ:ℝ)*
      (∑j:Fin (p+1),fee j)≤((raw.mean 0).coefficient:ℝ) :=
    (Real.le_coe_toNNReal _).trans (show (meanSource:ℝ)≤((raw.mean 0).coefficient:ℝ) from meanReceipt.1)
  have movement : ((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient≤raw.meanMovement 0 := meanReceipt.2.2.2.1
  have expLe : blockExponent stage≤site.exponent := by
    rw [fine]
    linarith only [fixed.beta_pos]
  have fit : (d:ℝ)≤v := Real.sqrt_le_sqrt
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small expLe)
  have small : site.δ≤1 := Real.rpow_le_one site.positive.le site.small ((blockExponent_pos stage).le.trans expLe)
  obtain ⟨src,cover,hc,hl,counted,layout,vel⟩ :=
    select site.exponent band (fit.trans within) admitted step spacing atoms slots other later
  let phase:=chargedPhaseRegister src other
  obtain ⟨sources⟩ := E₀.triangle_normal_sources_of_material_prices (q:=codim₁) R dual normal phase wave
    stage m order p ν C rates raw w bumps siteSmall rowFee frameFee inverseFee inverseNonnegative
    targetFee primaryFee fee nonnegative within fit small loss rows frames inverses targets primaries charge bought
  have realFine : site.exponent=blockExponent stage+2*actual.β :=
    fine.trans (congrArg (fun p : PhysicalFeedbackParameters n stage => blockExponent stage + 2 * p.β) eqn.symm)
  have mean := E₀.charged_grid_sitewise_mean_data_by_room_at_grade (q:=codim₁) R dual normal phase wave
    stage m order p grade C rates raw fixed band step atoms leftFee rightFee realFine loss movement le_rfl
    budget obs sources components (fun _=>(d:ℝ)^2)
  exact ⟨src,cover,hc,hl,counted,layout,mean,vel⟩

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
