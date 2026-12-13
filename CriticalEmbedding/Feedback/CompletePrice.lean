import CriticalEmbedding.Feedback.KernelProjection

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section RegisteredPhysicalSlotSolve
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference SignedPencils.P04 Endpoint.InvoicePrimitives GlobalEmbedding.Upgrade
open SliceCoordinates Incidence.ActualCopies DirectedMasterFunding Matrix
open scoped AtlasParameterInstances
open scoped TensorProduct ComplexConjugate InnerProductSpace
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 4096
variable [DecidableEq L]

/-- Solve with the physical grid mask. The same four profiles carry the
spectral receipts, the complementary inverse readings and the error budget.
The final table can be chosen after the solve, with the actual observed
symbols. No further residual identity or extension is required. -/
theorem exists_registered_physical_slot_solve_with_uv
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ), ∃ fee : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ fee k l) ∧
    ∀ (site : Site) (origins : L → X) (mesh : Pos) (o : L) (idx : Fin n → ℤ)
      {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Y}
    {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ (site.chart o) σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ (site.chart o).target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ (site.chart o).target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ (site.chart o).target))
    (χ : X → ℝ) (regularχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ)
    (l : κ) (harmonic : ℤ) (hp : 0 < harmonic) (grade : Fin 3)
    (d : Pos) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ (site.chart o).target))
    {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ},
    let chart := site.chart o
    let cell := physicalGridSourceBody site.atlas site.center site.scale origins mesh o idx
    let source := nativeGridMaskExtension site.atlas site.center site.scale origins mesh o idx
    let center₀ := nativeGridCenter (origins o) mesh idx
    let radius := materialGridRadius n mesh
    let ball₀ := ball center₀ radius
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l harmonic
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    cell.Nonempty → 2*radius ≤ site.atlas.radius → ball₀ ⊆ P.window →
    tsupport χ ⊆ ball₀ → (∀ z ∈ cell, χ =ᶠ[𝓝 z] fun _ ↦ 1) →
    0 < wave l → (d:ℝ) = registeredHarmonicScale (wave l) harmonic → (d:ℝ) ≤ 1 →
    ∃ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U V : M → Y),
      (∃ input : Fin 2 → SchwartzMap X ℂ,
        (∀ i y, let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
          input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
            ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
      (∃ (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X)
          (r s : SchwartzMap X (StrongDual ℝ (N₁.row c).ker)),
        (∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
        (∀ y (q : (N₁.row c).ker), let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
          r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
        let H := P.ordinaryKernelAction j c t 2 A B
        let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
        let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H) ∧
        T = mixedStressRangeSection N₁.stress (N₁.row c) ξ ∧
        let er := r-SchwartzMap.postcompCLM re H
        let ei := s-SchwartzMap.postcompCLM im H
        let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
        (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
        ∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      ∃ sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U, ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω χ
        (ordinaryReturnCovectors c d β carrier A B a b) carrier rows.1 rows.2 U V ∧
      (∀ (m : ℕ) (center : X) (B₀ K rowFee : ℝ),
        let w : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
        let x := fun y : X => c+(d:ℝ) • y
        ball₀ ⊆ Z → m+4 ≤ ord → 0 < ℓ → 0 < cG →
        (∀ z ∈ ball₀, ‖N₁.row z‖ ≤ B₀) →
        (∀ y ∈ x ⁻¹' ball₀, φ l =ᶠ[𝓝 (x y)] fun z => ξ (z-center)) →
        ForcingJet (m+4) mesh univ univ χ K →
        ForcingJet (m+3) w ball₀ ball₀ rows.1 rowFee →
        ForcingJet (m+3) w ball₀ ball₀ rows.2 rowFee →
        let p := (max 1 ((w:ℝ)/ℓ))^(m+4)
        let freq := (max 1 ‖(2:ℝ) • ξ‖)^(m+4)
        let W₀ := ‖Complex.ofRealCLM‖*freq + (2:ℝ)^(m+4)*freq*‖Complex.I‖
        let cutFee := (max 1 ((w:ℝ)/(mesh:ℝ)))^(m+4)*K
        let L₀ := registeredSlotProfileFee (m+4) d β A B a b cutFee W₀
        let H₀ := registeredSlotStressFee N₁.stress (m+3) w cG (p*|G₀|) L₀
        let rotated := (2:ℝ)^(m+3)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W₀)*rowFee
        ∀ α γ, RegisteredSlotTariff h N₁.stress (N₁.metric c) (m+3) cG (p*|G₀|) B₀
          (p*|R₀*Δ| / ℓ) |R_B| (p*|F₀|) (p*|E₀|) α γ →
        let speed := α*(|σ₁| * L₀) + γ*(H₀ + |(1/2:ℝ)| * rotated)
        let atProfile := (max 1 ((d:ℝ)/(w:ℝ)))^(m+3)*speed
        ForcingJet (m+3) w ball₀ ball₀ (U ∘ (chart.symm : X → M)) speed ∧
        ForcingJet (m+3) w ball₀ ball₀ (V ∘ (chart.symm : X → M)) speed ∧
        ForcingJet (m+3) d ball₀ ball₀ (U ∘ (chart.symm : X → M)) atProfile ∧
        ForcingJet (m+3) d ball₀ ball₀ (V ∘ (chart.symm : X → M)) atProfile) ∧
      let mode := registeredHarmonicMode U V sU
      let combine := fun (p q : StrongDual ℝ S) =>
        Complex.ofRealCLM.comp p + Complex.I • (Complex.ofRealCLM.comp q)
      let forcing := fun z => combine (rows.1 z) (rows.2 z)
      let cov := ordinaryReturnCovectors c d β carrier A B a b
      let hom := fun z => combine (homogeneousStress N₁.stress G (fun y => χ y • (cov y).1) z)
        (homogeneousStress N₁.stress G (fun y => χ y • (cov y).2) z)
      let src := fun u w z => forcing z (N₁.stress.symm (symmetricSquareProduct X u w))
      let principal := fun z u w => (carrier z * src u w z).re
      RegisteredCutoffMode chart center₀ radius mode ∧
      ∀ (m : ℕ) (center : X) {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
        (fixedFee : I → ℝ) (C shift G₁ R H : ℝ),
      let x := fun y : X => c+(d:ℝ) • y
      let O := x ⁻¹' ball₀
      let proj := fun y => metricKernelProjection (N₁.metric (x y)) (N₁.row (x y))
      let p₀ := metricKernelProjection (N₁.metric c) (N₁.row c)
      let back := p₀.codRestrict (N₁.row c).ker
        (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
          (N₁.row c) (N₁.onto c (P.inDomain hc)))
      let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
      let cost := ∑ i, (2:ℝ)^m * (‖read i‖ * (‖back‖ * C)) * fixedFee i
      let drift := ((2:ℝ)^m*shift)^2 * ((2:ℝ)^m*C)
      let total := ‖Complex.reCLM‖ * doubleReturnResidualFee m G₁ cost R H drift *
        ‖normalMeanStressReader N₁.stress‖
      let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
      (∀ y ∈ O, φ l =ᶠ[𝓝 (x y)] fun z => ξ (z-center)) →
      (∀ i, ForcingJet m d O O
        (fun y => P.ordinaryDoubleKernelRemainder j c y t (basis i) d A B a b χ) (fixedFee i)) →
      ForcingJet m d O O proj C → ForcingJet m d O O (fun y => proj y-p₀) shift →
      ForcingJet m d O O (carrier ∘ x) G₁ →
      ForcingJet m d O O (forcing ∘ x) R → ForcingJet m d O O (hom ∘ x) H →
      0 ≤ total ∧ ∃ err : X → ChartForm X, ContDiffOn ℝ ∞ err ball₀ ∧
        (∀ z ∈ ball₀, ∀ u w, quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) z -
          principal z u w = err z u w) ∧
        (∀ k ≤ m, ∀ u w : X, ForcingJet k v ball₀ ball₀ (fun z => err z u w) (total * ‖u‖ * ‖w‖)) ∧
        ∀ (speedWidth : Pos), (speedWidth:ℝ) ≤ 1 → ∀ (realFee imagFee : ℝ) {N : ℕ} («D» : QuarticComponentData n L N) (s : Fin N),
        let room := tsupport (physicalGridMask site.atlas site.center site.scale origins mesh o idx) ∪
          (tsupport U ∪ tsupport V)
        let T := site.atlas.integerPacketTransitionCost site.atlas.observationBody
          (fun i => (site.atlas.compact_observationBody i).isClosed) site.atlas.observationBody_subset_source m
        let price := fun p : ℝ => packetTransitionPrice T (m+2) *
          ((max 1 (site.δ/(speedWidth:ℝ)))^(m+2) * (p/(speedWidth:ℝ)))
        ForcingJet (m+3) speedWidth ball₀ ball₀ (U ∘ (chart.symm : X → M)) realFee →
        ForcingJet (m+3) speedWidth ball₀ ball₀ (V ∘ (chart.symm : X → M)) imagFee →
        «D».wavelength s ≠ 0 →
        (∀ i, «D».carrier i s = observedIntegerCarrier chart (site.chart i) ball₀ carrier) →
        (∀ i, «D».principal i s = observedIntegerPrincipal chart (site.chart i) ball₀ src) →
        (∀ i, ∀ z ∈ site.obs i, 0 ≤ «D».packetValue i z s ∧ ∀ k ≤ m, 0 ≤ «D».packetError i z k s) →
        (∀ i, ∀ z ∈ site.obs i, (site.chart i).symm z ∈ room →
          price realFee ≤ «D».packetValue i z s ∧ ∀ k ≤ m, packetTransportPrice T k *
            (max 1 ((site.δ/(v:ℝ))^k) * total) ≤ «D».packetError i z k s) →
        «D».ModeReady site.chart site.obs F₁ σ₁ site.δ m s mode ∧
        ∀ i, ∀ z ∈ site.obs i, NativePacketBound (site.chart i) z (m+2) site.δ V
          (if (site.chart i).symm z ∈ tsupport V then price imagFee else 0) := by
  obtain ⟨ids,fee,nn,buy⟩ := exists_priced_registered_harmonic_residual_with_section_and_fields
    (n:=n) (M:=M) (Vg:=S) (qFrame:=h) floor cap lower upper
  refine ⟨ids,fee,nn,?_⟩
  intro site origins mesh o idx Host law body F₁ σ₁ N₁ yc P j std c hc t ε pos sel paid sF nonzero
    κ _ A₀ B₀ C₀ pa pb pc ka kb kc ia ib ic sa sb sc χ hχ cχ l harmonic hp grade d φ wave regφ
    Z ℓ Δ cG G₀ R₀ R_B F₀ E₀ ord chart cell source center₀ radius ball₀ Ω field addr ξ β sym label
    rows carrier G str physical tests pair W gap rank metric geo live fits roomIn held flat positive scale small
  have atlas (i : L) : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have target : ball₀ ⊆ chart.target := fun _ hz =>
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
      (physicalGrid_closedBall_observed site origins mesh o idx live fits (ball_subset_closedBall hz))
  have contained : ball₀ ⊆ Ω := subset_inter roomIn target
  have mask := nativeGridMaskExtension_spec site.atlas site.center site.scale origins mesh o idx site.smallScale
  have localCell : cell ⊆ ball₀ := physicalGridSourceBody_ball site origins mesh o idx
  have maskCell : tsupport source ⊆ cell := mask.1
  have cs : HasCompactSupport source :=
    (physicalGridSourceBody_spec site.atlas site.center site.scale origins mesh o idx site.smallScale).1.of_isClosed_subset
      (isClosed_tsupport _) maskCell
  obtain ⟨A,B,a,b,U,V,profiles,complement,sU,sV,ku,kv,reps,actual⟩ :=
    buy P j std c hc t pos sel paid (atlas o) sF nonzero ka kb kc ia ib ic sa sb sc
      source mask.2.1 cs (maskCell.trans (localCell.trans contained)) χ hχ cχ (held.trans contained)
      (fun z hz => flat z (maskCell hz)) l harmonic hp grade d d.2 φ wave regφ rank metric geo
  refine ⟨A,B,a,b,U,V,profiles,complement,sU,sV,ku,kv,reps,?_,?_⟩
  · intro m center B₀ K rowFee w x sample order pell hcG bound affine maskJet r₁ r₂
    have narrow : (w:ℝ) ≤ d := by
      change (d:ℝ)^2 ≤ d
      rw [pow_two]
      exact mul_le_of_le_one_right d.2.le small
    have zero (z : X) (hz : z ∈ ball₀) :
        ‖physicalMaterialShapeRow N₁.stress σ₁ G N₁.frame str z‖ ≤ B₀ := by
      have row := normalChart_physical_shape N₁ z (P.inDomain (roomIn hz))
        (geo.smooth.contDiffAt ((P.openWindow.inter chart.open_target).mem_nhds (contained hz)))
      simpa only [G,str,row] using bound z hz
    have localPhase (z : X) (hz : z ∈ ball₀) :
        φ l =ᶠ[𝓝 z] fun u ↦ ξ (u-center) := by
      let y := (d:ℝ)⁻¹ • (z-c)
      have back : x y = z := by
        dsimp only [x,y]
        rw [smul_smul,mul_inv_cancel₀ d.2.ne',one_smul]
        abel
      have here : y ∈ x ⁻¹' ball₀ := by change x y ∈ ball₀; rwa [back]
      simpa only [back] using affine y here
    have clock : (harmonic:ℝ)*(w:ℝ) = 2*wave l := by
      have hh : 0 < (harmonic:ℝ) := by exact_mod_cast hp
      change (harmonic:ℝ)*(d:ℝ)^2 = _
      rw [scale,registeredHarmonicScale,Real.sq_sqrt (by positivity)]
      field_simp [hh.ne'] <;> ring
    have osc := ForcingJet.harmonic_affine_carrier l harmonic hp φ wave (m+4) w clock ξ center
      (regφ.mono contained) localPhase
    have cutJet := maskJet.change_width (v:=w) (le_refl _) (subset_univ ball₀) (subset_univ ball₀)
    exact RegisteredSlotRepresentatives.paid (d:=d) (m:=m) reps geo isOpen_ball contained sample order
      pell hcG zero w (narrow.trans small) narrow cutJet osc r₁ r₂
  intro mode combine forcing cov hom src principal
  have cut := registered_solved_slot_cutoff chart center₀ radius χ cχ held (held.trans target) mode ku kv
  refine ⟨cut,?_⟩
  intro m center I _ basis fixedFee C shift G₁ R H x O proj p₀ back read cost drift total v
    affine fixed projection variation phaseJet load stress
  have domain : ball₀ ⊆ N₁.domain := fun _ hz => P.inDomain (roomIn hz)
  obtain ⟨nonneg,err,regular,defect,testsPaid,_⟩ := P.registered_slot_error std j c hc t d
    A B a b χ hχ l φ center (J:=m) (Ω:=ball₀) isOpen_ball domain basis fixedFee C shift G₁ R H
    U V carrier forcing hom affine fixed projection variation phaseJet load stress
    (fun y u w hy => actual y u w center (contained hy) positive scale (affine y hy))
  refine ⟨nonneg,err,regular,defect,testsPaid,?_⟩
  intro speedWidth speedSmall realFee imagFee N «D» s room T price realJet imagJet wavelength obsCarrier obsPrincipal sign fees
  have active (i : L) (y : X) : «D».carrier i s y ≠ 0 := by
    rw [obsCarrier,observedIntegerCarrier]
    split
    · have unit (z : X) : ‖carrier z‖ = 1 := materialIntegerPhase_unit label φ wave z
      exact norm_pos_iff.mp (by rw [unit]; exact one_pos)
    exact one_ne_zero
  refine registered_slot_mode_ready site origins mesh o idx m speedWidth v speedSmall «D» s mode sV F₁ sF σ₁ nonzero
    wavelength active realFee imagFee (fun _ => total) (fun _ _ => nonneg) principal err
    live fits cut realJet imagJet regular defect testsPaid ?_ sign fees ?_
  · intro i y hy outside u w
    rw [obsPrincipal]
    by_cases hit : y ∈ integerModeSolveOverlap chart (site.chart i) ball₀
    · let z := chart ((site.chart i).symm y)
      have gone : z ∉ tsupport source := by
        intro hz
        apply outside
        left
        rw [← physicalGridSourceBody_inverse_image site origins mesh o idx]
        exact ⟨z,maskCell hz,chart.left_inv hit.1.2⟩
      have zero : source z = 0 := image_eq_zero_of_notMem_tsupport gone
      have vanish : ∀ p q, src p q z = 0 := by
        intro p q
        simp [src,forcing,combine,rows,quarticFoldedSourceRows,zero]
      simp only [observedIntegerPrincipal,if_pos hit]
      exact vanish _ _
    simp only [observedIntegerPrincipal,if_neg hit]
  · intro i z hz member u w
    have sourceRoom : room ⊆ chart.symm '' ball₀ := by
      apply Set.union_subset
      · rw [← physicalGridSourceBody_inverse_image site origins mesh o idx]
        exact image_mono localCell
      exact (Set.union_subset ku kv).trans (image_mono held)
    obtain ⟨y,hy,eq⟩ := sourceRoom member
    have hit : z ∈ integerModeSolveOverlap chart (site.chart i) ball₀ := by
      refine ⟨⟨nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) _ _ hz,?_⟩,?_⟩
      · rw [← eq]
        exact chart.map_target (target hy)
      · rw [← eq,chart.right_inv (target hy)]
        exact hy
    filter_upwards [observedIntegerSymbols_germ chart (site.chart i) (atlas o) (atlas i)
      isOpen_ball carrier src z u w hit] with y hy
    let f := (chart : M → X) ∘ ((site.chart i).symm : X → M)
    change («D».carrier i s y * «D».principal i s u w y).re =
      (carrier (f y) * src (fderiv ℝ f y u) (fderiv ℝ f y w) (f y)).re
    rw [obsCarrier,obsPrincipal,hy.1,hy.2] <;> rfl

#print axioms exists_registered_physical_slot_solve_with_uv

theorem exists_registered_physical_slot_solve
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ), ∃ fee : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ fee k l) ∧
    ∀ (site : Site) (origins : L → X) (mesh : Pos) (o : L) (idx : Fin n → ℤ)
      {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Y}
    {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ (site.chart o) σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ (site.chart o).target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ (site.chart o).target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ (site.chart o).target))
    (χ : X → ℝ) (regularχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ)
    (l : κ) (harmonic : ℤ) (hp : 0 < harmonic) (grade : Fin 3)
    (d : Pos) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ (site.chart o).target))
    {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ},
    let chart := site.chart o
    let cell := physicalGridSourceBody site.atlas site.center site.scale origins mesh o idx
    let source := nativeGridMaskExtension site.atlas site.center site.scale origins mesh o idx
    let center₀ := nativeGridCenter (origins o) mesh idx
    let radius := materialGridRadius n mesh
    let ball₀ := ball center₀ radius
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l harmonic
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    cell.Nonempty → 2*radius ≤ site.atlas.radius → ball₀ ⊆ P.window →
    tsupport χ ⊆ ball₀ → (∀ z ∈ cell, χ =ᶠ[𝓝 z] fun _ ↦ 1) →
    0 < wave l → (d:ℝ) = registeredHarmonicScale (wave l) harmonic → (d:ℝ) ≤ 1 →
    ∃ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U V : M → Y),
      (∃ input : Fin 2 → SchwartzMap X ℂ,
        (∀ i y, let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
          input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
            ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
      (∃ (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X)
          (r s : SchwartzMap X (StrongDual ℝ (N₁.row c).ker)),
        (∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
        (∀ y (q : (N₁.row c).ker), let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
          r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
        let H := P.ordinaryKernelAction j c t 2 A B
        let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
        let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H) ∧
        T = mixedStressRangeSection N₁.stress (N₁.row c) ξ ∧
        let er := r-SchwartzMap.postcompCLM re H
        let ei := s-SchwartzMap.postcompCLM im H
        let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
        (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
        ∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      ∃ sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U, ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      let mode := registeredHarmonicMode U V sU
      let combine := fun (p q : StrongDual ℝ S) =>
        Complex.ofRealCLM.comp p + Complex.I • (Complex.ofRealCLM.comp q)
      let forcing := fun z => combine (rows.1 z) (rows.2 z)
      let cov := ordinaryReturnCovectors c d β carrier A B a b
      let hom := fun z => combine (homogeneousStress N₁.stress G (fun y => χ y • (cov y).1) z)
        (homogeneousStress N₁.stress G (fun y => χ y • (cov y).2) z)
      let src := fun u w z => forcing z (N₁.stress.symm (symmetricSquareProduct X u w))
      let principal := fun z u w => (carrier z * src u w z).re
      RegisteredCutoffMode chart center₀ radius mode ∧
      ∀ (m : ℕ) (center : X) {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
        (fixedFee : I → ℝ) (C shift G₁ R H : ℝ),
      let x := fun y : X => c+(d:ℝ) • y
      let O := x ⁻¹' ball₀
      let proj := fun y => metricKernelProjection (N₁.metric (x y)) (N₁.row (x y))
      let p₀ := metricKernelProjection (N₁.metric c) (N₁.row c)
      let back := p₀.codRestrict (N₁.row c).ker
        (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
          (N₁.row c) (N₁.onto c (P.inDomain hc)))
      let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
      let cost := ∑ i, (2:ℝ)^m * (‖read i‖ * (‖back‖ * C)) * fixedFee i
      let drift := ((2:ℝ)^m*shift)^2 * ((2:ℝ)^m*C)
      let total := ‖Complex.reCLM‖ * doubleReturnResidualFee m G₁ cost R H drift *
        ‖normalMeanStressReader N₁.stress‖
      let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
      (∀ y ∈ O, φ l =ᶠ[𝓝 (x y)] fun z => ξ (z-center)) →
      (∀ i, ForcingJet m d O O
        (fun y => P.ordinaryDoubleKernelRemainder j c y t (basis i) d A B a b χ) (fixedFee i)) →
      ForcingJet m d O O proj C → ForcingJet m d O O (fun y => proj y-p₀) shift →
      ForcingJet m d O O (carrier ∘ x) G₁ →
      ForcingJet m d O O (forcing ∘ x) R → ForcingJet m d O O (hom ∘ x) H →
      0 ≤ total ∧ ∃ err : X → ChartForm X, ContDiffOn ℝ ∞ err ball₀ ∧
        (∀ z ∈ ball₀, ∀ u w, quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) z -
          principal z u w = err z u w) ∧
        (∀ k ≤ m, ∀ u w : X, ForcingJet k v ball₀ ball₀ (fun z => err z u w) (total * ‖u‖ * ‖w‖)) ∧
        ∀ (realFee imagFee : ℝ) {N : ℕ} («D» : QuarticComponentData n L N) (s : Fin N),
        let room := tsupport (physicalGridMask site.atlas site.center site.scale origins mesh o idx) ∪
          (tsupport U ∪ tsupport V)
        let T := site.atlas.integerPacketTransitionCost site.atlas.observationBody
          (fun i => (site.atlas.compact_observationBody i).isClosed) site.atlas.observationBody_subset_source m
        let price := fun p : ℝ => packetTransitionPrice T (m+2) *
          ((max 1 (site.δ/(d:ℝ)))^(m+2) * (p/(d:ℝ)))
        ForcingJet (m+3) d ball₀ ball₀ (U ∘ (chart.symm : X → M)) realFee →
        ForcingJet (m+3) d ball₀ ball₀ (V ∘ (chart.symm : X → M)) imagFee →
        «D».wavelength s ≠ 0 →
        (∀ i, «D».carrier i s = observedIntegerCarrier chart (site.chart i) ball₀ carrier) →
        (∀ i, «D».principal i s = observedIntegerPrincipal chart (site.chart i) ball₀ src) →
        (∀ i, ∀ z ∈ site.obs i, 0 ≤ «D».packetValue i z s ∧ ∀ k ≤ m, 0 ≤ «D».packetError i z k s) →
        (∀ i, ∀ z ∈ site.obs i, (site.chart i).symm z ∈ room →
          price realFee ≤ «D».packetValue i z s ∧ ∀ k ≤ m, packetTransportPrice T k *
            (max 1 ((site.δ/(v:ℝ))^k) * total) ≤ «D».packetError i z k s) →
        «D».ModeReady site.chart site.obs F₁ σ₁ site.δ m s mode ∧
        ∀ i, ∀ z ∈ site.obs i, NativePacketBound (site.chart i) z (m+2) site.δ V
          (if (site.chart i).symm z ∈ tsupport V then price imagFee else 0) := by
  obtain ⟨ids,fee,nn,buy⟩ := exists_registered_physical_slot_solve_with_uv
    (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap lower upper
  refine ⟨ids,fee,nn,?_⟩
  intro site origins mesh o idx Host law body F₁ σ₁ N₁ yc P j std c hc t ε pos sel paid sF nonzero
    κ _ A₀ B₀ C₀ pa pb pc ka kb kc ia ib ic sa sb sc χ hχ cχ l harmonic hp grade d φ wave regφ
    Z ℓ Δ cG G₀ R₀ R_B F₀ E₀ ord chart cell source center₀ radius ball₀ Ω field addr ξ β sym label
    rows carrier G str physical tests pair W gap rank metric geo live fits roomIn held flat positive scale small
  obtain ⟨A,B,a,b,U,V,profiles,complement,sU,sV,ku,kv,_,_,receipt⟩ :=
    buy site origins mesh o idx P j std c hc t pos sel paid sF nonzero ka kb kc ia ib ic sa sb sc
      χ hχ cχ l harmonic hp grade d φ wave regφ rank metric geo live fits roomIn held flat positive scale small
  refine ⟨A,B,a,b,U,V,profiles,complement,sU,sV,ku,kv,?_⟩
  intro mode combine forcing cov hom src principal
  refine ⟨receipt.1,?_⟩
  intro m center I _ basis fixedFee C shift G₁ R H x O proj p₀ back read cost drift total v
    affine fixed projection variation phaseJet load stress
  obtain ⟨nonneg,err,regular,defect,testsPaid,output⟩ :=
    receipt.2 m center basis fixedFee C shift G₁ R H affine fixed projection variation phaseJet load stress
  exact ⟨nonneg,err,regular,defect,testsPaid,output d small⟩

#print axioms exists_registered_physical_slot_solve
section RegisteredCompletePrice

set_option maxHeartbeats 12000000

@[reducible] private local instance registeredCompleteFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredCompleteFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

theorem registeredSlotPhaseOffset {m N : ℕ} (le : m ≤ N) (c : X) (d : Pos)
    {B : Set X} {f : X → ℂ} {C : ℝ}
    (jet : ForcingJet N (⟨(d:ℝ)^2,pow_pos d.2 2⟩ : Pos) B B f C) :
    let x := fun y : X => c+(d:ℝ) • y
    ForcingJet m d (x ⁻¹' B) (x ⁻¹' B) (f ∘ x) C := by
  intro x
  have affine : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul (d:ℝ))
  have smooth : ContDiffOn ℝ ∞ (f ∘ x) (x ⁻¹' B) :=
    jet.smooth.comp affine.contDiffOn (fun _ hz => hz)
  refine ⟨smooth,smooth.of_le (by simp),jet.budget.2.1,?_⟩
  intro k hk y hy
  change (d:ℝ)^k * ‖iteratedFDeriv ℝ k (fun z => f (c+(d:ℝ) • z)) y‖ ≤ _
  rw [registered_affine_jet_norm f c d k y,← mul_assoc,← mul_pow,← sq]
  exact jet.budget.2.2 k (hk.trans le) (x y) hy

/-- The same physical solve supplies the two velocity tables and the observed
strain estimate. The folded source, the projections, both kernel columns,
the carrier and the homogeneous stress use the original ball and fields. -/
theorem exists_registered_physical_slot_solve_complete
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ), ∃ fee : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ fee k l) ∧
    ∀ (site : Site) (origins : L → X) (mesh : Pos) (o : L) (idx : Fin n → ℤ)
      {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Y}
    {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ (site.chart o) σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ (site.chart o).target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ (site.chart o).target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ (site.chart o).target))
    (χ : X → ℝ) (regularχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ)
    (l : κ) (harmonic : ℤ) (hp : 0 < harmonic) (grade : Fin 3)
    (d : Pos) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ (site.chart o).target))
    {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ},
    let chart := site.chart o
    let cell := physicalGridSourceBody site.atlas site.center site.scale origins mesh o idx
    let source := nativeGridMaskExtension site.atlas site.center site.scale origins mesh o idx
    let center₀ := nativeGridCenter (origins o) mesh idx
    let radius := materialGridRadius n mesh
    let ball₀ := ball center₀ radius
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l harmonic
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    cell.Nonempty → 2*radius ≤ site.atlas.radius → ball₀ ⊆ P.window →
    tsupport χ ⊆ ball₀ → (∀ z ∈ cell, χ =ᶠ[𝓝 z] fun _ ↦ 1) →
    0 < wave l → (d:ℝ) = registeredHarmonicScale (wave l) harmonic → (d:ℝ) ≤ 1 →
    ∃ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U V : M → Y) (input : Fin 2 → SchwartzMap X ℂ)
      (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X)
      (r s : SchwartzMap X (StrongDual ℝ (N₁.row c).ker)),
      ((∀ i y, let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
          input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
            ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
      ((∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
        (∀ y (q : (N₁.row c).ker), let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
          r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
        let H := P.ordinaryKernelAction j c t 2 A B
        let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
        let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H) ∧
        T = mixedStressRangeSection N₁.stress (N₁.row c) ξ ∧
        let er := r-SchwartzMap.postcompCLM re H
        let ei := s-SchwartzMap.postcompCLM im H
        let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
        (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
        ∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      ∃ sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U, ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω χ
        (ordinaryReturnCovectors c d β carrier A B a b) carrier rows.1 rows.2 U V ∧
      let mode := registeredHarmonicMode U V sU
      let combine := fun (p q : StrongDual ℝ S) =>
        Complex.ofRealCLM.comp p + Complex.I • (Complex.ofRealCLM.comp q)
      let forcing := fun z => combine (rows.1 z) (rows.2 z)
      let cov := ordinaryReturnCovectors c d β carrier A B a b
      let hom := fun z => combine (homogeneousStress N₁.stress G (fun y => χ y • (cov y).1) z)
        (homogeneousStress N₁.stress G (fun y => χ y • (cov y).2) z)
      let src := fun u w z => forcing z (N₁.stress.symm (symmetricSquareProduct X u w))
      let principal := fun z u w => (carrier z * src u w z).re
      RegisteredCutoffMode chart center₀ radius mode ∧
      ∀ (m : ℕ) (center : X) {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
        (Bmax K : ℝ),
      let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
      let x := fun y : X => c+(d:ℝ) • y
      let O := x ⁻¹' ball₀
      let p := (max 1 ((v:ℝ)/ℓ))^(m+4)
      ball₀ ⊆ Z → m+4 ≤ ord → 0 < ℓ → 0 < cG → (mesh:ℝ) ≤ 1 →
      (∀ z ∈ ball₀, ‖N₁.row z‖ ≤ Bmax) →
      (∀ y ∈ O, φ l =ᶠ[𝓝 (x y)] fun z => ξ (z-center)) →
      ForcingJet (m+4) mesh univ univ χ K →
      ∃ grid K₁ F α γ : ℝ, 0 ≤ grid ∧ 0 ≤ K₁ ∧ 0 ≤ F ∧ 0 ≤ α ∧ 0 ≤ γ ∧
      RegisteredSlotTariff h N₁.stress (N₁.metric c) (m+3) cG (p*|G₀|) Bmax
        (p*|R₀*Δ| / ℓ) |R_B| (p*|F₀|) (p*|E₀|) α γ ∧
      ∀ z ∈ ball₀, ∀ (a₁ : Option (Fin A₀.count) → ℝ)
        (b₁ : Option (Fin B₀.count) → ℝ) (c₁ : Option (Fin C₀.count) → ℝ),
      FullVelocityJetTable pa chart (m+3) v ball₀ ball₀ a₁ →
      (1 ≤ grade.val → FullVelocityJetTable pb chart (m+3) v ball₀ ball₀ b₁) →
      (2 ≤ grade.val → FullVelocityJetTable pc chart (m+3) v ball₀ ball₀ c₁) →
      let Q := quarticSourcePrice ka kb kc (m+3) a₁ b₁ c₁
      let mask := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+3)*grid
      let rowFee := (2:ℝ)^(m+3)*mask*(‖integerFeedbackStressRead N₁.stress‖*(Q label grade+Q (-label) grade))
      let freq := (max 1 ‖(2:ℝ) • ξ‖)^(m+4)
      let W₀ := ‖Complex.ofRealCLM‖*freq + (2:ℝ)^(m+4)*freq*‖Complex.I‖
      let cutFee := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+4)*K
      let L₀ := registeredSlotProfileFee (m+4) d β A B a b cutFee W₀
      let H₀ := registeredSlotStressFee N₁.stress (m+3) v cG (p*|G₀|) L₀
      let rotated := (2:ℝ)^(m+3)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W₀)*rowFee
      let speed := α*(|σ₁| * L₀) + γ*(H₀ + |(1/2:ℝ)| * rotated)
      let atProfile := (max 1 ((d:ℝ)/(v:ℝ)))^(m+3)*speed
      let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
      let clock := registeredProjectionScale m (R₀*Δ)*ℓ
      let w := max (d:ℝ) clock
      let C := (max 1 (w/clock))^(m+1)*F
      let shift := max ((radius+dist center₀ z)/w) ((d:ℝ)/w)*C + ‖proj z-proj c‖
      let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
      let gateFee := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(m+1)*K
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM) H
      let ei := s-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM) H
      let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
      let u := 1+ordinaryPrimitiveGramPrice 2 W
      let v₁ := (1+ordinaryPhysicalRowPrice 2 W)^2
      let out := Finset.Iic (m+2,m+1)
      let req := out.biUnion fun i => ids i.1 i.2
      let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
      let price := (2:ℝ)^(m+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v₁
      let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i ei) +
        ∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i er)
      let row := (max 1 ((d:ℝ)/ℓ))^(m+1)*|G₀|
      let fixedFee := fun i : I =>
        let ev := ContinuousLinearMap.apply ℝ S (basis i).val
        registeredKernelFee N₁.stress ξ β m d ⟨1,zero_lt_one⟩ gate K₁ gateFee
          (‖ev‖*C) (‖ev‖*shift) cG row sectionFee price gap size
      let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
      let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
      let R := ‖re‖*rowFee+‖im‖*rowFee
      let stressFee := ‖re‖*H₀+‖im‖*H₀
      let p₀ := proj c
      let back := p₀.codRestrict (N₁.row c).ker
        (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
          (N₁.row c) (N₁.onto c (P.inDomain hc)))
      let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
      let cost := ∑ i, (2:ℝ)^m * (‖read i‖ * (‖back‖ * C)) * fixedFee i
      let drift := ((2:ℝ)^m*shift)^2 * ((2:ℝ)^m*C)
      let total := ‖Complex.reCLM‖ * doubleReturnResidualFee m W₀ cost R stressFee drift *
        ‖normalMeanStressReader N₁.stress‖
      ForcingJet (m+3) v ball₀ ball₀ (U ∘ (chart.symm : X → M)) speed ∧
      ForcingJet (m+3) v ball₀ ball₀ (V ∘ (chart.symm : X → M)) speed ∧
      ForcingJet (m+3) d ball₀ ball₀ (U ∘ (chart.symm : X → M)) atProfile ∧
      ForcingJet (m+3) d ball₀ ball₀ (V ∘ (chart.symm : X → M)) atProfile ∧
      0 ≤ total ∧ ∃ err : X → ChartForm X, ContDiffOn ℝ ∞ err ball₀ ∧
        (∀ z ∈ ball₀, ∀ u w, quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) z -
          principal z u w = err z u w) ∧
        (∀ k ≤ m, ∀ u w : X, ForcingJet k v ball₀ ball₀ (fun z => err z u w) (total * ‖u‖ * ‖w‖)) ∧
        ∀ (speedWidth : Pos), (speedWidth:ℝ) ≤ 1 → ∀ {N : ℕ} («D» : QuarticComponentData n L N) (s : Fin N),
        let room := tsupport (physicalGridMask site.atlas site.center site.scale origins mesh o idx) ∪
          (tsupport U ∪ tsupport V)
        let T := site.atlas.integerPacketTransitionCost site.atlas.observationBody
          (fun i => (site.atlas.compact_observationBody i).isClosed) site.atlas.observationBody_subset_source m
        let price := fun p : ℝ => packetTransitionPrice T (m+2) *
          ((max 1 (site.δ/(speedWidth:ℝ)))^(m+2) * (p/(speedWidth:ℝ)))
        let observed := (max 1 ((speedWidth:ℝ)/(v:ℝ)))^(m+3)*speed
        «D».wavelength s ≠ 0 →
        (∀ i, «D».carrier i s = observedIntegerCarrier chart (site.chart i) ball₀ carrier) →
        (∀ i, «D».principal i s = observedIntegerPrincipal chart (site.chart i) ball₀ src) →
        (∀ i, ∀ z ∈ site.obs i, 0 ≤ «D».packetValue i z s ∧ ∀ k ≤ m, 0 ≤ «D».packetError i z k s) →
        (∀ i, ∀ z ∈ site.obs i, (site.chart i).symm z ∈ room →
          price observed ≤ «D».packetValue i z s ∧ ∀ k ≤ m, packetTransportPrice T k *
            (max 1 ((site.δ/(v:ℝ))^k) * total) ≤ «D».packetError i z k s) →
        «D».ModeReady site.chart site.obs F₁ σ₁ site.δ m s mode ∧
        ∀ i, ∀ z ∈ site.obs i, NativePacketBound (site.chart i) z (m+2) site.δ V
          (if (site.chart i).symm z ∈ tsupport V then price observed else 0) := by
  obtain ⟨ids,fee,nn,buy⟩ := exists_registered_physical_slot_solve_with_uv
    (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap lower upper
  refine ⟨ids,fee,nn,?_⟩
  intro site origins mesh o idx Host law body F₁ σ₁ N₁ yc P j std c hc t ε pos sel paid sF nonzero
    κ _ A₀ B₀ C₀ pa pb pc ka kb kc ia ib ic sa sb sc χ hχ cχ l harmonic hp grade d φ wave regφ
    Z ℓ Δ cG G₀ R₀ R_B F₀ E₀ ord chart cell source center₀ radius ball₀ Ω field addr ξ β sym label
    rows carrier G str physical tests pair W gap rank metric geo live fits roomIn held flat positive scale small
  obtain ⟨A,B,a,b,U,V,⟨input,profiles⟩,⟨T,r,s,complement⟩,sU,sV,ku,kv,reps,uv,receipt⟩ :=
    buy site origins mesh o idx P j std c hc t pos sel paid sF nonzero ka kb kc ia ib ic sa sb sc
      χ hχ cχ l harmonic hp grade d φ wave regφ rank metric geo live fits roomIn held flat positive scale small
  refine ⟨A,B,a,b,U,V,input,T,r,s,profiles,complement,sU,sV,ku,kv,reps,?_⟩
  intro mode combine forcing cov hom src principal
  refine ⟨receipt.1,?_⟩
  intro m center I _ basis Bmax K v x O p sample order pell hcG tiny bound affine maskJet
  have op : IsOpen ball₀ := isOpen_ball
  have contained : ball₀ ⊆ Ω := fun _ hz => ⟨roomIn hz,N₁.inside (P.inDomain (roomIn hz))⟩
  have np : 0 ≤ p := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hg := mul_nonneg np (abs_nonneg G₀)
  have hb : 0 ≤ Bmax := by
    obtain ⟨y,hy⟩ := live
    exact (norm_nonneg _).trans (bound y (physicalGridSourceBody_ball site origins mesh o idx hy))
  obtain ⟨α,γ,hα,hγ,tariff⟩ := exists_registered_slot_tariff h N₁.stress (N₁.metric c)
    (N₁.positive c (P.inDomain hc)) (m+3) cG (p*|G₀|) Bmax (p*|R₀*Δ| / ℓ) |R_B| (p*|F₀|) (p*|E₀|)
    hcG hg hb (div_nonneg (mul_nonneg np (abs_nonneg _)) pell.le)
    (abs_nonneg _) (mul_nonneg np (abs_nonneg _)) (mul_nonneg np (abs_nonneg _))
  obtain ⟨grid,ng,fold⟩ := registered_physical_folded_source_price (S:=S) site (m+3)
  have low : ForcingJet (m+1) mesh univ univ χ K :=
    registered_lower_jet (registered_lower_jet (registered_lower_jet maskJet))
  obtain ⟨K₁,F,nk,nf,kernels⟩ := P.registered_kernel_on_ball_gain j c hc t
    (fun i => basis i) χ cχ roomIn sample held metric geo (by omega : m+1 ≤ ord) pell hcG low
  refine ⟨grid,K₁,F,α,γ,ng,nk,nf,hα,hγ,tariff,?_⟩
  intro z hz a₁ b₁ c₁ first second third Q mask rowFee freq W₀ cutFee L₀ H₀ rotated speed atProfile
    proj clock w C shift gate gateFee H er ei invFee u v₁ out req size price sectionFee row fixedFee
    re im R stressFee p₀ back read cost drift total
  obtain ⟨left,right⟩ := fold origins mesh o idx N₁.stress ka kb kc label grade d a₁ b₁ c₁
    tiny live fits first second third
  obtain ⟨real,imag,realD,imagD⟩ := uv m center Bmax K rowFee sample order pell hcG bound affine
    maskJet left right α γ tariff
  refine ⟨real,imag,realD,imagD,?_⟩
  have gapPos : 0 < gap := mul_pos (by norm_num : (0:ℝ) < 2)
    (mul_pos (abs_pos.mpr (P.pure_draw_transport j c hc t pos sel).1.ne) pos)
  have hu : 0 ≤ u := by dsimp only [u,ordinaryPrimitiveGramPrice]; positivity
  have hv : 0 ≤ v₁ := sq_nonneg _
  obtain ⟨projection,variation,fixed⟩ := kernels d small z hz
  have columns : ∀ i, ForcingJet m d O O
      (fun y => P.ordinaryDoubleKernelRemainder j c y t (basis i) d A B a b χ) (fixedFee i) :=
    fixed A B a b ids fee nn input er ei (invFee:=invFee)
      complement.2.2.2.2.2.2 hu hv gapPos profiles.2
  have sourceJet : ForcingJet m d O O (forcing ∘ x) R :=
    registered_folded_offset_price (by omega : m ≤ m+3) c d op left right
  have narrow : (v:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.2.le small
  have localPhase (z : X) (hz : z ∈ ball₀) :
      φ l =ᶠ[𝓝 z] fun u ↦ ξ (u-center) := by
    let y := (d:ℝ)⁻¹ • (z-c)
    have back : x y = z := by
      dsimp only [x,y]
      rw [smul_smul,mul_inv_cancel₀ d.2.ne',one_smul]
      abel
    have here : y ∈ x ⁻¹' ball₀ := by change x y ∈ ball₀; rwa [back]
    simpa only [back] using affine y here
  have scaleEq : (harmonic:ℝ)*(v:ℝ) = 2*wave l := by
    have hh : 0 < (harmonic:ℝ) := by exact_mod_cast hp
    change (harmonic:ℝ)*(d:ℝ)^2 = _
    rw [scale,registeredHarmonicScale,Real.sq_sqrt (by positivity)]
    field_simp [hh.ne'] <;> ring
  have osc := ForcingJet.harmonic_affine_carrier l harmonic hp φ wave (m+4) v scaleEq ξ center
    (regφ.mono contained) localPhase
  have phaseJet : ForcingJet m d O O (carrier ∘ x) W₀ :=
    registeredSlotPhaseOffset (by omega : m ≤ m+4) c d osc
  have maskV : ForcingJet (m+4) v ball₀ ball₀ χ cutFee :=
    maskJet.change_width le_rfl (subset_univ _) (subset_univ _)
  have cuts : ForcingJet (m+4) v ball₀ ball₀ (fun y => χ y • (cov y).1) L₀ ∧
      ForcingJet (m+4) v ball₀ ball₀ (fun y => χ y • (cov y).2) L₀ :=
    ForcingJet.harmonic_cut_profiles op Subset.rfl narrow c β A B a b maskV osc
  have geom := registered_slot_geometry geo contained sample order pell v
  have connection := PhysicalSourceRowGeometry.harmonic_connection (N:=m+3) (b:=v) (w:=v)
    geom op Subset.rfl hcG hg le_rfl
  have stress (f : X → X) (jet : ForcingJet (m+4) v ball₀ ball₀ f L₀) :
      ForcingJet (m+3) v ball₀ ball₀ (homogeneousStress N₁.stress G f) H₀ :=
    ForcingJet.harmonic_covector_stress N₁.stress G op Subset.rfl jet
      (fun i => connection (EuclideanSpace.basisFun (Fin n) ℝ i))
  have stressJet : ForcingJet m d O O (hom ∘ x) stressFee :=
    registered_folded_offset_price (by omega : m ≤ m+3) c d op (stress _ cuts.1) (stress _ cuts.2)
  obtain ⟨nonneg,err,regular,defect,testsPaid,output⟩ :=
    receipt.2 m center basis fixedFee C shift W₀ R stressFee affine columns projection variation
      phaseJet sourceJet stressJet
  refine ⟨nonneg,err,regular,defect,testsPaid,?_⟩
  intro speedWidth sw N «D» slot room T₁ cost₁ observed
  exact output speedWidth sw observed observed «D» slot
    (real.change_width le_rfl Subset.rfl Subset.rfl)
    (imag.change_width le_rfl Subset.rfl Subset.rfl)

#print axioms exists_registered_physical_slot_solve_complete

end RegisteredCompletePrice

section RegisteredFundedPrice

set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

@[reducible] private local instance registeredFundedFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFundedFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- The zero-order row is paid by the same position and frame table
used for the stress. No row norm on the closure is needed. -/
theorem registered_slot_row_value
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ} (D₁ : NormalMeanChart S h F e σ)
    {O Ω Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry D₁.stress σ (F ∘ (e.symm : X → M)) D₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) Ω Z ℓ Δ N cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen Ω) (sub : O ⊆ Ω) (dom : O ⊆ D₁.domain) (sample : O ⊆ Z)
    (first : 1 ≤ N) (pos : 0 < ℓ) :
    ∀ z ∈ O, ‖D₁.row z‖ ≤ ‖Coefficients.ReachedShape.assembleShapeRows h D₁.stress‖ *
      (|F₀| * |E₀| * (|σ⁻¹| * (|G₀| / ℓ))) := by
  let w : Pos := ⟨ℓ,pos⟩
  let G := F ∘ (e.symm : X → M)
  have localGeo := registered_slot_geometry geo sub sample first pos w
  have scale : (max 1 ((w:ℝ)/ℓ))^1 = 1 := by
    change (max 1 (ℓ/ℓ))^1 = 1
    rw [div_self pos.ne',max_self,one_pow]
  simp only [scale,one_mul] at localGeo
  intro z hz
  have price : ‖σ⁻¹ • ShapeResponse.rawHessian G z‖ ≤ |σ⁻¹| * (|G₀| / ℓ) := by
    rw [norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have raw : ‖iteratedFDeriv ℝ 0 (ShapeResponse.rawHessian G) z‖ ≤ |G₀| / ℓ := by
      apply (le_div_iff₀ pos).mpr
      rw [mul_comm]
      simp only [ShapeResponse.rawHessian,norm_iteratedFDeriv_fderiv]
      simpa only [pow_one] using (geo.position 1 first z (sample hz)).trans (le_abs_self _)
    simpa only [norm_iteratedFDeriv_zero] using raw
  rw [normalChart_physical_shape D₁ z (dom hz) (geo.smooth.contDiffAt (op.mem_nhds (sub hz)))]
  exact PhysicalSourceRowGeometry.material_row_norm_le D₁.stress localGeo Subset.rfl
    (abs_nonneg _) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) pos.le)) z hz price

/-- One-point velocity receipts on the observed source ball give a
uniform bound for each selected slot. This does not bound the sum of
the separate suprema by the pointwise total. -/
theorem registered_slot_velocity_table (site : Site) (W : Weight) (o : L)
    {U : Set X} (seen : U ⊆ site.obs o)
    {N : ℕ} {b v : Pos} (smaller : (v:ℝ) ≤ b) {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ}
    (observed : ∀ z ∈ site.obs o, site.observedVelocityWindow W o N b rate τ prior z) :
    FullVelocityJetTable (WeightCarrierTable.integer W.weight W.label (site.phase o) (site.wavelength o))
      (site.chart o) N v U U (fun _ => rate.value site.amplitude site.δ τ prior) := by
  let T := WeightCarrierTable.integer W.weight W.label (site.phase o) (site.wavelength o)
  let fee := rate.value site.amplitude site.δ τ prior
  have nn : 0 ≤ fee := rate.value_nonneg site.positive.le (Real.rpow_pos_of_pos site.positive _).le τ prior
  have glue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : X → V)
      (paid : ∀ z ∈ U, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ ForcingJet N b O {z} f fee) :
      ForcingJet N v U U f fee := by
    have reg : ContDiffOn ℝ ∞ f U := by
      intro z hz
      obtain ⟨O,opened,member,jet⟩ := paid z hz
      exact (jet.smooth.contDiffAt (opened.mem_nhds member)).contDiffWithinAt
    refine ⟨reg,reg.of_le (by simp),nn,?_⟩
    intro k hk z hz
    obtain ⟨O,_,_,jet⟩ := paid z hz
    exact (registeredSlotNarrow smaller jet).budget.2.2 k hk z (Set.mem_singleton _)
  intro i
  have each (z : X) (hz : z ∈ U) :
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
        ForcingJet N b O {z} (fun y => (fullIntegerVelocityOperators T (site.chart o) y i).1) fee ∧
        ForcingJet N b O {z} (fun y => (fullIntegerVelocityOperators T (site.chart o) y i).2) fee := by
    obtain ⟨O,cost,opened,member,_,table,paid⟩ := observed z (seen hz)
    have bound : cost i ≤ fee :=
      (Finset.single_le_sum (f:=cost) (fun j _ => (table j).1.budget.2.1) (Finset.mem_univ i)).trans paid.bound
    exact ⟨O,opened,member,(table i).1.increase bound,(table i).2.increase bound⟩
  constructor
  · apply glue
    intro z hz
    obtain ⟨O,opened,member,left,_⟩ := each z hz
    exact ⟨O,opened,member,left⟩
  · apply glue
    intro z hz
    obtain ⟨O,opened,member,_,right⟩ := each z hz
    exact ⟨O,opened,member,right⟩

/-- The actual mesh receipt controls the half-width of each allocated
room. It is unnecessary to shrink the grid to the global partition gap. -/
theorem registered_charged_mesh_collar
    (site : Site) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {spectral detPrice : Pos}
    (paid : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (width : ℝ)
    (wide : 16*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128) ≤ width) :
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (mesh:ℝ) ≤ 1 ∧ 2*materialGridRadius n mesh ≤ site.atlas.radius ∧
      2*materialGridRadius n mesh ≤ width/2 := by
  intro mesh
  let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
  have lower : Real.sqrt (n:ℝ) ≤ n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg n,?_⟩
    rcases Nat.eq_zero_or_pos n with zero|positive
    · simp [zero]
    have one : 1 ≤ (n:ℝ) := by exact_mod_cast positive
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (sub_nonneg.mpr one)]
  refine ⟨paid.1,paid.2.2.2.1,?_⟩
  let w := 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128
  have pos : 0 ≤ w := by
    have ht := site.positive
    unfold w
    positivity
  calc
    2*materialGridRadius n mesh = (2*(Real.sqrt (n:ℝ)+1))*(mesh:ℝ) := by
      rw [materialGridRadius,mul_assoc]
    _ ≤ (2*((n:ℝ)+1))*(mesh:ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add lower le_rfl) (by norm_num)) mesh.2.le
    _ ≤ cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ)) :=
      le_mul_of_one_le_left (mul_nonneg (by positivity) mesh.2.le) cmp.choose_spec.2.choose_spec.1
    _ ≤ 4*w := paid.2.2.1
    _ ≤ width/2 := by change 16*w ≤ width at wide; linarith only [pos,wide]

/-- Nonzero folded rows force contact with the actual charged letter.
The off-chart extension is handled by the support of the native mask. -/
theorem registered_double_contact
    (site : Site) (W : Weight) (cover : MixedPrimaryCover site W)
    (named : ∀ a, W.label a = Finsupp.single (Sum.inl a.val) 1)
    (slot : Fin W.weight.count) (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (origins : L → X) (mesh : Pos) (o : L) (idx : Fin n → ℤ) (owner : cover.source slot = o)
    (inside : cover.body slot ⊆ (site.chart o).target) :
    let e := site.chart o
    let mask := nativeGridMaskExtension site.atlas site.center site.scale origins mesh o idx
    let cell := physicalGridSourceBody site.atlas site.center site.scale origins mesh o idx
    let ka := W.carriers (site.phase o) (site.wavelength o)
    let label := Finsupp.single (Sum.inl slot.val : Key) (2:ℤ)
    let rows := fun s => quarticFoldedSourceRows tensor ka ka ka e e s 0 mask
    (¬ (cell ∩ cover.body slot).Nonempty) →
      rows label = 0 ∧ rows (-label) = 0 := by
  intro e mask cell ka label rows away
  have support : tsupport mask ⊆ cell :=
    (nativeGridMaskExtension_spec site.atlas site.center site.scale origins mesh o idx site.smallScale).1
  have target : cell ⊆ e.target :=
    (physicalGridSourceBody_spec site.atlas site.center site.scale origins mesh o idx site.smallScale).2.2
  have zero (y : X) : (rows label).1 y = 0 ∧ (rows label).2 y = 0 := by
    by_cases body : y ∈ cell
    · have vanish (u v : X) : foldedIntegerSource (site.forcing W W W 0 o u v y) label = 0 := by
        by_contra nz
        have member : Sum.inl slot.val ∈ label.support := Finsupp.mem_support_iff.mpr (by simp [label])
        have hit := (charged_first_gram_word_support cover named o y u v label
          ((foldedIntegerSource_ne_zero_iff _ _).1 nz)).1 slot member
        rw [owner] at hit
        obtain ⟨z,hz,back⟩ := hit
        have same : z = y := by
          change e.symm z = e.symm y at back
          exact (e.right_inv (inside hz)).symm.trans ((congrArg e back).trans (e.right_inv (target body)))
        exact away ⟨y,body,by rwa [← same]⟩
      apply integerReturnPrincipal_zero_at tensor (rows label) y
      intro u v
      have read := quarticFoldedSourceRows_principal tensor ka ka ka e e label 0 mask y u v
      let path := (e : M → X) ∘ (e.symm : X → M)
      let J := fderiv ℝ path y
      change integerReturnPrincipal tensor (rows label) u v y = (mask y : ℂ)*
        (foldedIntegerSource (site.forcing W W W 0 o (J u) (J v) (path y)) label +
         foldedIntegerSource (site.forcing W W W 0 o (J v) (J u) (path y)) label)/2 at read
      have same : path y = y := e.right_inv (target body)
      simpa only [same,vanish,add_zero,mul_zero,zero_div] using read
    · have dead : mask y = 0 := image_eq_zero_of_notMem_tsupport (fun hz => body (support hz))
      simp [rows,quarticFoldedSourceRows,dead]
  have both : rows label = 0 := Prod.ext (funext fun y => (zero y).1) (funext fun y => (zero y).2)
  refine ⟨both,?_⟩
  change quarticFoldedSourceRows tensor ka ka ka e e (-label) 0 mask = 0
  rw [quarticFoldedSourceRows_neg]
  change ((rows label).1,-(rows label).2) = 0
  rw [both]
  change ((0 : X → StrongDual ℝ S),-(0 : X → StrongDual ℝ S)) = (0,0)
  rw [neg_zero]


/-- On disjoint physical supports, the owner's indicator has zero
folded forcing for both orientations, regardless of chart overlap. -/
theorem registered_owner_disjoint_rows
    (site : Site) (W : Weight) (cover : MixedPrimaryCover site W)
    (named : ∀ a, W.label a = Finsupp.single (Sum.inl a.val) 1)
    (slot : Fin W.weight.count) (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (o : L) (f : M → ℝ) (K : Set M)
    (held : (site.chart (cover.source slot)).symm '' cover.body slot ⊆ K) :
    let e := site.chart o
    let mask := e.target.indicator (f ∘ (e.symm : X → M))
    let ka := W.carriers (site.phase o) (site.wavelength o)
    let label := Finsupp.single (Sum.inl slot.val : Key) (2:ℤ)
    let rows := fun s => quarticFoldedSourceRows tensor ka ka ka e e s 0 mask
    (¬ (tsupport f ∩ K).Nonempty) → rows label = 0 ∧ rows (-label) = 0 := by
  intro e mask ka label rows away
  have zero (y : X) : (rows label).1 y = 0 ∧ (rows label).2 y = 0 := by
    by_cases dead : mask y = 0
    · simp [rows,quarticFoldedSourceRows,dead]
    have target : y ∈ e.target := by
      by_contra off
      exact dead (Set.indicator_of_notMem off _)
    have live : e.symm y ∈ tsupport f := by
      apply subset_tsupport
      change f (e.symm y) ≠ 0
      exact fun kill => dead ((Set.indicator_of_mem target (f ∘ (e.symm : X → M))).trans kill)
    have vanish (u v : X) : foldedIntegerSource (site.forcing W W W 0 o u v y) label = 0 := by
      by_contra nz
      have member : Sum.inl slot.val ∈ label.support := Finsupp.mem_support_iff.mpr (by simp [label])
      have hit := (charged_first_gram_word_support cover named o y u v label
        ((foldedIntegerSource_ne_zero_iff _ _).1 nz)).1 slot member
      exact away ⟨e.symm y,live,held hit⟩
    apply integerReturnPrincipal_zero_at tensor (rows label) y
    intro u v
    have read := quarticFoldedSourceRows_principal tensor ka ka ka e e label 0 mask y u v
    let path := (e : M → X) ∘ (e.symm : X → M)
    let J := fderiv ℝ path y
    change integerReturnPrincipal tensor (rows label) u v y = (mask y : ℂ)*
      (foldedIntegerSource (site.forcing W W W 0 o (J u) (J v) (path y)) label +
       foldedIntegerSource (site.forcing W W W 0 o (J v) (J u) (path y)) label)/2 at read
    have same : path y = y := e.right_inv target
    simpa only [same,vanish,add_zero,mul_zero,zero_div] using read
  have both : rows label = 0 := Prod.ext (funext fun y => (zero y).1) (funext fun y => (zero y).2)
  refine ⟨both,?_⟩
  change quarticFoldedSourceRows tensor ka ka ka e e (-label) 0 mask = 0
  rw [quarticFoldedSourceRows_neg]
  change ((rows label).1,-(rows label).2) = 0
  rw [both]
  change ((0 : X → StrongDual ℝ S),-(0 : X → StrongDual ℝ S)) = (0,0)
  rw [neg_zero]


#print axioms registered_owner_disjoint_rows

/-- Reversing a primary label conjugates both symbols on each observing
chart, including the constant extensions off the solving overlap. The
positive clock and the observation prices are unchanged. -/
theorem registered_opposite_slot
    (site : Site) (first : Weight) (o : L)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (mask : X → ℝ) (ball₀ : Set X)
    (label : Key →₀ ℤ) {N m : ℕ} (E₁ : QuarticComponentData n L N) (l : Fin N)
    (mode : QuarticModeField n M) (price : ℝ) :
    let chart := site.chart o
    let φ := site.phase o
    let wave := site.wavelength o
    let ka := first.carriers φ wave
    let rows := fun s => quarticFoldedSourceRows tensor ka ka ka chart chart s 0 mask
    let carrier := fun b s => observedIntegerCarrier chart (site.chart b) ball₀
      (materialIntegerPhase s φ wave)
    let principal := fun b s => observedIntegerPrincipal chart (site.chart b) ball₀
      (integerReturnPrincipal tensor (rows s))
    let positive := { E₁ with
      carrier := fun b _ => carrier b label
      principal := fun b _ => principal b label }
    (∀ b, E₁.carrier b l = carrier b (-label)) →
    (∀ b, E₁.principal b l = principal b (-label)) →
    E₁.wavelength l ≠ 0 →
    (positive.ModeReady site.chart site.obs site.reference site.σ site.δ m l mode ∧
      ∀ i, ∀ z ∈ site.obs i, NativePacketBound (site.chart i) z (m+2) site.δ mode.imagField
        (if (site.chart i).symm z ∈ tsupport mode.imagField then price else 0)) →
    E₁.ModeReady site.chart site.obs site.reference site.σ site.δ m l mode.registered_neg_imag ∧
      ∀ i, ∀ z ∈ site.obs i, NativePacketBound (site.chart i) z (m+2) site.δ
        mode.registered_neg_imag.imagField
        (if (site.chart i).symm z ∈ tsupport mode.imagField then price else 0) := by
  intro chart φ wave ka rows carrier principal positive cn pn hw solved
  refine ⟨?_,fun i z hz => (solved.2 i z hz).registered_neg
    (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) (site.center i) site.scale hz)⟩
  have cp (b : L) : positive.carrier b l = carrier b label := rfl
  have pp (b : L) : positive.principal b l = principal b label := rfl
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have unit : ∀ b y, E₁.carrier b l y ≠ 0 := by
    intro b y
    rw [cn]
    simp only [carrier,observedIntegerCarrier]
    split
    · exact norm_ne_zero_iff.mp ((materialIntegerPhase_unit _ _ _ _).trans_ne one_ne_zero)
    · exact one_ne_zero
  have ph (z : X) : materialIntegerPhase (-label) φ wave z = conj (materialIntegerPhase label φ wave z) := by
    simpa only [zero_sub,materialIntegerPhase_zero,mul_one] using
      materialIntegerPhase_sub label 0 φ wave z
  have row (a d z : X) : integerReturnPrincipal tensor (rows (-label)) a d z =
      conj (integerReturnPrincipal tensor (rows label) a d z) := by
    unfold rows
    rw [quarticFoldedSourceRows_neg]
    simp [integerReturnPrincipal] <;> ring
  refine QuarticComponentData.ModeReady.registered_neg_imag ?_ nz hw
  refine solved.1.of_local_real_product E₁ l site.smooth nz hw unit
    (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl) ?_
  intro b z _ a d
  filter_upwards with y
  rw [cn,pn,cp,pp]
  simp only [carrier,principal,observedIntegerCarrier,observedIntegerPrincipal]
  split
  · rw [ph,row,← map_mul,Complex.conj_re]
  · rfl

/-- The two orientations of an empty cell both vanish. On contact the
three geometric inequalities are exactly the output of
`registered_charged_mesh_collar` for the charged grid. Only this branch
requires the analytic inputs of the physical solve. -/
theorem exists_registered_primary_slot_or_zero (m : ℕ)
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ), ∃ fee : ℕ → ℕ → ℝ, ∃ K : ℝ,
    (∀ k l, 0 ≤ fee k l) ∧ 0 ≤ K ∧
    ∀ {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms) (order₀ p₀ : ℕ) (scalar : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {exponent : ℝ}
    (band : exponent = blockExponent stage ∨ exponent = blockExponent stage+2*par.β)
    (step : Pos) (atoms : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
      OriginalAngularAtoms (part.gaussian rooms order₀ i).law₀)
    (other : Key → M → ℝ) (later : Key → ℝ),
    let d : Pos := ⟨Real.sqrt (site.amplitude^exponent),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => part.chargedGridPrimary rooms order₀ p₀ scalar par band i d step
    let first : Weight := ⟨originalSiteLatticeWeight atoms prim (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σ p : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step))),
      Fin 1 × Fin (atoms p.1 p.2).count
    ∀ (letters : Fin first.weight.count → FixedGaussianMaterial site),
    let actual := site.withMaterialPhases (chargedPhaseRegister letters other)
      (chargedWaveRegister first.weight.count d later)
    ∀ (cover : MixedPrimaryCover actual first),
    part.ChargedBufferedLayout rooms cover letters (part.chargedGridPhaseData rooms order₀ step d atoms)
      (part.chargedGridRoom rooms order₀ step atoms) →
    ∀ (slot : Fin first.weight.count) (origins : L → X) (mesh : Pos) (idx : Fin n → ℤ),
    let node := (Fintype.equivFin layout).symm slot
    let i := node.1.1
    let key := (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm node.1.2
    let o := owner i.val
    let j := key.1
    let c := physicalLatticeSite (step:ℝ) key.2.val
    let N₁ := (rooms i.val).normal
    let P := (rooms i.val).packet
    let t := P.key j ((atoms i node.1.2).point node.2.2)
    let hc : c ∈ P.window := (Endpoint.charged_grid_ordinary_address rooms part order₀ step d atoms slot).2.1
    let F₁ := site.reference
    let σ₁ := site.σ
    let φ := actual.phase o
    let wave := actual.wavelength o
    let l : Key := .inl slot.val
    let ka := first.carriers φ wave
    let chart := site.chart o
    let cell := physicalGridSourceBody site.atlas site.center site.scale origins mesh o idx
    let source := nativeGridMaskExtension site.atlas site.center site.scale origins mesh o idx
    let label := Finsupp.single l (2:ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
    ((¬ (cell ∩ cover.body slot).Nonempty) ∧ rows = 0 ∧
      quarticFoldedSourceRows N₁.stress ka ka ka chart chart (-label) 0 source = 0) ∨
    ((cell ∩ cover.body slot).Nonempty ∧
    ∀ {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ ε : ℝ} {ord : ℕ}
      {rate : ForcingSeedRate} {τ : ℝ},
    P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis →
    0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j c t) ε →
    P.PolynomialGaussianBounds P.samplingRadius floor cap →
    let center₀ := nativeGridCenter (origins o) mesh idx
    let radius := materialGridRadius n mesh
    let ball₀ := ball center₀ radius
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ((mesh:ℝ) ≤ 1 ∧ 2*radius ≤ site.atlas.radius ∧ 2*radius ≤ part.width i.val/2) →
    ball₀ ⊆ Z → m+4 ≤ ord → 0 < ℓ → 0 < cG →
    (∀ z ∈ site.obs o, actual.observedVelocityWindow first o (m+3) d rate τ 0 z) →
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ ball₀ ∧
      (∀ z ∈ cell, χ =ᶠ[𝓝 z] fun _ => 1) ∧ ForcingJet (m+4) mesh univ univ χ K ∧
    ∃ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U V : M → Y) (input : Fin 2 → SchwartzMap X ℂ)
      (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X)
      (r s : SchwartzMap X (StrongDual ℝ (N₁.row c).ker)),
      ((∀ i y, let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
          input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
            ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
      ((∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
        (∀ y (q : (N₁.row c).ker), let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
          r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
        let H := P.ordinaryKernelAction j c t 2 A B
        let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
        let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H) ∧
        T = mixedStressRangeSection N₁.stress (N₁.row c) ξ ∧
        let er := r-SchwartzMap.postcompCLM re H
        let ei := s-SchwartzMap.postcompCLM im H
        let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
        (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
        ∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      ∃ sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U, ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω χ
        (ordinaryReturnCovectors c d β carrier A B a b) carrier rows.1 rows.2 U V ∧
      let mode := registeredHarmonicMode U V sU
      let combine := fun (p q : StrongDual ℝ S) =>
        Complex.ofRealCLM.comp p + Complex.I • (Complex.ofRealCLM.comp q)
      let forcing := fun z => combine (rows.1 z) (rows.2 z)
      let cov := ordinaryReturnCovectors c d β carrier A B a b
      let hom := fun z => combine (homogeneousStress N₁.stress G (fun y => χ y • (cov y).1) z)
        (homogeneousStress N₁.stress G (fun y => χ y • (cov y).2) z)
      let src := fun u w z => forcing z (N₁.stress.symm (symmetricSquareProduct X u w))
      let principal := fun z u w => (carrier z * src u w z).re
      RegisteredCutoffMode chart center₀ radius mode ∧
      ∀ {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker),
      let Bmax := ‖Coefficients.ReachedShape.assembleShapeRows h N₁.stress‖ *
        (|F₀| * |E₀| * (|σ₁⁻¹| * (|G₀| / ℓ)))
      let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
      let x := fun y : X => c+(d:ℝ) • y
      let O := x ⁻¹' ball₀
      let p := (max 1 ((v:ℝ)/ℓ))^(m+4)
      ∃ grid K₁ F α γ : ℝ, 0 ≤ grid ∧ 0 ≤ K₁ ∧ 0 ≤ F ∧ 0 ≤ α ∧ 0 ≤ γ ∧
      RegisteredSlotTariff h N₁.stress (N₁.metric c) (m+3) cG (p*|G₀|) Bmax
        (p*|R₀*Δ| / ℓ) |R_B| (p*|F₀|) (p*|E₀|) α γ ∧
      ∀ z ∈ ball₀,
      let a₁ := fun _ : Option (Fin first.weight.count) => rate.value actual.amplitude actual.δ τ 0
      let Q := quarticSourcePrice ka ka ka (m+3) a₁ a₁ a₁
      let mask := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+3)*grid
      let rowFee := (2:ℝ)^(m+3)*mask*(‖integerFeedbackStressRead N₁.stress‖*(Q label 0+Q (-label) 0))
      let freq := (max 1 ‖(2:ℝ) • ξ‖)^(m+4)
      let W₀ := ‖Complex.ofRealCLM‖*freq + (2:ℝ)^(m+4)*freq*‖Complex.I‖
      let cutFee := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+4)*K
      let L₀ := registeredSlotProfileFee (m+4) d β A B a b cutFee W₀
      let H₀ := registeredSlotStressFee N₁.stress (m+3) v cG (p*|G₀|) L₀
      let rotated := (2:ℝ)^(m+3)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W₀)*rowFee
      let speed := α*(|σ₁| * L₀) + γ*(H₀ + |(1/2:ℝ)| * rotated)
      let atProfile := (max 1 ((d:ℝ)/(v:ℝ)))^(m+3)*speed
      let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
      let clock := registeredProjectionScale m (R₀*Δ)*ℓ
      let w := max (d:ℝ) clock
      let C := (max 1 (w/clock))^(m+1)*F
      let shift := max ((radius+dist center₀ z)/w) ((d:ℝ)/w)*C + ‖proj z-proj c‖
      let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
      let gateFee := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(m+1)*K
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM) H
      let ei := s-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM) H
      let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
      let u := 1+ordinaryPrimitiveGramPrice 2 W
      let v₁ := (1+ordinaryPhysicalRowPrice 2 W)^2
      let out := Finset.Iic (m+2,m+1)
      let req := out.biUnion fun i => ids i.1 i.2
      let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
      let price := (2:ℝ)^(m+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v₁
      let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i ei) +
        ∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i er)
      let row := (max 1 ((d:ℝ)/ℓ))^(m+1)*|G₀|
      let fixedFee := fun i : I =>
        let ev := ContinuousLinearMap.apply ℝ S (basis i).val
        registeredKernelFee N₁.stress ξ β m d ⟨1,zero_lt_one⟩ gate K₁ gateFee
          (‖ev‖*C) (‖ev‖*shift) cG row sectionFee price gap size
      let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
      let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
      let R := ‖re‖*rowFee+‖im‖*rowFee
      let stressFee := ‖re‖*H₀+‖im‖*H₀
      let p₀ := proj c
      let back := p₀.codRestrict (N₁.row c).ker
        (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
          (N₁.row c) (N₁.onto c (P.inDomain hc)))
      let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
      let cost := ∑ i, (2:ℝ)^m * (‖read i‖ * (‖back‖ * C)) * fixedFee i
      let drift := ((2:ℝ)^m*shift)^2 * ((2:ℝ)^m*C)
      let total := ‖Complex.reCLM‖ * doubleReturnResidualFee m W₀ cost R stressFee drift *
        ‖normalMeanStressReader N₁.stress‖
      ForcingJet (m+3) v ball₀ ball₀ (U ∘ (chart.symm : X → M)) speed ∧
      ForcingJet (m+3) v ball₀ ball₀ (V ∘ (chart.symm : X → M)) speed ∧
      ForcingJet (m+3) d ball₀ ball₀ (U ∘ (chart.symm : X → M)) atProfile ∧
      ForcingJet (m+3) d ball₀ ball₀ (V ∘ (chart.symm : X → M)) atProfile ∧
      0 ≤ total ∧ ∃ err : X → ChartForm X, ContDiffOn ℝ ∞ err ball₀ ∧
        (∀ z ∈ ball₀, ∀ u w, quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) z -
          principal z u w = err z u w) ∧
        (∀ k ≤ m, ∀ u w : X, ForcingJet k v ball₀ ball₀ (fun z => err z u w) (total * ‖u‖ * ‖w‖)) ∧
        ∀ (speedWidth : Pos), (speedWidth:ℝ) ≤ 1 → ∀ {N : ℕ} («D» : QuarticComponentData n L N) (s : Fin N),
        let room := tsupport (physicalGridMask site.atlas site.center site.scale origins mesh o idx) ∪
          (tsupport U ∪ tsupport V)
        let T := site.atlas.integerPacketTransitionCost site.atlas.observationBody
          (fun i => (site.atlas.compact_observationBody i).isClosed) site.atlas.observationBody_subset_source m
        let price := fun p : ℝ => packetTransitionPrice T (m+2) *
          ((max 1 (site.δ/(speedWidth:ℝ)))^(m+2) * (p/(speedWidth:ℝ)))
        let observed := (max 1 ((speedWidth:ℝ)/(v:ℝ)))^(m+3)*speed
        «D».wavelength s ≠ 0 →
        (∀ i, «D».carrier i s = observedIntegerCarrier chart (site.chart i) ball₀ carrier) →
        (∀ i, «D».principal i s = observedIntegerPrincipal chart (site.chart i) ball₀ src) →
        (∀ i, ∀ z ∈ site.obs i, 0 ≤ «D».packetValue i z s ∧ ∀ k ≤ m, 0 ≤ «D».packetError i z k s) →
        (∀ i, ∀ z ∈ site.obs i, (site.chart i).symm z ∈ room →
          price observed ≤ «D».packetValue i z s ∧ ∀ k ≤ m, packetTransportPrice T k *
            (max 1 ((site.δ/(v:ℝ))^k) * total) ≤ «D».packetError i z k s) →
        «D».ModeReady site.chart site.obs F₁ σ₁ site.δ m s mode ∧
        ∀ i, ∀ z ∈ site.obs i, NativePacketBound (site.chart i) z (m+2) site.δ V
          (if (site.chart i).symm z ∈ tsupport V then price observed else 0)) := by
  classical
  obtain ⟨ids,fee,nn,solve⟩ := exists_registered_physical_slot_solve_complete
    (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap lower upper
  obtain ⟨K,plateau⟩ := exists_registered_native_plateau_prices n (m+4)
  refine ⟨ids,fee,K,nn,K.2,?_⟩
  intro site owner tensor met Host law body rad rooms part order₀ p₀ scalar stage par exponent band
    step atoms other later d prim first layout letters actual cover receipt slot origins mesh idx
    node i key o j c N₁ P t hc F₁ σ₁ φ wave l ka chart cell source label rows
  have address := Endpoint.charged_grid_ordinary_address rooms part order₀ step d atoms slot
  let mat := letters slot
  have ownerEq : mat.source = o := (receipt.1 slot).2.1.trans
    ((receipt.1 slot).1.trans (congrArg Prod.fst address.1))
  have chartEq : mat.chart = chart := congrArg site.chart ownerEq
  have bodyEq : mat.body = closedBall (rooms i.val).center (part.width i.val) :=
    (receipt.2 slot).2.1
  by_cases contact : (cell ∩ cover.body slot).Nonempty
  swap
  · have own : cover.source slot = o := (receipt.1 slot).1.trans (congrArg Prod.fst address.1)
    have inside : cover.body slot ⊆ chart.target := by
      rw [← chartEq]
      exact (receipt.1 slot).2.2.2.2.trans mat.target
    exact Or.inl ⟨contact, registered_double_contact actual first cover (fun _ => rfl)
      slot N₁.stress origins mesh o idx own inside contact⟩
  refine Or.inr ⟨contact,?_⟩
  intro Z ℓ Δ cG G₀ R₀ R_B F₀ E₀ ε ord rate τ std pos sel paid
    center₀ radius ball₀ Ω field addr ξ β sym carrier G str physical tests pair W gap
    rank geo budget sample order pell hcG observed
  obtain ⟨tiny,fits,collar⟩ := budget
  have freqEq : mat.frequency = ξ := (receipt.1 slot).2.2.2.1.trans
    (congrArg (fun p => p.2.2) address.1)
  obtain ⟨y,hy,live⟩ := contact
  have hit : cell.Nonempty := ⟨y,hy⟩
  have witness : y ∈ ball₀ := physicalGridSourceBody_ball site origins mesh o idx hy
  have partHit : chart.symm y ∈ tsupport (part.part i : M → ℝ) := by
    rw [← ((part.amplitude_data rooms).1 i).2.2.1]
    have mapped : mat.chart.symm y ∈ tsupport (part.amplitude rooms i) :=
      (receipt.2 slot).2.2 ⟨y,live,rfl⟩
    rwa [chartEq] at mapped
  have half : y ∈ ball (rooms i.val).center (part.width i.val/2) := by
    have here : y ∈ chart.target := by
      rw [← chartEq]
      exact mat.target ((receipt.1 slot).2.2.2.2 live)
    have «near» : chart (chart.symm y) ∈ ball (rooms i.val).center (part.width i.val/2) :=
      (part.subordinate i partHit).2
    rwa [chart.right_inv here] at «near»
  have wide : ball₀ ⊆ mat.body := by
    rw [bodyEq]
    intro z hz
    apply mem_closedBall.mpr
    have step₁ : dist z center₀ < radius := mem_ball.mp hz
    have step₂ : dist center₀ y < radius := (dist_comm _ _).trans_lt (mem_ball.mp witness)
    have step₃ := mem_ball.mp half
    exact (dist_triangle z y (rooms i.val).center).trans
      ((add_le_add (dist_triangle z center₀ y) le_rfl).trans (by
        linarith only [step₁,step₂,step₃,collar]))
  have roomIn : ball₀ ⊆ P.window := by
    intro z hz
    have here := wide hz
    rw [bodyEq] at here
    exact (rooms i.val).subset ((part.buffer i.val).2 here).1
  have contained : ball₀ ⊆ Ω := fun _ hz => ⟨roomIn hz,N₁.inside (P.inDomain (roomIn hz))⟩
  have seen : ball₀ ⊆ site.obs o := ball_subset_closedBall.trans
    (physicalGrid_closedBall_observed site origins mesh o idx hit fits)
  have atlas : chart ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center _) site.scale
  have phaseSmooth (a : Fin first.weight.count) :
      ContDiffOn ℝ ∞ (φ (.inl a.val)) Ω := by
    intro z hz
    change ContDiffWithinAt ℝ ∞ (chargedPhaseRegister letters other (.inl a.val) ∘
      (chart.symm : X → M)) Ω z
    simp only [chargedPhaseRegister,dif_pos a.isLt]
    exact ((((letters a).extension.smooth _).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas hz.2)).contDiffAt).contDiffWithinAt
  let tab := WeightCarrierTable.integer first.weight first.label φ wave
  have regular (a : Fin first.weight.count) : ContDiffOn ℝ ∞ (tab.phase a) Ω := by
    have one : tab.phase a = fun z => Complex.exp (Complex.I*((φ (.inl a.val) z/wave (.inl a.val):ℝ):ℂ)) := by
      funext z
      change materialIntegerPhase (Finsupp.single (.inl a.val : Key) 1) _ _ z = _
      simp [materialIntegerPhase]
    rw [one]
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((phaseSmooth a).div_const _))).cexp
  have imag (a : Fin first.weight.count) : ContMDiff IM 𝓘(ℝ,Y) ∞ (first.weight.imagField a) := by
    let k := (Fintype.equivFin layout).symm a
    exact ((atoms k.1.1 k.1.2).positions (prim k.1.1 k.1.2)).imagSmooth k.2.2
  have small : (d:ℝ) ≤ 1 := by
    have he : 0 ≤ exponent := by
      rcases band with e|e <;> rw [e] <;> linarith only [blockExponent_pos stage,par.beta_pos]
    simpa only [d,Real.sqrt_one] using Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small he)
  have waveEq : wave l = (d:ℝ)^2 := by
    change chargedWaveRegister first.weight.count d later (.inl slot.val) = _
    simp [chargedWaveRegister,slot.isLt]
  have positive : 0 < wave l := by rw [waveEq]; exact pow_pos d.2 2
  have scale : (d:ℝ) = registeredHarmonicScale (wave l) 2 := by
    rw [registeredHarmonicScale,waveEq]
    have eq : 2*(d:ℝ)^2/((2:ℤ):ℝ) = (d:ℝ)^2 := by push_cast; ring
    rw [eq,Real.sqrt_sq d.2.le]
  have metric : ∀ z ∈ Ω, N₁.metric z = N₁.metric c := by
    intro z _
    have eq : N₁.metric = fun _ => met := (rooms i.val).metric_eq
    rw [eq]
  have nz : σ₁ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  obtain ⟨χ,hχ,cχ,held,flat,gate⟩ := plateau site origins mesh o idx
  obtain ⟨A,B,a,b,U,V,input,T,r,s,profiles,complement,sU,sV,ku,kv,reps,result⟩ :=
    solve site origins mesh o idx P j std c hc t pos sel paid site.smooth nz ka ka ka
      imag imag imag regular regular regular χ hχ cχ l 2 (by decide) 0 d φ wave (phaseSmooth slot)
      rank metric geo hit fits roomIn held flat positive scale small
  refine ⟨χ,hχ,cχ,held,flat,gate,A,B,a,b,U,V,input,T,r,s,profiles,complement,sU,sV,ku,kv,reps,?_⟩
  intro mode combine forcing cov hom src principal
  refine ⟨result.1,?_⟩
  intro I _ basis Bmax v x O p
  have bound : ∀ z ∈ ball₀, ‖N₁.row z‖ ≤ Bmax := registered_slot_row_value N₁ geo
    (P.openWindow.inter chart.open_target) contained (fun _ hz => P.inDomain (roomIn hz))
    sample (by omega) pell
  have affine : ∀ z ∈ O, φ l =ᶠ[𝓝 (x z)] fun u => ξ (u-mat.center) := by
    intro z hz
    have owned := mat.registered_double_affine (wide (show x z ∈ ball₀ from hz))
    rw [chartEq,freqEq] at owned
    change chargedPhaseRegister letters other (.inl slot.val) ∘ (chart.symm : X → M) =ᶠ[𝓝 (x z)] _
    simpa only [chargedPhaseRegister,dif_pos slot.isLt] using owned
  obtain ⟨grid,K₁,F,α,γ,ng,nk,nf,hα,hγ,tariff,ready⟩ :=
    result.2 m mat.center basis Bmax K sample order pell hcG tiny bound affine gate
  refine ⟨grid,K₁,F,α,γ,ng,nk,nf,hα,hγ,tariff,?_⟩
  intro z hz
  have narrow : (v:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.2.le small
  have speed := registered_slot_velocity_table actual first o (U:=ball₀) seen narrow observed
  let price := fun _ : Option (Fin first.weight.count) => rate.value actual.amplitude actual.δ τ 0
  exact ready z hz price price price speed (fun _ => speed) (fun _ => speed)

/-- The registered positive double of a primary letter, on a cell which
meets its allocated body. The half-width room pays for the full ball.
The centre, phase, angular draw and two row tables come from one address. -/
theorem exists_registered_funded_primary_slot (m : ℕ)
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ), ∃ fee : ℕ → ℕ → ℝ, ∃ K : ℝ,
    (∀ k l, 0 ≤ fee k l) ∧ 0 ≤ K ∧
    ∀ {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms) (order₀ p₀ : ℕ) (scalar : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {exponent : ℝ}
    (band : exponent = blockExponent stage ∨ exponent = blockExponent stage+2*par.β)
    (step : Pos) (atoms : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
      OriginalAngularAtoms (part.gaussian rooms order₀ i).law₀)
    (other : Key → M → ℝ) (later : Key → ℝ),
    let d : Pos := ⟨Real.sqrt (site.amplitude^exponent),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => part.chargedGridPrimary rooms order₀ p₀ scalar par band i d step
    let first : Weight := ⟨originalSiteLatticeWeight atoms prim (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σ p : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step))),
      Fin 1 × Fin (atoms p.1 p.2).count
    ∀ (letters : Fin first.weight.count → FixedGaussianMaterial site),
    let actual := site.withMaterialPhases (chargedPhaseRegister letters other)
      (chargedWaveRegister first.weight.count d later)
    ∀ (cover : MixedPrimaryCover actual first),
    part.ChargedBufferedLayout rooms cover letters (part.chargedGridPhaseData rooms order₀ step d atoms)
      (part.chargedGridRoom rooms order₀ step atoms) →
    ∀ (slot : Fin first.weight.count) (origins : L → X) (mesh : Pos) (idx : Fin n → ℤ),
    let node := (Fintype.equivFin layout).symm slot
    let i := node.1.1
    let key := (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm node.1.2
    let o := owner i.val
    let j := key.1
    let c := physicalLatticeSite (step:ℝ) key.2.val
    let N₁ := (rooms i.val).normal
    let P := (rooms i.val).packet
    let t := P.key j ((atoms i node.1.2).point node.2.2)
    let hc : c ∈ P.window := (Endpoint.charged_grid_ordinary_address rooms part order₀ step d atoms slot).2.1
    let F₁ := site.reference
    let σ₁ := site.σ
    let φ := actual.phase o
    let wave := actual.wavelength o
    let l : Key := .inl slot.val
    let ka := first.carriers φ wave
    ∀ {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ ε : ℝ} {ord : ℕ}
      {rate : ForcingSeedRate} {τ : ℝ},
    P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis →
    0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j c t) ε →
    P.PolynomialGaussianBounds P.samplingRadius floor cap →
    let chart := site.chart o
    let cell := physicalGridSourceBody site.atlas site.center site.scale origins mesh o idx
    let source := nativeGridMaskExtension site.atlas site.center site.scale origins mesh o idx
    let center₀ := nativeGridCenter (origins o) mesh idx
    let radius := materialGridRadius n mesh
    let ball₀ := ball center₀ radius
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l (2:ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    (cell ∩ cover.body slot).Nonempty → 2*radius ≤ site.atlas.radius → 2*radius ≤ part.gap →
    ball₀ ⊆ Z → m+4 ≤ ord → 0 < ℓ → 0 < cG → (mesh:ℝ) ≤ 1 →
    (∀ z ∈ site.obs o, actual.observedVelocityWindow first o (m+3) d rate τ 0 z) →
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ ball₀ ∧
      (∀ z ∈ cell, χ =ᶠ[𝓝 z] fun _ => 1) ∧ ForcingJet (m+4) mesh univ univ χ K ∧
    ∃ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U V : M → Y) (input : Fin 2 → SchwartzMap X ℂ)
      (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X)
      (r s : SchwartzMap X (StrongDual ℝ (N₁.row c).ker)),
      ((∀ i y, let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
          input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
            ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
      ((∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
        (∀ y (q : (N₁.row c).ker), let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
          r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
        let H := P.ordinaryKernelAction j c t 2 A B
        let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
        let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H) ∧
        T = mixedStressRangeSection N₁.stress (N₁.row c) ξ ∧
        let er := r-SchwartzMap.postcompCLM re H
        let ei := s-SchwartzMap.postcompCLM im H
        let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
        (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
        ∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      ∃ sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U, ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω χ
        (ordinaryReturnCovectors c d β carrier A B a b) carrier rows.1 rows.2 U V ∧
      let mode := registeredHarmonicMode U V sU
      let combine := fun (p q : StrongDual ℝ S) =>
        Complex.ofRealCLM.comp p + Complex.I • (Complex.ofRealCLM.comp q)
      let forcing := fun z => combine (rows.1 z) (rows.2 z)
      let cov := ordinaryReturnCovectors c d β carrier A B a b
      let hom := fun z => combine (homogeneousStress N₁.stress G (fun y => χ y • (cov y).1) z)
        (homogeneousStress N₁.stress G (fun y => χ y • (cov y).2) z)
      let src := fun u w z => forcing z (N₁.stress.symm (symmetricSquareProduct X u w))
      let principal := fun z u w => (carrier z * src u w z).re
      RegisteredCutoffMode chart center₀ radius mode ∧
      ∀ {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker),
      let Bmax := ‖Coefficients.ReachedShape.assembleShapeRows h N₁.stress‖ *
        (|F₀| * |E₀| * (|σ₁⁻¹| * (|G₀| / ℓ)))
      let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
      let x := fun y : X => c+(d:ℝ) • y
      let O := x ⁻¹' ball₀
      let p := (max 1 ((v:ℝ)/ℓ))^(m+4)
      ∃ grid K₁ F α γ : ℝ, 0 ≤ grid ∧ 0 ≤ K₁ ∧ 0 ≤ F ∧ 0 ≤ α ∧ 0 ≤ γ ∧
      RegisteredSlotTariff h N₁.stress (N₁.metric c) (m+3) cG (p*|G₀|) Bmax
        (p*|R₀*Δ| / ℓ) |R_B| (p*|F₀|) (p*|E₀|) α γ ∧
      ∀ z ∈ ball₀,
      let a₁ := fun _ : Option (Fin first.weight.count) => rate.value actual.amplitude actual.δ τ 0
      let Q := quarticSourcePrice ka ka ka (m+3) a₁ a₁ a₁
      let mask := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+3)*grid
      let rowFee := (2:ℝ)^(m+3)*mask*(‖integerFeedbackStressRead N₁.stress‖*(Q label 0+Q (-label) 0))
      let freq := (max 1 ‖(2:ℝ) • ξ‖)^(m+4)
      let W₀ := ‖Complex.ofRealCLM‖*freq + (2:ℝ)^(m+4)*freq*‖Complex.I‖
      let cutFee := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+4)*K
      let L₀ := registeredSlotProfileFee (m+4) d β A B a b cutFee W₀
      let H₀ := registeredSlotStressFee N₁.stress (m+3) v cG (p*|G₀|) L₀
      let rotated := (2:ℝ)^(m+3)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W₀)*rowFee
      let speed := α*(|σ₁| * L₀) + γ*(H₀ + |(1/2:ℝ)| * rotated)
      let atProfile := (max 1 ((d:ℝ)/(v:ℝ)))^(m+3)*speed
      let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
      let clock := registeredProjectionScale m (R₀*Δ)*ℓ
      let w := max (d:ℝ) clock
      let C := (max 1 (w/clock))^(m+1)*F
      let shift := max ((radius+dist center₀ z)/w) ((d:ℝ)/w)*C + ‖proj z-proj c‖
      let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
      let gateFee := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(m+1)*K
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM) H
      let ei := s-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM) H
      let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
      let u := 1+ordinaryPrimitiveGramPrice 2 W
      let v₁ := (1+ordinaryPhysicalRowPrice 2 W)^2
      let out := Finset.Iic (m+2,m+1)
      let req := out.biUnion fun i => ids i.1 i.2
      let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
      let price := (2:ℝ)^(m+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v₁
      let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i ei) +
        ∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i er)
      let row := (max 1 ((d:ℝ)/ℓ))^(m+1)*|G₀|
      let fixedFee := fun i : I =>
        let ev := ContinuousLinearMap.apply ℝ S (basis i).val
        registeredKernelFee N₁.stress ξ β m d ⟨1,zero_lt_one⟩ gate K₁ gateFee
          (‖ev‖*C) (‖ev‖*shift) cG row sectionFee price gap size
      let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
      let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
      let R := ‖re‖*rowFee+‖im‖*rowFee
      let stressFee := ‖re‖*H₀+‖im‖*H₀
      let p₀ := proj c
      let back := p₀.codRestrict (N₁.row c).ker
        (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
          (N₁.row c) (N₁.onto c (P.inDomain hc)))
      let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
      let cost := ∑ i, (2:ℝ)^m * (‖read i‖ * (‖back‖ * C)) * fixedFee i
      let drift := ((2:ℝ)^m*shift)^2 * ((2:ℝ)^m*C)
      let total := ‖Complex.reCLM‖ * doubleReturnResidualFee m W₀ cost R stressFee drift *
        ‖normalMeanStressReader N₁.stress‖
      ForcingJet (m+3) v ball₀ ball₀ (U ∘ (chart.symm : X → M)) speed ∧
      ForcingJet (m+3) v ball₀ ball₀ (V ∘ (chart.symm : X → M)) speed ∧
      ForcingJet (m+3) d ball₀ ball₀ (U ∘ (chart.symm : X → M)) atProfile ∧
      ForcingJet (m+3) d ball₀ ball₀ (V ∘ (chart.symm : X → M)) atProfile ∧
      0 ≤ total ∧ ∃ err : X → ChartForm X, ContDiffOn ℝ ∞ err ball₀ ∧
        (∀ z ∈ ball₀, ∀ u w, quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) z -
          principal z u w = err z u w) ∧
        (∀ k ≤ m, ∀ u w : X, ForcingJet k v ball₀ ball₀ (fun z => err z u w) (total * ‖u‖ * ‖w‖)) ∧
        ∀ (speedWidth : Pos), (speedWidth:ℝ) ≤ 1 → ∀ {N : ℕ} («D» : QuarticComponentData n L N) (s : Fin N),
        let room := tsupport (physicalGridMask site.atlas site.center site.scale origins mesh o idx) ∪
          (tsupport U ∪ tsupport V)
        let T := site.atlas.integerPacketTransitionCost site.atlas.observationBody
          (fun i => (site.atlas.compact_observationBody i).isClosed) site.atlas.observationBody_subset_source m
        let price := fun p : ℝ => packetTransitionPrice T (m+2) *
          ((max 1 (site.δ/(speedWidth:ℝ)))^(m+2) * (p/(speedWidth:ℝ)))
        let observed := (max 1 ((speedWidth:ℝ)/(v:ℝ)))^(m+3)*speed
        «D».wavelength s ≠ 0 →
        (∀ i, «D».carrier i s = observedIntegerCarrier chart (site.chart i) ball₀ carrier) →
        (∀ i, «D».principal i s = observedIntegerPrincipal chart (site.chart i) ball₀ src) →
        (∀ i, ∀ z ∈ site.obs i, 0 ≤ «D».packetValue i z s ∧ ∀ k ≤ m, 0 ≤ «D».packetError i z k s) →
        (∀ i, ∀ z ∈ site.obs i, (site.chart i).symm z ∈ room →
          price observed ≤ «D».packetValue i z s ∧ ∀ k ≤ m, packetTransportPrice T k *
            (max 1 ((site.δ/(v:ℝ))^k) * total) ≤ «D».packetError i z k s) →
        «D».ModeReady site.chart site.obs F₁ σ₁ site.δ m s mode ∧
        ∀ i, ∀ z ∈ site.obs i, NativePacketBound (site.chart i) z (m+2) site.δ V
          (if (site.chart i).symm z ∈ tsupport V then price observed else 0) := by
  classical
  obtain ⟨ids,fee,K,nn,nk,solve⟩ := exists_registered_primary_slot_or_zero
    (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) m floor cap lower upper
  refine ⟨ids,fee,K,nn,nk,?_⟩
  intro site owner tensor met Host law body rad rooms part order₀ p₀ scalar stage par exponent band
    step atoms other later d prim first layout letters actual cover receipt slot origins mesh idx
    node i key o j c N₁ P t hc F₁ σ₁ φ wave l ka Z ℓ Δ cG G₀ R₀ R_B F₀ E₀ ε ord rate τ std pos sel paid
    chart cell source center₀ radius ball₀ Ω field addr ξ β sym label rows carrier G str physical tests pair W gap
    rank geo contact fits collar sample order pell hcG tiny observed
  rcases solve rooms part order₀ p₀ scalar par band step atoms other later letters cover receipt
    slot origins mesh idx with off | live
  · exact (off.1 contact).elim
  · exact live.2 (Z:=Z) (ℓ:=ℓ) (Δ:=Δ) (cG:=cG) (G₀:=G₀) (R₀:=R₀) (R_B:=R_B)
      (F₀:=F₀) (E₀:=E₀) (ε:=ε) (ord:=ord) (rate:=rate) (τ:=τ) std pos sel paid rank geo
      ⟨tiny,fits,collar.trans (part.gap_le i.val i.property)⟩ sample order pell hcG observed

#print axioms registered_charged_mesh_collar
#print axioms registered_double_contact
#print axioms registered_opposite_slot
#print axioms exists_registered_primary_slot_or_zero
#print axioms registered_slot_row_value
#print axioms registered_slot_velocity_table
#print axioms exists_registered_funded_primary_slot

end RegisteredFundedPrice

end RegisteredPhysicalSlotSolve

section RegisteredForwardGrid

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

section SharpPrimaryJoin
open Set Filter Function Convergence Correction.IntegerCarriers
open scoped Topology Classical
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Convergence.Smoothing
variable [DecidableEq L]

/-- Upgrade the recorded count to exactly the elected allowance. This keeps
the same chart, body and primary letter for each field and leaves all the
already observed velocity tables unchanged. -/
private theorem registered_cover_at_allowance
    (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (U : Weight) (old : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rate : ForcingSeedRate) {τ : ℝ} (hτ : 0 ≤ τ)
    (many : old.countRate ≤ rate.coefficient) (loss : (old.loss:ℝ) ≤ (rate.loss:ℝ)*τ) :
    ∃ cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U,
      cover.source = old.source ∧ cover.body = old.body ∧ cover.primary = old.primary ∧
      cover.countRate = rate.coefficient ∧ (cover.loss:ℝ) = (rate.loss:ℝ)*τ := by
  let allowance : ℝ≥0 := ⟨(rate.loss:ℝ)*τ,mul_nonneg rate.loss.2 hτ⟩
  have exp : site.amplitude^(-(old.loss:ℝ)) ≤ site.amplitude^(-(allowance:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg loss)
  have scaled : (old.countRate:ℝ)*site.amplitude^(-(old.loss:ℝ)) ≤
      (rate.coefficient:ℝ)*site.amplitude^(-(allowance:ℝ)) :=
    mul_le_mul (show (old.countRate:ℝ) ≤ (rate.coefficient:ℝ) from many) exp (Real.rpow_nonneg site.positive.le _) rate.coefficient.2
  let cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U :=
    { old with
      countRate := rate.coefficient
      loss := allowance
      count := fun b z hz ↦ (old.count b z hz).trans scaled }
  exact ⟨cover,rfl,rfl,rfl,rfl,rfl⟩

/-- Use one primary receipt for the union of every active cut at a point.
The first leg goes to the common observation. Pulling the two previously
placed fields back adds just two further legs, even on grid boundaries. -/
theorem ReachedGaussianPartition.registered_common_mixed_palette
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {spectral detPrice : Pos}
    (paid : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      P spectral detPrice site.amplitude site.positive)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (cost : NativeGridSeedCosts)
    (U : Weight) (old : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (many : old.countRate ≤ cost.primaryCount.coefficient)
    (loss : (old.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η))
    (chart : L → M)
    (charted : ∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (chart a))
    (covering : ∀ a, originalCutoffBody site.atlas chart a ⊆ interior (site.window a)) :
    let C := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ (B : Set M) (center : L → X),
      (∀ i : ↥E₀.labels, ∀ x ∈ B, x ∈ tsupport (E₀.amplitude R i) →
        dist (center (owner i.val)) (site.chart (owner i.val) x) ≤
          (step:ℝ)*((C:ℝ)*site.amplitude^(-(P.β+P.β)))) →
      ∃ K : ℕ, (K:ℝ) ≤ (cost.primaryCount.coefficient:ℝ)*
          site.amplitude^(-((cost.primaryCount.loss:ℝ)*(P.β+P.η))) ∧
        (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K) →
    let installed := site.withMaterialPhases phase wave
    ∃ cover : MixedPrimaryCover installed U,
      cover.source = old.source ∧ cover.body = old.body ∧ cover.primary = old.primary ∧
      cover.countRate = cost.primaryCount.coefficient ∧
      (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(P.β+P.η) ∧
      (b:ℝ) ≤ 1 ∧
      (∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*P.β →
        Real.sqrt (site.amplitude^y) ≤ b) ∧
      ∀ o : L → X, ∃ box : Finset (Fin n → ℤ),
      ∃ enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box,
      let cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
      let part := physicalGridPartition site.atlas site.center site.scale o b box enough
      let origin := fun c : ↥cuts ↦ c.val.1
      let idx := fun c : ↥cuts ↦ c.val.2
      let room := fun c : ↥cuts ↦ tsupport (part c)
      let window := fun c : ↥cuts ↦ (site.chart (origin c)).symm ''
        (nativeGridPaletteWindow site o b (origin c) (idx c) ∪
          Metric.closedBall (nativeGridCenter (o (origin c)) b (idx c)) (materialGridRadius n b))
      ∃ inside : ∀ c, tsupport (part c) ⊆ (installed.chart (origin c)).source,
        (∀ c, room c ⊆ window c) ∧
        ∀ (V Z : Weight) (i : Fin 3)
          (two : 1 ≤ i.val → V.hasLetterOrder 2) (three : 2 ≤ i.val → Z.hasLetterOrder 3),
          let G := RegisteredGridSpectrum.on_rooms installed U V Z i cover.hasLetterOrder two three origin part inside
          (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card L * 2^n) ∧
          (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o b (G.origin c) (idx c)) ∧
          (∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o b (G.origin c) (idx c)) ∧
          (∀ c, G.palette c = occupiedFeedbackPalette U V Z i (room c)) ∧
          ((1 ≤ i.val → V.carriedByRooms window (fun c ↦ U.occupiedLetters (room c))) →
           (2 ≤ i.val → Z.carriedByRooms window (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
           RegisteredGridSpectrum.roomPaletteBound site phase wave G cover) := by
  intro C b receipt installed
  obtain ⟨cover,src,bodyEq,letters,amount,charged⟩ :=
    registered_cover_at_allowance site phase wave U old cost.primaryCount
      (add_nonneg P.beta_pos.le P.eta_pos.le) many loss
  have fits := registered_width_cover site.positive site.small (blockExponent_pos stage) P.beta_pos
  refine ⟨cover,src,bodyEq,letters,amount,charged,fits.1,fits.2,?_⟩
  intro o
  obtain ⟨box,enough⟩ := exists_gridStencil_truncation site.atlas site.center site.scale o b
  refine ⟨box,enough,?_⟩
  intro cuts part origin idx room window
  have carry (a : L) : tsupport (site.atlas.part a) ⊆ site.window a :=
    (registered_part_carried site.atlas chart charted a).trans ((covering a).trans interior_subset)
  have spec := physicalGridPartition_spec site.atlas site.center site.scale o b box enough
  have inside (c : ↥cuts) : tsupport (part c) ⊆ (installed.chart (origin c)).source :=
    (spec.2.2.2 c).trans ((carry (origin c)).trans (site.inside (origin c)))
  have sub (c : ↥cuts) : room c ⊆ window c := by
    intro p hp
    have mem : p ∈ (site.chart (origin c)).symm ''
        physicalGridSourceBody site.atlas site.center site.scale o b (origin c) (idx c) := by
      rw [physicalGridSourceBody_inverse_image site o b (origin c) (idx c)]
      exact hp
    obtain ⟨z,hz,rfl⟩ := mem
    exact ⟨z,Or.inl ((nativeGridPaletteWindow_spec site o b (origin c) (idx c)).2.2 hz),rfl⟩
  refine ⟨inside,sub,?_⟩
  intro V Z i two three G
  have pal := RegisteredGridSpectrum.on_rooms_spec installed U V Z i cover.hasLetterOrder two three origin part inside
  refine ⟨spec.2.2.1,fun _ ↦ rfl,fun _ ↦ rfl,fun c ↦ (pal.2.2 c).2,?_⟩
  intro second third
  have source (c : ↥cuts) : G.palette c ⊆ occupiedFeedbackPalette U V Z i (room c) := by
    have eq : G.palette c = occupiedFeedbackPalette U V Z i (room c) := (pal.2.2 c).2
    exact fun _ hl ↦ eq ▸ hl
  refine RegisteredGridSpectrum.roomPaletteBound_of_supports site phase wave G cover room window window
    second third source ?_
  intro x B
  let rad := (2*((n:ℝ)+1))*(b:ℝ)
  have collar : 2*materialGridRadius n b ≤ site.atlas.radius := paid.2.2.2.1
  have leg : ∀ c, ∀ p ∈ room c, ∀ y ∈ window c, RegisteredMeshLeg site rad p y := by
    intro c p hp
    have active : (tsupport (physicalGridMask site.atlas site.center site.scale o b (origin c) (idx c))).Nonempty :=
      ⟨p,hp⟩
    exact registered_harmonic_grid_leg site carry o b (origin c) (idx c) collar active p (sub c hp)
  have anchor : ∀ p ∈ ({x} : Set M), RegisteredMeshPath site rad 0 p x := by
    intro p hp
    exact (Set.mem_singleton_iff.mp hp : p = x)
  have direct : ∀ p ∈ B, RegisteredMeshPath site rad 1 p x :=
    registered_mesh_path_pullback (room:=room) (window:=room)
      (fun c p hp y hy ↦ leg c p hp y (sub c hy)) anchor
  let A := returnSourceRegion room window (returnSourceRegion room window B)
  have reach : ∀ p ∈ A, RegisteredMeshPath site rad 3 p x :=
    registered_mesh_path_pullback leg (registered_mesh_path_pullback leg direct)
  have spread := E₀.registered_mesh_spread R P paid w bumps hw wide fine step spacing
    (k:=3) (by decide) reach
  obtain ⟨K,cap,modes,_⟩ := receipt A (fun a ↦ site.chart a x)
    (fun l p hp live ↦ (spread l p hp live).2.2)
  rw [amount,charged]
  exact (show ((U.occupiedModes A).card:ℝ) ≤ (K:ℝ) by exact_mod_cast modes).trans cap

#print axioms ReachedGaussianPartition.registered_common_mixed_palette

end SharpPrimaryJoin
end RegisteredForwardGrid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
