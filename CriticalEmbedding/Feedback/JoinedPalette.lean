import CriticalEmbedding.Feedback.BandCardinality
import CriticalEmbedding.Feedback.OriginalRegisterReading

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredPalettePriceRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M


local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)

section RegisteredPaletteJoin
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare Model} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)


/-- The original mesh allowance bounds the coarse width and hence both
widths. The integer box also covers the three owner displacements. -/
theorem registered_paid_palette_scale (site : Site)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (np : 0<n)
    {spectral detPrice : Pos}
    (funded : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (w : Pos)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128) :
    let box := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    12 ≤ box ∧ Real.sqrt (site.amplitude^(blockExponent stage)) ≤ (w:ℝ) ∧
      ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
        Real.sqrt (site.amplitude^y) ≤ (w:ℝ) := by
  intro box
  let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
  have pre := registered_atlas_mesh_price_spec site.atlas geo
  have four : 4 ≤ registeredAtlasMeshPrice site.atlas geo := by
    have dim : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from np)
    have unit : (4:ℝ) ≤ 2*((n:ℝ)+1) := by linarith only [dim]
    have cap := (unit.trans (le_mul_of_one_le_left (by positivity) pre.1)).trans pre.2.1
    exact_mod_cast cap
  have twelve : 12 ≤ box := Nat.mul_le_mul_left 3 four
  let width := Real.sqrt (site.amplitude^(blockExponent stage))
  let cmp := original_charged_chart_displacement_near site.atlas geo
  let A := cmp.choose_spec.2.choose
  have enough : A*((2*((n:ℝ)+1))*width) ≤ 4*(w:ℝ) := by
    rw [hw]
    exact funded.2.2.1
  have dim : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from np)
  have unit : (4:ℝ) ≤ 2*((n:ℝ)+1) := by linarith only [dim]
  have bound : 4*width ≤ 4*(w:ℝ) :=
    (mul_le_mul_of_nonneg_right unit (Real.sqrt_nonneg _)).trans
      ((le_mul_of_one_le_left (by dsimp only [width]; positivity) pre.1).trans enough)
  have fits : width ≤ (w:ℝ) := by linarith only [bound]
  exact ⟨twelve,fits,fun y hy =>
    (funded.2.2.2.2.1 y hy).trans fits⟩

/-- A single grid for the two paid bands. The enumeration may be the
one already bearing the radial tickets. Both position supports stay in
the same buffered source body after the change of count allowance. -/
theorem ReachedGaussianPartition.registered_joined_native_palette [DecidableEq L]
    (order p m J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (nPos : 0<n) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos) (pre : ℝ)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (bumps:E₀.PhysicalBumps R w)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀t i a,E₀.admitsBand R order par (x t) site.amplitude i a)
    (atoms:∀t:Fin 2,∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i (step t)))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀t i l,(atoms t i l).count≤angles) (other:Letter→M→ℝ) (later:Letter→ℝ)
    {spectral detPrice : Pos}
    (funded : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*par.β)
    (chart : L → M)
    (charted : ∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (chart a))
    (covering : ∀ a, originalCutoffBody site.atlas chart a ⊆ interior (site.window a))
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let cap := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let depth := nativeGridFeedbackDepth n stage
    let N := quarticFeedbackOrder m depth
    let d:=fun t:Fin 2=>(⟨Real.sqrt (site.amplitude^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let prim:=fun t i=>E₀.chargedGridPrimary R order p C par (band t) i (d t) (step t)
    let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let windows : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let cost := registeredFirstMovement (registeredPhysicalAtoms windows stage m
      (registeredCoarseCount n cap M L sheets) angles det dv power pre mass material tariff.toNNReal value.toNNReal)
    let W := registered_band_weight U
    let I := Σ t : Fin 2, Fin (U t).weight.count
    let read : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
    let geometry := fun t => E₀.chargedGridPhaseData R order (step t) (d t) (atoms t)
    let picked := fun a => geometry (read a).1 (read a).2
    let room := fun t => E₀.chargedGridRoom R order (step t) (atoms t)
    let rooms := fun a => room (read a).1 (read a).2
    let high := fun l : Fin W.weight.count => decide (x (read l).1 ≠ blockExponent stage)
    let wave := chargedWavelengthRegister (fun l => if high l then
      site.amplitude^(blockExponent stage+2*par.β) else site.amplitude^(blockExponent stage)) later
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    W.weight.field = (U 0).weight.field + (U 1).weight.field ∧
    (∀ l, W.weight.wavelength l = wave (Sum.inl l.val) ∧
       wave (Sum.inl l.val) = site.amplitude^(x (read l).1)) ∧
    (∃ (src : Fin W.weight.count → FixedGaussianMaterial site)
       (old : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other) wave) W),
       old.countRate = 2*count.coefficient ∧ old.loss = count.loss*⟨par.β,par.beta_pos.le⟩ ∧
       E₀.ChargedBufferedLayout R old src picked rooms) ∧
    ∀ src : Fin W.weight.count → FixedGaussianMaterial site,
      let phase := chargedPhaseRegister src other
      let installed := site.withMaterialPhases phase wave
      ∀ old : MixedPrimaryCover installed W,
        old.countRate = 2*count.coefficient → old.loss = count.loss*⟨par.β,par.beta_pos.le⟩ →
        E₀.ChargedBufferedLayout R old src picked rooms →
        (∀ (φ : Letter → Model → ℝ) (waves:Letter→ℝ) (e:OpenPartialHomeomorph M Model) (z u v:Model),
          W.observedGram W φ waves e z u v = ∑ t, ∑ i, ∑ l, (atoms t i l).diagonal (prim t i l) e z u v) ∧
        (∀ j : Fin 3,
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          installed.observedVelocityWindow W o (quarticFeedbackSourceOrder m depth j) v cost.primary (par.β+par.η) 0 z) ∧
        ∃ cover : MixedPrimaryCover installed W,
          E₀.ChargedBufferedLayout R cover src picked rooms ∧
          (∀ l, tsupport (W.weight.realField l) ∪ tsupport (W.weight.imagField l) ⊆
            tsupport (E₀.amplitude R (rooms l))) ∧
          cover.source = old.source ∧ cover.body = old.body ∧ cover.primary = old.primary ∧
          cover.countRate = cost.primaryCount.coefficient ∧
          (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
          (b:ℝ) ≤ 1 ∧
          (∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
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
              let G := RegisteredGridSpectrum.on_rooms installed W V Z i cover.hasLetterOrder two three origin part inside
              (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card L * 2^n) ∧
              (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o b (G.origin c) (idx c)) ∧
              (∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o b (G.origin c) (idx c)) ∧
              (∀ c, G.palette c = occupiedFeedbackPalette W V Z i (room c)) ∧
              (∀ (v : Fin G.count → ℝ) (mean : QuarticMeanField n M)
                  (modes : Fin G.count → QuarticModeField n M),
                (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
                  let c := mixedGridCell G.labels a
                  RegisteredCutoffMode (installed.chart (origin c))
                    (nativeGridCenter (o (origin c)) b (idx c)) (materialGridRadius n b) (modes a)) →
                (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
                  tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
                    room (mixedGridCell G.labels a)) →
                let out : Weight := ⟨QuarticWeight.fromComponents v mean modes,mixedGridLabel G.labels⟩
                out.hasLetterOrder (i.val+2) ∧
                out.carriedByRooms window (fun c => occupiedFeedbackPalette W V Z i (room c))) ∧
              ((1 ≤ i.val → V.carriedByRooms window (fun c ↦ W.occupiedLetters (room c))) →
               (2 ≤ i.val → Z.carriedByRooms window (fun c ↦ W.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
               RegisteredGridSpectrum.roomPaletteBound site phase wave G cover ∧
               ∀ (δ A : ℝ), 1 ≤ A → ChargedAtlasComparisonNear site.atlas windows δ A →
               ∀ big : Pos, (big:ℝ) = (4*((n:ℝ)+1)*(1+A*(A*2+2)))*(b:ℝ) →
               let reach := ((n:ℝ)+1)*(b:ℝ)
               (site.scale:ℝ)*(A*(2*reach)+2*reach) ≤ δ →
               ∀ a : Fin G.count,
                 let c := mixedGridCell G.labels a
                 let word := mixedGridLabel G.labels a
                 let z := nativeGridCenter (o (origin c)) b (idx c)
                 let shifted := fun _ : L => z
                 let zero := fun _ : Fin n => (0:ℤ)
                 let O := nativeGridPaletteWindow installed shifted big (origin c) zero
                 nativeGridCenter (shifted (origin c)) big zero = z ∧
                 (physicalGridSourceBody site.atlas site.center site.scale shifted big (origin c) zero).Nonempty ∧
                 word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed W cover (origin c) O) (i.val+2) ∧
                 ∀ l : Fin W.weight.count, Sum.inl l.val ∈ word.support →
                   ∃ y ∈ O, (site.chart (origin c)).symm y ∈
                     (site.chart (cover.source l)).symm '' cover.body l) := by

  classical
  intro cap depth N d prim U mass material tariff count windows cost W I read geometry picked room rooms high wave b
  obtain ⟨twelve,coarse,fits⟩ := registered_paid_palette_scale site par nPos funded w hw
  have within (t:Fin 2) := fits (x t) (band t)
  have waves (l : Fin W.weight.count) :
      W.weight.wavelength l = wave (Sum.inl l.val) ∧
        wave (Sum.inl l.val) = site.amplitude^(x (read l).1) := by
    have expEq : (if high l then site.amplitude^(blockExponent stage+2*par.β)
        else site.amplitude^(blockExponent stage)) = site.amplitude^(x (read l).1) := by
      by_cases h : x (read l).1 = blockExponent stage
      · simp [high,h]
      · have second := (band (read l).1).resolve_left h
        have hf : high l = true := decide_eq_true h
        rw [if_pos hf,second]
    have matchWave : wave (Sum.inl l.val) = site.amplitude^(x (read l).1) := by
      simp only [wave,chargedWavelengthRegister,dif_pos l.isLt,expEq]
    have sq : (d (read l).1:ℝ)^2 = site.amplitude^(x (read l).1) :=
      Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)
    exact ⟨sq.trans matchWave.symm,matchWave⟩
  refine ⟨registered_band_weight_field U,waves,?_,?_⟩
  · have selected (t:Fin 2) := E₀.registered_one_band_velocity R order p N J sheets angles C par
      (band t) site.small (step t) (spacing t) w (within t) bumps site.smallScale sheetBound cut rate value
      positive early (admitted t) (atoms t) (angleBound t) other later fees μcap sheetCap lawBound sheetMass paid
    let prior := fun t => (selected t).choose
    let Q := fun t => (selected t).choose_spec.choose
    have both (t:Fin 2) := (selected t).choose_spec.choose_spec
    let src := fun l : Fin W.weight.count => prior (read l).1 (read l).2
    obtain ⟨old,_,_,amount,loss,layout⟩ := registered_band_cover R E₀ U prior geometry room
      (fun t => chargedPhaseRegister (prior t) other)
      (fun t => chargedWaveRegister (U t).weight.count (d t) later) Q
      count.coefficient (count.loss*⟨par.β,par.beta_pos.le⟩)
      (fun t => ⟨(both t).1,(both t).2.1,(both t).2.2.1⟩)
      (chargedPhaseRegister src other) wave
    exact ⟨src,old,amount,loss,layout⟩
  intro src phase installed old amount loss layout
  obtain ⟨diagonal,bill,velocity⟩ := E₀.registered_two_band_at_native_price R order p m J sheets angles
    C par nPos cap det dv power pre x band step spacing w within bumps site.smallScale sheetBound
    cut rate value positive early admitted atoms angleBound other later fees μcap sheetCap lawBound
    sheetMass paid src wave old layout.1 (fun l => (waves l).1)
  obtain ⟨many,charged⟩ := bill amount loss
  refine ⟨diagonal,velocity,?_⟩
  let fineStep : Pos := ⟨Real.sqrt site.δ*site.amplitude^par.β,
    mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)) (Real.rpow_pos_of_pos site.positive _)⟩
  have receipt (B : Set M) (center : L → X)
      (spread : ∀ i : ↥E₀.labels, ∀ v ∈ B, v ∈ tsupport (E₀.amplitude R i) →
        dist (center (owner i.val)) (site.chart (owner i.val) v) ≤
          (fineStep:ℝ)*((cap:ℝ)*site.amplitude^(-(par.β+par.β)))) :
      ∃ K : ℕ, (K:ℝ) ≤ (cost.primaryCount.coefficient:ℝ)*
          site.amplitude^(-((cost.primaryCount.loss:ℝ)*(par.β+par.η))) ∧
        (W.occupiedModes B).card ≤ K ∧ (W.occupiedLetters B).card ≤ K := by
    have tight (i : ↥E₀.labels) (v : M) (hv : v ∈ B) (hit : v ∈ tsupport (E₀.amplitude R i)) :=
      (spread i v hv hit).trans_eq
        (registered_site_step_mul_scaled_return par site fine fineStep rfl (cap:ℝ))
    exact E₀.registered_merged_lattice_price R order p sheets angles C par x band step spacing w bumps
      sheetBound admitted atoms angleBound nPos cap (le_trans (by decide : 1≤12) twelve)
      dv power B center tight (fun i v hv hit => (tight i v hv hit).trans
        (mul_le_mul_of_nonneg_left coarse (Nat.cast_nonneg _)))
  obtain ⟨cover,srcEq,bodyEq,primaryEq,price,paidLoss,small,covered,grid⟩ :=
    E₀.registered_common_mixed_palette R par funded w bumps hw wide fine fineStep rfl phase wave
      cost W old many charged chart charted covering receipt
  have buffer : E₀.ChargedBufferedLayout R cover src picked rooms := by
    constructor
    · intro l
      rw [srcEq,bodyEq]
      exact layout.1 l
    · intro l
      rw [bodyEq]
      exact layout.2 l
  refine ⟨cover,buffer,?_,srcEq,bodyEq,primaryEq,price,paidLoss,small,covered,?_⟩
  · intro l
    have contained := (buffer.2 l).2.2
    change (site.chart (src l).source).symm '' cover.body l ⊆ _ at contained
    rw [(buffer.1 l).2.1] at contained
    exact (union_subset (cover.realBody l) (cover.imagBody l)).trans contained
  intro o
  obtain ⟨box,enough,rest⟩ := grid o
  refine ⟨box,enough,?_⟩
  intro cuts part origin idx cells window
  obtain ⟨inside,sub,stages⟩ := rest
  refine ⟨inside,sub,?_⟩
  intro V Z i two three G
  obtain ⟨overlap,domain,mask,alphabet,charge⟩ := stages V Z i two three
  refine ⟨overlap,domain,mask,alphabet,?_,?_⟩
  · intro v mean modes single mixed out
    have placed := registered_split_mode_windows installed G o b idx funded.2.2.2.1
      (fun c _ hx => (domain c) ▸ hx) modes single mixed
    exact ⟨G.hasLetterOrder v mean modes,G.output_carried v mean modes window
      (fun c => occupiedFeedbackPalette W V Z i (cells c)) (fun c => fun _ hx => (alphabet c) ▸ hx) placed.2.1⟩
  · intro second third
    refine ⟨charge second third,?_⟩
    intro δ A one compare big scale reach collar a c word z shifted zero O
    have carry (j : L) : tsupport (site.atlas.part j) ⊆ site.window j :=
      (registered_part_carried site.atlas chart charted j).trans ((covering j).trans interior_subset)
    have roomFit : 4*(reach+A*(A*(2*reach)+2*reach)) ≤ (big:ℝ) := by
      rw [scale]
      dsimp only [reach]
      exact le_of_eq (by ring)
    have selected : word ∈ selectedReturnWordSet (G.palette c) (i.val+2)
        (G.body c) (installed.forcing W V Z i (G.origin c)) :=
      (mixedGridIndex G.labels a).2.property
    rw [alphabet c,domain c] at selected
    exact registered_selected_word_window installed W V Z cover (fun _ => rfl)
      carry o b origin idx funded.2.2.2.1 δ A one compare big i c collar roomFit
      second third word selected

#print axioms registered_paid_palette_scale
#print axioms ReachedGaussianPartition.registered_joined_native_palette

set_option maxHeartbeats 110000000 in
/-- The corrected table uses the same coarse count for the three spectra.
The marked bodies are unchanged by the increased count rate. -/
theorem ReachedGaussianPartition.registered_actual_native_palette [DecidableEq L]
    (order p sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (angleBound:∀i l,(atoms i l).count≤angles)
    (other:Letter→M→ℝ) (later:Letter→ℝ)
    (m:ℕ) (nPos:0<n) (det:Fin 3→Pos) (dv:ℕ) (power:Pos) (pre:ℝ)
    (same : x = site.exponent)
    {spectral detPrice : Pos}
    (funded : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*par.β)
    (chart : L → M)
    (charted : ∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (chart a))
    (covering : ∀ a, originalCutoffBody site.atlas chart a ⊆ interior (site.window a))
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) :
    let cap := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let depth := nativeGridFeedbackDepth n stage
    let N := quarticFeedbackOrder m depth
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨2*Real.sqrt μcap,by positivity⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
      value (K/α)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    let windows : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let cost := registeredFirstMovement (registeredPhysicalAtoms windows stage m
      (registeredCoarseCount n cap M L sheets) angles det dv power pre mass material tariff.toNNReal value.toNNReal)
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let geo := E₀.chargedGridPhaseData R order step d atoms
    let groups := E₀.chargedGridRoom R order step atoms
    ∀ src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase := chargedPhaseRegister src other
      let installed := site.withMaterialPhases phase wave
      ∀ old:MixedPrimaryCover installed U, old.countRate=count.coefficient →
        old.loss=count.loss*⟨par.β,par.beta_pos.le⟩ →
        E₀.ChargedBufferedLayout R old src geo groups →
        (∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          installed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) par.β 0 z) →
        (∀ j : Fin 3,
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v cost.primary (par.β+par.η) 0 z) ∧
        ∃ cover : MixedPrimaryCover installed U,
          E₀.ChargedBufferedLayout R cover src geo groups ∧
          (∀ l,tsupport (U.weight.realField l) ∪ tsupport (U.weight.imagField l) ⊆
            tsupport (E₀.amplitude R (groups l))) ∧
          cover.source = old.source ∧ cover.body = old.body ∧ cover.primary = old.primary ∧
          cover.countRate = cost.primaryCount.coefficient ∧
          (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
          (b:ℝ) ≤ 1 ∧
          (∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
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
              (∀ (v : Fin G.count → ℝ) (mean : QuarticMeanField n M)
                  (modes : Fin G.count → QuarticModeField n M),
                (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
                  let c := mixedGridCell G.labels a
                  RegisteredCutoffMode (installed.chart (origin c))
                    (nativeGridCenter (o (origin c)) b (idx c)) (materialGridRadius n b) (modes a)) →
                (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
                  tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
                    room (mixedGridCell G.labels a)) →
                let out : Weight := ⟨QuarticWeight.fromComponents v mean modes,mixedGridLabel G.labels⟩
                out.hasLetterOrder (i.val+2) ∧
                out.carriedByRooms window (fun c => occupiedFeedbackPalette U V Z i (room c))) ∧
              ((1 ≤ i.val → V.carriedByRooms window (fun c ↦ U.occupiedLetters (room c))) →
               (2 ≤ i.val → Z.carriedByRooms window (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
               RegisteredGridSpectrum.roomPaletteBound site phase wave G cover) := by
  classical
  intro cap depth N d prim U mass material tariff count wave windows cost b geo groups
    src phase installed old amount spent layout speed
  have factor : 2*count.coefficient ≤ cost.primaryCount.coefficient :=
    registered_native_count_factor (M:=M) (L:=L) nPos cap sheets angles
  have loss : count.loss ≤ cost.primaryCount.loss := by
    change (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dv) (fun _ => power)
    exact le_add_of_nonneg_right (zero_le _)
  constructor
  · intro j y yb o z hz width
    let ledger := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth
    let k := quarticFeedbackSourceOrder m depth j
    have grade : k ≤ N := quarticFeedbackSourceOrder_le m depth j
    have fits := returnedVelocityAtlasBudget_covers site m depth j
    let rawFee := sampledPrimarySeedRate count (mass*material) tariff.toNNReal value.toNNReal ledger N
    have coeff : 2*rawFee.coefficient ≤ cost.primary.coefficient := by
      let unit := ledger*((mass*material)*tariff.toNNReal*(1+(2:ℝ≥0)^N*value.toNNReal))
      change 2*(count.coefficient*unit) ≤ cost.primaryCount.coefficient*unit
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right factor (zero_le _)
    have price : rawFee.loss ≤ cost.primary.loss := add_le_add loss (le_refl (N:ℝ≥0))
    obtain ⟨O,fee,op,mem,domain,table,paid⟩ := speed k grade ledger fits y yb o z hz
    refine ⟨O,fee,op,mem,domain,table,?_⟩
    exact (registered_pair_rate site.positive site.small par.beta_pos.le par.eta_pos.le coeff price
      paid paid).down paid.nonneg (le_add_of_nonneg_right paid.nonneg)
  obtain ⟨twelve,coarse,_⟩ := registered_paid_palette_scale site par nPos funded w hw
  have many : old.countRate ≤ cost.primaryCount.coefficient := by
    rw [amount]
    exact (le_mul_of_one_le_left (zero_le _) (by norm_num : (1:ℝ≥0) ≤ 2)).trans factor
  have charged : (old.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(par.β+par.η) := by
    rw [spent,NNReal.coe_mul]
    exact mul_le_mul (show (count.loss:ℝ) ≤ cost.primaryCount.loss from loss)
      (le_add_of_nonneg_right par.eta_pos.le) par.beta_pos.le cost.primaryCount.loss.property
  have spacing₀ : (step:ℝ) = Real.sqrt site.δ*site.amplitude^par.β := by
    rw [same] at spacing
    exact spacing
  have receipt (B : Set M) (center : L → X)
      (spread : ∀ i : ↥E₀.labels, ∀ v ∈ B, v ∈ tsupport (E₀.amplitude R i) →
        dist (center (owner i.val)) (site.chart (owner i.val) v) ≤
          (step:ℝ)*((cap:ℝ)*site.amplitude^(-(par.β+par.β)))) :
      ∃ K : ℕ, (K:ℝ) ≤ (cost.primaryCount.coefficient:ℝ)*
          site.amplitude^(-((cost.primaryCount.loss:ℝ)*(par.β+par.η))) ∧
        (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K := by
    have tight (i : ↥E₀.labels) (v : M) (hv : v ∈ B) (hit : v ∈ tsupport (E₀.amplitude R i)) :=
      (spread i v hv hit).trans_eq
        (registered_site_step_mul_scaled_return par site fine step spacing₀ (cap:ℝ))
    exact E₀.registered_actual_lattice_price R order p sheets angles C par band small step spacing w within bumps siteSmall
      sheetBound cut rate value positive early admitted atoms raw F grid gain ha right floor angleBound nPos cap (le_trans (by decide : 1≤12) twelve)
      dv power B center spread (fun i v hv hit => (tight i v hv hit).trans
        (mul_le_mul_of_nonneg_left coarse (Nat.cast_nonneg _)))
  obtain ⟨cover,srcEq,bodyEq,primaryEq,price,paidLoss,size,covered,rooms⟩ :=
    E₀.registered_common_mixed_palette R par funded w bumps hw wide fine step spacing₀ phase wave
      cost U old many charged chart charted covering receipt
  have buffer : E₀.ChargedBufferedLayout R cover src geo groups := by
    constructor
    · intro l
      rw [srcEq,bodyEq]
      exact layout.1 l
    · intro l
      rw [bodyEq]
      exact layout.2 l
  refine ⟨cover,buffer,?_,srcEq,bodyEq,primaryEq,price,paidLoss,size,covered,?_⟩
  · intro l
    have contained := (buffer.2 l).2.2
    change (site.chart (src l).source).symm '' cover.body l ⊆ _ at contained
    rw [(buffer.1 l).2.1] at contained
    exact (union_subset (cover.realBody l) (cover.imagBody l)).trans contained
  intro o
  obtain ⟨box,enough,rest⟩ := rooms o
  refine ⟨box,enough,?_⟩
  intro cuts part origin idx cells window
  obtain ⟨inside,sub,stages⟩ := rest
  refine ⟨inside,sub,?_⟩
  intro V Z i two three G
  obtain ⟨overlap,domain,mask,alphabet,charge⟩ := stages V Z i two three
  refine ⟨overlap,domain,mask,alphabet,?_,?_⟩
  · intro v mean modes single mixed out
    have placed := registered_split_mode_windows installed G o b idx funded.2.2.2.1
      (fun c _ hx => (domain c) ▸ hx) modes single mixed
    exact ⟨G.hasLetterOrder v mean modes,G.output_carried v mean modes window
      (fun c => occupiedFeedbackPalette U V Z i (cells c)) (fun c => fun _ hx => (alphabet c) ▸ hx) placed.2.1⟩
  · exact charge

#print axioms ReachedGaussianPartition.registered_actual_native_palette
end RegisteredPaletteJoin
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredSelectionRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M


local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)

section RegisteredTicketAccuracy
variable [DecidableEq L]

/-- A reference test on the selected packet gives an estimate for the
actual observer. Keep its signed multiplicities and both wavelength ratios. -/
theorem registered_ticket_frequency_receipt
    {Node : Type*} [Fintype Node] [DecidableEq Node]
    {site : Site} {U : Weight} (cover : MixedPrimaryCover site U)
    (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (ticket : Node ≃ Fin U.weight.count) (zone : Node → Finset Node)
    (o : L) (O : Set Model) (degree : ℕ) (limit : degree ≤ 4)
    (m : (ℕ⊕ℕ) →₀ ℤ) (mixed : 2 ≤ m.support.card)
    (admitted : m ∈ integerPrimaryWords (fourierCellPrimaryPalette site U cover o O) degree)
    (fine : Fin U.weight.count → Bool) (later : Letter → ℝ)
    (e β loss : ℝ) (bp : 0 ≤ β)
    (geometry : Fin U.weight.count → L × Model × StrongDual ℝ Model)
    (other : Letter → M → ℝ) (z : Model) (owner : Node → L)
    (field : Node → Node → StrongDual ℝ Model)
    (home : ∀ k, (geometry (ticket k)).1 = owner k) :
    let h := site.amplitude
    let J := fun a => fderiv ℝ (((site.chart (owner a)):M→Model) ∘ ((site.chart o).symm:Model→M)) z
    let ξ := chargedObservedFrequency site.chart geometry other (site.chart o) z
    let key := fun k : Node => (Sum.inl (ticket k).val : ℕ⊕ℕ)
    let hit := fun k : Node => ∃ y ∈ O, (site.chart o).symm y ∈
      (site.chart (cover.source (ticket k))).symm '' cover.body (ticket k)
    let wave := fun t : Bool => if t then h^(e+2*β) else h^e
    let waves := chargedWavelengthRegister (fun a => wave (fine a)) later
    let x := if ∃ l ∈ m.support, chargedBandAt fine l = true then e+2*β else e
    (∀ a k, hit a → hit k → k ∈ zone a ∧
      ‖(geometry (ticket k)).2.2.comp (J k) - (field a k).comp (J a)‖ ≤ h^loss/4) →
    ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Node,
      (some sg,letters) ∈ registeredClusterTests zone ∧
      let word := quarticOccurrenceWord sg letters
      let fast := decide (∃ k ∈ word.support, fine (ticket k) = true)
      word.support.image key = m.support ∧ (∀ k ∈ word.support, hit k) ∧
      wave fast = h^x ∧
      ∃ a ∈ word.support,
        let model := ∑ k ∈ word.support, ((word k:ℝ)*(wave fast/wave (fine (ticket k)))) • field a k
        let actual := ∑ l ∈ m.support, ((m l:ℝ)*(h^x/waves l)) • ξ l
        ‖model.comp (J a) - actual‖ ≤ h^loss ∧
        (2*h^loss ≤ ‖model.comp (J a)‖ → h^loss ≤ ‖actual‖) := by
  intro h J ξ key hit wave waves x pair
  obtain ⟨sg,letters,test,rows⟩ := registered_mixed_word_nodes cover named ticket zone o O degree limit m mixed
    admitted fine later h e β (fun a k ha hk => (pair a k ha hk).1)
  refine ⟨sg,letters,test,?_⟩
  intro word fast
  obtain ⟨same,live,chosen,transfer⟩ := rows
  change word.support.image key = m.support at same
  have active : word.support.Nonempty := by
    have pos : 0 < (word.support.image key).card := by rw [same]; omega
    obtain ⟨l,hl⟩ := Finset.card_pos.mp pos
    obtain ⟨a,ha,_⟩ := Finset.mem_image.mp hl
    exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := active
  refine ⟨same,live,chosen,a,ha,?_⟩
  intro model actual
  let ρ : Letter → StrongDual ℝ Model := fun l => match l with
    | .inl j => if hj : j < U.weight.count then field a (ticket.symm ⟨j,hj⟩) else 0
    | .inr _ => 0
  have read (k : Node) : ρ (key k) = field a k := by
    change (if hj : (ticket k).val < U.weight.count then
      field a (ticket.symm ⟨(ticket k).val,hj⟩) else 0) = field a k
    rw [dif_pos (ticket k).isLt]
    exact congrArg (field a) (ticket.symm_apply_apply k)
  have eq : model = ∑ l ∈ m.support, ((m l:ℝ)*(h^x/waves l)) • ρ l := by
    refine Eq.trans ?_ (transfer ρ)
    change (∑ k ∈ word.support, ((word k:ℝ)*(wave fast/wave (fine (ticket k)))) • field a k) =
      ∑ k ∈ word.support, ((word k:ℝ)*(wave fast/wave (fine (ticket k)))) • ρ (key k)
    exact Finset.sum_congr rfl (fun k _ => by rw [read])
  have nn := (Real.rpow_pos_of_pos site.positive loss).le
  have per (l : Fin U.weight.count) (_ : Sum.inl l.val ∈ m.support)
      (seen : ∃ y ∈ O, (site.chart o).symm y ∈ (site.chart (cover.source l)).symm '' cover.body l) :
      ‖(geometry l).2.2.comp (fderiv ℝ (((site.chart (geometry l).1):M→Model) ∘
          ((site.chart o).symm:Model→M)) z) - (ρ (Sum.inl l.val)).comp (J a)‖ ≤ h^loss/4 := by
    obtain ⟨k,rfl⟩ := ticket.surjective l
    rw [home k,show ρ (Sum.inl (ticket k).val) = field a k from read k]
    exact (pair a k (live a ha) seen).2
  have error : ‖model.comp (J a) - actual‖ ≤ h^loss := by
    rw [eq]
    have localBound := (registered_word_owner_frequency cover named o O degree m fine later
      (e:=e) site.positive site.small bp admitted geometry other z (J a) ρ (h^loss/4)
      (div_nonneg nn (by norm_num)) per).2
    exact localBound.trans (by
      have hdeg : (degree:ℝ) ≤ 4 := by exact_mod_cast limit
      have hn : 0 ≤ h^loss := nn
      nlinarith only [mul_le_mul_of_nonneg_right hdeg hn])
  refine ⟨error,?_⟩
  intro gap
  have tri := norm_add_le (model.comp (J a) - actual) actual
  rw [sub_add_cancel] at tri
  linarith only [error,gap,tri]

#print axioms registered_ticket_frequency_receipt
end RegisteredTicketAccuracy

section JoinedSelectionReading
open SignedPencils SignedPencils.P03 SignedPencils.P04
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}

local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))

variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}
variable (fullBank : cbk.Anchors δ₁ δpos δsmall)


set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 18000

/-- Use the original radial tickets for the price, the harmonic placements,
the active alphabet and the observed mixed test. The packet choice is made
once, after the same reference frequencies have been fixed. -/
theorem registered_joined_packet_selection [DecidableEq L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    (Rᵣ : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (Eᵣ : ReachedGaussianPartition Rᵣ)
    (trace : ∀ p, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (Rᵣ p) true)
    (order p N grade J sheets degree slots:ℕ) (C₀:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (widthEq:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (wide:∀i:↥Eᵣ.labels,16*(w:ℝ)≤Eᵣ.width i.val)
    (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds radius rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (A δ₀ fee : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ₀) (feeNN : 0 ≤ fee) (vNN : 0 ≤ value)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ₀ A)
    (hJ : 1 ≤ N)
    (joint : ∀ i : ↥Eᵣ.labels, ∀ T ⊆ (Rᵣ i.val).packet.window,
      (Rᵣ i.val).packet.JointCoefficientPrice N w T fee)
    (det : Fin 3 → Pos) (dv : ℕ) (power : Pos) (pre : ℝ)
    {spectral detPrice : Pos}
    (funded : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (siteFine : site.exponent = blockExponent stage + 2*par.β)
    (charted : ∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (chart a))
    (covering : ∀ a, originalCutoffBody site.atlas chart a ⊆ interior (site.window a))
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥Eᵣ.labels,(Eᵣ.gaussian Rᵣ order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥Eᵣ.labels) a,((Rᵣ i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥Eᵣ.labels) a j, j≤p→WeightedJetBound (J-j) w (Eᵣ.equation Rᵣ i).domain
      (fun z=>(w:ℝ)^j • (Eᵣ.sharedTargets Rᵣ order C₀ j).densityRead Rᵣ Eᵣ order j C₀ i a z) (fees j).2) :
    let cap := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let depth := nativeGridFeedbackDepth n stage
    let Hmax := quarticFeedbackOrder grade depth
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(Hmax+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (Hmax+1)*
      ((groundParameterMenu n rate value positive).positionPrice (Hmax+1):ℝ)
    let windows : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let cost := registeredFirstMovement (registeredPhysicalAtoms windows stage grade
      (registeredCoarseCount n cap M L sheets) slots det dv power pre mass material tariff.toNNReal value.toNNReal)
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let price := chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let bill := fee*price + value*price^3
    let priceOne : 1 ≤ price := (compact_material_native_transition_price site.atlas.chart
      site.atlas.smoothChart site.window (fun k => (site.closed k).isCompact) site.inside 2).choose_spec.1.trans
        (le_max_right _ _)
    let priceNN := zero_le_one.trans priceOne
    let billNN : 0 ≤ bill := add_nonneg (mul_nonneg feeNN priceNN) (mul_nonneg vNN (pow_nonneg priceNN 3))
    let entry := (registered_wide_word_entry par A δ₀ site.atlas.radius bill hA hδ
      site.atlas.radius_pos billNN).2.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let C₁ := A*factor
    let e := blockExponent stage
    let h₀ := site.amplitude
    let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let halo := span*h₀^(e/2-par.β)
    let big := factor*Real.sqrt (h₀^e)
    let d:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let center:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>owner a.2.1.val) center
      (fun a:Key=>(Rᵣ a.2.1.val).packet.window) halo
    let own := fun a : Key => owner a.2.1.val
    let ref := fun (a k : Key) => site.chart (own k) ((site.chart (own a)).symm (center a))
    let baseRadius := ((n:ℝ)+1)*Real.sqrt (h₀^e)
    let sheet := fun a : Key => (trace a.2.1.val).registered_sheet (anchors:=fullBank) a.2.2.1.1
    1 ≤ price ∧ 0 < entry ∧ entry ≤ 1 ∧ (h₀ ≤ entry →
    0 ≤ halo ∧ halo ≤ (w:ℝ) ∧ ∃ large : Pos, (large:ℝ) = big ∧
    (site.scale:ℝ)*(A*(2*baseRadius)+2*baseRadius) ≤ δ₀ ∧
    2*materialGridRadius n large ≤ site.atlas.radius ∧
    (site.scale:ℝ)*((2*(n+1:ℝ))*(large:ℝ)) ≤ δ₀ ∧ A*((2*(n+1:ℝ))*(large:ℝ)) ≤ 4*(w:ℝ) ∧
    ∃ coord : Key → Key → StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
    let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ Model)
    let chartRead := fun a k => if a=k then idv else
      if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ price then coord a k else idv
    let rf := fun a k => if ref a k ∈ (Rᵣ k.2.1.val).packet.window then
      fun t : radialMomentBody (arity k.2.1) =>
        chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
      else fun _ => 0
    ∀ (packets:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots)
      (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
      let index:=fun (t:Fin 2) (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm
      let atoms:=fun t i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets t ⟨i,index t i l⟩)
      let prim:=fun t i=>Eᵣ.chargedGridPrimary Rᵣ order p C₀ par (band t) i (d t) (step t)
      let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
      let lay:=fun t:Fin 2=>Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))),
        Fin 1×Fin slots
      let room:=fun (t:Fin 2) (l:Fin (U t).weight.count)=>((Fintype.equivFin (lay t)).symm l).1.1
      let ticket:=fun a:Key=>Fintype.equivFin (lay a.1)
        ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩
      let geometry := fun t => Eᵣ.chargedGridPhaseData Rᵣ order (step t) (d t) (atoms t)
      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      let reach := fun t : Fin 2 => Real.sqrt (n:ℝ)*((d t:ℝ)*(2/h₀^par.β))
      let W := registered_band_weight U
      let I := Σ t : Fin 2, Fin (U t).weight.count
      let decode : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
      let picked := fun l : Fin W.weight.count => geometry (decode l).1 (decode l).2
      let rooms := fun l : Fin W.weight.count => room (decode l).1 (decode l).2
      let fine := fun l : Fin W.weight.count => decide (x (decode l).1 ≠ e)
      let waves := chargedWavelengthRegister (fun l => if fine l then h₀^(e+2*par.β) else h₀^e) later
      W.weight.field = (U 0).weight.field + (U 1).weight.field ∧
      (∀ l, W.label l = Finsupp.single (Sum.inl l.val) 1) ∧
      (∀ l, W.weight.wavelength l = waves (Sum.inl l.val) ∧
        waves (Sum.inl l.val) = site.amplitude^(x (decode l).1)) ∧
      ∃ number : Key ≃ Fin W.weight.count,
        (∀ a, decode (number a) = ⟨a.1,ticket a⟩) ∧
      ∃ src : Fin W.weight.count → FixedGaussianMaterial site,
        let phase := chargedPhaseRegister src other
        let installed := site.withMaterialPhases phase waves
        (∀ (φ : Letter → Model → ℝ) (waves:Letter→ℝ) (e:OpenPartialHomeomorph M Model) (z u v:Model),
          W.observedGram W φ waves e z u v = ∑ t, ∑ i, ∑ l, (atoms t i l).diagonal (prim t i l) e z u v) ∧
        (∀ j : Fin 3,
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          installed.observedVelocityWindow W o (quarticFeedbackSourceOrder grade depth j) v cost.primary (par.β+par.η) 0 z) ∧
        ∃ cover : MixedPrimaryCover installed W,
          Eᵣ.ChargedBufferedLayout Rᵣ cover src picked rooms ∧
          (∀ l, tsupport (W.weight.realField l) ∪ tsupport (W.weight.imagField l) ⊆
            tsupport (Eᵣ.amplitude Rᵣ (rooms l))) ∧
        (∀ l, ‖(picked l).2.2‖ ≤ value) ∧
        (∀ a : Key, rooms (number a) = a.2.1 ∧ (src (number a)).center = center a ∧
          cover.body (number a) ⊆ Metric.closedBall (center a) (reach a.1) ∧
          center a ∈ Metric.closedBall (Rᵣ a.2.1.val).center (Eᵣ.width a.2.1.val) ∧
          (picked (number a)).1 = own a) ∧
          cover.countRate = cost.primaryCount.coefficient ∧
          (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
          (b:ℝ) ≤ 1 ∧
          (∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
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
            (∀ c, ∀ p ∈ room c, ∀ y ∈ window c, RegisteredMeshLeg site ((2*((n:ℝ)+1))*(b:ℝ)) p y) ∧
            (∀ c,
              let B := returnSourceRegion room window (returnSourceRegion room window (room c))
              ∃ K : ℕ, (K:ℝ) ≤ (cost.primaryCount.coefficient:ℝ)*
                  site.amplitude^(-((cost.primaryCount.loss:ℝ)*(par.β+par.η))) ∧
                (W.occupiedModes B).card ≤ K ∧ (W.occupiedLetters B).card ≤ K) ∧
            ∀ (V Z : Weight) (i : Fin 3)
              (two : 1 ≤ i.val → V.hasLetterOrder 2) (three : 2 ≤ i.val → Z.hasLetterOrder 3),
              let G := RegisteredGridSpectrum.on_rooms installed W V Z i cover.hasLetterOrder two three origin part inside
              (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card L * 2^n) ∧
              (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o b (G.origin c) (idx c)) ∧
              (∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o b (G.origin c) (idx c)) ∧
              (∀ c, G.palette c = occupiedFeedbackPalette W V Z i (room c)) ∧
              (∀ (v : Fin G.count → ℝ) (mean : QuarticMeanField n M)
                  (modes : Fin G.count → QuarticModeField n M),
                (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
                  let c := mixedGridCell G.labels a
                  RegisteredCutoffMode (installed.chart (origin c))
                    (nativeGridCenter (o (origin c)) b (idx c)) (materialGridRadius n b) (modes a)) →
                (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
                  tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
                    room (mixedGridCell G.labels a)) →
                let out : Weight := ⟨QuarticWeight.fromComponents v mean modes,mixedGridLabel G.labels⟩
                out.hasLetterOrder (i.val+2) ∧
                out.carriedByRooms window (fun c => occupiedFeedbackPalette W V Z i (room c))) ∧
              ((1 ≤ i.val → V.carriedByRooms window (fun c ↦ W.occupiedLetters (room c))) →
               (2 ≤ i.val → Z.carriedByRooms window (fun c ↦ W.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
               RegisteredGridSpectrum.roomPaletteBound site phase waves G cover ∧
               ∀ a : Fin G.count,
                 let c := mixedGridCell G.labels a
                 let word := mixedGridLabel G.labels a
                 let z := nativeGridCenter (o (origin c)) b (idx c)
                 let shifted := fun _ : L => z
                 let zero := fun _ : Fin n => (0:ℤ)
                 let O := nativeGridPaletteWindow installed shifted large (origin c) zero
                 nativeGridCenter (shifted (origin c)) large zero = z ∧
                 (physicalGridSourceBody site.atlas site.center site.scale shifted large (origin c) zero).Nonempty ∧
                 word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed W cover (origin c) O) (i.val+2) ∧
                 (∀ l : Fin W.weight.count, Sum.inl l.val ∈ word.support →
                   ∃ y ∈ O, (site.chart (origin c)).symm y ∈
                     (site.chart (cover.source l)).symm '' cover.body l) ∧
                 (2 ≤ word.support.card →
                  let J₀ := fun a => fderiv ℝ (((site.chart (own a)):M→Model) ∘
                    ((site.chart (origin c)).symm:Model→M)) z
                  let ξ := chargedObservedFrequency site.chart picked other (site.chart (origin c)) z
                  let key := fun k : Key => (Sum.inl (number k).val : ℕ⊕ℕ)
                  let hit := fun k : Key => ∃ y ∈ O, (site.chart (origin c)).symm y ∈
                    (site.chart (cover.source (number k))).symm '' cover.body (number k)
                  let wave := fun t : Bool => if t then h₀^(e+2*par.β) else h₀^e
                  let y := if ∃ l ∈ word.support, chargedBandAt fine l = true then e+2*par.β else e
                  ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Key,
                    (some sg,letters) ∈ registeredClusterTests zone ∧
                    let u := quarticOccurrenceWord sg letters
                    let fast := decide (∃ k ∈ u.support, fine (number k) = true)
                    u.support.image key = word.support ∧ (∀ k ∈ u.support, hit k) ∧
                    wave fast = h₀^y ∧
                    ∃ a ∈ u.support,
                      let reference := ∑ k ∈ u.support,
                        ((u k:ℝ)*(wave fast/wave (fine (number k)))) • rf a k (draw k)
                      let actual := ∑ l ∈ word.support, ((word l:ℝ)*(h₀^y/waves l)) • ξ l
                      ‖reference.comp (J₀ a) - actual‖ ≤ h₀^par.detLoss ∧
                      (2*h₀^par.detLoss ≤ ‖reference.comp (J₀ a)‖ →
                        h₀^par.detLoss ≤ ‖actual‖)))) := by

  classical
  intro cap depth Hmax mass material tariff windows cost b
  intro price bill priceOne priceNN billNN entry factor C₁ e h₀ span halo big d Sites Key center zone own ref baseRadius sheet
  have carried (o : L) : tsupport (site.atlas.part o) ⊆ site.window o :=
    (registered_part_carried site.atlas chart charted o).trans ((covering o).trans interior_subset)
  have eight (i : ↥Eᵣ.labels) : 8*(w:ℝ) ≤ Eᵣ.width i.val := by
    linarith only [wide i,w.property]
  have within (t:Fin 2) :=
    (registered_paid_palette_scale site par pos funded w widthEq).2.2 (x t) (band t)
  obtain ⟨one,posEntry,entryOne,all⟩ := registered_joined_radial_window (fullBank:=fullBank)
    Rᵣ Eᵣ trace order p N sheets degree slots C₀ par x band step spacing w widthEq within bumps eight
    site.smallScale sheetBound cut rate value positive early admitted arity selected A δ₀ fee hA hδ feeNN vNN
    compare carried hJ joint
  refine ⟨one,posEntry,entryOne,?_⟩
  intro low
  obtain ⟨hp,hw,large,largeEq,path,fits,collar,mesh,coord,read⟩ := all low
  refine ⟨hp,hw,large,largeEq,path,fits,collar,mesh,coord,?_⟩
  intro idv chartRead rf packets other later index atoms prim U lay room ticket geometry draw reach
    W I decode picked rooms fine waves
  obtain ⟨sum,named,_,number,encoded,src,old,amount,loss,layout,frequency,nodes,pair⟩ :=
    read packets other later
  have angleBound (t:Fin 2) (i:↥Eᵣ.labels)
      (l:Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))) : (atoms t i l).count ≤ slots := le_rfl
  obtain ⟨_,waveEq,_,transfer⟩ := Eᵣ.registered_joined_native_palette Rᵣ order p grade J sheets slots C₀ par
    pos det dv power pre x band step spacing w bumps sheetBound cut rate value positive early admitted
    atoms angleBound other later funded widthEq wide siteFine chart charted covering fees μcap sheetCap
    lawBound sheetMass paid
  refine ⟨sum,named,waveEq,number,encoded,src,?_⟩
  intro phase installed
  obtain ⟨diagonal,velocity,cover,buffer,live,sourceEq,bodyEq,_,rateEq,paidLoss,small,covered,grid⟩ :=
    transfer src old amount loss layout
  refine ⟨diagonal,velocity,cover,buffer,live,frequency,?_,rateEq,paidLoss,small,covered,?_⟩
  · intro a
    rw [bodyEq]
    exact nodes a
  intro o
  obtain ⟨box,enough,rest⟩ := grid o
  refine ⟨box,enough,?_⟩
  intro cuts part origin idx cells window
  obtain ⟨inside,sub,stages⟩ := rest
  have leg (c:↥cuts) (p:M) (hp:p∈cells c) :
      ∀ y ∈ window c, RegisteredMeshLeg site ((2*((n:ℝ)+1))*(b:ℝ)) p y :=
    registered_harmonic_grid_leg site carried o b (origin c) (idx c) funded.2.2.2.1 ⟨p,hp⟩ p (sub c hp)
  refine ⟨inside,sub,leg,?_,?_⟩
  · exact Eᵣ.registered_joined_two_returns Rᵣ order p sheets slots C₀ par x band step spacing w bumps
      sheetBound admitted atoms angleBound pos dv power funded widthEq wide siteFine cells window window
      (fun c p hp y hy => leg c p hp y (sub c hy)) leg leg
  intro V Z i two three G
  obtain ⟨overlap,domain,mask,alphabet,placed,charge⟩ := stages V Z i two three
  refine ⟨overlap,domain,mask,alphabet,placed,?_⟩
  intro second third
  obtain ⟨limit,membership⟩ := charge second third
  refine ⟨limit,?_⟩
  intro a c word z shifted zero O
  obtain ⟨originEq,nonempty,member,hits⟩ := membership δ₀ A hA compare large largeEq path a
  refine ⟨originEq,nonempty,member,hits,?_⟩
  intro mixed
  have bound : i.val+2 ≤ 4 := by omega
  refine registered_ticket_frequency_receipt cover named number zone (origin c) O (i.val+2)
    bound word mixed member fine later e par.β par.detLoss par.beta_pos.le picked other z own
    (fun j k => rf j k (draw k)) (fun k => (nodes k).2.2.2.2) ?_
  intro j k hj hk
  change (∃ y ∈ O, (site.chart (origin c)).symm y ∈
    (site.chart (cover.source (number j))).symm '' cover.body (number j)) at hj
  change (∃ y ∈ O, (site.chart (origin c)).symm y ∈
    (site.chart (cover.source (number k))).symm '' cover.body (number k)) at hk
  rw [sourceEq,bodyEq] at hj hk
  have comparison := pair shifted (origin c) zero nonempty
  rw [show nativeGridCenter (shifted (origin c)) large zero = z from originEq] at comparison
  obtain ⟨withinZone,_,err⟩ := comparison j k hj hk
  exact ⟨withinZone,err⟩

#print axioms registered_joined_packet_selection
end JoinedSelectionReading
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
