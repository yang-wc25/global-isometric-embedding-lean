import CriticalEmbedding.Installation.TerminalPrepaidTemplateContext

/-!
# Stage 1b per-site builders on `PrepaidContext` (`siteSeed`..`sitePointSigns`)

Delegates `siteForcing` to the opaque zero-context `native_angular_menu_forcing` theorem in
`TerminalAngularEnergy`, eliminating all kernel unification over `PrepaidContext` + `hSp.choose_spec`.
-/

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500
set_option linter.unusedSectionVars false
set_option linter.defProp false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms MeasureTheory
open scoped Classical BigOperators ContDiff Topology Matrix.Norms.Elementwise InnerProductSpace TensorProduct Bundle MeasureTheory NNReal ENNReal Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation _root_.CriticalEmbedding.Endpoint
  CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
  NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
  CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
  GlobalEmbedding.Upgrade SignedPencilScratch CriticalEmbedding.ThirdBatch06 Module

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

namespace PrepaidContext

universe uM uIdx uX uTile

variable {n : ℕ} {M : Type uM} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]
  {Idx : Type uIdx} {X : Type uX} {S : Type} {k dim : ℕ} {Tile : Idx → Type uTile}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (ctx : PrepaidContext n M Idx X S k dim Tile)

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

attribute [local irreducible] nativeAngularColumn nativeAngularLocalMenu nativeAngularSlot nativeAngularMass
  compactMaterialHaar NativeAngularField.unitColumn nativeMeanGraphRead nativeMeanResponse
  PhysicalMeanMenu.fullMean PhysicalMeanMenu.intensity

/-- Stage-1b seed positive span. -/
def siteSeed (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :=
  letI : Nonempty (ctx.siteT site) := ctx.siteNonempty site
  letI : ∀ t : ctx.siteT site, (ctx.siteLaw site t).IsAddHaarMeasure := fun _ => ctx.haar _ _ _ _
  native_angular_columns_positive_span ctx.upd (ctx.onD ctx.hy) ctx.frame
    (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site)
    (fun _ => ctx.compactBody _ _ _ _) (fun _ => ctx.mass _ _ _ _)
    (ctx.siteG site atSite) (fun t => ctx.siteShift site t ctx.y) ctx.a
    (fun t => ctx.siteMaps site atSite t ctx.y (ctx.siteAtActive site atSite))
    (ctx.siteSigned site atSite)

/-- Stage-1b spatial menu patch. -/
def siteSpatial (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :=
  letI : Nonempty (ctx.siteT site) := ctx.siteNonempty site
  letI : ∀ t : ctx.siteT site, (ctx.siteLaw site t).IsAddHaarMeasure := fun _ => ctx.haar _ _ _ _
  native_angular_menu_spatial ctx.upd (ctx.siteActive site) (ctx.siteOpenActive site)
    (fun _ hx => ctx.onD hx.1.1) ctx.y (ctx.siteAtActive site atSite) ctx.frame
    (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site)
    (fun _ => ctx.compactBody _ _ _ _) (fun _ => ctx.mass _ _ _ _)
    (ctx.siteG site atSite) (ctx.siteShift site) ctx.a
    (ctx.siteSmooth site atSite) (ctx.siteMaps site atSite) (ctx.siteSigned site atSite) ctx.cRoom

/-- Stage-1b 1-node spatial window and opaque menus projection (zero 5-deep choose_spec). -/
def siteW (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) : Set Model :=
  letI : Nonempty (ctx.siteT site) := ctx.siteNonempty site
  letI : ∀ t : ctx.siteT site, (ctx.siteLaw site t).IsAddHaarMeasure := fun _ => ctx.haar _ _ _ _
  nativeAngularSpatialW ctx.upd (ctx.siteActive site) (ctx.siteOpenActive site)
    (fun _ hx => ctx.onD hx.1.1) ctx.y (ctx.siteAtActive site atSite) ctx.frame
    (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site)
    (fun _ => ctx.compactBody _ _ _ _) (fun _ => ctx.mass _ _ _ _)
    (ctx.siteG site atSite) (ctx.siteShift site) ctx.a
    (ctx.siteSmooth site atSite) (ctx.siteMaps site atSite) (ctx.siteSigned site atSite) ctx.cRoom

theorem siteMenus (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :
    letI : Nonempty (ctx.siteT site) := ctx.siteNonempty site
    letI : ∀ t : ctx.siteT site, (ctx.siteLaw site t).IsAddHaarMeasure := fun _ => ctx.haar _ _ _ _
    ∀ x ∈ ctx.siteW site atSite, ∃ hx : x ∈ ctx.siteActive site ∩ ctx.cRoom.domain,
      (∀ t, nativeAngularColumn ctx.upd (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site)
          (ctx.siteG site atSite) (ctx.siteShift site) ctx.a x t =
        (nativeAngularLocalMenu ctx.upd (ctx.siteActive site) (fun _ hx => ctx.onD hx.1.1) ctx.y
          (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site) (fun _ => ctx.compactBody _ _ _ _)
          (ctx.siteG site atSite) (ctx.siteShift site) ctx.a (ctx.siteMaps site atSite) ctx.cRoom ctx.modelRoom x hx t).column
          (nativeAngularSlot ctx.upd (ctx.siteActive site) (fun _ hx => ctx.onD hx.1.1) ctx.y
            (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site) (fun _ => ctx.compactBody _ _ _ _)
            (ctx.siteG site atSite) (ctx.siteShift site) ctx.a (ctx.siteMaps site atSite) ctx.cRoom ctx.modelRoom x hx t)) ∧
      (∀ t, nativeMeanGraphRead ctx.upd ctx.cRoom ctx.modelRoom x
          (nativeAngularColumn ctx.upd (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site)
            (ctx.siteG site atSite) (ctx.siteShift site) ctx.a x t) =
        ((ctx.cRoom.fiberEquiv x hx.2).symm.trans ctx.modelRoom)
          (ctx.upd.projectMean x (ctx.onD hx.1.1.1)
            (nativeAngularColumn ctx.upd (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site)
              (ctx.siteG site atSite) (ctx.siteShift site) ctx.a x t))) ∧
      NativeTaggedMeanMenu ctx.upd (ctx.onD hx.1.1.1) ((ctx.cRoom.fiberEquiv x hx.2).symm.trans ctx.modelRoom)
        (nativeAngularLocalMenu ctx.upd (ctx.siteActive site) (fun _ hx => ctx.onD hx.1.1) ctx.y
          (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site) (fun _ => ctx.compactBody _ _ _ _)
          (ctx.siteG site atSite) (ctx.siteShift site) ctx.a (ctx.siteMaps site atSite) ctx.cRoom ctx.modelRoom x hx)
        (nativeAngularSlot ctx.upd (ctx.siteActive site) (fun _ hx => ctx.onD hx.1.1) ctx.y
          (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site) (fun _ => ctx.compactBody _ _ _ _)
          (ctx.siteG site atSite) (ctx.siteShift site) ctx.a (ctx.siteMaps site atSite) ctx.cRoom ctx.modelRoom x hx) :=
  letI : Nonempty (ctx.siteT site) := ctx.siteNonempty site
  letI : ∀ t : ctx.siteT site, (ctx.siteLaw site t).IsAddHaarMeasure := fun _ => ctx.haar _ _ _ _
  nativeAngularSpatial_menus ctx.upd (ctx.siteActive site) (ctx.siteOpenActive site)
    (fun _ hx => ctx.onD hx.1.1) ctx.y (ctx.siteAtActive site atSite) ctx.frame
    (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site)
    (fun _ => ctx.compactBody _ _ _ _) (fun _ => ctx.mass _ _ _ _)
    (ctx.siteG site atSite) (ctx.siteShift site) ctx.a
    (ctx.siteSmooth site atSite) (ctx.siteMaps site atSite) (ctx.siteSigned site atSite) ctx.cRoom

/-- Stage-1b forcing & `NativeSiteForcing` assembly via the opaque zero-context `native_angular_menu_forcing`. -/
def siteForcing (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :=
  letI : Nonempty (ctx.siteT site) := ctx.siteNonempty site
  letI : ∀ t : ctx.siteT site, (ctx.siteLaw site t).IsAddHaarMeasure := fun _ => ctx.haar _ _ _ _
  native_angular_menu_forcing ctx.upd (ctx.siteActive site) (ctx.siteOpenActive site)
    (fun _ hx => ctx.onD hx.1.1) ctx.y (ctx.siteAtActive site atSite) ctx.frame
    (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site)
    (fun _ => ctx.compactBody _ _ _ _) (fun _ => ctx.mass _ _ _ _)
    (ctx.siteG site atSite) (ctx.siteShift site) ctx.a
    (ctx.siteSmooth site atSite) (ctx.siteMaps site atSite) (ctx.siteSigned site atSite) ctx.cRoom
    (ctx.amps site) (ctx.siteMaskReg site)

def siteRows (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :
    NativeSiteForcing ctx.upd (ctx.siteT site) ctx.y (ctx.amps site) :=
  (ctx.siteForcing site atSite).2.choose

theorem siteRows_window (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :
    (ctx.siteRows site atSite).window = ctx.siteW site atSite :=
  (ctx.siteForcing site atSite).2.choose_spec.1

theorem siteRows_column (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :
    (ctx.siteRows site atSite).column = nativeAngularColumn ctx.upd (ctx.siteDeg site)
      (ctx.siteBody site) (ctx.siteLaw site) (ctx.siteG site atSite) (ctx.siteShift site) ctx.a :=
  (ctx.siteForcing site atSite).2.choose_spec.2.1

theorem siteRows_intensity (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :
    (ctx.siteRows site atSite).intensity = nativeAngularIntensity ctx.upd ctx.cRoom ctx.modelRoom
      (nativeAngularColumn ctx.upd (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site)
        (ctx.siteG site atSite) (ctx.siteShift site) ctx.a) (ctx.amps site) :=
  (ctx.siteForcing site atSite).2.choose_spec.2.2

theorem siteInActive (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :
    (ctx.siteRows site atSite).window ⊆ ctx.siteActive site := fun _ hx =>
  letI : Nonempty (ctx.siteT site) := ctx.siteNonempty site
  letI : ∀ t : ctx.siteT site, (ctx.siteLaw site t).IsAddHaarMeasure := fun _ => ctx.haar _ _ _ _
  (nativeAngularSpatial_sub ctx.upd (ctx.siteActive site) (ctx.siteOpenActive site)
    (fun _ h => ctx.onD h.1.1) ctx.y (ctx.siteAtActive site atSite) ctx.frame
    (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site)
    (fun _ => ctx.compactBody _ _ _ _) (fun _ => ctx.mass _ _ _ _)
    (ctx.siteG site atSite) (ctx.siteShift site) ctx.a
    (ctx.siteSmooth site atSite) (ctx.siteMaps site atSite) (ctx.siteSigned site atSite) ctx.cRoom
    ((ctx.siteRows_window site atSite) ▸ hx)).1

theorem siteColEq (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site))
    (t : ctx.siteT site) (x : Model) :
    (ctx.siteRows site atSite).column x t =
      ∫ θ : ctx.siteBody site t, (ctx.siteG site atSite t).unitColumn (x, ctx.siteShift site t x + ctx.a • θ.val)
        ∂compactMaterialHaar (ctx.siteBody site t) (ctx.siteLaw site t) := by
  rw [ctx.siteRows_column site atSite]; unfold nativeAngularColumn; rfl

/-- Stage-1b compact affine ground materials. -/
def siteMaterials (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site))
    (K : Set Model) (ck : IsCompact K) (inK : K ⊆ (ctx.siteRows site atSite).window)
    (χ : Model → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ) (t : ctx.siteT site) :=
  letI : (ctx.siteLaw site t).IsAddHaarMeasure := ctx.haar _ _ _ _
  And.intro
    (native_compact_affine_ground_menu ctx.upd (ctx.siteG site atSite t) (ctx.siteBody site t)
      (ctx.compactBody _ _ _ _) (ctx.siteLaw site t) (ctx.siteActive site) (ctx.siteShift site t) ctx.a
      (ctx.siteSmooth site atSite t) (ctx.siteMaps site atSite t) K ck (inK.trans (ctx.siteInActive site atSite)) χ sc cc)
    (prepaid_site_materials_step ctx.upd (ctx.siteG site atSite t) (ctx.siteBody site t)
      (ctx.compactBody _ _ _ _) (ctx.siteLaw site t) (ctx.siteActive site) (ctx.siteShift site t) ctx.a
      (ctx.siteSmooth site atSite t) (ctx.siteMaps site atSite t) (fun x => (ctx.siteRows site atSite).column x t)
      (ctx.siteColEq site atSite t) K ck (inK.trans (ctx.siteInActive site atSite)) χ sc cc)

/-- Stage-1b centered Gaussian menu & fixed ground source placement. -/
def siteCentered (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site))
    (K : Set Model) (ck : IsCompact K) (inK : K ⊆ (ctx.siteRows site atSite).window)
    (χ : Model → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (one : ∀ u : Model, ‖u‖ < 1 → χ u = 1) (t : ctx.siteT site) :=
  letI : (ctx.siteLaw site t).IsAddHaarMeasure := ctx.haar _ _ _ _
  let menu := prepaid_site_centered_menu_step ctx.upd (ctx.siteG site atSite t) (ctx.siteBody site t)
    (ctx.compactBody _ _ _ _) (ctx.siteLaw site t) (ctx.siteActive site) (ctx.siteOpenActive site)
    (ctx.siteShift site t) ctx.a (ctx.siteSmooth site atSite t) (ctx.siteMaps site atSite t)
    K ck (inK.trans (ctx.siteInActive site atSite)) χ sc cc one
  let P := menu.choose
  let saved : tsupport P.cutoff ⊆ tsupport χ := by
    dsimp only [P]; rw [menu.choose_spec.2.1]
  let placed := fun (U : Set Model) (inside : U ⊆ ctx.ep.target) (tube : GaussianSourceTube K (tsupport χ) U)
      (maximal : ctx.ep ∈ maximalAtlas IM ∞ M) (x : Model) (hx : x ∈ K) (d : {b : ℝ // 0 < b})
      (ρ : ℝ) (hr : ρ ≠ 0) (small : |(d : ℝ) / ρ| ≤ tube.cap) (θ : ctx.siteBody site t) =>
    native_fixed_ground_source P ctx.ep maximal K U ck inside tube saved x hx d ρ hr small θ
  And.intro menu placed

/-- Stage-1b spectral marginal event on a site. -/
def siteSpectral (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site))
    (x : Model) (hx : x ∈ (ctx.siteRows site atSite).window) (t : ctx.siteT site) :=
  letI : (ctx.siteLaw site t).IsAddHaarMeasure := ctx.haar _ _ _ _
  let openAt := ctx.siteInActive site atSite hx
  let rad := ctx.facts.r ctx.index
  let below := (ctx.facts.windows ctx.index (ctx.siteLab site t)).2.2.1
  let original := native_original_physical_window_on_template ctx.upd ctx.jg ctx.gm ctx.gmPos ctx.coords
    (ctx.siteCenter site t) (ctx.siteCell site t) (ctx.facts.guards ctx.index (ctx.siteLab site t)).1
    (ctx.siteLaw site t) (ctx.siteBody site t) (ctx.siteProto site t) 1 rad below
    (Metric.ball (ctx.siteProto site t) rad) (ctx.templates.region site) (ctx.templates.info.2.2 site).1
    ((ctx.templates.info.2.2 site).2.2.2.2 t false) ctx.V ctx.openV ctx.onD ctx.liftY ctx.test ctx.rawOn
    ctx.onto ctx.undo x openAt.1.1 openAt.1.2
  let ν := compactMaterialHaar (ctx.siteBody site t) (ctx.siteLaw site t)
  let ratio := fun θ : ctx.siteBody site t =>
    let p := (x, ctx.siteShift site t x + ctx.a • θ.val)
    nativePhysicalRatio ctx.upd.stress (ctx.upd.metric x) ctx.coords (ctx.upd.row x) (fderiv ℝ ctx.upd.row x)
      (ctx.siteXi site t p) ((ctx.siteG site atSite t).right p) ((ctx.siteG site atSite t).left p) ((ctx.siteG site atSite t).hessian p)
  let cost := (ctx.siteCell site t).constant / ctx.a * (4 * (2 * ((ctx.siteCell site t).cutoff : ℝ) + 3))
  let event := show (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ν (spectralFailure ratio ε) ≤ ENNReal.ofReal (cost * ε)) ∧
      ∀ U : Set (ctx.siteBody site t), 0 < ν U →
        let margin := min 1 ((ν U).toReal / (2 * (cost + 1)))
        0 < margin ∧ margin ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ margin → ∃ θ ∈ U, SpectralSeparated (ratio θ) ε from by
    have hratio : ratio = fun θ : ctx.siteBody site t =>
        let p := (x, ctx.siteShift site t x + ctx.a • θ.val)
        nativePhysicalRatio ctx.jg (ctx.upd.metric x) ctx.coords (ctx.upd.row x) (fderiv ℝ ctx.upd.row x)
          (ctx.siteXi site t p) ((ctx.siteCell site t).right (ctx.siteInc site t p))
          ((ctx.siteCell site t).left (ctx.siteInc site t p)) ((ctx.siteCell site t).hessian (ctx.siteInc site t p)) := by
      funext θ
      dsimp only [ratio]
      rw [ctx.sameStress, ctx.siteG_right, ctx.siteG_left, ctx.siteG_hessian]
    rw [hratio]
    exact native_original_spectral_marginal (ctx.siteLaw site t) (ctx.siteBody site t) (ctx.compactBody _ _ _ _)
      original.2.2.2.2.2.2.1 (ctx.facts.guards ctx.index (ctx.siteLab site t)).2.2.2.le ctx.a ctx.ha (ctx.har.trans below)
  And.intro event (fun θ : ctx.siteBody site t =>
    (ctx.siteG site atSite t).physical (x, ctx.siteShift site t x + ctx.a • θ.val) (ctx.siteMaps site atSite t x openAt θ.property))

/-- Stage-1b radial quadrature and section inverse bound on a site. -/
def siteRadial (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site))
    (K : Set Model) (ck : IsCompact K) (fits : K ⊆ (ctx.siteRows site atSite).window) (t : ctx.siteT site) :=
  letI : (ctx.siteLaw site t).IsAddHaarMeasure := ctx.haar _ _ _ _
  let activeK := fits.trans (ctx.siteInActive site atSite)
  let rad := ctx.facts.r ctx.index
  let below := (ctx.facts.windows ctx.index (ctx.siteLab site t)).2.2.1
  let rawFit : IsCompact ((ctx.siteRawAt site t) '' K) := ck.image_of_continuousOn
    (((ctx.rawOn.fst.prodMk contDiffOn_const).prodMk ctx.rawOn.snd).continuousOn.mono (fun _ hx => (activeK hx).1.1))
  let worksAt (v) (hv : v ∈ (ctx.siteRawAt site t) '' K) :=
    show (ctx.siteCell site t).works ctx.jg ctx.gm ctx.coords (ctx.siteCenter site t) (ctx.siteLaw site t) (ctx.siteBody site t) v from by
      obtain ⟨x, hx, rfl⟩ := hv
      exact ((ctx.templates.info.2.2 site).2.2.2.2 t false (ctx.par x) (activeK hx).1.2).1
  let ontoAt (v) (hv : v ∈ (ctx.siteRawAt site t) '' K) := show Surjective v.2.1 from by
    obtain ⟨x, hx, rfl⟩ := hv; exact ctx.onto x (activeK hx).1.1
  let inverse := (ctx.siteCell site t).exists_uniform_mixedStressRangeSection_bound_on_tube
    ctx.jg ctx.gm ctx.coords (ctx.siteCenter site t) rawFit (ctx.compactBody _ _ _ _) worksAt
    (ctx.facts.guards ctx.index (ctx.siteLab site t)).2.1 ontoAt
    (show rad ∈ Icc (0 : ℝ) (ctx.siteCell site t).scale from ⟨ctx.ha.le.trans ctx.har, below⟩)
  let mapsAt (x : Model) (hx : x ∈ K) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) rad) (θ : ctx.siteZ site t) (hθ : θ ∈ ctx.siteBody site t) :
      (x, ctx.siteShift site t x + r • θ) ∈ (ctx.siteG site atSite t).guard := by
    let full := native_original_physical_window_on_template ctx.upd ctx.jg ctx.gm ctx.gmPos ctx.coords
      (ctx.siteCenter site t) (ctx.siteCell site t) (ctx.facts.guards ctx.index (ctx.siteLab site t)).1
      (ctx.siteLaw site t) (ctx.siteBody site t) (ctx.siteProto site t) 1 rad below
      (Metric.ball (ctx.siteProto site t) rad) (ctx.templates.region site) (ctx.templates.info.2.2 site).1
      ((ctx.templates.info.2.2 site).2.2.2.2 t false) ctx.V ctx.openV ctx.onD ctx.liftY ctx.test ctx.rawOn
      ctx.onto ctx.undo x (activeK hx).1.1 (activeK hx).1.2
    rcases hr.1.eq_or_lt with eq | pos
    · subst r; rw [zero_smul, add_zero, ctx.siteG_guard]; exact full.2.2.2.2.1
    · rw [ctx.siteG_guard]; exact full.2.2.2.2.2.2.2.2.1 x (activeK hx).1 r pos hr.2 hθ
  let receipt := prepaid_site_radial_receipt_step ctx.upd (ctx.siteG site atSite t) (ctx.siteBody site t)
    (ctx.compactBody _ _ _ _) (ctx.siteLaw site t) (ctx.siteShift site t) K ck
    ((ctx.siteSmooth site atSite t).continuousOn.mono activeK) rad ctx.a ctx.ha ctx.har mapsAt
    (fun x => (ctx.siteRows site atSite).column x t) (ctx.siteColEq site atSite t)
  And.intro receipt inverse

/-- Stage-1b point-sign recovery on a site. -/
theorem sitePointSigns (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site))
    (x : Model) (hx : x ∈ (ctx.siteRows site atSite).window) (inPad : ctx.par x ∈ ctx.ray.choose)
    (onPart : ctx.par x ∈ tsupport (ctx.templates.part site)) (v : (ctx.upd.row x).ker) (nv : (v : S) ≠ 0) :
    ∃ t : ctx.siteT site, ∀ θ : ctx.siteBody site t,
      0 < (ctx.siteG site atSite t).unitColumn (x, ctx.siteShift site t x + ctx.a • θ.val) v := by
  let siteMargin := native_prepaid_signed_kernel_margin Tile ctx.jg ctx.gm ctx.coords ctx.K ctx.C ctx.D₁ ctx.E₀
    ctx.μ ctx.L ctx.i₀ ctx.l₀ ctx.compact ctx.cn ctx.cd ctx.ce ctx.epos ctx.resc ctx.bought site
  obtain ⟨u, hu, _⟩ := ctx.undo x (ctx.siteInActive site atSite hx).1.1
  obtain ⟨t, found⟩ := siteMargin.choose_spec.2 (ctx.par x) inPad onPart (ctx.upd.row x) ⟨u, hu⟩ v.val nv v.property
  refine ⟨t, prepaid_site_point_sign_step ctx.upd ctx.sameStress (ctx.siteG site atSite)
    (ctx.siteShift site) ctx.a x v t (ctx.siteMaps site atSite t x (ctx.siteInActive site atSite hx)) (fun θ hθ => ?_)⟩
  have sight := (mul_nonneg siteMargin.choose_spec.1.le (norm_nonneg v.val)).trans_lt (found false ctx.a ctx.ha.le ctx.har θ hθ)
  change 0 < (1 : ℝ) * mixedStressCovector ctx.jg
    (ctx.siteXi site t (x, ctx.siteShift site t x + ctx.a • θ))
    (ctx.siteXi site t (x, ctx.siteShift site t x + ctx.a • θ)) v at sight
  simpa only [one_mul] using sight

end PrepaidContext

#print axioms PrepaidContext.siteSeed
#print axioms PrepaidContext.siteSpatial
#print axioms PrepaidContext.siteForcing
#print axioms PrepaidContext.sitePointSigns
#print axioms PrepaidContext.siteRadial

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
