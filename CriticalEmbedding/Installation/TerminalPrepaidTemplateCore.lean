import CriticalEmbedding.Installation.TerminalPrepaidActualHelpers

/-!
# Low-parameter `PrepaidContext` and modular Stage-1 builders for `TerminalPrepaidTemplateColumns`

Bundles the 35 fixed site/room parameters into one `PrepaidContext` structure and splits
`prepaidPerSite` into small standalone declarations (`siteG`, `siteSeed`, `siteSpatial`,
`siteForcing`, `siteMaterials`, `siteCentered`, `siteSpectral`, `siteRadial`, `sitePointSigns`)
so no single declaration triggers DAG-to-tree `let` expansion in Lean 4.35.
-/

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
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

universe uM uIdx uX uTile

/-- Bundled fixed inputs for the prepaid template-column stages (controls parameter explosion). -/
structure PrepaidContext
    (n : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [CompactSpace M]
    (Idx : Type uIdx) (X : Type uX) (S : Type) (k dim : ℕ) (Tile : Idx → Type uTile)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] where
  jg : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)
  gm : S ≃L[ℝ] StrongDual ℝ S
  gmPos : ∀ v : S, v ≠ 0 → 0 < gm v v
  coords : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)
  K : ∀ i, Tile i → Set X
  C : Idx → X → S →L[ℝ] CriticalEmbedding.E k
  D₁ : Idx → X → CriticalEmbedding.E n →L[ℝ] S →L[ℝ] CriticalEmbedding.E k
  E₀ : ∀ i l, (↥(K i l)) × S → ℝ
  μ : Idx → ℝ → X × S → ∀ d, Measure (NativeMarkSource 96 d)
  L : Idx → ℝ → X × S → ∀ d, Set (NativeMarkSource 96 d)
  i₀ : Idx
  l₀ : Tile i₀
  compact : IsCompact (K i₀ l₀)
  cn : ContinuousOn (C i₀) (K i₀ l₀)
  cd : ContinuousOn (D₁ i₀) (K i₀ l₀)
  ce : Continuous (E₀ i₀ l₀)
  epos : ∀ key v, v ≠ 0 → 0 < E₀ i₀ l₀ (key, v)
  resc : ∀ key v (r : ℝ), E₀ i₀ l₀ (key, r • v) = r * r * E₀ i₀ l₀ (key, v)
  bought : NativeSignedUnitCellBook jg gm coords
    (fun p : (Σ i : Idx, Tile i × Bool) => K p.1 p.2.1) (fun p => C p.1) (fun p => D₁ p.1) (fun p => E₀ p.1 p.2.1)
    (fun p => if p.2.2 then (-1 : ℝ) else 1)
    (fun p => μ p.1 (if p.2.2 then (-1 : ℝ) else 1)) (fun p => L p.1 (if p.2.2 then (-1 : ℝ) else 1))
  ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)
  F₀ : M → CriticalEmbedding.E (criticalDim n)
  amp : ℝ
  upd : NormalMeanChart (n := n) S k F₀ ep amp
  V : Set (CriticalEmbedding.E n)
  openV : IsOpen V
  onD : V ⊆ upd.domain
  liftY : CriticalEmbedding.E n → X
  test : CriticalEmbedding.E n → S →L[ℝ] CriticalEmbedding.E k
  rawOn : ContDiffOn ℝ ∞ (fun y : CriticalEmbedding.E n => (liftY y, (test y, fderiv ℝ test y))) V
  onto : ∀ y ∈ V, Surjective (test y)
  undo : ∀ y ∈ V, ∃ u : CriticalEmbedding.E k ≃L[ℝ] CriticalEmbedding.E k,
    (∀ v, upd.row y v = u (test y v)) ∧
    ∀ h v, v ∈ (test y).ker → fderiv ℝ upd.row y h v = u (fderiv ℝ test y h v)
  sameStress : upd.stress = jg
  haar : ∀ i s w d, (μ i s w d).IsAddHaarMeasure
  compactBody : ∀ i s w d, IsCompact (L i s w d)
  mass : ∀ i s w d, 0 < μ i s w d (L i s w d)
  y : CriticalEmbedding.E n
  hy : y ∈ V
  base : (liftY y, (test y, fderiv ℝ test y)) ∈ Prod.fst '' {q : (X × ((S →L[ℝ] CriticalEmbedding.E k) × (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] CriticalEmbedding.E k))) × S |
    ∃ h : q.1.1 ∈ K i₀ l₀, E₀ i₀ l₀ (⟨q.1.1, h⟩, q.2) = 1 ∧ q.1.2.1 q.2 = 0 ∧
      ‖q.1.2.1 - C i₀ q.1.1‖ ≤ min (Classical.choice bought).ρ (Classical.choice bought).δ / 2 ∧
      ‖q.1.2.2 - D₁ i₀ q.1.1‖ ≤ min (Classical.choice bought).ρ (Classical.choice bought).δ / 2}
  a : ℝ
  ha : 0 < a
  har : a ≤ (Classical.choice bought).r ⟨i₀, l₀, false⟩
  frame : (upd.row y).ker ≃L[ℝ] CriticalEmbedding.E dim

namespace PrepaidContext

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

def templates :=
  nativePairedMenu Tile ctx.jg ctx.gm ctx.coords ctx.K ctx.C ctx.D₁ ctx.E₀ ctx.μ ctx.L
    ctx.i₀ ctx.l₀ ctx.compact ctx.cn ctx.cd ctx.ce ctx.epos ctx.resc ctx.bought

def facts := Classical.choice ctx.bought
abbrev index : Σ i : Idx, Tile i × Bool := ⟨ctx.i₀, ctx.l₀, false⟩

def ray :=
  native_prepaid_signed_ray_collar Tile ctx.jg ctx.gm ctx.coords ctx.K ctx.C ctx.D₁ ctx.E₀ ctx.μ ctx.L
    ctx.i₀ ctx.l₀ ctx.compact ctx.cn ctx.cd ctx.ce ctx.epos ctx.resc ctx.bought

abbrev par : Model → X × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k)) :=
  fun x => (ctx.liftY x, (ctx.test x, fderiv ℝ ctx.test x))

abbrev selected := ctx.templates.part.exists_pos_of_mem ctx.base
abbrev primary := ctx.selected.choose
abbrev positive : Set Model := ctx.V ∩ ctx.par ⁻¹' {p | 0 < ctx.templates.part ctx.primary p}
abbrev den (x : Model) : ℝ := ∑ s : ↥ctx.templates.sites, (ctx.templates.part s (ctx.par x)) ^ 2
abbrev amps (s : ↥ctx.templates.sites) (x : Model) : ℝ := ctx.templates.part s (ctx.par x) / Real.sqrt (ctx.den x)

abbrev participants :=
  Finset.univ.filter (fun s : ↥ctx.templates.sites => ctx.par ctx.y ∈ tsupport (ctx.templates.part s))

abbrev off := Finset.univ \ ctx.participants

theorem posOpen : IsOpen ctx.positive :=
  ctx.rawOn.continuousOn.isOpen_inter_preimage ctx.openV
    (isOpen_lt continuous_const (ctx.templates.part ctx.primary).contMDiff.continuous)

theorem posCenter : ctx.y ∈ ctx.positive := ⟨ctx.hy, ctx.selected.choose_spec⟩

theorem denominator (x : Model) (hx : x ∈ ctx.positive) : 0 < ctx.den x :=
  (sq_pos_of_pos hx.2).trans_le
    (Finset.single_le_sum (s := Finset.univ) (f := fun s : ↥ctx.templates.sites => (ctx.templates.part s (ctx.par x)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ctx.primary))

theorem partition (x : Model) (hx : x ∈ ctx.positive) : (∑ s : ↥ctx.templates.sites, (ctx.amps s x) ^ 2) = 1 := by
  have hd := ctx.denominator x hx
  simp only [amps, div_pow, Real.sq_sqrt hd.le, ← Finset.sum_div]
  exact div_self hd.ne'

/-- Stage 1a: early raw radial quadrature per `(site, tag)`. -/
def earlyRaw (site : ↥ctx.templates.sites) (tag : ↥(ctx.templates.tags site)) :=
  let lab := ctx.templates.labelAt tag.val.val false
  let c := ctx.facts.cell ctx.index lab
  let center := ctx.facts.centers ctx.index lab.val
  let proto := (ctx.templates.anchor tag.val.val false).val.2
  let b := ctx.L ctx.i₀ 1 lab.val.val c.d
  let μ₀ := ctx.μ ctx.i₀ 1 lab.val.val c.d
  letI : μ₀.IsAddHaarMeasure := ctx.haar _ _ _ _
  let Par := X × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k))
  letI : ProperSpace Par := FiniteDimensional.proper ℝ Par
  let input := fun w : Par => ((w.1, proto), w.2)
  let padSite := ctx.ray.choose ∩ tsupport (ctx.templates.part site)
  let compactSite : IsCompact padSite := ctx.ray.choose_spec.1.inter_right (isClosed_tsupport _)
  let buffer := exists_compact_between compactSite (ctx.templates.info.2.2 site).1
    (fun _ hp => ctx.templates.info.1 site hp.2)
  let H := input '' buffer.choose
  let cH : IsCompact H := buffer.choose_spec.1.image ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  let actual (v) (hv : v ∈ H) := show c.works ctx.jg ctx.gm ctx.coords center μ₀ b v from by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ((ctx.templates.info.2.2 site).2.2.2.2 tag false w (buffer.choose_spec.2.2 hw)).1
  let maps (v) (hv : v ∈ H) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) c.scale) (θ) (hθ : θ ∈ b) :
      (v, c.sectionPoint v + r • θ) ∈ c.guard := by
    rcases hr.1.eq_or_lt with eq | pos
    · subst r; simpa only [zero_smul, add_zero] using (actual v hv).1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, sampling⟩ := actual v hv
      exact (sampling r pos hr.2).1 hθ
  let face := fun p => center.chart (1, c.angle p)
  let material := fun p => ((face p, (c.right p 0, c.right p 1)), ((c.left p 0, c.left p 1), c.hessian p))
  let smooth := (ctx.facts.guards ctx.index lab).2.1
  let reg : ContDiffOn ℝ ∞ material c.guard :=
    ((((ContinuousLinearEquiv.contDiff center.chart).comp_contDiffOn
        ((contDiffOn_const (c := (1 : ℝ))).prodMk smooth.2.2.2)).prodMk
      ((smooth.1 0).prodMk (smooth.1 1))).prodMk (((smooth.2.1 0).prodMk (smooth.2.1 1)).prodMk smooth.2.2.1))
  let priced := native_radial_column_quadrature material c.guard (ctx.facts.guards ctx.index lab).1 reg H cH b
    (ctx.compactBody _ _ _ _) μ₀ c.sectionPoint (fun v hv => (actual v hv).2.1.continuousAt.continuousWithinAt) c.scale maps
  let raw := fun (w : Par) (hw : w ∈ buffer.choose) => priced.choose_spec.2 (input w) ⟨w, hw, rfl⟩
  And.intro buffer (And.intro priced.choose_spec.1 raw)

-- Lightweight per-site accessors (1-line abbrevs, zero proof bloat)
abbrev siteT (site : ↥ctx.templates.sites) := ↥(ctx.templates.tags site)
abbrev siteLab (site : ↥ctx.templates.sites) (t : ctx.siteT site) := ctx.templates.labelAt t.val.val false
abbrev siteCell (site : ↥ctx.templates.sites) (t : ctx.siteT site) := ctx.facts.cell ctx.index (ctx.siteLab site t)
abbrev siteCenter (site : ↥ctx.templates.sites) (t : ctx.siteT site) := ctx.facts.centers ctx.index (ctx.siteLab site t).val
abbrev siteDeg (site : ↥ctx.templates.sites) (t : ctx.siteT site) := (ctx.siteCell site t).d
abbrev siteZ (site : ↥ctx.templates.sites) (t : ctx.siteT site) := NativeMarkSource 96 (ctx.siteDeg site t)
abbrev siteProto (site : ↥ctx.templates.sites) (t : ctx.siteT site) := (ctx.templates.anchor t.val.val false).val.2
abbrev siteRawAt (site : ↥ctx.templates.sites) (t : ctx.siteT site) (p : Model) :=
  ((ctx.liftY p, ctx.siteProto site t), (ctx.test p, fderiv ℝ ctx.test p))
abbrev siteInc (site : ↥ctx.templates.sites) (t : ctx.siteT site) (p : Model × ctx.siteZ site t) :=
  (ctx.siteRawAt site t p.1, p.2)
abbrev siteO (site : ↥ctx.templates.sites) : Set Model := ctx.V ∩ ctx.par ⁻¹' ctx.templates.region site
abbrev siteGuard (site : ↥ctx.templates.sites) (t : ctx.siteT site) : Set (Model × ctx.siteZ site t) :=
  (Prod.fst ⁻¹' ctx.siteO site) ∩ (ctx.siteInc site t ⁻¹' (ctx.siteCell site t).guard)
abbrev siteOffset (site : ↥ctx.templates.sites) (t : ctx.siteT site) :=
  (ctx.siteCell site t).sectionPoint (ctx.siteRawAt site t ctx.y)
abbrev siteXi (site : ↥ctx.templates.sites) (t : ctx.siteT site) (p : Model × ctx.siteZ site t) :=
  (ctx.siteCenter site t).chart (1, (ctx.siteCell site t).angle (ctx.siteInc site t p))
abbrev siteLaw (site : ↥ctx.templates.sites) (t : ctx.siteT site) :=
  ctx.μ ctx.i₀ 1 (ctx.siteLab site t).val.val (ctx.siteDeg site t)
abbrev siteBody (site : ↥ctx.templates.sites) (t : ctx.siteT site) :=
  ctx.L ctx.i₀ 1 (ctx.siteLab site t).val.val (ctx.siteDeg site t)
abbrev siteActive (site : ↥ctx.templates.sites) : Set Model :=
  ctx.siteO site ∩ ctx.par ⁻¹' {p | 0 < ctx.templates.part ctx.primary p}
abbrev siteShift (site : ↥ctx.templates.sites) (t : ctx.siteT site) (x : Model) :=
  (ctx.siteCell site t).sectionPoint (ctx.siteRawAt site t x)

theorem siteNonempty (site : ↥ctx.templates.sites) : Nonempty (ctx.siteT site) :=
  ⟨⟨(ctx.templates.info.2.2 site).2.2.1.choose, (ctx.templates.info.2.2 site).2.2.1.choose_spec⟩⟩

theorem siteOpenO (site : ↥ctx.templates.sites) : IsOpen (ctx.siteO site) :=
  ctx.rawOn.continuousOn.isOpen_inter_preimage ctx.openV (ctx.templates.info.2.2 site).1

theorem siteOpenActive (site : ↥ctx.templates.sites) : IsOpen (ctx.siteActive site) :=
  (ctx.rawOn.continuousOn.mono (show ctx.siteO site ⊆ ctx.V from inter_subset_left)).isOpen_inter_preimage
    (ctx.siteOpenO site) (isOpen_lt continuous_const (ctx.templates.part ctx.primary).contMDiff.continuous)

theorem siteAtActive (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) : ctx.y ∈ ctx.siteActive site :=
  ⟨⟨ctx.hy, ctx.templates.info.1 site atSite⟩, ctx.selected.choose_spec⟩

theorem siteNormalized (site : ↥ctx.templates.sites) (x : Model) (hx : x ∈ ctx.siteActive site) :
    (∑ s : ↥ctx.templates.sites, (ctx.amps s x) ^ 2) = 1 :=
  ctx.partition x ⟨hx.1.1, hx.2⟩

theorem siteMaskReg (site : ↥ctx.templates.sites) : ContDiffOn ℝ ∞ (ctx.amps site) (ctx.siteActive site) := by
  have inV : ctx.siteActive site ⊆ ctx.V := fun _ h => h.1.1
  have each (s : ↥ctx.templates.sites) : ContDiffOn ℝ ∞ (fun z => ctx.templates.part s (ctx.par z)) (ctx.siteActive site) :=
    (ctx.templates.part s).contMDiff.contDiff.comp_contDiffOn (ctx.rawOn.mono inV)
  have regDen : ContDiffOn ℝ ∞ ctx.den (ctx.siteActive site) := ContDiffOn.sum (fun s _ => (each s).pow 2)
  intro x hx
  have hd := ctx.denominator x ⟨hx.1.1, hx.2⟩
  exact (((each site).contDiffAt ((ctx.siteOpenActive site).mem_nhds hx)).div
    ((Real.contDiffAt_sqrt hd.ne').comp x (regDen.contDiffAt ((ctx.siteOpenActive site).mem_nhds hx)))
    (Real.sqrt_pos.mpr hd).ne').contDiffWithinAt

theorem siteCount (site : ↥ctx.templates.sites) :
    Fintype.card (ctx.siteT site) ≤ ∑ q : ↥ctx.templates.sites, (ctx.templates.tags q).card := by
  simpa only [Fintype.card_coe] using Finset.single_le_sum
    (s := Finset.univ) (f := fun q : ↥ctx.templates.sites => (ctx.templates.tags q).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ site)

/-- Opaque per-site angular field (1-node constant symbol for downstream theorems). -/
def siteG (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site))
    (t : ctx.siteT site) :
    NativeAngularField ctx.upd ctx.coords (fderiv ℝ ctx.upd.row) (ctx.siteXi site t) (ctx.y, ctx.siteOffset site t) :=
  let source := native_active_template_physical_family Tile ctx.jg ctx.gm ctx.gmPos ctx.coords ctx.K ctx.C ctx.D₁ ctx.E₀
    ctx.μ ctx.L ctx.i₀ ctx.l₀ ctx.compact ctx.cn ctx.cd ctx.ce ctx.epos ctx.resc ctx.bought
    ctx.upd ctx.V ctx.openV ctx.onD ctx.liftY ctx.test ctx.rawOn ctx.onto ctx.undo site t false ctx.y ctx.hy atSite
  let rawReg : ContDiffOn ℝ ∞ (ctx.siteRawAt site t) ctx.V :=
    (ctx.rawOn.fst.prodMk contDiffOn_const).prodMk ctx.rawOn.snd
  let track : ContDiffOn ℝ ∞ (ctx.siteInc site t) (ctx.siteGuard site t) :=
    (rawReg.comp contDiffOn_fst (fun _ hp => hp.1.1)).prodMk contDiffOn_snd
  let inside : MapsTo (ctx.siteInc site t) (ctx.siteGuard site t) (ctx.siteCell site t).guard := fun _ hp => hp.2
  let smooth := (ctx.facts.guards ctx.index (ctx.siteLab site t)).2.1
  { guard := ctx.siteGuard site t
    isOpen_guard := source.2.2.2.1
    anchor := source.2.2.2.2.1
    inDomain := fun _ hp => ctx.onD hp.1.1
    right := fun p => (ctx.siteCell site t).right (ctx.siteInc site t p)
    left := fun p => (ctx.siteCell site t).left (ctx.siteInc site t p)
    hessian := fun p => (ctx.siteCell site t).hessian (ctx.siteInc site t p)
    face := (ContinuousLinearEquiv.contDiff (ctx.siteCenter site t).chart).comp_contDiffOn
      ((contDiffOn_const (c := (1 : ℝ))).prodMk (smooth.2.2.2.comp track inside))
    smoothRight := fun j => (smooth.1 j).comp track inside
    smoothLeft := fun j => (smooth.2.1 j).comp track inside
    smoothHessian := smooth.2.2.1.comp track inside
    physical := fun p hp => by rw [ctx.sameStress]; exact (source.2.2.2.2.2.1 p hp).2 }

theorem siteG_guard (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) (t : ctx.siteT site) :
    (ctx.siteG site atSite t).guard = ctx.siteGuard site t := rfl

theorem siteSmooth (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) (t : ctx.siteT site) :
    ContDiffOn ℝ ∞ (ctx.siteShift site t) (ctx.siteActive site) :=
  (native_active_template_physical_family Tile ctx.jg ctx.gm ctx.gmPos ctx.coords ctx.K ctx.C ctx.D₁ ctx.E₀
    ctx.μ ctx.L ctx.i₀ ctx.l₀ ctx.compact ctx.cn ctx.cd ctx.ce ctx.epos ctx.resc ctx.bought
    ctx.upd ctx.V ctx.openV ctx.onD ctx.liftY ctx.test ctx.rawOn ctx.onto ctx.undo site t false ctx.y ctx.hy atSite).2.2.2.2.2.2.2.1.mono inter_subset_left

theorem siteMaps (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) (t : ctx.siteT site)
    (x : Model) (hx : x ∈ ctx.siteActive site) :
    MapsTo (fun θ => (x, ctx.siteShift site t x + ctx.a • θ)) (ctx.siteBody site t) (ctx.siteG site atSite t).guard :=
  (native_active_template_physical_family Tile ctx.jg ctx.gm ctx.gmPos ctx.coords ctx.K ctx.C ctx.D₁ ctx.E₀
    ctx.μ ctx.L ctx.i₀ ctx.l₀ ctx.compact ctx.cn ctx.cd ctx.ce ctx.epos ctx.resc ctx.bought
    ctx.upd ctx.V ctx.openV ctx.onD ctx.liftY ctx.test ctx.rawOn ctx.onto ctx.undo site t false ctx.y ctx.hy atSite).2.2.2.2.2.2.2.2.1 x hx.1 ctx.a ctx.ha ctx.har

theorem siteSigned (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site))
    (v : (ctx.upd.row ctx.y).ker) (nv : (v : S) ≠ 0) :
    ∃ t : ctx.siteT site, ∀ θ ∈ ctx.siteBody site t,
      let p := (ctx.y, ctx.siteOffset site t + ctx.a • θ)
      0 < mixedStressCovector ctx.upd.stress (ctx.siteXi site t p) (ctx.siteXi site t p) v := by
  let siteMargin := native_prepaid_signed_kernel_margin Tile ctx.jg ctx.gm ctx.coords ctx.K ctx.C ctx.D₁ ctx.E₀
    ctx.μ ctx.L ctx.i₀ ctx.l₀ ctx.compact ctx.cn ctx.cd ctx.ce ctx.epos ctx.resc ctx.bought site
  obtain ⟨u, hu, _⟩ := ctx.undo ctx.y ctx.hy
  obtain ⟨t, hit⟩ := siteMargin.choose_spec.2 (ctx.par ctx.y) (interior_subset (ctx.ray.choose_spec.2.1 ctx.base))
    atSite (ctx.upd.row ctx.y) ⟨u, hu⟩ v.val nv v.property
  refine ⟨t, fun θ hθ => ?_⟩
  have good := (mul_nonneg siteMargin.choose_spec.1.le (norm_nonneg v.val)).trans_lt (hit false ctx.a ctx.ha.le ctx.har θ hθ)
  change 0 < (1 : ℝ) * mixedStressCovector ctx.jg (ctx.siteXi site t (ctx.y, ctx.siteOffset site t + ctx.a • θ))
    (ctx.siteXi site t (ctx.y, ctx.siteOffset site t + ctx.a • θ)) v at good
  rw [ctx.sameStress]
  simpa only [one_mul] using good

def cRoom : KernelAtlasChart ctx.upd.row (ctx.upd.row ctx.y).ker ctx.y :=
  nativeAngularRoomChart ctx.upd ctx.y (ctx.onD ctx.hy)
abbrev modelRoom := (ctx.cRoom.fiberEquiv ctx.y ctx.cRoom.center_mem).trans ctx.frame

/-- Opaque Stage-1b seed positive span. -/
def siteSeed (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :=
  letI : Nonempty (ctx.siteT site) := ctx.siteNonempty site
  letI : ∀ t : ctx.siteT site, (ctx.siteLaw site t).IsAddHaarMeasure := fun _ => ctx.haar _ _ _ _
  native_angular_columns_positive_span ctx.upd (ctx.onD ctx.hy) ctx.frame
    (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site)
    (fun _ => ctx.compactBody _ _ _ _) (fun _ => ctx.mass _ _ _ _)
    (ctx.siteG site atSite) (fun t => ctx.siteShift site t ctx.y) ctx.a
    (fun t => ctx.siteMaps site atSite t ctx.y (ctx.siteAtActive site atSite))
    (ctx.siteSigned site atSite)

/-- Opaque Stage-1b spatial menu patch (1-node constant symbol for `siteForcing`). -/
def siteSpatial (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :=
  letI : Nonempty (ctx.siteT site) := ctx.siteNonempty site
  letI : ∀ t : ctx.siteT site, (ctx.siteLaw site t).IsAddHaarMeasure := fun _ => ctx.haar _ _ _ _
  native_angular_menu_spatial ctx.upd (ctx.siteActive site) (ctx.siteOpenActive site)
    (fun _ hx => ctx.onD hx.1.1) ctx.y (ctx.siteAtActive site atSite) ctx.frame
    (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site)
    (fun _ => ctx.compactBody _ _ _ _) (fun _ => ctx.mass _ _ _ _)
    (ctx.siteG site atSite) (ctx.siteShift site) ctx.a
    (ctx.siteSmooth site atSite) (ctx.siteMaps site atSite) (ctx.siteSigned site atSite) ctx.cRoom

/-- Opaque Stage-1b forcing & `NativeSiteForcing` assembly from `siteSpatial`. -/
def siteForcing (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :=
  letI : Nonempty (ctx.siteT site) := ctx.siteNonempty site
  letI : ∀ t : ctx.siteT site, (ctx.siteLaw site t).IsAddHaarMeasure := fun _ => ctx.haar _ _ _ _
  let hSp := ctx.siteSpatial site atSite
  native_angular_menu_forcing_of_patch ctx.upd (O := ctx.siteActive site) (fun _ hx => ctx.onD hx.1.1) ctx.y ctx.cRoom ctx.modelRoom
    (nativeAngularColumn ctx.upd (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site) (ctx.siteG site atSite) (ctx.siteShift site) ctx.a)
    (ctx.amps site) (ctx.siteMaskReg site)
    (nativeAngularLocalMenu ctx.upd (ctx.siteActive site) (fun _ hx => ctx.onD hx.1.1) ctx.y
      (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site) (fun _ => ctx.compactBody _ _ _ _)
      (ctx.siteG site atSite) (ctx.siteShift site) ctx.a (ctx.siteMaps site atSite) ctx.cRoom ctx.modelRoom)
    (nativeAngularSlot ctx.upd (ctx.siteActive site) (fun _ hx => ctx.onD hx.1.1) ctx.y
      (ctx.siteDeg site) (ctx.siteBody site) (ctx.siteLaw site) (fun _ => ctx.compactBody _ _ _ _)
      (ctx.siteG site atSite) (ctx.siteShift site) ctx.a (ctx.siteMaps site atSite) ctx.cRoom ctx.modelRoom)
    hSp.choose hSp.choose_spec.1 hSp.choose_spec.2.1 hSp.choose_spec.2.2.1
    hSp.choose_spec.2.2.2.choose hSp.choose_spec.2.2.2.choose_spec.1
    hSp.choose_spec.2.2.2.choose_spec.2.1 hSp.choose_spec.2.2.2.choose_spec.2.2.1
    hSp.choose_spec.2.2.2.choose_spec.2.2.2.2.2

def siteRows (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :
    NativeSiteForcing ctx.upd (ctx.siteT site) ctx.y (ctx.amps site) :=
  (ctx.siteForcing site atSite).2.choose

theorem siteRows_window (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :
    (ctx.siteRows site atSite).window = (ctx.siteSpatial site atSite).choose :=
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
  ((ctx.siteSpatial site atSite).choose_spec.2.2.1 ((ctx.siteRows_window site atSite) ▸ hx)).1

theorem siteColEq (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site))
    (t : ctx.siteT site) (x : Model) :
    (ctx.siteRows site atSite).column x t =
      ∫ θ : ctx.siteBody site t, (ctx.siteG site atSite t).unitColumn (x, ctx.siteShift site t x + ctx.a • θ.val)
        ∂compactMaterialHaar (ctx.siteBody site t) (ctx.siteLaw site t) := by
  rw [ctx.siteRows_column site atSite]; unfold nativeAngularColumn; rfl

/-- Opaque Stage-1b compact affine ground materials. -/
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

/-- Opaque Stage-1b centered Gaussian menu & fixed ground source placement. -/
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

/-- Opaque Stage-1b spectral marginal event on a site. -/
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
    dsimp only [ratio]; rw [ctx.sameStress]
    exact native_original_spectral_marginal (ctx.siteLaw site t) (ctx.siteBody site t) (ctx.compactBody _ _ _ _)
      original.2.2.2.2.2.2.1 (ctx.facts.guards ctx.index (ctx.siteLab site t)).2.2.2.le ctx.a ctx.ha (ctx.har.trans below)
  And.intro event (fun θ : ctx.siteBody site t =>
    (ctx.siteG site atSite t).physical (x, ctx.siteShift site t x + ctx.a • θ.val) (ctx.siteMaps site atSite t x openAt θ.property))

/-- Opaque Stage-1b radial quadrature and section inverse bound on a site. -/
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

/-- Opaque Stage-1b point-sign recovery on a site. -/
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
