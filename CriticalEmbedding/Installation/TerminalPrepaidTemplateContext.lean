import CriticalEmbedding.Installation.TerminalPrepaidActualHelpers

/-!
# Low-parameter `PrepaidContext`, `earlyRaw`, and `siteG` (Stage 1a)

Bundles the 35 fixed site/room parameters into `PrepaidContext` and provides the 1-node `def`s
(`templates`, `facts`, `ray`, `cRoom`, `siteG`) plus `earlyRaw`, `siteSmooth`, `siteMaps`, and
`siteSigned`, isolated from Stage 1b (`TerminalPrepaidTemplateCore`).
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

private theorem finDim_locallyCompactSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : LocallyCompactSpace E := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem earlyRaw_compact_between
    {K U : Set (X × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k)))}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ W, IsCompact W ∧ K ⊆ interior W ∧ W ⊆ U := by
  haveI : LocallyCompactSpace X := finDim_locallyCompactSpace X
  haveI : LocallyCompactSpace (S →L[ℝ] CriticalEmbedding.E k) :=
    finDim_locallyCompactSpace (S →L[ℝ] CriticalEmbedding.E k)
  haveI : LocallyCompactSpace (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k) :=
    finDim_locallyCompactSpace (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k)
  exact exists_compact_between hK hU hKU

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem earlyRaw_quadrature_step {d : ℕ}
    (F : (((X × S) × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k))) ×
      NativeMarkSource 96 d) →
      ((StrongDual ℝ Model × (StrongDual ℝ Model × StrongDual ℝ Model)) ×
        ((S × S) × Matrix (Fin n) (Fin n) ℂ)))
    (guard : Set (((X × S) × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k))) ×
      NativeMarkSource 96 d))
    (opened : IsOpen guard) (regular : ContDiffOn ℝ ∞ F guard)
    (H : Set ((X × S) × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k))))
    (cH : IsCompact H) (b : Set (NativeMarkSource 96 d)) (cb : IsCompact b)
    (μ₀ : Measure (NativeMarkSource 96 d)) [μ₀.IsAddHaarMeasure]
    (shift : ((X × S) × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k))) →
      NativeMarkSource 96 d)
    (actual : ContinuousOn shift H) (rad : ℝ)
    (maps : ∀ x ∈ H, ∀ a ∈ Icc (0 : ℝ) rad, ∀ θ ∈ b, (x, shift x + a • θ) ∈ guard) :
    let ν := compactMaterialHaar b μ₀
    ∃ L > 0, ∀ x ∈ H, ∀ a ∈ Icc (0 : ℝ) rad, ∀ θ : b,
      let mark := fun η : b => F (x, shift x + a • η.val)
      ‖ν.real univ • mark θ - ∫ η, mark η ∂ν‖ ≤ (2 * L * a) * ν.real univ := by
  have : CompleteSpace (StrongDual ℝ Model) := FiniteDimensional.complete ℝ _
  have : CompleteSpace S := FiniteDimensional.complete ℝ S
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℝ _
  exact native_radial_column_quadrature F guard opened regular H cH b cb μ₀ shift actual rad maps

private theorem earlyRaw_maps_step {α : Type*} {d : ℕ} {G : Set (α × NativeMarkSource 96 d)}
    {v : α} {p : NativeMarkSource 96 d} {s : ℝ} {L : Set (NativeMarkSource 96 d)}
    (h0 : (v, p) ∈ G) (hpos : ∀ r, 0 < r → r ≤ s → ∀ θ ∈ L, (v, p + r • θ) ∈ G)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) s) {θ : NativeMarkSource 96 d} (hθ : θ ∈ L) :
    (v, p + r • θ) ∈ G := by
  rcases hr.1.eq_or_lt with rfl | pos
  · simpa only [zero_smul, add_zero] using h0
  · exact hpos r pos hr.2 θ hθ

private theorem earlyRaw_reg (site : ↥ctx.templates.sites) (tag : ↥(ctx.templates.tags site)) :
    let lab := ctx.templates.labelAt tag.val.val false
    let c := ctx.facts.cell ctx.index lab
    let center := ctx.facts.centers ctx.index lab.val
    ContDiffOn ℝ ∞
      (fun p => ((center.chart (1, c.angle p), (c.right p 0, c.right p 1)),
        ((c.left p 0, c.left p 1), c.hessian p))) c.guard := by
  intro lab c center
  have smooth := (ctx.facts.guards ctx.index lab).2.1
  exact ((((center.chart.toContinuousLinearMap.contDiff).comp_contDiffOn
      ((contDiffOn_const (c := (1 : ℝ))).prodMk smooth.2.2.2)).prodMk
    ((smooth.1 0).prodMk (smooth.1 1))).prodMk (((smooth.2.1 0).prodMk (smooth.2.1 1)).prodMk smooth.2.2.1))

/-- Compact intermediate buffer between `ray ∩ tsupport (part site)` and `templates.region site`. -/
theorem earlyRaw_buffer (site : ↥ctx.templates.sites) :
    ∃ W : Set (X × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k))),
      IsCompact W ∧ (ctx.ray.choose ∩ tsupport (ctx.templates.part site)) ⊆ interior W ∧
      W ⊆ ctx.templates.region site := by
  have compactSite : IsCompact (ctx.ray.choose ∩ tsupport (ctx.templates.part site)) :=
    ctx.ray.choose_spec.1.inter_right (isClosed_tsupport _)
  exact earlyRaw_compact_between compactSite (ctx.templates.info.2.2 site).1
    (fun _ hp => ctx.templates.info.1 site hp.2)

/-- Opaque radial quadrature existence on `earlyRaw_buffer site`. -/
theorem earlyRaw_priced (site : ↥ctx.templates.sites) (tag : ↥(ctx.templates.tags site)) :
    let lab := ctx.templates.labelAt tag.val.val false
    let c := ctx.facts.cell ctx.index lab
    let center := ctx.facts.centers ctx.index lab.val
    let proto := (ctx.templates.anchor tag.val.val false).val.2
    let b := ctx.L ctx.i₀ 1 lab.val.val c.d
    let μ₀ := ctx.μ ctx.i₀ 1 lab.val.val c.d
    let Par := X × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k))
    let input := fun w : Par => ((w.1, proto), w.2)
    let face := fun p => center.chart (1, c.angle p)
    let material := fun p => ((face p, (c.right p 0, c.right p 1)), ((c.left p 0, c.left p 1), c.hessian p))
    ∃ L > 0, ∀ w ∈ (ctx.earlyRaw_buffer site).choose, ∀ a ∈ Icc (0 : ℝ) c.scale, ∀ θ : b,
      let mark := fun η : b => material (input w, c.sectionPoint (input w) + a • η.val)
      ‖(compactMaterialHaar b μ₀).real univ • mark θ - ∫ η, mark η ∂compactMaterialHaar b μ₀‖ ≤
        (2 * L * a) * (compactMaterialHaar b μ₀).real univ := by
  intro lab c center proto b μ₀ Par input face material
  haveI : μ₀.IsAddHaarMeasure := ctx.haar _ _ _ _
  have buffer := ctx.earlyRaw_buffer site
  let H := input '' buffer.choose
  have cH : IsCompact H := buffer.choose_spec.1.image ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have actual : ∀ v ∈ H, ContinuousWithinAt c.sectionPoint H v := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ((ctx.templates.info.2.2 site).2.2.2.2 tag false w (buffer.choose_spec.2.2 hw)).1.2.1.continuousAt.continuousWithinAt
  have maps : ∀ v ∈ H, ∀ r ∈ Icc (0 : ℝ) c.scale, ∀ θ ∈ b, (v, c.sectionPoint v + r • θ) ∈ c.guard :=
    fun v hv r hr θ hθ => by
      obtain ⟨w, hw, rfl⟩ := hv
      have act := ((ctx.templates.info.2.2 site).2.2.2.2 tag false w (buffer.choose_spec.2.2 hw)).1
      exact earlyRaw_maps_step act.1 (fun r' pos le θ' hθ' => (act.2.2.2.2.2.2.2.2.2.2.2.2.2 r' pos le).1 hθ') hr hθ
  obtain ⟨L, hLpos, hL⟩ := earlyRaw_quadrature_step material c.guard (ctx.facts.guards ctx.index lab).1
    (ctx.earlyRaw_reg site tag) H cH b (ctx.compactBody _ _ _ _) μ₀ c.sectionPoint actual c.scale maps
  exact ⟨L, hLpos, fun w hw => hL (input w) ⟨w, hw, rfl⟩⟩

/-- Stage 1a: early raw radial quadrature per `(site, tag)`. -/
theorem earlyRaw (site : ↥ctx.templates.sites) (tag : ↥(ctx.templates.tags site)) :
    let lab := ctx.templates.labelAt tag.val.val false
    let c := ctx.facts.cell ctx.index lab
    let center := ctx.facts.centers ctx.index lab.val
    let proto := (ctx.templates.anchor tag.val.val false).val.2
    let b := ctx.L ctx.i₀ 1 lab.val.val c.d
    let μ₀ := ctx.μ ctx.i₀ 1 lab.val.val c.d
    let Par := X × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k))
    let input := fun w : Par => ((w.1, proto), w.2)
    let face := fun p => center.chart (1, c.angle p)
    let material := fun p => ((face p, (c.right p 0, c.right p 1)), ((c.left p 0, c.left p 1), c.hessian p))
    (∃ W : Set Par, IsCompact W ∧ (ctx.ray.choose ∩ tsupport (ctx.templates.part site)) ⊆ interior W ∧
      W ⊆ ctx.templates.region site) ∧
    (0 < (ctx.earlyRaw_priced site tag).choose ∧
      ∀ w ∈ (ctx.earlyRaw_buffer site).choose, ∀ a ∈ Icc (0 : ℝ) c.scale, ∀ θ : b,
        let mark := fun η : b => material (input w, c.sectionPoint (input w) + a • η.val)
        ‖(compactMaterialHaar b μ₀).real univ • mark θ - ∫ η, mark η ∂compactMaterialHaar b μ₀‖ ≤
          (2 * (ctx.earlyRaw_priced site tag).choose * a) * (compactMaterialHaar b μ₀).real univ) :=
  And.intro (ctx.earlyRaw_buffer site)
    (And.intro (ctx.earlyRaw_priced site tag).choose_spec.1 (ctx.earlyRaw_priced site tag).choose_spec.2)

-- Lightweight per-site accessors on 1-node `templates`/`facts`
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

private theorem siteG_track (site : ↥ctx.templates.sites) (t : ctx.siteT site) :
    ContDiffOn ℝ ∞ (ctx.siteInc site t) (ctx.siteGuard site t) :=
  (((ctx.rawOn.fst.prodMk contDiffOn_const).prodMk ctx.rawOn.snd).comp contDiffOn_fst (fun _ hp => hp.1.1)).prodMk contDiffOn_snd

private theorem siteG_isOpen (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) (t : ctx.siteT site) :
    IsOpen (ctx.siteGuard site t) :=
  (native_active_template_physical_family Tile ctx.jg ctx.gm ctx.gmPos ctx.coords ctx.K ctx.C ctx.D₁ ctx.E₀
    ctx.μ ctx.L ctx.i₀ ctx.l₀ ctx.compact ctx.cn ctx.cd ctx.ce ctx.epos ctx.resc ctx.bought
    ctx.upd ctx.V ctx.openV ctx.onD ctx.liftY ctx.test ctx.rawOn ctx.onto ctx.undo site t false ctx.y ctx.hy atSite).2.2.2.1

private theorem siteG_anchor (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) (t : ctx.siteT site) :
    (ctx.y, ctx.siteOffset site t) ∈ ctx.siteGuard site t :=
  (native_active_template_physical_family Tile ctx.jg ctx.gm ctx.gmPos ctx.coords ctx.K ctx.C ctx.D₁ ctx.E₀
    ctx.μ ctx.L ctx.i₀ ctx.l₀ ctx.compact ctx.cn ctx.cd ctx.ce ctx.epos ctx.resc ctx.bought
    ctx.upd ctx.V ctx.openV ctx.onD ctx.liftY ctx.test ctx.rawOn ctx.onto ctx.undo site t false ctx.y ctx.hy atSite).2.2.2.2.1

private theorem siteG_face (site : ↥ctx.templates.sites) (t : ctx.siteT site) :
    ContDiffOn ℝ ∞ (ctx.siteXi site t) (ctx.siteGuard site t) := by
  change ContDiffOn ℝ ∞
    (fun p => (ctx.siteCenter site t).chart.toContinuousLinearMap (1, ((ctx.siteCell site t).angle ∘ ctx.siteInc site t) p))
    (ctx.siteGuard site t)
  exact (ctx.siteCenter site t).chart.toContinuousLinearMap.contDiff.comp_contDiffOn
    ((contDiffOn_const (c := (1 : ℝ))).prodMk
      ((ctx.facts.guards ctx.index (ctx.siteLab site t)).2.1.2.2.2.comp (ctx.siteG_track site t) (fun _ hp => hp.2)))

private theorem siteG_smoothRight (site : ↥ctx.templates.sites) (t : ctx.siteT site) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun p => (ctx.siteCell site t).right (ctx.siteInc site t p) j) (ctx.siteGuard site t) :=
  ((ctx.facts.guards ctx.index (ctx.siteLab site t)).2.1.1 j).comp (ctx.siteG_track site t) (fun _ hp => hp.2)

private theorem siteG_smoothLeft (site : ↥ctx.templates.sites) (t : ctx.siteT site) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun p => (ctx.siteCell site t).left (ctx.siteInc site t p) j) (ctx.siteGuard site t) :=
  ((ctx.facts.guards ctx.index (ctx.siteLab site t)).2.1.2.1 j).comp (ctx.siteG_track site t) (fun _ hp => hp.2)

private theorem siteG_smoothHessian (site : ↥ctx.templates.sites) (t : ctx.siteT site) :
    ContDiffOn ℝ ∞ (fun p => (ctx.siteCell site t).hessian (ctx.siteInc site t p)) (ctx.siteGuard site t) :=
  (ctx.facts.guards ctx.index (ctx.siteLab site t)).2.1.2.2.1.comp (ctx.siteG_track site t) (fun _ hp => hp.2)

private theorem siteG_physical (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) (t : ctx.siteT site)
    (p : Model × ctx.siteZ site t) (hp : p ∈ ctx.siteGuard site t) :
    NativePhysicalSampleAt ctx.upd.stress (ctx.upd.metric p.1) ctx.coords (ctx.upd.row p.1) (fderiv ℝ ctx.upd.row p.1)
      (ctx.siteXi site t p) ((ctx.siteCell site t).right (ctx.siteInc site t p))
      ((ctx.siteCell site t).left (ctx.siteInc site t p)) ((ctx.siteCell site t).hessian (ctx.siteInc site t p)) := by
  rw [ctx.sameStress]
  exact ((native_active_template_physical_family Tile ctx.jg ctx.gm ctx.gmPos ctx.coords ctx.K ctx.C ctx.D₁ ctx.E₀
    ctx.μ ctx.L ctx.i₀ ctx.l₀ ctx.compact ctx.cn ctx.cd ctx.ce ctx.epos ctx.resc ctx.bought
    ctx.upd ctx.V ctx.openV ctx.onD ctx.liftY ctx.test ctx.rawOn ctx.onto ctx.undo site t false ctx.y ctx.hy atSite).2.2.2.2.2.1 p hp).2

/-- Opaque per-site angular field (zero inline `let` proofs; every proof field is an opaque theorem). -/
def siteG (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site))
    (t : ctx.siteT site) :
    NativeAngularField ctx.upd ctx.coords (fderiv ℝ ctx.upd.row) (ctx.siteXi site t) (ctx.y, ctx.siteOffset site t) :=
  { guard := ctx.siteGuard site t
    isOpen_guard := ctx.siteG_isOpen site atSite t
    anchor := ctx.siteG_anchor site atSite t
    inDomain := fun _ hp => ctx.onD hp.1.1
    right := fun p => (ctx.siteCell site t).right (ctx.siteInc site t p)
    left := fun p => (ctx.siteCell site t).left (ctx.siteInc site t p)
    hessian := fun p => (ctx.siteCell site t).hessian (ctx.siteInc site t p)
    face := ctx.siteG_face site t
    smoothRight := ctx.siteG_smoothRight site t
    smoothLeft := ctx.siteG_smoothLeft site t
    smoothHessian := ctx.siteG_smoothHessian site t
    physical := ctx.siteG_physical site atSite t }

theorem siteG_guard (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) (t : ctx.siteT site) :
    (ctx.siteG site atSite t).guard = ctx.siteGuard site t := rfl

theorem siteG_right (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) (t : ctx.siteT site)
    (p : Model × ctx.siteZ site t) :
    (ctx.siteG site atSite t).right p = (ctx.siteCell site t).right (ctx.siteInc site t p) := rfl

theorem siteG_left (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) (t : ctx.siteT site)
    (p : Model × ctx.siteZ site t) :
    (ctx.siteG site atSite t).left p = (ctx.siteCell site t).left (ctx.siteInc site t p) := rfl

theorem siteG_hessian (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) (t : ctx.siteT site)
    (p : Model × ctx.siteZ site t) :
    (ctx.siteG site atSite t).hessian p = (ctx.siteCell site t).hessian (ctx.siteInc site t p) := rfl

theorem siteSmooth (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) (t : ctx.siteT site) :
    ContDiffOn ℝ ∞ (ctx.siteShift site t) (ctx.siteActive site) :=
  (native_active_template_physical_family Tile ctx.jg ctx.gm ctx.gmPos ctx.coords ctx.K ctx.C ctx.D₁ ctx.E₀
    ctx.μ ctx.L ctx.i₀ ctx.l₀ ctx.compact ctx.cn ctx.cd ctx.ce ctx.epos ctx.resc ctx.bought
    ctx.upd ctx.V ctx.openV ctx.onD ctx.liftY ctx.test ctx.rawOn ctx.onto ctx.undo site t false ctx.y ctx.hy atSite).2.2.2.2.2.2.2.1.mono inter_subset_left

theorem siteMaps (site : ↥ctx.templates.sites)
    (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) (t : ctx.siteT site)
    (x : Model) (hx : x ∈ ctx.siteActive site) :
    MapsTo (fun θ => (x, ctx.siteShift site t x + ctx.a • θ)) (ctx.siteBody site t) (ctx.siteG site atSite t).guard := by
  rw [ctx.siteG_guard]
  exact (native_active_template_physical_family Tile ctx.jg ctx.gm ctx.gmPos ctx.coords ctx.K ctx.C ctx.D₁ ctx.E₀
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

end PrepaidContext

#print axioms PrepaidContext.earlyRaw
#print axioms PrepaidContext.siteG
#print axioms PrepaidContext.siteSigned

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
