import CriticalEmbedding.Installation.TerminalPrepaidActualHelpers

/-!
# Modular `prepaidEarlyRaw`, `prepaidPerSite`, and `prepaidAggregateAndGround`

Breaks the 969-line untyped `Prop`-`abbrev` `native_prepaid_template_columns` into three small
opaque `def`s delegating all heavy proofs to the flat standalone theorems in
`TerminalPrepaidSiteHelpers` and `TerminalPrepaidAggregateHelpers`.
-/

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500
set_option linter.unusedSectionVars false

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

section PrepaidTemplateCore

/-- Stage 1a: early raw radial quadrature per `(site, tag)` (opaque `def` returning a `Prop`). -/
def prepaidEarlyRaw
    {Idx X : Type*} {S : Type} {k : ℕ} (Tile : Idx → Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S)
    (coords : Module.Basis (Fin n) ℝ Model)
    (K : ∀ i, Tile i → Set X) (C : Idx → X → S →L[ℝ] CriticalEmbedding.E k)
    (D₁ : Idx → X → Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k) (E₀ : ∀ i l, (↥(K i l)) × S → ℝ)
    (μ : Idx → ℝ → X × S → ∀ d, Measure (NativeMarkSource 96 d))
    (L : Idx → ℝ → X × S → ∀ d, Set (NativeMarkSource 96 d))
    (i₀ : Idx) (l₀ : Tile i₀) (compact : IsCompact (K i₀ l₀))
    (cn : ContinuousOn (C i₀) (K i₀ l₀)) (cd : ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce : Continuous (E₀ i₀ l₀)) (epos : ∀ key v, v ≠ 0 → 0 < E₀ i₀ l₀ (key, v))
    (resc : ∀ key v (r : ℝ), E₀ i₀ l₀ (key, r • v) = r * r * E₀ i₀ l₀ (key, v))
    (bought : NativeSignedUnitCellBook jg gm coords
      (fun p : (Σ i : Idx, Tile i × Bool) => K p.1 p.2.1) (fun p => C p.1) (fun p => D₁ p.1) (fun p => E₀ p.1 p.2.1)
      (fun p => if p.2.2 then (-1 : ℝ) else 1)
      (fun p => μ p.1 (if p.2.2 then (-1 : ℝ) else 1)) (fun p => L p.1 (if p.2.2 then (-1 : ℝ) else 1)))
    (haar : ∀ i s w d, (μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d, IsCompact (L i s w d))
    (site : ↥(nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought).sites)
    (tag : ↥((nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought).tags site)) :=
  let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought
  let index : Σ i : Idx, Tile i × Bool := ⟨i₀, l₀, false⟩
  let lab := templates.labelAt tag.val.val false
  let facts := Classical.choice bought
  let c := facts.cell index lab
  let center := facts.centers index lab.val
  let proto := (templates.anchor tag.val.val false).val.2
  let b := L i₀ 1 lab.val.val c.d
  let μ₀ := μ i₀ 1 lab.val.val c.d
  letI : μ₀.IsAddHaarMeasure := haar _ _ _ _
  let Par := X × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k))
  let ray := native_prepaid_signed_ray_collar Tile jg gm coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought
  let input := fun w : Par => ((w.1, proto), w.2)
  let padSite := ray.choose ∩ tsupport (templates.part site)
  let compactSite : IsCompact padSite := ray.choose_spec.1.inter_right (isClosed_tsupport _)
  let buffer := exists_compact_between compactSite (templates.info.2.2 site).1 (fun _ hp => templates.info.1 site hp.2)
  let H := input '' buffer.choose
  let continuous : Continuous input := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  let cH : IsCompact H := buffer.choose_spec.1.image continuous
  let actual (v) (hv : v ∈ H) := show c.works jg gm coords center μ₀ b v from by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ((templates.info.2.2 site).2.2.2.2 tag false w (buffer.choose_spec.2.2 hw)).1
  let maps (v) (hv : v ∈ H) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) c.scale) (θ) (hθ : θ ∈ b) :
      (v, c.sectionPoint v + a • θ) ∈ c.guard := by
    rcases ha.1.eq_or_lt with eq | pos
    · subst a; simpa only [zero_smul, add_zero] using (actual v hv).1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, sampling⟩ := actual v hv
      exact (sampling a pos ha.2).1 hθ
  let face := fun p => center.chart (1, c.angle p)
  let material := fun p => ((face p, (c.right p 0, c.right p 1)), ((c.left p 0, c.left p 1), c.hessian p))
  let smooth := (facts.guards index lab).2.1
  let reg : ContDiffOn ℝ ∞ material c.guard :=
    (((center.chart.contDiff.comp_contDiffOn (contDiffOn_const.prodMk smooth.2.2.2)).prodMk
      ((smooth.1 0).prodMk (smooth.1 1))).prodMk (((smooth.2.1 0).prodMk (smooth.2.1 1)).prodMk smooth.2.2.1))
  let priced := native_radial_column_quadrature material c.guard (facts.guards index lab).1 reg H cH b
    (compactBody _ _ _ _) μ₀ c.sectionPoint (fun v hv => (actual v hv).2.1.continuousAt.continuousWithinAt) c.scale maps
  let raw := fun (w : Par) (hw : w ∈ buffer.choose) => priced.choose_spec.2 (input w) ⟨w, hw, rfl⟩
  And.intro buffer (And.intro priced.choose_spec.1 raw)

/-- Stage 1b: per-site menu, materials, centered menu, spectral, radial, and point signs (opaque `def`). -/
def prepaidPerSite
    {Idx X : Type*} {S : Type} {k : ℕ} (Tile : Idx → Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S) (gmPos : ∀ v : S, v ≠ 0 → 0 < gm v v)
    (coords : Module.Basis (Fin n) ℝ Model)
    (K : ∀ i, Tile i → Set X) (C : Idx → X → S →L[ℝ] CriticalEmbedding.E k)
    (D₁ : Idx → X → Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k) (E₀ : ∀ i l, (↥(K i l)) × S → ℝ)
    (μ : Idx → ℝ → X × S → ∀ d, Measure (NativeMarkSource 96 d))
    (L : Idx → ℝ → X × S → ∀ d, Set (NativeMarkSource 96 d))
    (i₀ : Idx) (l₀ : Tile i₀) (compact : IsCompact (K i₀ l₀))
    (cn : ContinuousOn (C i₀) (K i₀ l₀)) (cd : ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce : Continuous (E₀ i₀ l₀)) (epos : ∀ key v, v ≠ 0 → 0 < E₀ i₀ l₀ (key, v))
    (resc : ∀ key v (r : ℝ), E₀ i₀ l₀ (key, r • v) = r * r * E₀ i₀ l₀ (key, v))
    (bought : NativeSignedUnitCellBook jg gm coords
      (fun p : (Σ i : Idx, Tile i × Bool) => K p.1 p.2.1) (fun p => C p.1) (fun p => D₁ p.1) (fun p => E₀ p.1 p.2.1)
      (fun p => if p.2.2 then (-1 : ℝ) else 1)
      (fun p => μ p.1 (if p.2.2 then (-1 : ℝ) else 1)) (fun p => L p.1 (if p.2.2 then (-1 : ℝ) else 1)))
    {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀ : M → CriticalEmbedding.E (criticalDim n)}
    {amp : ℝ} (upd : NormalMeanChart (n := n) S k F₀ ep amp) (V : Set Model) (openV : IsOpen V) (onD : V ⊆ upd.domain)
    (liftY : Model → X) (test : Model → S →L[ℝ] CriticalEmbedding.E k)
    (rawOn : ContDiffOn ℝ ∞ (fun y : Model => (liftY y, (test y, fderiv ℝ test y))) V)
    (onto : ∀ y ∈ V, Surjective (test y))
    (undo : ∀ y ∈ V, ∃ u : CriticalEmbedding.E k ≃L[ℝ] CriticalEmbedding.E k,
      (∀ v, upd.row y v = u (test y v)) ∧
      ∀ h v, v ∈ (test y).ker → fderiv ℝ upd.row y h v = u (fderiv ℝ test y h v))
    (sameStress : upd.stress = jg)
    (haar : ∀ i s w d, (μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d, IsCompact (L i s w d)) (mass : ∀ i s w d, 0 < μ i s w d (L i s w d))
    (y : Model) (hy : y ∈ V)
    (base : (liftY y, (test y, fderiv ℝ test y)) ∈ Prod.fst '' {q : (X × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k))) × S |
      ∃ h : q.1.1 ∈ K i₀ l₀, E₀ i₀ l₀ (⟨q.1.1, h⟩, q.2) = 1 ∧ q.1.2.1 q.2 = 0 ∧
        ‖q.1.2.1 - C i₀ q.1.1‖ ≤ min (Classical.choice bought).ρ (Classical.choice bought).δ / 2 ∧
        ‖q.1.2.2 - D₁ i₀ q.1.1‖ ≤ min (Classical.choice bought).ρ (Classical.choice bought).δ / 2})
    (a : ℝ) (ha : 0 < a) (har : a ≤ (Classical.choice bought).r ⟨i₀, l₀, false⟩)
    {dim : ℕ} (frame : (upd.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (site : ↥(nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought).sites)
    (atSite : (liftY y, (test y, fderiv ℝ test y)) ∈
      tsupport ((nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought).part site)) :=
  let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought
  let facts := Classical.choice bought
  let index : Σ i : Idx, Tile i × Bool := ⟨i₀, l₀, false⟩
  let ray := native_prepaid_signed_ray_collar Tile jg gm coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought
  let par := fun x : Model => (liftY x, (test x, fderiv ℝ test x))
  let selected := templates.part.exists_pos_of_mem base
  let primary := selected.choose
  let positive := V ∩ par ⁻¹' {p | 0 < templates.part primary p}
  let den := fun x : Model => ∑ s : ↥templates.sites, (templates.part s (par x)) ^ 2
  let amps := fun (s : ↥templates.sites) (x : Model) => templates.part s (par x) / Real.sqrt (den x)
  let denominator (x : Model) (hx : x ∈ positive) : 0 < den x := (sq_pos_of_pos hx.2).trans_le
    (Finset.single_le_sum (s := Finset.univ) (f := fun s : ↥templates.sites => (templates.part s (par x)) ^ 2)
      (fun s _ => sq_nonneg _) (Finset.mem_univ primary))
  let partition (x : Model) (hx : x ∈ positive) : (∑ s : ↥templates.sites, (amps s x) ^ 2) = 1 := by
    have hd := denominator x hx
    simp only [amps, div_pow, Real.sq_sqrt hd.le, ← Finset.sum_div]; exact div_self hd.ne'
  let activeFamily := fun (t : ↥(templates.tags site)) (bit : Bool) =>
    native_active_template_physical_family Tile jg gm gmPos coords K C D₁ E₀ μ L
      i₀ l₀ compact cn cd ce epos resc bought upd V openV onD liftY test rawOn onto undo
      site t bit y hy atSite
  let siteMargin := native_prepaid_signed_kernel_margin Tile jg gm coords K C D₁ E₀ μ L
    i₀ l₀ compact cn cd ce epos resc bought site
  let T := ↥(templates.tags site)
  letI : Nonempty T := ⟨⟨(templates.info.2.2 site).2.2.1.choose, (templates.info.2.2 site).2.2.1.choose_spec⟩⟩
  let lab := fun t : T => templates.labelAt t.val.val false
  let cell := fun t : T => facts.cell index (lab t)
  let center := fun t : T => facts.centers index (lab t).val
  let deg := fun t : T => (cell t).d
  let Z := fun t : T => NativeMarkSource 96 (deg t)
  let prototype := fun t : T => (templates.anchor t.val.val false).val.2
  let rawAt := fun (t : T) (p : Model) => ((liftY p, prototype t), (test p, fderiv ℝ test p))
  let inc := fun (t : T) (p : Model × Z t) => (rawAt t p.1, p.2)
  let O := V ∩ par ⁻¹' templates.region site
  let guard := fun t : T => (Prod.fst ⁻¹' O) ∩ (inc t ⁻¹' (cell t).guard)
  let offset := fun t : T => (cell t).sectionPoint (rawAt t y)
  let ξ := fun (t : T) (p : Model × Z t) => (center t).chart (1, (cell t).angle (inc t p))
  let law := fun t : T => μ i₀ 1 (lab t).val.val (deg t)
  let body := fun t : T => L i₀ 1 (lab t).val.val (deg t)
  let G (t : T) : NativeAngularField upd coords (fderiv ℝ upd.row) (ξ t) (y, offset t) := by
    let source := activeFamily t false
    have rawReg : ContDiffOn ℝ ∞ (rawAt t) V := (rawOn.fst.prodMk contDiffOn_const).prodMk rawOn.snd
    have track : ContDiffOn ℝ ∞ (inc t) (guard t) :=
      (rawReg.comp contDiffOn_fst (fun _ hp => hp.1.1)).prodMk contDiffOn_snd
    have inside : MapsTo (inc t) (guard t) (cell t).guard := fun _ hp => hp.2
    have smooth := (facts.guards index (lab t)).2.1
    exact
      { guard := guard t, isOpen_guard := source.2.2.2.1, anchor := source.2.2.2.2.1
        inDomain := fun _ hp => onD hp.1.1
        right := fun p => (cell t).right (inc t p), left := fun p => (cell t).left (inc t p)
        hessian := fun p => (cell t).hessian (inc t p)
        face := (center t).chart.contDiff.comp_contDiffOn (contDiffOn_const.prodMk (smooth.2.2.2.comp track inside))
        smoothRight := fun j => (smooth.1 j).comp track inside
        smoothLeft := fun j => (smooth.2.1 j).comp track inside
        smoothHessian := smooth.2.2.1.comp track inside
        physical := fun p hp => by rw [sameStress]; exact (source.2.2.2.2.2.1 p hp).2 }
  let signed (v : (upd.row y).ker) (nv : (v : S) ≠ 0) := show ∃ t : T, ∀ θ ∈ body t,
      let p := (y, offset t + a • θ)
      0 < mixedStressCovector upd.stress (ξ t p) (ξ t p) v from by
    obtain ⟨u, hu, _⟩ := undo y hy
    obtain ⟨t, hit⟩ := siteMargin.choose_spec.2 (par y) (interior_subset (ray.choose_spec.2.1 base))
      atSite (upd.row y) ⟨u, hu⟩ v.val nv v.property
    refine ⟨t, fun θ hθ => ?_⟩
    have good := (mul_nonneg siteMargin.choose_spec.1.le (norm_nonneg v.val)).trans_lt (hit false a ha.le har θ hθ)
    change 0 < (1 : ℝ) * mixedStressCovector jg (ξ t (y, offset t + a • θ)) (ξ t (y, offset t + a • θ)) v at good
    rw [sameStress]; simpa only [one_mul] using good
  letI : ∀ t : T, (law t).IsAddHaarMeasure := fun _ => haar _ _ _ _
  let active := O ∩ par ⁻¹' {p | 0 < templates.part primary p}
  let openO : IsOpen O := rawOn.continuousOn.isOpen_inter_preimage openV (templates.info.2.2 site).1
  let openActive : IsOpen active := (rawOn.continuousOn.mono (show O ⊆ V from inter_subset_left)).isOpen_inter_preimage
    openO (isOpen_lt continuous_const (templates.part primary).contMDiff.continuous)
  let atActive : y ∈ active := ⟨⟨hy, templates.info.1 site atSite⟩, selected.choose_spec⟩
  let normalized := fun x (hx : x ∈ active) => partition x ⟨hx.1.1, hx.2⟩
  let maskReg : ContDiffOn ℝ ∞ (amps site) active := by
    have inV : active ⊆ V := fun _ h => h.1.1
    have each (s : ↥templates.sites) : ContDiffOn ℝ ∞ (fun z => templates.part s (par z)) active :=
      (templates.part s).contMDiff.contDiff.comp_contDiffOn (rawOn.mono inV)
    have regDen : ContDiffOn ℝ ∞ den active := ContDiffOn.sum (fun s _ => (each s).pow 2)
    intro x hx
    have hd := denominator x ⟨hx.1.1, hx.2⟩
    exact (((each site).contDiffAt (openActive.mem_nhds hx)).div
      ((Real.contDiffAt_sqrt hd.ne').comp x (regDen.contDiffAt (openActive.mem_nhds hx)))
      (Real.sqrt_pos.mpr hd).ne').contDiffWithinAt
  let shift := fun (t : T) (x : Model) => (cell t).sectionPoint (rawAt t x)
  let smooth (t : T) : ContDiffOn ℝ ∞ (shift t) active := (activeFamily t false).2.2.2.2.2.2.2.1.mono inter_subset_left
  let maps (t : T) (x : Model) (hx : x ∈ active) : MapsTo (fun θ => (x, shift t x + a • θ)) (body t) (G t).guard :=
    (activeFamily t false).2.2.2.2.2.2.2.2.1 x hx.1 a ha har
  let count : Fintype.card T ≤ ∑ q : ↥templates.sites, (templates.tags q).card := by
    simpa only [Fintype.card_coe] using Finset.single_le_sum
      (s := Finset.univ) (f := fun q : ↥templates.sites => (templates.tags q).card) (fun q _ => Nat.zero_le _) (Finset.mem_univ site)
  let cRoom := nativeAngularRoomChart upd y (onD atActive.1.1)
  let modelRoom := (cRoom.fiberEquiv y cRoom.center_mem).trans frame
  let hSeed := native_angular_columns_positive_span upd (onD atActive.1.1) frame deg body law
    (fun _ => compactBody _ _ _ _) (fun _ => mass _ _ _ _) G (fun t => shift t y) a
    (fun t => maps t y atActive) signed
  let hSpatial := native_angular_menu_spatial upd active openActive (fun _ hx => onD hx.1.1) y atActive
    frame deg body law (fun _ => compactBody _ _ _ _) (fun _ => mass _ _ _ _) G shift a smooth maps
    signed cRoom
  let hForcing := native_angular_menu_forcing_of_patch upd (fun _ hx => onD hx.1.1) y cRoom modelRoom
    (nativeAngularColumn upd deg body law G shift a) (amps site) maskReg
    (nativeAngularLocalMenu upd active (fun _ hx => onD hx.1.1) y deg body law
      (fun _ => compactBody _ _ _ _) G shift a maps cRoom modelRoom)
    (nativeAngularSlot upd active (fun _ hx => onD hx.1.1) y deg body law
      (fun _ => compactBody _ _ _ _) G shift a maps cRoom modelRoom)
    hSpatial.choose hSpatial.choose_spec.1 hSpatial.choose_spec.2.1 hSpatial.choose_spec.2.2.1
    hSpatial.choose_spec.2.2.2.choose hSpatial.choose_spec.2.2.2.choose_spec.1
    hSpatial.choose_spec.2.2.2.choose_spec.2.1 hSpatial.choose_spec.2.2.2.choose_spec.2.2.1
    hSpatial.choose_spec.2.2.2.choose_spec.2.2.2.2.2
  let reached := And.intro hSeed (And.intro hSpatial hForcing)
  let rows := reached.2.2.2.choose
  let inActive : rows.window ⊆ active := fun _ hx =>
    (reached.2.1.choose_spec.2.2.1 (reached.2.2.2.choose_spec.1 ▸ hx)).1
  let hColEq (t : T) (x : Model) : rows.column x t =
      ∫ θ : body t, (G t).unitColumn (x, shift t x + a • θ.val) ∂compactMaterialHaar (body t) (law t) := by
    rw [reached.2.2.2.choose_spec.2.1]; rfl
  let materials := fun (K : Set Model) (ck : IsCompact K) (inK : K ⊆ rows.window)
      (χ : Model → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ) (t : T) =>
    And.intro
      (native_compact_affine_ground_menu upd (G t) (body t) (compactBody _ _ _ _) (law t) active (shift t) a
        (smooth t) (maps t) K ck (inK.trans inActive) χ sc cc)
      (prepaid_site_materials_step upd (G t) (body t) (compactBody _ _ _ _) (law t) active (shift t) a
        (smooth t) (maps t) (fun x => rows.column x t) (hColEq t) K ck (inK.trans inActive) χ sc cc)
  let centered := fun (K : Set Model) (ck : IsCompact K) (inK : K ⊆ rows.window)
      (χ : Model → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ) (one : ∀ u : Model, ‖u‖ < 1 → χ u = 1) (t : T) =>
    let menu := prepaid_site_centered_menu_step upd (G t) (body t) (compactBody _ _ _ _) (law t)
      active openActive (shift t) a (smooth t) (maps t) K ck (inK.trans inActive) χ sc cc one
    let P := menu.choose
    let saved : tsupport P.cutoff ⊆ tsupport χ := by
      simpa only [menu.choose_spec.2.1] using (Subset.rfl : tsupport χ ⊆ tsupport χ)
    let placed := fun (U : Set Model) (inside : U ⊆ ep.target) (tube : GaussianSourceTube K (tsupport χ) U)
        (maximal : ep ∈ maximalAtlas IM ∞ M) (x : Model) (hx : x ∈ K) (d : {b : ℝ // 0 < b})
        (ρ : ℝ) (hr : ρ ≠ 0) (small : |(d : ℝ) / ρ| ≤ tube.cap) (θ : body t) =>
      native_fixed_ground_source P ep maximal K U ck inside tube saved x hx d ρ hr small θ
    And.intro menu placed
  let spectral := fun (x : Model) (hx : x ∈ rows.window) (t : T) =>
    let openAt := inActive hx
    let rad := facts.r index
    let below := (facts.windows index (lab t)).2.2.1
    let original := native_original_physical_window_on_template upd jg gm gmPos coords (center t) (cell t)
      (facts.guards index (lab t)).1 (law t) (body t) (prototype t) 1 rad below
      (Metric.ball (prototype t) rad) (templates.region site) (templates.info.2.2 site).1 ((templates.info.2.2 site).2.2.2.2 t false)
      V openV onD liftY test rawOn onto undo x openAt.1.1 openAt.1.2
    let ν := compactMaterialHaar (body t) (law t)
    let ratio := fun θ : body t =>
      let p := (x, shift t x + a • θ.val)
      nativePhysicalRatio upd.stress (upd.metric x) coords (upd.row x) (fderiv ℝ upd.row x)
        (ξ t p) ((G t).right p) ((G t).left p) ((G t).hessian p)
    let cost := (cell t).constant / a * (4 * (2 * ((cell t).cutoff : ℝ) + 3))
    let event := show (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ν (spectralFailure ratio ε) ≤ ENNReal.ofReal (cost * ε)) ∧
        ∀ U : Set (body t), 0 < ν U →
          let margin := min 1 ((ν U).toReal / (2 * (cost + 1)))
          0 < margin ∧ margin ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ margin → ∃ θ ∈ U, SpectralSeparated (ratio θ) ε from by
      dsimp only [ratio]; rw [sameStress]
      exact native_original_spectral_marginal (law t) (body t) (compactBody _ _ _ _) original.2.2.2.2.2.2.1
        (facts.guards index (lab t)).2.2.2.le a ha (har.trans below)
    And.intro event (fun θ : body t => (G t).physical (x, shift t x + a • θ.val) (maps t x openAt θ.property))
  let radial := fun (K : Set Model) (ck : IsCompact K) (fits : K ⊆ rows.window) (t : T) =>
    let activeK := fits.trans inActive
    let rad := facts.r index
    let below := (facts.windows index (lab t)).2.2.1
    let rawFit : IsCompact ((rawAt t) '' K) := ck.image_of_continuousOn
      (((rawOn.fst.prodMk contDiffOn_const).prodMk rawOn.snd).continuousOn.mono (fun _ hx => (activeK hx).1.1))
    let worksAt (v) (hv : v ∈ (rawAt t) '' K) := show (cell t).works jg gm coords (center t) (law t) (body t) v from by
      obtain ⟨x, hx, rfl⟩ := hv
      exact ((templates.info.2.2 site).2.2.2.2 t false (par x) (activeK hx).1.2).1
    let ontoAt (v) (hv : v ∈ (rawAt t) '' K) := show Surjective v.2.1 from by
      obtain ⟨x, hx, rfl⟩ := hv; exact onto x (activeK hx).1.1
    let inverse := (cell t).exists_uniform_mixedStressRangeSection_bound_on_tube jg gm coords (center t)
      rawFit (compactBody _ _ _ _) worksAt (facts.guards index (lab t)).2.1 ontoAt
      (show rad ∈ Icc (0 : ℝ) (cell t).scale from ⟨ha.le.trans har, below⟩)
    let mapsAt (x : Model) (hx : x ∈ K) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) rad) (θ : Z t) (hθ : θ ∈ body t) :
        (x, shift t x + r • θ) ∈ (G t).guard := by
      let full := native_original_physical_window_on_template upd jg gm gmPos coords (center t) (cell t)
        (facts.guards index (lab t)).1 (law t) (body t) (prototype t) 1 rad below
        (Metric.ball (prototype t) rad) (templates.region site) (templates.info.2.2 site).1 ((templates.info.2.2 site).2.2.2.2 t false)
        V openV onD liftY test rawOn onto undo x (activeK hx).1.1 (activeK hx).1.2
      rcases hr.1.eq_or_lt with eq | pos
      · subst r; simpa only [zero_smul, add_zero] using full.2.2.2.2.1
      · exact full.2.2.2.2.2.2.2.2.1 x (activeK hx).1 r pos hr.2 hθ
    let receipt := prepaid_site_radial_receipt_step upd (G t) (body t) (compactBody _ _ _ _) (law t)
      (shift t) K ck ((smooth t).continuousOn.mono activeK) rad a ha har mapsAt (fun x => rows.column x t) (hColEq t)
    And.intro receipt inverse
  let pointSigns := fun (x : Model) (hx : x ∈ rows.window) (inPad : par x ∈ ray.choose)
      (onPart : par x ∈ tsupport (templates.part site)) (v : (upd.row x).ker) (nv : (v : S) ≠ 0) =>
    show ∃ t : T, ∀ θ : body t, 0 < (G t).unitColumn (x, shift t x + a • θ.val) v from by
      obtain ⟨u, hu, _⟩ := undo x (inActive hx).1.1
      obtain ⟨t, found⟩ := siteMargin.choose_spec.2 (par x) inPad onPart (upd.row x) ⟨u, hu⟩ v.val nv v.property
      refine ⟨t, prepaid_site_point_sign_step upd sameStress G shift a x v t (maps t x (inActive hx)) (fun θ hθ => ?_)⟩
      have sight := (mul_nonneg siteMargin.choose_spec.1.le (norm_nonneg v.val)).trans_lt (found false a ha.le har θ hθ)
      change 0 < (1 : ℝ) * mixedStressCovector jg (ξ t (x, shift t x + a • θ)) (ξ t (x, shift t x + a • θ)) v at sight
      simpa only [one_mul] using sight
  And.intro (And.intro (And.intro (And.intro count (And.intro reached.1 (And.intro reached.2.1 (And.intro normalized reached.2.2)))) materials) centered) (And.intro spectral (And.intro radial pointSigns))

end PrepaidTemplateCore

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
