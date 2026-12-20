import CriticalEmbedding.Installation.TerminalPrepaidTemplateAggregate

/-!
# Prepaid template columns on terminal rooms (slim assembler)

Calls the modular opaque builders `prepaidEarlyRaw`, `prepaidPerSite`,
`prepaidAggregateAndGround`, and `TerminalPrepaidActualHelpers` while preserving the exact
output structure consumed by `TerminalSampledShape.lean`.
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

/-- Stage 3: `actual` tables, spectral nodes, native velocities, diagonal errors, and exact weights. -/
def prepaidActualBlock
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
    (maximal : ep ∈ maximalAtlas IM ∞ M) :=
  let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought
  let facts := Classical.choice bought
  let ray := native_prepaid_signed_ray_collar Tile jg gm coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought
  let par := fun x : Model => (liftY x, (test x, fderiv ℝ test x))
  let selected := templates.part.exists_pos_of_mem base
  let primary := selected.choose
  let participants := Finset.univ.filter (fun s : ↥templates.sites => par y ∈ tsupport (templates.part s))
  let elected := fun s : ↥participants =>
    prepaidPerSite Tile jg gm gmPos coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought
      upd V openV onD liftY test rawOn onto undo sameStress haar compactBody mass y hy base a ha har frame
      s.val (Finset.mem_filter.mp s.property).2
  let agg := prepaidAggregateAndGround Tile jg gm gmPos coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought
    upd V openV onD liftY test rawOn onto undo sameStress haar compactBody mass y hy base a ha har frame
  let aggregate := agg.1.1.1
  let amount := aggregate.2.2.1
  let supported := aggregate.2.2.2.1
  let fund := supported.1
  let rows := fun s : ↥participants => (fund s).2.2.2.2.2.choose
  let subWindow := supported.2.2.2.1
  let full := supported.2.2.2.2.2.1
  let commonPositive := aggregate.2.2.2.2
  let coreRoom := commonPositive.choose_spec.2
  let radialB := Metric.isOpen_iff.mp coreRoom.choose_spec.1 y coreRoom.choose_spec.2.1
  let radius := radialB.choose / 2
  let positiveRadius : 0 < radius := half_pos radialB.choose_spec.1
  let K₀ := Metric.closedBall y radius
  let buffered : K₀ ⊆ coreRoom.choose :=
    (Metric.closedBall_subset_ball (half_lt_self radialB.choose_spec.1)).trans radialB.choose_spec.2
  let inW := buffered.trans coreRoom.choose_spec.2.2.1
  let cutoff := Classical.choice (PrimaryGaussianTransport.exists_nativeMaterialBuffer
    (Metric.closedBall (0 : Model) 1) (Metric.ball 0 2) (isCompact_closedBall _ _) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)))
  let materials := agg.2.2.1
  let tube := Classical.choice (exists_gaussianSourceTube K₀ (tsupport cutoff.cutoff) coreRoom.choose
    (isCompact_closedBall _ _) cutoff.compact coreRoom.choose_spec.1 buffered)
  let inside : coreRoom.choose ⊆ ep.target := fun _ hx => upd.inside (onD (coreRoom.choose_spec.2.2.1 hx).1.1)
  let source := fun (s : ↥participants) (t : ↥(templates.tags s.val)) =>
    (elected s).1.2 K₀ (isCompact_closedBall _ _) (inW.trans (subWindow s)) cutoff.cutoff cutoff.smooth
      cutoff.compact (fun u hu => cutoff.plateau (cutoff.includes (by simpa only [mem_closedBall, dist_zero_right] using hu.le))) t
  let srcBody (s : ↥participants) (t : ↥(templates.tags s.val)) :=
    L i₀ 1 (templates.labelAt t.val.val false).val.val (facts.cell ⟨i₀, l₀, false⟩ (templates.labelAt t.val.val false)).d
  let sourceLaw (s : ↥participants) (t : ↥(templates.tags s.val)) :=
    μ i₀ 1 (templates.labelAt t.val.val false).val.val (facts.cell ⟨i₀, l₀, false⟩ (templates.labelAt t.val.val false)).d
  let place := fun (x : Model) (hx : x ∈ K₀) (d : {b : ℝ // 0 < b}) (ρ : ℝ) (hr : ρ ≠ 0) (small : |(d : ℝ) / ρ| ≤ tube.cap)
      (s : ↥participants) (t : ↥(templates.tags s.val)) (θ : ↥(srcBody s t)) =>
    (source s t).2 coreRoom.choose inside tube maximal x hx d ρ hr small θ
  let column := fun (x : Model) (hx : x ∈ K₀) (d : {b : ℝ // 0 < b}) (ρ : ℝ) (hr : ρ ≠ 0) (small : |(d : ℝ) / ρ| ≤ tube.cap)
      (s : ↥participants) (t : ↥(templates.tags s.val)) =>
    let raw := (source s t).1
    let cellT := facts.cell ⟨i₀, l₀, false⟩ (templates.labelAt t.val.val false)
    let track := fun θ : ↥(srcBody s t) =>
      (x, cellT.sectionPoint ((liftY x, (templates.anchor t.val.val false).val.2), (test x, fderiv ℝ test x)) + a • θ.val)
    prepaid_actual_column_step upd raw.choose raw.choose_spec.1 (materials s t).1.choose_spec.choose
      track x (d : ℝ) (fun θ => (place x hx d ρ hr small s t θ).choose) ((rows s).column x t)
      ((materials s t).2.1 x hx (d : ℝ))
      (fun θ => let eq := raw.choose_spec.2.2.2 x hx θ (d : ℝ); ⟨eq.2.2.1, eq.2.2.2.1, eq.2.2.2.2.2⟩)
      (fun θ => (place x hx d ρ hr small s t θ).choose_spec.2.2.2.1)
  let family := fun (x : Model) (hx : x ∈ K₀) (d : {b : ℝ // 0 < b}) (ρ : ℝ) (hr : ρ ≠ 0) (small : |(d : ℝ) / ρ| ≤ tube.cap) =>
    let Ω := Σ s : ↥participants, Σ t : ↥(templates.tags s.val), ↥(srcBody s t)
    prepaid_actual_family_step (ep := ep) (fun θ : Ω => (place x hx d ρ hr small θ.1 θ.2.1 θ.2.2).choose) coreRoom.choose
      (fun θ => let h := (place x hx d ρ hr small θ.1 θ.2.1 θ.2.2).choose_spec
        ⟨h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
  let schedule := fun (ν : ℝ) (nonneg : 0 ≤ ν) (short : ν < 1) =>
    let positive : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ^ ν ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)] with d hd
      exact (Real.rpow_pos_of_pos hd ν).ne'
    let available := exists_gaussian_radius_width tube.cap tube.positive (gaussian_power_effective_radius short) positive
    let cap := min 1 available.choose
    let uniform := fun (d : ℝ) (hd : d ∈ Ioc 0 cap) =>
      let p : {b : ℝ // 0 < b} := ⟨d, hd.1⟩
      let scale := available.choose_spec.2 d ⟨hd.1, hd.2.trans (min_le_right _ _)⟩
      let bounded : d ∈ Icc (0 : ℝ) 1 := ⟨hd.1.le, hd.2.trans (min_le_left _ _)⟩
      let hρ : d ^ ν ∈ Icc (0 : ℝ) 1 := ⟨(Real.rpow_pos_of_pos hd.1 ν).le, Real.rpow_le_one hd.1.le bounded.2 nonneg⟩
      let original := fun (x : Model) (hx : x ∈ K₀) (s : ↥participants) (t : ↥(templates.tags s.val)) (θ : ↥(srcBody s t)) =>
        And.intro (place x hx p (d ^ ν) scale.1 scale.2 s t θ)
          (fun (J : ℕ) (Y : Set Model) => (materials s t).2.2.2 x hx θ.val θ.property d bounded J (d ^ ν) hρ Y)
      And.intro hρ (And.intro scale.2 original)
    And.intro (lt_min zero_lt_one available.choose_spec.1) uniform
  let profileCost := fun (J : ℕ) (s : ↥participants) (t : ↥(templates.tags s.val)) =>
    (materials s t).1.choose_spec.choose.positionPrice (J + 1)
  let price := fun J : ℕ => ∑ s : ↥participants, ∑ t : ↥(templates.tags s.val), profileCost J s t
  let bound (J : ℕ) (s : ↥participants) (t : ↥(templates.tags s.val)) : profileCost J s t ≤ price J :=
    (Finset.single_le_sum (s := Finset.univ) (f := profileCost J s) (fun _ _ => zero_le _) (Finset.mem_univ t)).trans
      (Finset.single_le_sum (s := Finset.univ) (f := fun s => ∑ t : ↥(templates.tags s.val), profileCost J s t)
        (fun _ _ => zero_le _) (Finset.mem_univ s))
  let sampled := fun (x : Model) (hx : x ∈ K₀) (d : {b : ℝ // 0 < b}) (short : (d : ℝ) ≤ 1)
      (ρ : ℝ) (positive : 0 < ρ) (unit : ρ ≤ 1) (small : |(d : ℝ) / ρ| ≤ tube.cap)
      (s : ↥participants) (t : ↥(templates.tags s.val)) (θ : ↥(srcBody s t)) (J : ℕ) =>
    let raw := (source s t).1
    let ground := (materials s t).1.choose_spec.choose_spec
    let paid := raw.choose_spec.2.2.2 x hx θ (d : ℝ)
    let receipt := place x hx d ρ positive.ne' small s t θ
    let cellT := facts.cell ⟨i₀, l₀, false⟩ (templates.labelAt t.val.val false)
    let track := (x, cellT.sectionPoint ((liftY x, (templates.anchor t.val.val false).val.2), (test x, fderiv ℝ test x)) + a • θ.val)
    let hJ := prepaid_actual_sampled_jets raw.choose (materials s t).1.choose_spec.choose
      raw.choose_spec.1 (raw.choose_spec.2.1.trans ground.2.1.symm)
      raw.choose_spec.2.2.1 ground.2.2.1 x θ d ρ J track
      paid.2.2.2.1 paid.2.2.2.2.1 paid.2.2.2.2.2 receipt.choose
      receipt.choose_spec.2.2.2.2.2.2.1 receipt.choose_spec.2.2.2.2.2.2.2.1
      ((materials s t).2.2.2 x hx θ.val θ.property (d : ℝ) ⟨d.property.le, short⟩ (J + 1) ρ ⟨positive.le, unit⟩
        (GaussianPrimary.offset receipt.choose.center receipt.choose.width '' receipt.choose.footprint)).2
    let output := native_sampled_fixed_source receipt.choose J (profileCost J s t) hJ.1 hJ.2
    And.intro output (output.choose_spec.2.2.2.1.le.trans (bound J s t))
  let power := fun (ν : ℝ) (hν : 0 ≤ ν) (short : ν < 1) =>
    let original := schedule ν hν short
    let realized := fun (d : ℝ) hd =>
      let reached := original.2 d hd
      fun (x : Model) (hx : x ∈ K₀) (s : ↥participants) (t : ↥(templates.tags s.val)) (θ : ↥(srcBody s t)) (J : ℕ) =>
        sampled x hx ⟨d, hd.1⟩ (hd.2.trans (min_le_left _ _)) (d ^ ν) (Real.rpow_pos_of_pos hd.1 ν)
          reached.1.2 reached.2.1 s t θ J
    And.intro original.1 realized
  let tables := And.intro bound (And.intro sampled power)
  let Tag := Σ s : ↥templates.sites, ↥(templates.tags s)
  let cellAt := fun k : Tag => facts.cell ⟨i₀, l₀, false⟩ (templates.labelAt k.2.val.val false)
  let feeAt := fun k : Tag => (cellAt k).constant / a * (4 * (2 * ((cellAt k).cutoff : ℝ) + 3))
  let bodyAt := fun k : Tag => L i₀ 1 (templates.labelAt k.2.val.val false).val.val (cellAt k).d
  let sourceAt := fun k : Tag => μ i₀ 1 (templates.labelAt k.2.val.val false).val.val (cellAt k).d
  let amountAt := fun k : Tag => (sourceAt k (bodyAt k)).toReal
  let positiveMass (k : Tag) : 0 < amountAt k := by
    letI : (sourceAt k).IsAddHaarMeasure := haar _ _ _ _
    exact ENNReal.toReal_pos (mass _ _ _ _).ne' ((compactBody _ _ _ _).measure_lt_top).ne
  let nonnegative (k : Tag) : 0 ≤ feeAt k := mul_nonneg
    (div_nonneg (facts.guards ⟨i₀, l₀, false⟩ (templates.labelAt k.2.val.val false)).2.2.2.le ha.le) (by positivity)
  let electedFloor := native_finite_ground_spectral_floor amountAt feeAt positiveMass nonnegative
  let ε := electedFloor.choose
  let nodes := fun (x : Model) (hx : x ∈ K₀) (s : ↥participants) (t : ↥(templates.tags s.val)) =>
    let k : Tag := ⟨s.val, t⟩
    let ν := compactMaterialHaar (bodyAt k) (sourceAt k)
    letI : (sourceAt k).IsAddHaarMeasure := haar _ _ _ _
    let marginal : ν univ = sourceAt k (bodyAt k) := by
      have h := congrArg (fun law : Measure (NativeMarkSource 96 (cellAt k).d) => law univ)
        (compactMaterialHaar_spec (bodyAt k) (sourceAt k) (compactBody _ _ _ _)).2
      simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] using h
    let pos : 0 < ν univ := by rw [marginal]; exact mass _ _ _ _
    let data := (elected s).2.1 x (subWindow s (inW hx)) t
    let fits : ε ≤ min 1 ((ν univ).toReal / (2 * (feeAt k + 1))) := by rw [marginal]; exact electedFloor.choose_spec.2.2 k
    let point := (data.1.2 univ pos).2.2 ε electedFloor.choose_spec.1 fits
    let real := fun (d : {b : ℝ // 0 < b}) (short : (d : ℝ) ≤ 1) (ρ : ℝ) (positive : 0 < ρ) (unit : ρ ≤ 1)
        (small : |(d : ℝ) / ρ| ≤ tube.cap) (J : ℕ) => sampled x hx d short ρ positive unit small s t point.choose J
    And.intro data.1 (And.intro point (And.intro (data.2 point.choose) real))
  let spectral := And.intro electedFloor.choose_spec.1 (And.intro electedFloor.choose_spec.2.1 nodes)
  let Active := Σ s : ↥participants, ↥(templates.tags s.val)
  let m := Fintype.card Active
  let name : Fin m ≃ Active := (Fintype.equivFin Active).symm
  let count : m ≤ ∑ s : ↥templates.sites, (templates.tags s).card := by
    simpa only [m, Active, Fintype.card_sigma, Fintype.card_coe] using amount
  let magnitude := fun (C : ℝ) (k : Active) => (isCompact_closedBall y radius).exists_bound_of_continuousOn
    (((rows k.1).intensity_smooth C k.2).continuousOn.mono (inW.trans (subWindow k.1)))
  let frequency := fun k : Active =>
    let T₀ := (materials k.1 k.2).1.choose_spec.choose
    T₀.compactParameters.exists_bound_of_continuousOn T₀.smoothMark.frequency.continuous.continuousOn
  let key := fun i : Fin m => (⟨(name i).1.val, (name i).2⟩ : Tag)
  let Ω₀ := fun i : Fin m => ↥(bodyAt (key i))
  let marginal := fun i : Fin m => compactMaterialHaar (bodyAt (key i)) (sourceAt (key i))
  let massOf (i : Fin m) : marginal i univ = ENNReal.ofReal (amountAt (key i)) := by
    let k := key i
    letI : (sourceAt k).IsAddHaarMeasure := haar _ _ _ _
    have h := congrArg (fun μ₀ : Measure (NativeMarkSource 96 (cellAt k).d) => μ₀ univ)
      (compactMaterialHaar_spec (bodyAt k) (sourceAt k) (compactBody _ _ _ _)).2
    have hm : marginal i univ = sourceAt k (bodyAt k) := by
      simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] using h
    exact hm.trans (ENNReal.ofReal_toReal ((compactBody _ _ _ _).measure_lt_top).ne).symm
  let rate := fun (upper : Fin m → ℝ) (J : ℕ) (i : Fin m) =>
    Real.sqrt (amountAt (key i)) * Real.sqrt (upper i) *
      (profileCost J (name i).1 (name i).2 : ℝ) * (1 + (2 : ℝ) ^ J * max 0 (frequency (name i)).choose)
  let withWeights := fun (x : Model) (hx : x ∈ K₀) (d : {b : ℝ // 0 < b}) (short : (d : ℝ) ≤ 1)
      (ρ : ℝ) (positive : 0 < ρ) (unit : ρ ≤ 1) (small : |(d : ℝ) / ρ| ≤ tube.cap) (J : ℕ)
      (intensity upper : Fin m → ℝ) (bright : ∀ i, 0 < intensity i) (capped : ∀ i, intensity i ≤ upper i) =>
    let Ω := Σ s : ↥participants, Σ t : ↥(templates.tags s.val), ↥(srcBody s t)
    let atTag := fun i : Fin m => nodes x hx (name i).1 (name i).2
    let pick : Fin m → Ω := fun i => ⟨(name i).1, (name i).2, (atTag i).2.1.choose⟩
    let origin := family x hx d ρ positive.ne' small
    let G := origin.choose.select pick
    let made := fun i : Fin m => place x hx d ρ positive.ne' small (pick i).1 (pick i).2.1 (pick i).2.2
    let site := fun i : Fin m => (made i).choose
    let original : ∀ i, G.realPosition i = (site i).realPosition ∧ G.imagPosition i = (site i).imagPosition :=
      fun i => ⟨(origin.choose_spec (pick i)).1, (origin.choose_spec (pick i)).2.1⟩
    let receipt := fun i : Fin m => (atTag i).2.2.2 d short ρ positive unit small J
    let raw := fun i : Fin m => (receipt i).1.choose
    let thin (i : Fin m) : ((raw i).spatial : ℝ) ≤ 1 := by
      rw [(receipt i).1.choose_spec.2.1, (made i).choose_spec.2.2.1]; exact short
    let cap (i : Fin m) : Real.sqrt (amountAt (key i)) * Real.sqrt (intensity i) * ((raw i).profile : ℝ) *
        (1 + (2 : ℝ) ^ J * ‖(raw i).frequency‖) ≤ rate upper J i := by
      let k := name i
      have freq : ‖(raw i).frequency‖ ≤ max 0 (frequency k).choose := by
        let θ := (pick i).2.2
        have parameter := (materials k.1 k.2).1.choose_spec.choose_spec.2.2.2.2.1
          x hx θ.val θ.property (d : ℝ) (show (d : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨d.property.le, short⟩)
        rw [(receipt i).1.choose_spec.2.2.1, (made i).choose_spec.2.2.2.1,
          ((source k.1 k.2).1.choose_spec.2.2.2 x hx θ (d : ℝ)).2.2.1]
        exact ((frequency k).choose_spec _ parameter).trans (le_max_right _ _)
      rw [(receipt i).1.choose_spec.2.2.2.1]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (capped i)) (Real.sqrt_nonneg _)) (profileCost J k.1 k.2).property)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left freq (by positivity))) (by positivity) (by positivity)
    let velocities := native_selected_ground_velocity G site original Ω₀ marginal (fun i => amountAt (key i)) intensity massOf
      (fun i => positiveMass (key i)) bright J raw thin (rate upper J) cap
    And.intro (fun i : Fin m => And.intro (atTag i).2.1.choose_spec.2 (atTag i).2.2.1) velocities
  let integer := fun (x : Model) (hx : x ∈ K₀) (d : {b : ℝ // 0 < b}) (short : (d : ℝ) ≤ 1)
      (ρ : ℝ) (positive : 0 < ρ) (unit : ρ ≤ 1) (small : |(d : ℝ) / ρ| ≤ tube.cap) (J : ℕ)
      (C : ℝ) (enough : commonPositive.choose ≤ C) =>
    let intensity := fun i : Fin m => (rows (name i).1).intensity C x (name i).2
    let bright (i : Fin m) : 0 < intensity i :=
      zero_lt_one.trans ((commonPositive.choose_spec.2.choose_spec.2.2.2 C enough).1 (name i).1 (name i).2 x (buffered hx))
    let upper := fun i : Fin m => max 0 (magnitude C (name i)).choose
    let capped (i : Fin m) : intensity i ≤ upper i :=
      ((le_abs_self (intensity i)).trans (by simpa only [Real.norm_eq_abs] using (magnitude C (name i)).choose_spec x hx)).trans (le_max_right _ _)
    withWeights x hx d short ρ positive unit small J intensity upper bright capped
  let native := And.intro count integer
  let earlyRaw := fun (s : ↥templates.sites) (t : ↥(templates.tags s)) =>
    prepaidEarlyRaw Tile jg gm coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought haar compactBody s t
  let funding := fun (s : ↥participants) (t : ↥(templates.tags s.val)) =>
    (elected s).2.2.1 K₀ (isCompact_closedBall _ _) (inW.trans (subWindow s)) t
  let radial := fun (s : ↥participants) (t : ↥(templates.tags s.val)) => (funding s t).1
  let sectionPrice := fun (s : ↥participants) (t : ↥(templates.tags s.val)) => (funding s t).2
  let lawAt := fun (s : ↥participants) (t : ↥(templates.tags s.val)) => compactMaterialHaar (srcBody s t) (sourceLaw s t)
  let sampledMean := fun (C : ℝ) (x : Model) (hx : x ∈ K₀) =>
    prepaid_actual_sampledMean_step upd rows
      (fun s t => (lawAt s t).real univ • (radial s t).choose x (nodes x hx s t).2.1.choose) a C
      (fun s t => max 0 (magnitude C (⟨s, t⟩ : Active)).choose)
      (fun _ _ => le_max_left _ _)
      (fun s t => (by simpa only [Real.norm_eq_abs] using (magnitude C (⟨s, t⟩ : Active)).choose_spec x hx).trans (le_max_right _ _))
      (fun s t => (radial s t).choose_spec.2.choose)
      (fun s t => (lawAt s t).real univ)
      (fun s t => (radial s t).choose_spec.2.choose_spec.2.2 x hx (nodes x hx s t).2.1.choose)
      (fun v hv => (full (fun _ => C)).2 x (inW hx) v hv)
  let centerRaw := fun (s : ↥participants) (t : ↥(templates.tags s.val)) =>
    let receipt := earlyRaw s.val t
    let member := receipt.1.choose_spec.2.1
      (show par y ∈ ray.choose ∩ tsupport (templates.part s.val) from
        ⟨interior_subset (ray.choose_spec.2.1 base), (Finset.mem_filter.mp s.property).2⟩)
    let small : a ≤ (cellAt ⟨s.val, t⟩).scale := har.trans
      ((facts.windows ⟨i₀, l₀, false⟩ (templates.labelAt t.val.val false)).2.2.1)
    receipt.2.2 (par y) (interior_subset member) a ⟨ha.le, small⟩ (nodes y (Metric.mem_closedBall_self positiveRadius.le) s t).2.1.choose
  let atSection := fun (x : Model) (hx : x ∈ K₀) (s : ↥participants) (t : ↥(templates.tags s.val)) =>
    let θ := (nodes x hx s t).2.1.choose
    let v := ((liftY x, (templates.anchor t.val.val false).val.2), (test x, fderiv ℝ test x))
    (sectionPrice s t).choose_spec.2 v ⟨x, hx, rfl⟩ a ⟨ha.le, har⟩ θ.val θ.property
  let diagonal := And.intro (And.intro earlyRaw centerRaw)
    (And.intro (And.intro sectionPrice atSection) (And.intro radial sampledMean))
  let primarySlot : ↥participants := ⟨primary, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, subset_tsupport _ selected.choose_spec.ne'⟩⟩
  let pointRoom := Metric.ball y radius ∩ (V ∩ par ⁻¹' interior ray.choose)
  let roomOpen : IsOpen pointRoom := Metric.isOpen_ball.inter (rawOn.continuousOn.isOpen_inter_preimage openV isOpen_interior)
  let atOrigin : y ∈ pointRoom := ⟨Metric.mem_ball_self positiveRadius, hy, ray.choose_spec.2.1 base⟩
  let exactNodes := fun (x : Model) (belongs : x ∈ pointRoom) =>
    let hx : x ∈ K₀ := Metric.ball_subset_closedBall belongs.1
    let hxD := onD belongs.2.1
    let fiber := (upd.row x).ker
    let coord := (stdOrthonormalBasis ℝ fiber).repr.toContinuousLinearEquiv
    let draw := fun (k : Active) => (nodes x hx k.1 k.2).2.1.choose
    let pointColumn := fun (k : Active) => (radial k.1 k.2).choose x (draw k)
    let H := fun (i : Fin m) => amountAt (key i) • pointColumn (name i)
    let vector := fun (i : Fin m) => coord (upd.projectMean x hxD (H i))
    let target := coord (upd.projectMean x hxD (upd.forcing x))
    let hit : par x ∈ tsupport (templates.part primary) := subset_tsupport _ (inW hx).1.2.ne'
    let cover := (elected primarySlot).2.2.2 x (subWindow primarySlot (inW hx)) (interior_subset belongs.2.2) hit
    let signs (u) (nu : u ≠ 0) := show ∃ i, 0 < inner ℝ (vector i) u from by
      obtain ⟨v, nonzero, tested⟩ := native_kernel_metric_test upd hxD coord u nu
      obtain ⟨t, observed⟩ := cover v nonzero
      let i := name.symm ⟨primarySlot, t⟩
      have mark : 0 < pointColumn ⟨primarySlot, t⟩ v := by
        change 0 < (radial primarySlot t).choose x (draw ⟨primarySlot, t⟩) v
        rw [(radial primarySlot t).choose_spec.1]; exact observed (draw ⟨primarySlot, t⟩)
      have actualH : 0 < H i v := by
        change 0 < amountAt (key i) * pointColumn (name (name.symm ⟨primarySlot, t⟩)) v
        rw [name.apply_symm_apply]; exact mul_pos (positiveMass (key i)) mark
      have orth := metricKernelProjection_orthogonal (upd.metric x) (upd.row x) ((upd.metric x).symm (H i)) v.val v.property
      change upd.metric x ((upd.metric x).symm (H i) - (upd.projectMean x hxD (H i) : S)) v = 0 at orth
      rw [map_sub, ContinuousLinearMap.sub_apply, ContinuousLinearEquiv.apply_symm_apply] at orth
      exact ⟨i, actualH.trans_eq ((sub_eq_zero.mp orth).trans ((tested (upd.projectMean x hxD (H i))).trans (real_inner_comm _ _)))⟩
    let first := (templates.info.2.2 primary).2.2.1
    letI : Nonempty (Fin m) := ⟨name.symm ⟨primarySlot, ⟨first.choose, first.choose_spec⟩⟩⟩
    let aim := target - ∑ i, vector i
    let z₀ := matrixExponentialMomentInverse vector aim
    let weight := fun i => 1 + Real.exp (inner ℝ (vector i) z₀)
    let solved := native_exact_positive_node_weights vector signs target
    let rec := prepaid_actual_exactNodes_step upd hxD H signs
    let baseline := ∑ i, weight i
    let prices := fun (d : {b : ℝ // 0 < b}) (short : (d : ℝ) ≤ 1) (ρ : ℝ) (pos : 0 < ρ) (unit : ρ ≤ 1)
        (small : |(d : ℝ) / ρ| ≤ tube.cap) (J : ℕ) =>
      withWeights x hx d short ρ pos unit small J weight (fun _ => baseline) (fun i => zero_lt_one.trans (solved.1 i)) solved.2.2
    And.intro signs (And.intro solved (And.intro rec.1 (And.intro rec.2 prices)))
  let exactTable := And.intro roomOpen (And.intro atOrigin exactNodes)
  And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (fun (s : ↥participants) (t : ↥(templates.tags s.val)) => (source s t).1)
    (And.intro place (And.intro column (And.intro family schedule)))) tables) spectral) native) diagonal) exactTable

/-- Thin opaque assembler preserving the exact call signature and return structure consumed by
`TerminalSampledShape.lean` while eliminating the 969-line 80-`let` `Prop`-`abbrev`. -/
def native_prepaid_template_columns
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
    {dim : ℕ} (frame : (upd.row y).ker ≃L[ℝ] CriticalEmbedding.E dim) :=
  And.intro
    (prepaidAggregateAndGround Tile jg gm gmPos coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought
      upd V openV onD liftY test rawOn onto undo sameStress haar compactBody mass y hy base a ha har frame)
    (fun maximal =>
      prepaidActualBlock Tile jg gm gmPos coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought
        upd V openV onD liftY test rawOn onto undo sameStress haar compactBody mass y hy base a ha har frame maximal)

#print axioms native_prepaid_template_columns

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
