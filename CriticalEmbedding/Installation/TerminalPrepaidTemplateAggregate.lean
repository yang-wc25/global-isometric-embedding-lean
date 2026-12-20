import CriticalEmbedding.Installation.TerminalPrepaidTemplateCore

/-!
# Modular `prepaidAggregateAndGround` (Stage 2 of `TerminalPrepaidTemplateColumns`)

Assembles `aggregate`, `positions`, `covers`, and `ground` as a single opaque `def` calling
`prepaidPerSite` and the flat standalone theorems in `TerminalPrepaidAggregateHelpers`.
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

section PrepaidTemplateAggregate

/-- Stage 2: `(((aggregate, positions), covers), ground)` as an opaque `def` calling
`prepaidPerSite` + `TerminalPrepaidAggregateHelpers`. -/
def prepaidAggregateAndGround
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
  let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought
  let facts := Classical.choice bought
  let par := fun x : Model => (liftY x, (test x, fderiv ℝ test x))
  let selected := templates.part.exists_pos_of_mem base
  let primary := selected.choose
  let positive := V ∩ par ⁻¹' {p | 0 < templates.part primary p}
  let posOpen : IsOpen positive := rawOn.continuousOn.isOpen_inter_preimage openV
    (isOpen_lt continuous_const (templates.part primary).contMDiff.continuous)
  let posCenter : y ∈ positive := ⟨hy, selected.choose_spec⟩
  let den := fun x : Model => ∑ s : ↥templates.sites, (templates.part s (par x)) ^ 2
  let amps := fun (s : ↥templates.sites) (x : Model) => templates.part s (par x) / Real.sqrt (den x)
  let denominator (x : Model) (hx : x ∈ positive) : 0 < den x := (sq_pos_of_pos hx.2).trans_le
    (Finset.single_le_sum (s := Finset.univ) (f := fun s : ↥templates.sites => (templates.part s (par x)) ^ 2)
      (fun s _ => sq_nonneg _) (Finset.mem_univ primary))
  let partition (x : Model) (hx : x ∈ positive) : (∑ s : ↥templates.sites, (amps s x) ^ 2) = 1 := by
    have hd := denominator x hx
    simp only [amps, div_pow, Real.sq_sqrt hd.le, ← Finset.sum_div]; exact div_self hd.ne'
  let perSite := fun (site : ↥templates.sites) (atSite : par y ∈ tsupport (templates.part site)) =>
    prepaidPerSite Tile jg gm gmPos coords K C D₁ E₀ μ L i₀ l₀ compact cn cd ce epos resc bought
      upd V openV onD liftY test rawOn onto undo sameStress haar compactBody mass y hy base a ha har frame site atSite
  let initial := (perSite primary (subset_tsupport _ selected.choose_spec.ne')).1.1.1
  let participants := Finset.univ.filter (fun s : ↥templates.sites => par y ∈ tsupport (templates.part s))
  let elected := fun s : ↥participants => perSite s.val (Finset.mem_filter.mp s.property).2
  let fund := fun s : ↥participants => (elected s).1.1.1
  let rows := fun s : ↥participants => (fund s).2.2.2.2.2.choose
  let off := Finset.univ \ participants
  let outside := fun s : ↥off => V ∩ par ⁻¹' (tsupport (templates.part s.val))ᶜ
  let neighborhood := positive ∩ ((⋂ s : ↥participants, (rows s).window) ∩ (⋂ s : ↥off, outside s))
  let subWindow (s : ↥participants) : neighborhood ⊆ (rows s).window := fun _ hx => mem_iInter.mp hx.2.1 s
  let opened : IsOpen neighborhood := posOpen.inter ((isOpen_iInter_of_finite (fun s => (rows s).opened)).inter
    (isOpen_iInter_of_finite (fun s => rawOn.continuousOn.isOpen_inter_preimage openV (isClosed_tsupport _).isOpen_compl)))
  let centerIn : y ∈ neighborhood := ⟨posCenter, mem_iInter.mpr (fun s => (rows s).center), mem_iInter.mpr fun s =>
    ⟨hy, fun active => (Finset.mem_sdiff.mp s.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, active⟩)⟩⟩
  let activeSquares (x : Model) (hx : x ∈ neighborhood) : (∑ s : ↥participants, (amps s.val x) ^ 2) = 1 := by
    rw [Finset.sum_coe_sort participants (fun s => (amps s x) ^ 2)]
    calc
      _ = ∑ s : ↥templates.sites, (amps s x) ^ 2 := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro s hs no
        have outsideAt := (mem_iInter.mp hx.2.2 ⟨s, Finset.mem_sdiff.mpr ⟨hs, no⟩⟩).2
        have zero : templates.part s (par x) = 0 := by by_contra h; exact outsideAt (subset_tsupport _ h)
        simp only [amps, zero, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ = 1 := partition x hx.1
  let full := prepaid_aggregate_full_step upd rows neighborhood subWindow activeSquares
  let correction := prepaid_aggregate_correction_step upd rows neighborhood (fun _ hx => onD hx.1.1)
    (fun C x hx v hv => (full C).2 x hx v hv)
  let commonPositive := prepaid_aggregate_commonPositive_step upd rows neighborhood opened centerIn subWindow
    (fun C x hx v hv => (full C).2 x hx v hv)
  let amount : (∑ s : ↥participants, (templates.tags s.val).card) ≤ ∑ s : ↥templates.sites, (templates.tags s).card := by
    rw [Finset.sum_coe_sort participants (fun s => (templates.tags s).card)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  let original := And.intro initial.2.1 (And.intro initial.2.2.1 (And.intro initial.2.2.2.1 initial.2.2.2.2.1))
  let supported := And.intro fund (And.intro opened (And.intro centerIn (And.intro subWindow
    (And.intro activeSquares (And.intro full correction)))))
  let aggregate := And.intro initial.1 (And.intro original (And.intro amount (And.intro supported commonPositive)))
  let positions := fun (regular : ∀ z ∈ V, ContDiffAt ℝ 2 (F₀ ∘ (ep.symm : Model → M)) z)
      (C : ↥participants → ℝ) =>
    let pos := native_spatial_remainder_normal_position upd neighborhood opened
      (fun _ hx => onD hx.1.1) (fun x => ∑ s : ↥participants, ∑ t, (rows s).intensity (C s) x t • (rows s).column x t)
      (full C).1 (correction C)
    And.intro pos.1 (And.intro pos.2.1 (And.intro pos.2.2.1 (And.intro pos.2.2.2.1
      (fun x (hx : x ∈ neighborhood) => pos.2.2.2.2 x hx (regular x hx.1.1)))))
  let srcBody (s : ↥participants) (t : ↥(templates.tags s.val)) :=
    let lab := templates.labelAt t.val.val false
    L i₀ 1 lab.val.val (facts.cell ⟨i₀, l₀, false⟩ lab).d
  let Source := fun s : ↥participants => Σ t : ↥(templates.tags s.val), ↥(srcBody s t)
  let covers := fun (x : Model) (hx : x ∈ neighborhood) =>
    let atSite (s : ↥participants) :=
      let spatial := (fund s).2.2.1
      let here : x ∈ spatial.choose := (fund s).2.2.2.2.2.choose_spec.1 ▸ subWindow s hx
      spatial.choose_spec.2.2.2.choose_spec.2.2.2.2.2 x here
    let tagged := fun s : ↥participants => (atSite s).choose_spec.2.2
    let Q (s : ↥participants) : PhysicalMeanMenu upd x (onD hx.1.1) (Source s) := (tagged s).choose
    let label := fun s : ↥participants => (tagged s).choose_spec.2.2.2.choose
    let signed (s : ↥participants) : (Q s).Signed := (tagged s).choose_spec.2.2.2.choose_spec.2.2.2.2.1
    let col (s : ↥participants) (j : Fin (Q s).count) : (Q s).column j = (rows s).column x (label s j) := by
      rw [(fund s).2.2.2.2.2.choose_spec.2.1]
      exact ((tagged s).choose_spec.2.2.2.choose_spec.2.2.2.1 j).trans ((atSite s).choose_spec.1 _).symm
    let weight (s : ↥participants) (b : ℝ) (j : Fin (Q s).count) :
        (Q s).intensity b (amps s.val x) (upd.forcing x) j = (rows s).intensity b x (label s j) := by
      rw [(fund s).2.2.2.2.2.choose_spec.2.2]
      let here : x ∈ (fund s).2.2.1.choose := (fund s).2.2.2.2.2.choose_spec.1 ▸ subWindow s hx
      exact ((fund s).2.2.2.2.1.2 x here b).1 j
    let countEq : (∑ s : ↥participants, (Q s).count) = ∑ s : ↥participants, Fintype.card ↥(templates.tags s.val) :=
      Finset.sum_congr rfl (fun s _ => (tagged s).choose_spec.1)
    let countCard : (∑ s : ↥participants, (Q s).count) = ∑ s : ↥participants, (templates.tags s.val).card :=
      Finset.sum_congr rfl (fun s _ => (tagged s).choose_spec.1.trans (Fintype.card_coe _))
    let labels : ∀ s : ↥participants, ∃ e : Fin (Q s).count ≃ ↥(templates.tags s.val),
        (∀ j, (Q s).column j = (rows s).column x (e j)) ∧
        ∀ b j, (Q s).intensity b (amps s.val x) (upd.forcing x) j = (rows s).intensity b x (e j) :=
      fun s => ⟨label s, col s, weight s⟩
    let step := prepaid_covers_step upd rows Q signed label col weight countEq (activeSquares x hx)
      (fun C hC => (commonPositive.choose_spec.2.choose_spec.2.2.2 C hC).1)
    let cover := fun gate : ↥participants → ℝ => native_supported_mean_cover upd (onD hx.1.1) Q signed
      (fun s => amps s.val x) gate (activeSquares x hx)
    let sizeCard (gate : ↥participants → ℝ) :
        (∑ i, ((cover gate).choose.menu i).count) = ∑ s : ↥participants, (templates.tags s.val).card :=
      (step.1 gate).1.trans (Finset.sum_congr rfl (fun s _ => Fintype.card_coe _))
    And.intro countCard (And.intro labels (And.intro (fun gate => And.intro (cover gate)
      (And.intro (sizeCard gate) (step.1 gate).2)) step.2))
  let coreRoom := commonPositive.choose_spec.2
  let radial := Metric.isOpen_iff.mp coreRoom.choose_spec.1 y coreRoom.choose_spec.2.1
  let radius := radial.choose / 2
  let positiveRadius : 0 < radius := half_pos radial.choose_spec.1
  let K₀ := Metric.closedBall y radius
  let buffered : K₀ ⊆ coreRoom.choose :=
    (Metric.closedBall_subset_ball (half_lt_self radial.choose_spec.1)).trans radial.choose_spec.2
  let inW : K₀ ⊆ neighborhood := buffered.trans coreRoom.choose_spec.2.2.1
  let cutoff := Classical.choice (PrimaryGaussianTransport.exists_nativeMaterialBuffer
    (Metric.closedBall (0 : Model) 1) (Metric.ball 0 2) (isCompact_closedBall _ _) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)))
  let materials := fun (s : ↥participants) (t : ↥(templates.tags s.val)) =>
    (elected s).1.1.2 K₀ (isCompact_closedBall _ _) (inW.trans (subWindow s))
      cutoff.cutoff cutoff.smooth cutoff.compact t
  let damping := fun (s : ↥participants) (t : ↥(templates.tags s.val)) => (materials s t).1.choose_spec.choose.dampingFloor
  let fl := prepaid_ground_floor_step damping (fun s t => (materials s t).1.choose_spec.choose.positive)
  let common := fun (s : ↥participants) (t : ↥(templates.tags s.val)) (x : Model) (hx : x ∈ K₀)
      (θ : NativeMarkSource 96 (facts.cell ⟨i₀, l₀, false⟩ (templates.labelAt t.val.val false)).d)
      (ht : θ ∈ srcBody s t) (d : ℝ) (hd : d ∈ Icc (0 : ℝ) 1) (v : Model) =>
    (mul_le_mul_of_nonneg_right (fl.2 s t) (sq_nonneg ‖v‖)).trans ((materials s t).2.2.1 x hx θ ht d hd v)
  let buffer := And.intro positiveRadius (And.intro buffered (And.intro cutoff.compact
    (And.intro cutoff.smooth (fun x (hx : x ∈ Metric.closedBall (0 : Model) 1) => cutoff.plateau (cutoff.includes hx)))))
  let ground := And.intro buffer (And.intro materials (And.intro fl.1 common))
  And.intro (And.intro (And.intro aggregate positions) covers) ground

end PrepaidTemplateAggregate

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
