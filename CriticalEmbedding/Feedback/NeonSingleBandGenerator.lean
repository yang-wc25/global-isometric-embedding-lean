import CriticalEmbedding.Feedback.PhysicalOrderMean
import CriticalEmbedding.Feedback.PhysicalJointLayers
import CriticalEmbedding.Feedback.PhysicalJointApplication
import CriticalEmbedding.Feedback.PhysicalMeasuredStencils
import CriticalEmbedding.Feedback.PhysicalPlacedHermite
import CriticalEmbedding.Feedback.PhysicalNativeFamily
import CriticalEmbedding.Feedback.PhysicalPrimaryDraw
import CriticalEmbedding.Feedback.PhysicalSignedExtension

/-!
# Single-Band Generator and Multi-Band Closure into `PhysicalOrderMean.installed_grid_mean_at`

Chains the verified `origin/main` room-level and band-level leaves:
- `PhysicalJointLayers.joint_layer_entry` (pre-site `PreparedLayout` + `EntryForRoomsWith`),
- `PhysicalNativeFamily.physical_native_family` (native Gaussian family + energy agreement),
- `physical_native_unit_coefficients` (automatic construction of `G.Coefficients a unitIntensity`,
  eliminating `unit`, `gate`, and `compactCenters` via smooth neighborhood cutoffs),
- `PhysicalJointApplication.realize_joint_room` (room `NormalPlan` + quadrature accuracy),
- `PhysicalPlacedHermite.registered_room_placements` (`PlacedReturn` + `SolvedColumn`),
- `PhysicalMeasuredStencils.measured_stencils` (`PhysicalBand` + `HistoryLayerLabels` +
  `LocalNormals` + `SolvedGrid`),
- `PhysicalOrderMean.installed_grid_mean_at` (`T`, `family`, `U = total family s`,
  `Nonempty (MaterialGridMeanData ... (compactPhysicalBook cost) U V Z 0)`), and
- `PhysicalPrimaryDraw.primary_draw_cover` (`MixedPrimaryCover site U` + `HistoryLayerLabels`
  palette/velocity/carrier visibility on the exact same `U`).

All pre-site parameters, thresholds, scale inequalities, `gate`/`compactCenters`/`unit`
coefficients, `G : SpatialGaussianFamily`, `FixedJointHaarEstimate`, `NormalPlan`,
`SolvedColumn`, `LocalNormals`, and `SolvedGrid` are constructed internally in strict
legal quantifier order, cleanly isolating the exact minimal remaining room-covering and
spectral/Hermite-profile hypotheses.
-/

noncomputable section

open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical

namespace CriticalEmbedding.Feedback.PhysicalBand

open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1
  Convergence.Smoothing CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
  Correction.IntegerCarriers CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets
  RealizedNormalMean Endpoint.SpatialGaussianFamily Endpoint.PhysicalAngles
  Endpoint.GaussianPrimary Endpoint.PhysicalSampleRoom
  PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
  GlobalEmbedding.Upgrade

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance neonChartFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))

@[reducible] private local instance neonChartFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private abbrev neonBandShapeAdd (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] :
    AddCommMonoid (StrongDual ℝ V × ChartForm V × ChartForm V × W × W) := by
  letI : AddCommMonoid (StrongDual ℝ V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] ℝ))
  letI : AddCommMonoid (ChartForm V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] StrongDual ℝ V))
  infer_instance

attribute [local instance 2500] neonBandShapeAdd

universe uIdx uM uRoom uJ uF uTest

local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: Parameter-stripped geometric, measure, and unit-coefficient helpers -/

/-- Exact predecessor order function linking `PhysicalOrderMean.installed_grid_mean_at`'s
`historyGrade` to `PhysicalJointApplication.realize_joint_room`'s `sufficient` bound. -/
def singleBandOrderNeed (n N q_mom degree : ℕ) (k : ℕ) : ℕ :=
  max (k + q_mom + n + 1) (N + 3) + degree

private def roomWidthPos (stage : ℕ) {h : ℝ} (hp : 0 < h) : Pos :=
  ⟨33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp _)) (by norm_num)⟩

private def transportMomentRule {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ν₁ ν₂ : Measure Ω} {φ : Ω → V} {L : ℕ} (h : ν₁ = ν₂)
    (r : PositiveMomentRule ν₁ φ L) : PositiveMomentRule ν₂ φ L := by
  subst h
  exact r

private theorem transportMomentRule_node {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ν₁ ν₂ : Measure Ω} {φ : Ω → V} {L : ℕ} (h : ν₁ = ν₂)
    (r : PositiveMomentRule ν₁ φ L) : (transportMomentRule h r).node = r.node := by
  cases h; rfl

private theorem menu_mark_eq_of_eq {n : ℕ} {P : Type*} {K : Set P}
    {m₁ m₂ : CenteredGaussianMenu K n} (h : m₁ = m₂)
    (z : ℝ × E n) (θ : K) (v : BroadShape n)
    (hv : m₂.mark θ z = nativeSheetEntry m₂.size z.1 v) :
    nativeSheetEntry m₁.size z.1 v = m₁.mark θ z := by
  subst h
  exact hv.symm

private theorem ball_eight_subset_closedBall_sixteen {n : ℕ} (c : E n) (u : Pos) :
    ball c (8 * (u : ℝ)) ⊆ closedBall c (16 * (u : ℝ)) :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [u.property]))

private theorem closedBall_four_subset_ball_thirtytwo {n : ℕ} (c : E n) (u : Pos) :
    closedBall c (4 * (u : ℝ)) ⊆ ball c (32 * (u : ℝ)) :=
  closedBall_subset_ball (by linarith only [u.property])

private theorem weightedJetBound_of_eventuallyEq {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} {r : Pos} {S : Set U} {f g : U → V} {B : ℝ}
    (heq : ∀ x ∈ S, f =ᶠ[𝓝 x] g) (hb : WeightedJetBound k r S g B) :
    WeightedJetBound k r S f B := by
  refine ⟨hb.1, fun j hj x hx => ?_⟩
  rw [((heq x hx).iteratedFDeriv ℝ j).eq_of_nhds]
  exact hb.2 j hj x hx

private theorem native_broadShape_contDiffOn {n k : ℕ} {M : Type uM} {S Z P : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {e : OpenPartialHomeomorph M (E n)} {F : M → E (criticalDim n)} {σ : ℝ}
    {«D» : NormalMeanChart S k F e σ} {basis : Module.Basis (Fin n) ℝ (E n)}
    {dC : E n → E n →L[ℝ] S →L[ℝ] E k} {ξ : E n × Z → StrongDual ℝ (E n)} {o : E n × Z}
    (field : NativeAngularField «D» basis dC ξ o)
    (offset : E n → Z) (W : Set (E n)) (opW : IsOpen W) (reg : ContDiffOn ℝ ∞ offset W)
    (read : P →L[ℝ] Z) (ρ : ℝ) :
    let U : Set (P × E n) := {p | p.2 ∈ W ∧ (p.2, offset p.2 + ρ • read p.1) ∈ field.guard}
    IsOpen U ∧
      ContDiffOn ℝ ∞ (fun p : P × E n => field.physicalShape offset p.2 (ρ • read p.1)) U := by
  intro U
  let src : Set (P × E n) := (Prod.snd : P × E n → E n) ⁻¹' W
  let phase : P × E n → E n × Z := fun p => (p.2, offset p.2 + ρ • read p.1)
  have hsrc : IsOpen src := opW.preimage continuous_snd
  have hphase : ContDiffOn ℝ ∞ phase src :=
    contDiffOn_snd.prodMk
      ((reg.comp contDiffOn_snd (fun _ h => h)).add
        ((read.contDiff.comp contDiff_fst).const_smul ρ).contDiffOn)
  have hU_eq : U = src ∩ phase ⁻¹' field.guard := rfl
  have hU : IsOpen U := by
    rw [hU_eq]
    exact hphase.continuousOn.isOpen_inter_preimage hsrc field.isOpen_guard
  have hsm : ContDiffOn ℝ ∞ phase U := hphase.mono inter_subset_left
  have hmaps : Set.MapsTo phase U field.guard := fun _ h => h.2
  let std := EuclideanSpace.equiv (Fin n) ℝ
  refine ⟨hU, ?_⟩
  exact (field.face.comp hsm hmaps).prodMk
    (((field.hessianForm_smooth std Complex.imCLM).comp hsm hmaps).prodMk
      (((field.hessianForm_smooth std Complex.reCLM).comp hsm hmaps).prodMk
        (((field.realGround_smooth 0).comp hsm hmaps).prodMk
          ((field.realGround_smooth 1).comp hsm hmaps))))

private theorem physicalNativeMenu_fields {n k : ℕ} {M : Type uM} {S Z P : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {e : OpenPartialHomeomorph M (E n)} {F : M → E (criticalDim n)} {σ : ℝ}
    {«D» : NormalMeanChart S k F e σ} {basis : Module.Basis (Fin n) ℝ (E n)}
    {dC : E n → E n →L[ℝ] S →L[ℝ] E k} {ξ : E n × Z → StrongDual ℝ (E n)} {o : E n × Z}
    (field : NativeAngularField «D» basis dC ξ o)
    (offset : E n → Z) (W : Set (E n)) (opW : IsOpen W) (reg : ContDiffOn ℝ ∞ offset W)
    (K : Set P) (read : P →L[ℝ] Z) (ρ : ℝ)
    (inside : ∀ x ∈ W, ∀ θ : K, (x, offset x + ρ • read θ.val) ∈ field.guard)
    (gate : E n → ℝ) (sg : ContDiff ℝ ∞ gate) (gs : tsupport gate ⊆ W)
    {M_menu : CenteredGaussianMenu K n}
    (heq : M_menu = field.physicalNativeMenu offset W opW reg K read ρ inside gate sg gs) :
    M_menu.size = 1 ∧
    M_menu.cutoff = physicalGroundCutoff n ∧
    (∀ (rate cap : ℝ) (pos : 0 < rate),
      M_menu.coordinate = (groundParameterMenu n rate cap pos).coordinate) ∧
    (M_menu.grade = fun _ => 0) ∧
    (M_menu.multi = fun _ _ => 0) := by
  subst heq
  exact ⟨rfl, rfl, fun _ _ _ => rfl, rfl, rfl⟩

private theorem singleHistoryMark_native_eq {n k : ℕ} {M : Type uM} {S Z P : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {e : OpenPartialHomeomorph M (E n)} {F : M → E (criticalDim n)} {σ : ℝ}
    {«D» : NormalMeanChart S k F e σ} {basis : Module.Basis (Fin n) ℝ (E n)}
    {dC : E n → E n →L[ℝ] S →L[ℝ] E k} {ξ : E n × Z → StrongDual ℝ (E n)} {o : E n × Z}
    (field : NativeAngularField «D» basis dC ξ o)
    (offset : E n → Z) (W : Set (E n)) (opW : IsOpen W) (reg : ContDiffOn ℝ ∞ offset W)
    (K : Set P) (read : P →L[ℝ] Z) (ρ : ℝ)
    (inside : ∀ x ∈ W, ∀ θ : K, (x, offset x + ρ • read θ.val) ∈ field.guard)
    (gate : E n → ℝ) (sg : ContDiff ℝ ∞ gate) (gs : tsupport gate ⊆ W)
    {M_menu : CenteredGaussianMenu K n}
    (heq : M_menu = field.physicalNativeMenu offset W opW reg K read ρ inside gate sg gs)
    (hs : M_menu.size = 1) (θ : K) (d₁ : ℝ) (z : E n) (hone : gate z = 1) :
    let v := field.physicalShape offset z (ρ • read θ.val)
    singleHistoryMark (M_menu.mark θ (d₁, z)) hs =
      (⟨d₁, 1, v.1, v.2.1, v.2.2.1, fun _ => v.2.2.2.1, fun _ => v.2.2.2.2⟩ :
        PolynomialMark (Fin 1) n (criticalDim n)) := by
  subst heq
  intro v
  change (⟨d₁, 1, (gate z • v).1, (gate z • v).2.1, (gate z • v).2.2.1,
    fun _ => (gate z • v).2.2.2.1, fun _ => (gate z • v).2.2.2.2⟩ :
      PolynomialMark (Fin 1) n (criticalDim n)) = _
  rw [hone, one_smul]

private theorem placedReturn_congr {n k₀ ℓ : ℕ} {idx : Type uIdx} {M : Type uM} {S : Type}
    [Fintype idx] [DecidableEq idx] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M} {i : idx}
    {N : NormalMeanChart S k₀ site.reference (site.chart i) site.σ}
    {ρ : ℝ} {O₁ O₂ : Set (E n)} {z : E n} {w : Pos}
    {m₁ m₂ : PolynomialMark (Fin 1) n (criticalDim n)}
    {trace : (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) →
      (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop}
    {u v : M → E (criticalDim n)}
    (hO : O₁ = O₂) (hm : m₁ = m₂)
    (h : PlacedReturn (site := site) (i := i) N ℓ ρ O₁ z w m₁ trace u v) :
    PlacedReturn (site := site) (i := i) N ℓ ρ O₂ z w m₂ trace u v := by
  subst hO
  subst hm
  exact h

/-- Construct `unit : ∀ a, G.Coefficients a unitIntensity` automatically for any
native family `G` produced by `SpatialGaussianFamily.physical_native_family`,
together with its buffer, constant density, compact center collar, germ equality
on `Kθ × compactCenters`, and `WeightedJetBound` transfer from the raw geometric
`physicalShape` to `flightRawShape`. -/
theorem physical_native_unit_coefficients
    {n k : ℕ} {idx : Type uIdx} {M : Type uM} {I P S : Type}
    [Fintype idx] [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    {Kθ : Set P} (hKθ : IsCompact Kθ)
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M} {i : idx} {σ : ℝ}
    {F : M → E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
    {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
    {Y : I → Type} [∀ a, NormedAddCommGroup (Y a)] [∀ a, NormedSpace ℝ (Y a)]
    [∀ a, FiniteDimensional ℝ (Y a)] [∀ a, MeasurableSpace (Y a)] [∀ a, BorelSpace (Y a)]
    {basis : Module.Basis (Fin n) ℝ (E n)}
    {ξ : ∀ a, E n × Y a → StrongDual ℝ (E n)} {anchor : ∀ a, E n × Y a}
    (field : ∀ a, NativeAngularField «D» basis (fderiv ℝ «D».row) (ξ a) (anchor a))
    (offset : ∀ a, E n → Y a) (read : ∀ a, P →L[ℝ] Y a)
    (W : Set (E n)) (opW : IsOpen W) (reg : ∀ a, ContDiffOn ℝ ∞ (offset a) W)
    (ρ : ℝ) (inside : ∀ a, ∀ x ∈ W, ∀ θ : Kθ,
      (x, offset a x + ρ • read a θ.val) ∈ (field a).guard)
    (gate : E n → ℝ) (sg : ContDiff ℝ ∞ gate) (gs : tsupport gate ⊆ W)
    (one : ∀ z ∈ «D».domain, gate z = 1)
    (c : E n) (u : Pos) (sub : «D».domain ⊆ ball c (32 * (u : ℝ)))
    (clSub : closure «D».domain ⊆ W)
    (density : I → ℝ≥0)
    (G : SpatialGaussianFamily (site := site) (i := i) A I)
    (hmenu : G.menu = fun a => (field a).physicalNativeMenu (offset a) W opW (reg a) Kθ
      (read a) ρ (inside a) gate sg gs)
    (hcenters : ∀ a, G.centers a = closure «D».domain)
    (hjac : ∀ a, G.jacobian a = fun _ => 1)
    (hwt : ∀ a, G.weights a = fun _ _ => density a) :
    ∃ (compactCenters : Set (E n)) (unit : ∀ a, G.Coefficients a unitIntensity),
      IsCompact compactCenters ∧
      closure «D».domain ⊆ interior compactCenters ∧
      compactCenters ⊆ W ∧
      (∀ a, (unit a).buffer = (Prod.snd : ℝ × E n → E n) ⁻¹' «D».domain) ∧
      (∀ a, (unit a).density = fun _ => (density a : ℝ)) ∧
      (∀ a, (unit a).compactCenters = compactCenters) ∧
      (∀ a, ∀ x ∈ compactCenters, ∀ θ : Kθ, ∀ d₁ : ℝ,
        (unit a).raw =ᶠ[𝓝 (θ.val, (d₁, x))]
          fun t => nativeSheetEntry (G.menu a).size t.2.1
            ((field a).physicalShape (offset a) t.2.2 (ρ • read a t.1))) ∧
      (∀ a (m₀ : ℕ) (w₀ : Pos) (B₀ : ℝ) (mark : Fin (G.menu a).size),
        WeightedJetBound m₀ w₀ {t : P × (ℝ × E n) | t.1 ∈ Kθ ∧ t.2.2 ∈ «D».domain}
          (fun t => (field a).physicalShape (offset a) t.2.2 (ρ • read a t.1)) B₀ →
        WeightedJetBound m₀ w₀ {t : P × (ℝ × E n) | t.1 ∈ Kθ ∧ t.2.2 ∈ «D».domain}
          (flightRawShape mark (unit a).raw) B₀) := by
  have hclCompact : IsCompact (closure «D».domain) :=
    (isCompact_closedBall c (32 * (u : ℝ))).of_isClosed_subset isClosed_closure
      (closure_minimal (sub.trans ball_subset_closedBall) isClosed_closedBall)
  obtain ⟨Kc, hKc, hclInt, hKcW⟩ := exists_compact_between hclCompact opW clSub
  have hpx (a : I) :
      ∃ (Va : Set (P × E n)) (cutPX : P × E n → ℝ),
        IsOpen Va ∧ Kθ ×ˢ Kc ⊆ Va ∧ ContDiff ℝ ∞ cutPX ∧
        tsupport cutPX ⊆ {p : P × E n | p.2 ∈ W ∧ (p.2, offset a p.2 + ρ • read a p.1) ∈ (field a).guard} ∧
        EqOn cutPX (fun _ => 1) Va ∧
        ContDiff ℝ ∞ (fun p : P × E n => cutPX p • (field a).physicalShape (offset a) p.2 (ρ • read a p.1)) := by
    obtain ⟨hUa, hsm⟩ := native_broadShape_contDiffOn (field a) (offset a) W opW (reg a) (read a) ρ
    have hsub : Kθ ×ˢ Kc ⊆ {p : P × E n | p.2 ∈ W ∧ (p.2, offset a p.2 + ρ • read a p.1) ∈ (field a).guard} := by
      rintro ⟨p, x⟩ ⟨hp, hx⟩
      exact ⟨hKcW hx, inside a x (hKcW hx) ⟨p, hp⟩⟩
    obtain ⟨cutPX, Va, hcut, _, hsupp, _, hVa, hKVa, honeVa⟩ :=
      exists_buffer_cutoff (hKθ.prod hKc) hUa hsub
    exact ⟨Va, cutPX, hVa, hKVa, hcut, hsupp, honeVa,
      ground_cut_extension _ hUa _ hsm cutPX hcut hsupp⟩
  choose Va cutPX hVa hKVa hcutPX hsuppPX honePX hsmPX using hpx
  let shapeExt (a : I) : P × (ℝ × E n) → BroadShape n := fun t =>
    cutPX a (t.1, t.2.2) • (field a).physicalShape (offset a) t.2.2 (ρ • read a t.1)
  have hshapeExt_sm (a : I) : ContDiff ℝ ∞ (shapeExt a) :=
    (hsmPX a).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  let unit : ∀ a : I, G.Coefficients a unitIntensity := fun a =>
    { buffer := (Prod.snd : ℝ × E n → E n) ⁻¹' «D».domain
      openBuffer := «D».openDomain.preimage continuous_snd
      centers := fun _ hz => hz
      inside := fun _ hz => hz
      placed := fun z hz => (G.plan a).tube.centers (by rw [hcenters a]; exact subset_closure hz)
      raw := fun t => nativeSheetEntry (G.menu a).size t.2.1 (shapeExt a t)
      smooth := by
        have hs := hshapeExt_sm a
        exact ⟨contDiff_fst.comp contDiff_snd, contDiff_const, hs.fst, hs.snd.fst,
          hs.snd.snd.fst, fun _ => hs.snd.snd.snd.fst, fun _ => hs.snd.snd.snd.snd⟩
      marks := by
        intro z hz θ
        have hmem : (θ.val, z.2) ∈ Va a := hKVa a ⟨θ.property, interior_subset (hclInt (subset_closure hz))⟩
        have hcut1 : cutPX a (θ.val, z.2) = 1 := honePX a hmem
        have hgate1 : gate z.2 = 1 := one z.2 hz
        change nativeSheetEntry (G.menu a).size z.1
            (cutPX a (θ.val, z.2) • (field a).physicalShape (offset a) z.2 (ρ • read a θ.val)) =
          (G.menu a).mark θ z
        rw [hcut1, one_smul]
        exact menu_mark_eq_of_eq (congrFun hmenu a) z θ _ (by
          change nativeSheetEntry 1 z.1
              (gate z.2 • (field a).physicalShape (offset a) z.2 (ρ • read a θ.val)) = _
          rw [hgate1, one_smul]
          rfl)
      density := fun _ => (density a : ℝ)
      smoothDensity := contDiff_const
      certified := fun z _ θ => by
        rw [hjac a, hwt a]
        change (density a : ℝ) = (1 * 1) * (density a : ℝ)
        ring
      compactCenters := Kc
      compact := hKc
      contains := subset_closure.trans (hclInt.trans interior_subset)
      definite := fun p hp x hx y hy => by
        have hcut1 : cutPX a (p, x) = 1 := honePX a (hKVa a ⟨hp, hx⟩)
        change (cutPX a (p, x) • (field a).physicalShape (offset a) x (ρ • read a p)).2.1 y y > 0
        rw [hcut1, one_smul]
        exact (field a).damping_definite (EuclideanSpace.equiv (Fin n) ℝ)
          (inside a x (hKcW hx) ⟨p, hp⟩) y hy }
  have hgerm (a : I) (x : E n) (hx : x ∈ Kc) (θ : Kθ) (d₁ : ℝ) :
      (unit a).raw =ᶠ[𝓝 (θ.val, (d₁, x))]
        fun t => nativeSheetEntry (G.menu a).size t.2.1
          ((field a).physicalShape (offset a) t.2.2 (ρ • read a t.1)) := by
    let O : Set (P × (ℝ × E n)) := (fun t : P × (ℝ × E n) => (t.1, t.2.2)) ⁻¹' Va a
    have hO : IsOpen O := (hVa a).preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have hmem : (θ.val, (d₁, x)) ∈ O := hKVa a ⟨θ.property, hx⟩
    refine Filter.mem_of_superset (hO.mem_nhds hmem) ?_
    intro t ht
    change nativeSheetEntry (G.menu a).size t.2.1
        (cutPX a (t.1, t.2.2) • (field a).physicalShape (offset a) t.2.2 (ρ • read a t.1)) = _
    rw [honePX a ht, one_smul]
  refine ⟨Kc, unit, hKc, hclInt, hKcW, fun _ => rfl, fun _ => rfl, fun _ => rfl, hgerm, ?_⟩
  intro a m₀ w₀ B₀ mark hb
  refine weightedJetBound_of_eventuallyEq (fun t ht => ?_) hb
  have hxKc : t.2.2 ∈ Kc := interior_subset (hclInt (subset_closure ht.2))
  exact (hgerm a t.2.2 hxKc ⟨t.1, ht.1⟩ t.2.1).mono fun s hs => by
    dsimp only [flightRawShape]
    rw [hs]
    rfl

/-! ## Section 2: Single-Room Realization & Hermite Placement Bundle -/

/-- Exact minimal room-level geometric, spectral, quadrature, and Hermite-profile
datum for a single room at band `t : Fin depth`. All derivable objects
(`gate`, `compactCenters`, `G : SpatialGaussianFamily`, `pol : EnergyAgreement`,
`unit : G.Coefficients`, `FixedJointHaarEstimate`, scale bounds, `NormalPlan`,
`SolvedColumn`) are constructed automatically by
`realize_single_joint_room_and_placements`. -/
structure SingleRoomRealizationInput
    {n k stage depth N₀ : ℕ} {idx : Type uIdx} {M : Type uM} {S : Type}
    [Fintype idx] [DecidableEq idx] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))
    (par : PhysicalFeedbackParameters n stage)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (t : Fin depth) (grade q_mom degree order count arityCap cap : ℕ)
    (c R₀ angular spatial Rad cutCost floor rowFee inverseFee cutFee : ℝ)
    {ℓ : ℕ} (fee_h solution : Fin (ℓ + 1) → ℝ) (initial_h freq right : ℝ)
    (grade_h : ℕ → ℕ)
    (owner : idx) (center : E n) (u : Pos)
    (R : NormalMeanChart S k site.reference (site.chart owner) site.σ)
    (mask : M → ℝ) (cut : E n → ℝ)
    (sheets slots : ℕ) (arity : Fin sheets → ℕ)
    (node : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots → ↥(Set.univ.pi fun a : Fin sheets => K (arity a)))
    (trace : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots →
      (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) ℂ) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop) where
  sheets_le : sheets ≤ count
  slots_le : slots ≤ cap
  arity_le : ∀ a, arity a ≤ arityCap
  stress : R.stress = tensor
  seen : R.domain ⊆ site.obs owner
  source : R.domain ⊆ CenteredGaussianMenu.sourceInterior site owner
  domain_ball : R.domain ⊆ ball center (32 * (u : ℝ))
  collar_source : closedBall center (64 * (u : ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site owner
  outer : R.support = closedBall center (8 * (u : ℝ))
  collar : closedBall center (16 * (u : ℝ)) ⊆ R.domain
  inside_target : closure R.domain ⊆ (site.chart owner).target
  metric : S ≃L[ℝ] StrongDual ℝ S
  fixed : ∀ z ∈ R.domain, R.metric z = metric
  geometry : PurchasedNormalRowBounds R metric order R.domain (128 * (u : ℝ)) rowFee inverseFee
  reg_mask : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ mask
  subordinate : tsupport mask ⊆ (site.chart owner).source ∩
    (site.chart owner) ⁻¹' closedBall center (4 * (u : ℝ))
  agree : EqOn cut (mask ∘ ((site.chart owner).symm : E n → M)) (site.chart owner).target
  smooth_cut : ContDiff ℝ ∞ cut
  cut_support : ∀ z, cut z ≠ 0 → z ∈ closedBall center (4 * (u : ℝ))
  jet_cut : WeightedJetBound (N₀ + 3) u univ cut cutFee
  cutPrice : WeightedJetBound (grade + 1) u univ cut cutCost
  rangeCut : ∀ x, cut x ∈ Icc (0 : ℝ) 1
  A : (z : R.domain) → PhysicalMeanCover R z.1 z.2 (Set.univ.pi fun a : Fin sheets => K (arity a))
  labels : ∀ z : R.domain, Fin sheets ≃ ((b : Fin (A z).count) × Fin ((A z).menu b).count)
  law : ∀ z : R.domain, ∀ a : Fin sheets,
    ((A z).menu (labels z a).1).law (labels z a).2 =
      (compactMaterialHaar (Set.univ.pi fun b => K (arity b)) (Measure.pi fun b => μ (arity b))).withDensity
        (fun _ => (productDensity μ K arity a : ℝ≥0∞))
  plateau : ∀ (z : R.domain) b, (A z).mask b ≠ 0 → (A z).guard b = 1
  guard_sq : ∀ (z : R.domain) b, ((A z).guard b) ^ 2 ≤ 1
  weight_bounds : ∀ (z : R.domain) b j, ((A z).menu b).positiveWeight j ∈ Icc floor (count : ℝ)
  basis : Module.Basis (Fin n) ℝ (E n)
  ξ : ∀ a : Fin sheets, E n × Y (arity a) → StrongDual ℝ (E n)
  anchor : ∀ a : Fin sheets, E n × Y (arity a)
  field : ∀ a : Fin sheets, NativeAngularField R basis (fderiv ℝ R.row) (ξ a) (anchor a)
  offset : ∀ a : Fin sheets, E n → Y (arity a)
  read : ∀ a : Fin sheets, (∀ b : Fin sheets, Y (arity b)) →L[ℝ] Y (arity a)
  read_norm : ∀ a, ‖read a‖ ≤ 1
  W : Set (E n)
  openW : IsOpen W
  domain_in_W : closure R.domain ⊆ W
  smooth_offset : ∀ a, ContDiffOn ℝ ∞ (offset a) W
  ρ : ℝ
  ρ_nonneg : 0 ≤ ρ
  ρ_le : ρ ≤ Rad * site.amplitude ^ par.β
  inside_guard : ∀ a, ∀ x ∈ W, ∀ θ : Set.univ.pi (fun b => K (arity b)),
    (x, offset a x + ρ • read a θ.val) ∈ (field a).guard
  column : ∀ z : R.domain, ∀ a : Fin sheets, ∀ θ : Set.univ.pi (fun b => K (arity b)),
    let pt := (z.1, offset a z.1 + ρ • read a θ.val)
    let β := (field a).right pt
    ((A z).menu (labels z a).1).mark (labels z a).2 θ =
      R.complexColumnMark z.1 (ξ a pt) (β 0) (β 1)
        (nativeGaussianMass (markHessianForm ((field a).hessian pt)
          (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))
  shape_angular : ∀ a, ∀ x ∈ W, ∀ θ : Set.univ.pi (fun b => K (arity b)),
    ∀ s ∈ Icc 0 ρ, ∀ j ≤ grade + q_mom + n + 1,
      ‖iteratedFDeriv ℝ j ((field a).physicalShape (offset a) x) (s • read a θ.val)‖ ≤ angular
  shape_damping : ∀ a, ∀ x ∈ W, ∀ θ : Set.univ.pi (fun b => K (arity b)),
    ∀ s ∈ Icc 0 ρ, ∀ y : E n,
      c * ‖y‖ ^ 2 ≤ ((field a).physicalShape (offset a) x (s • read a θ.val)).2.1 y y
  shape_spatial :
    let w : Pos := ⟨bandWidth par depth site.amplitude t.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ a, WeightedJetBound (max (grade + q_mom + n + 1) (N₀ + 3) + degree) w
      {p : (∀ b, Y (arity b)) × (ℝ × E n) |
        p.1 ∈ Set.univ.pi (fun b => K (arity b)) ∧ p.2.2 ∈ R.domain}
      (fun p => (field a).physicalShape (offset a) p.2.2 (ρ • read a p.1)) spatial
  geo_from_labels :
    let w : Pos := ⟨bandWidth par depth site.amplitude t.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ G : SpatialGaussianFamily (site := site) (i := owner) A (Fin sheets), G.labels = labels →
      ∃ geo : ∀ a, G.SelectedLabelGeometry a,
        ∀ a, ForcingJet (max (grade + q_mom + n + 1) (N₀ + 3) + degree) w
              R.domain R.domain (geo a).offset R₀ ∧
            ForcingJet (max (grade + q_mom + n + 1) (N₀ + 3) + degree) w
              R.domain R.domain (geo a).response R₀
  rule :
    let step : Pos := ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
      mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
        (Real.rpow_pos_of_pos site.positive _)⟩
    let Kθ := Set.univ.pi fun b : Fin sheets => K (arity b)
    let laws := Measure.pi fun b : Fin sheets => μ (arity b)
    Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u) step) →
      PositiveMomentRule (samplingProbability (compactMaterialHaar Kθ laws))
        (polynomialMoments (polynomialMomentExponent (σ := Axes (∀ b, Y (arity b))) q_mom)
          (coords Kθ)) slots
  rule_node : ∀ a j, (rule a j).node = node a j
  source_row_geo :
    let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ cG G₀ R₀' R_B F₀' E₀',
      PhysicalSourceRowGeometry R.stress site.σ
        (site.reference ∘ ((site.chart owner).symm : E n → M)) R.frame
        (fun _ : E n => ContinuousLinearMap.id ℝ (E k))
        (ball center (8 * (u : ℝ))) (ball center (8 * (u : ℝ)))
        (registeredPrimaryWidth d) 1 order cG G₀ R₀' R_B F₀' E₀'
  profiles :
    let h := site.amplitude
    let d : Pos := ⟨bandWidth par depth h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₀ := registeredPrimaryWidth d
    let vals := registeredFineValues fee_h h par.η (7 * (blockExponent stage / 5120)) initial_h
    ∀ a j l,
      let z := physicalLatticeSite (bandWidth par depth h t.succ.val * h ^ par.β) j.val
      let θ := node a j l
      let pt := (z, offset a z + ρ • read a θ.val)
      let v := (field a).physicalShape (offset a) z (ρ • read a θ.val)
      let mk : PolynomialMark (Fin 1) n (criticalDim n) :=
        ⟨(d : ℝ), 1, v.1, v.2.1, v.2.2.1, fun _ => v.2.2.2.1, fun _ => v.2.2.2.2⟩
      z ∈ tsupport (flightWindow center u) → cut z ≠ 0 → flightWindow center u z ≠ 0 →
      ‖broadEntries 0 mk‖ ≤ freq ∧ ‖(field a).right pt‖ ≤ right ∧
      ∃ (A₁ D₁ : ℕ → SchwartzMap (E n) ℂ) (a₁ b₁ : ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))),
        trace a j l ((field a).right pt) A₁ D₁ a₁ b₁ ∧ D₁ 0 = 0 ∧
        (∀ y, A₁ 0 y = registeredPrimaryScale d₀ *
          (physicalSchwartzChirp 2 0 mk.chirp y * (Real.exp (-mk.damping y y) : ℂ))) ∧
        ∀ p : Fin (ℓ + 1), ∀ j' ≤ grade_h p.val, RegisteredProfileCosts (grade_h p.val) j'
          (A₁ p.val) (D₁ p.val) (a₁ p.val) (b₁ p.val)
          (solution p * h ^ (-par.η) * ((d₀ : ℝ) ^ 3 * vals p.val))

/-- Exact single-room realization and Hermite placement specification consumed
by `PhysicalMeasuredStencils.measured_stencils`. -/
def SingleRoomRealization
    {n k stage depth N₀ : ℕ} {idx : Type uIdx} {M : Type uM} {S : Type}
    [Fintype idx] [DecidableEq idx] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (count arityCap q_mom cap : ℕ) (mass c : ℝ) (hc : 0 < c)
    (grade degree : Fin depth → ℕ)
    (initial floor R₀ angular spatial Rad cutCost total atom bill normal : Fin depth → ℝ)
    (t : Fin depth)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (order : ℕ) (rowFee inverseFee cutFee : ℝ)
    {ℓ : ℕ} (credit L_acc α freq right : ℝ)
    (fee_h solution : Fin (ℓ + 1) → ℝ) (initial_h : ℝ) (grade_h : ℕ → ℕ)
    (owner : idx) (center : E n) (u : Pos)
    (R : NormalMeanChart S k site.reference (site.chart owner) site.σ)
    (mask : M → ℝ) (cut : E n → ℝ)
    (sheets slots : ℕ) (arity : Fin sheets → ℕ)
    (node : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots → ↥(Set.univ.pi fun a : Fin sheets => K (arity a)))
    (trace : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots →
      (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) ℂ) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop)
    (data : SingleRoomRealizationInput (N₀ := N₀) μ K par site tensor t (grade t) q_mom (degree t)
      order count arityCap cap c (R₀ t) (angular t) (spatial t) (Rad t) (cutCost t) (floor t)
      rowFee inverseFee cutFee fee_h solution initial_h freq right grade_h
      owner center u R mask cut sheets slots arity node trace) : Prop :=
  let h := site.amplitude
  let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let d : Pos := ⟨bandWidth par depth h t.succ.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let step : Pos := ⟨bandWidth par depth h t.succ.val * h ^ par.β,
    mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
      (Real.rpow_pos_of_pos site.positive _)⟩
  let Kθ := Set.univ.pi fun a : Fin sheets => K (arity a)
  let χ := flightWindow center u
  let compact := flight_window_compact center u
  let sites := physicalLatticeSites (tsupport χ) compact step
  let φ := polynomialMoments
    (polynomialMomentExponent (σ := Axes (∀ a : Fin sheets, Y (arity a))) q_mom) (coords Kθ)
  let baseC := historyPurchaseBase tensor (R₀ t) (initial t) (floor t)
  let err := bandContinuumFee tensor c (spatial t) (R₀ t) mass baseC hc
    (historyPurchaseFee tensor (degree t) (max (grade t + q_mom + n + 1) (N₀ + 3))
      count c (spatial t) (R₀ t) mass (initial t) (floor t) hc)
    (degree t) (grade t) q_mom count (cutCost t) + (count : ℝ) * (mass * total t)
  ∃ (G : SpatialGaussianFamily (site := site) (i := owner) data.A (Fin sheets))
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (r : Fin sheets → ↥sites → PositiveMomentRule (samplingProbability G.law₀) φ slots),
    G.law₀ = compactMaterialHaar Kθ (Measure.pi fun a => μ (arity a)) ∧
    let family := fun a => PhysicalStencil.fromPolynomialRule q_mom (coords Kθ) step χ compact (r a)
    let A₁ := G.activeRoom pol T baseC (degree t) step d cut family
    (∀ a j, (r a j).node = node a j) ∧
    (∀ a j,
      (∑ b, G.law₀.real univ * (r a j).weight b) = G.law₀.real univ ∧
      (∑ b, (G.law₀.real univ * (r a j).weight b) • φ ((r a j).node b)) = ∫ θ, φ θ ∂G.law₀) ∧
    (∀ p : A₁.Point, cut (physicalLatticeSite (step : ℝ) (A₁.code p).2.2) ≠ 0) ∧
    (∃ P : NormalPlan.{_, _, 0} S site T (N₀ + 2) v d,
      P.owner = owner ∧ P.mask = mask ∧ P.region = (site.chart owner).symm '' R.support ∧
      (earlyNormalChartPrice atlas win (N₀ + 2) : ℝ) * P.price ≤ |normal t| * h ^ (-par.η) ∧
      (Injective A₁.code ∧ ∀ p : A₁.Point, (A₁.code p).1 < count ∧ (A₁.code p).2.1 < cap) ∧
      (∀ p : A₁.Point,
        let z := physicalLatticeSite (step : ℝ) (A₁.code p).2.2
        A₁.mass p ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom t) ∧
        IsClosed (A₁.body p) ∧ A₁.body p ⊆ P.region ∧
        tsupport (A₁.positions.realPosition p) ⊆ A₁.body p ∧
        tsupport (A₁.positions.imagPosition p) ⊆ A₁.body p ∧
        ∀ x ∈ A₁.body p, ‖site.chart P.owner x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
      ForcingJet (grade t) d P.chart.domain P.chart.support
        (P.nominal - A₁.reading (site.chart P.owner))
        (err * h ^ (3 * blockExponent stage / 8192))) ∧
    (∀ p : A₁.Point, ∃ f g : M → E (criticalDim n),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ f ∧
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ g ∧
      tsupport f ⊆ A₁.body p ∧ tsupport g ⊆ A₁.body p ∧
      (∃ (j : Fin sheets) (a : ↥sites) (b : Fin slots),
        let z := physicalLatticeSite (step : ℝ) a.val
        let θ := node j a b
        let v_sh := (data.field j).physicalShape (data.offset j) z (data.ρ • data.read j θ.val)
        let mk : PolynomialMark (Fin 1) n (criticalDim n) :=
          ⟨(d : ℝ), 1, v_sh.1, v_sh.2.1, v_sh.2.2.1, fun _ => v_sh.2.2.2.1, fun _ => v_sh.2.2.2.2⟩
        A₁.code p = ((Fintype.equivFin (Fin sheets) j).val, b.val, a.val) ∧
        (r j a).node b = node j a b ∧
        A₁.mass p = G.siteMass pol T baseC (degree t) j step d
          (fun x => cut x * χ x) z (node j a b) ((r j a).weight b) ∧
        PlacedReturn (site := site) (i := owner) R ℓ (h ^ par.β)
          (ball center (8 * (u : ℝ))) z d mk (trace j a b) f g) ∧
      ∀ (W₀ U₀ : QuarticWeight n M) (j' : Fin W₀.count) (l' : Fin U₀.count),
        W₀.realField j' = A₁.positions.realPosition p →
        W₀.imagField j' = A₁.positions.imagPosition p →
        U₀.realField l' = f → U₀.imagField l' = g →
        SolvedColumn.{_, _, _, 0} (W := W₀) (T := U₀) S par (grade t) order 2 credit L_acc α
          (bill t) site d owner j' l' (A₁.body p))

private def RoomHermiteOutput
    {n k stage depth N₀ : ℕ} {idx : Type uIdx} {M : Type uM} {S : Type}
    [Fintype idx] [DecidableEq idx] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))
    (par : PhysicalFeedbackParameters n stage)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (count arityCap q_mom cap : ℕ) (c : ℝ)
    (grade degree : Fin depth → ℕ)
    (initial floor R₀ angular spatial Rad cutCost bill : Fin depth → ℝ)
    (t : Fin depth)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (order : ℕ) (rowFee inverseFee cutFee : ℝ)
    {ℓ : ℕ} (credit L_acc α freq right : ℝ)
    (fee_h solution : Fin (ℓ + 1) → ℝ) (initial_h : ℝ) (grade_h : ℕ → ℕ)
    (owner : idx) (center : E n) (u : Pos)
    (R : NormalMeanChart S k site.reference (site.chart owner) site.σ)
    (mask : M → ℝ) (cut : E n → ℝ)
    (sheets slots : ℕ) (arity : Fin sheets → ℕ)
    (node : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots → ↥(Set.univ.pi fun a : Fin sheets => K (arity a)))
    (trace : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots →
      (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) ℂ) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop)
    (data : SingleRoomRealizationInput (N₀ := N₀) μ K par site tensor t (grade t) q_mom (degree t)
      order count arityCap cap c (R₀ t) (angular t) (spatial t) (Rad t) (cutCost t) (floor t)
      rowFee inverseFee cutFee fee_h solution initial_h freq right grade_h
      owner center u R mask cut sheets slots arity node trace)
    (G : SpatialGaussianFamily (site := site) (i := owner) data.A (Fin sheets))
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (rG : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      PositiveMomentRule (samplingProbability G.law₀)
        (polynomialMoments
          (polynomialMomentExponent (σ := Axes (∀ a : Fin sheets, Y (arity a))) q_mom)
          (coords (Set.univ.pi fun a : Fin sheets => K (arity a)))) slots) : Prop :=
  let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let step : Pos := ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
    mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
      (Real.rpow_pos_of_pos site.positive _)⟩
  let Kθ := Set.univ.pi fun a : Fin sheets => K (arity a)
  let χ := flightWindow center u
  let compact := flight_window_compact center u
  let sites := physicalLatticeSites (tsupport χ) compact step
  let baseC := historyPurchaseBase tensor (R₀ t) (initial t) (floor t)
  let family := fun a => PhysicalStencil.fromPolynomialRule q_mom (coords Kθ) step χ compact (rG a)
  let A₁ := G.activeRoom pol T baseC (degree t) step d cut family
  ∀ p : A₁.Point, ∃ f g : M → E (criticalDim n),
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ f ∧
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ g ∧
    tsupport f ⊆ A₁.body p ∧ tsupport g ⊆ A₁.body p ∧
    (∃ (j : Fin sheets) (a : ↥sites) (b : Fin slots),
      let z := physicalLatticeSite (step : ℝ) a.val
      let θ := node j a b
      let v_sh := (data.field j).physicalShape (data.offset j) z (data.ρ • data.read j θ.val)
      let mk : PolynomialMark (Fin 1) n (criticalDim n) :=
        ⟨(d : ℝ), 1, v_sh.1, v_sh.2.1, v_sh.2.2.1, fun _ => v_sh.2.2.2.1, fun _ => v_sh.2.2.2.2⟩
      A₁.code p = ((Fintype.equivFin (Fin sheets) j).val, b.val, a.val) ∧
      (rG j a).node b = node j a b ∧
      A₁.mass p = G.siteMass pol T baseC (degree t) j step d
        (fun x => cut x * χ x) z (node j a b) ((rG j a).weight b) ∧
      PlacedReturn (site := site) (i := owner) R ℓ (site.amplitude ^ par.β)
        (ball center (8 * (u : ℝ))) z d mk (trace j a b) f g) ∧
    ∀ (W₀ U₀ : QuarticWeight n M) (j' : Fin W₀.count) (l' : Fin U₀.count),
      W₀.realField j' = A₁.positions.realPosition p →
      W₀.imagField j' = A₁.positions.imagPosition p →
      U₀.realField l' = f → U₀.imagField l' = g →
      SolvedColumn.{_, _, _, 0} (W := W₀) (T := U₀) S par (grade t) order 2 credit L_acc α
        (bill t) site d owner j' l' (A₁.body p)

private def RoomNormalOutput
    {n k stage depth N₀ : ℕ} {idx : Type uIdx} {M : Type uM} {S : Type}
    [Fintype idx] [DecidableEq idx] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (count arityCap q_mom cap : ℕ) (mass c : ℝ) (hc : 0 < c)
    (grade degree : Fin depth → ℕ)
    (initial floor R₀ angular spatial Rad cutCost total atom normal : Fin depth → ℝ)
    (t : Fin depth)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (order : ℕ) (rowFee inverseFee cutFee : ℝ)
    {ℓ : ℕ} (fee_h solution : Fin (ℓ + 1) → ℝ) (initial_h freq right : ℝ) (grade_h : ℕ → ℕ)
    (owner : idx) (center : E n) (u : Pos)
    (R : NormalMeanChart S k site.reference (site.chart owner) site.σ)
    (mask : M → ℝ) (cut : E n → ℝ)
    (sheets slots : ℕ) (arity : Fin sheets → ℕ)
    (node : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots → ↥(Set.univ.pi fun a : Fin sheets => K (arity a)))
    (trace : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots →
      (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) ℂ) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop)
    (data : SingleRoomRealizationInput (N₀ := N₀) μ K par site tensor t (grade t) q_mom (degree t)
      order count arityCap cap c (R₀ t) (angular t) (spatial t) (Rad t) (cutCost t) (floor t)
      rowFee inverseFee cutFee fee_h solution initial_h freq right grade_h
      owner center u R mask cut sheets slots arity node trace)
    (G : SpatialGaussianFamily (site := site) (i := owner) data.A (Fin sheets))
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (rG : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      PositiveMomentRule (samplingProbability G.law₀)
        (polynomialMoments
          (polynomialMomentExponent (σ := Axes (∀ a : Fin sheets, Y (arity a))) q_mom)
          (coords (Set.univ.pi fun a : Fin sheets => K (arity a)))) slots) : Prop :=
  let h := site.amplitude
  let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let d : Pos := ⟨bandWidth par depth h t.succ.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let step : Pos := ⟨bandWidth par depth h t.succ.val * h ^ par.β,
    mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
      (Real.rpow_pos_of_pos site.positive _)⟩
  let Kθ := Set.univ.pi fun a : Fin sheets => K (arity a)
  let χ := flightWindow center u
  let compact := flight_window_compact center u
  let φ := polynomialMoments
    (polynomialMomentExponent (σ := Axes (∀ a : Fin sheets, Y (arity a))) q_mom) (coords Kθ)
  let baseC := historyPurchaseBase tensor (R₀ t) (initial t) (floor t)
  let err := bandContinuumFee tensor c (spatial t) (R₀ t) mass baseC hc
    (historyPurchaseFee tensor (degree t) (max (grade t + q_mom + n + 1) (N₀ + 3))
      count c (spatial t) (R₀ t) mass (initial t) (floor t) hc)
    (degree t) (grade t) q_mom count (cutCost t) + (count : ℝ) * (mass * total t)
  let family := fun a => PhysicalStencil.fromPolynomialRule q_mom (coords Kθ) step χ compact (rG a)
  let A₁ := G.activeRoom pol T baseC (degree t) step d cut family
  (∀ a j, (rG a j).node = node a j) ∧
  (∀ a j,
    (∑ b, G.law₀.real univ * (rG a j).weight b) = G.law₀.real univ ∧
    (∑ b, (G.law₀.real univ * (rG a j).weight b) • φ ((rG a j).node b)) = ∫ θ, φ θ ∂G.law₀) ∧
  (∀ p : A₁.Point, cut (physicalLatticeSite (step : ℝ) (A₁.code p).2.2) ≠ 0) ∧
  (∃ P : NormalPlan.{_, _, 0} S site T (N₀ + 2) v d,
    P.owner = owner ∧ P.mask = mask ∧ P.region = (site.chart owner).symm '' R.support ∧
    (earlyNormalChartPrice atlas win (N₀ + 2) : ℝ) * P.price ≤ |normal t| * h ^ (-par.η) ∧
    (Injective A₁.code ∧ ∀ p : A₁.Point, (A₁.code p).1 < count ∧ (A₁.code p).2.1 < cap) ∧
    (∀ p : A₁.Point,
      let z := physicalLatticeSite (step : ℝ) (A₁.code p).2.2
      A₁.mass p ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom t) ∧
      IsClosed (A₁.body p) ∧ A₁.body p ⊆ P.region ∧
      tsupport (A₁.positions.realPosition p) ⊆ A₁.body p ∧
      tsupport (A₁.positions.imagPosition p) ⊆ A₁.body p ∧
      ∀ x ∈ A₁.body p, ‖site.chart P.owner x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
    ForcingJet (grade t) d P.chart.domain P.chart.support
      (P.nominal - A₁.reading (site.chart P.owner))
      (err * h ^ (3 * blockExponent stage / 8192)))

private theorem realize_room_hermite_step
    {n k stage depth N₀ : ℕ} {idx : Type uIdx} {M : Type uM} {S : Type}
    [Fintype idx] [DecidableEq idx] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))
    (par : PhysicalFeedbackParameters n stage)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (count arityCap q_mom cap : ℕ) (c : ℝ) (hc : 0 < c)
    (grade degree : Fin depth → ℕ)
    (initial floor R₀ angular spatial Rad cutCost bill : Fin depth → ℝ)
    (t : Fin depth)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (order : ℕ) (rowFee inverseFee cutFee : ℝ)
    {ℓ : ℕ} (need_h moments : ℕ) (credit L_acc α freq right : ℝ)
    (fee_h solution : Fin (ℓ + 1) → ℝ) (initial_h : ℝ)
    (fnn : ∀ p, 0 ≤ fee_h p) (snn : ∀ p, 0 ≤ solution p) (zero_h : 0 ≤ initial_h)
    (grade_h : ℕ → ℕ) (hi_h : ∀ p, 8 * (grade t + 1) + 1 ≤ grade_h p)
    (lim_h : ∀ p, grade_h p ≤ need_h)
    (many_h : blockExponent stage / 1024 ≤ 2 * par.β * (moments : ℝ))
    (hcredit : solution 0 * initial_h ≤ credit)
    (hbill : coveredColumnCost par (grade t) k tensor fee_h solution initial_h L_acc α
      (historyVisitBound L_acc α rowFee inverseFee freq right
        (history_fine_masks n ℓ need_h).choose)
      rowFee inverseFee c (1 / 4) moments 1 hc ≤ bill t)
    (owner : idx) (center : E n) (u : Pos)
    (roomWidth : (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (R : NormalMeanChart S k site.reference (site.chart owner) site.σ)
    (mask : M → ℝ) (cut : E n → ℝ)
    (sheets slots : ℕ) (arity : Fin sheets → ℕ)
    (node : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots → ↥(Set.univ.pi fun a : Fin sheets => K (arity a)))
    (trace : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots →
      (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) ℂ) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop)
    (data : SingleRoomRealizationInput (N₀ := N₀) μ K par site tensor t (grade t) q_mom (degree t)
      order count arityCap cap c (R₀ t) (angular t) (spatial t) (Rad t) (cutCost t) (floor t)
      rowFee inverseFee cutFee fee_h solution initial_h freq right grade_h
      owner center u R mask cut sheets slots arity node trace)
    (gate : E n → ℝ) (hsg : ContDiff ℝ ∞ gate) (hgs : tsupport gate ⊆ data.W)
    (honeDom : ∀ z ∈ R.domain, gate z = 1)
    (G : SpatialGaussianFamily (site := site) (i := owner) data.A (Fin sheets))
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (hmenu : G.menu = fun a => (data.field a).physicalNativeMenu (data.offset a) data.W data.openW
      (data.smooth_offset a) (Set.univ.pi fun b => K (arity b)) (data.read a) data.ρ
      (data.inside_guard a) gate hsg hgs)
    (hcap : ∀ a, bandWidth par depth site.amplitude t.succ.val ≤ (G.plan a).cap)
    (hradius : ∀ a, G.radius a (bandWidth par depth site.amplitude t.succ.val) =
      site.amplitude ^ par.β)
    (hcenters : ∀ a, G.centers a = closure R.domain)
    (rG : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      PositiveMomentRule (samplingProbability G.law₀)
        (polynomialMoments
          (polynomialMomentExponent (σ := Axes (∀ a : Fin sheets, Y (arity a))) q_mom)
          (coords (Set.univ.pi fun a : Fin sheets => K (arity a)))) slots)
    (hrG_node : ∀ a j, (rG a j).node = node a j)
    (hh1 : site.amplitude ≤ 1)
    (hflight : bandWidth par depth site.amplitude t.succ.val * (2 / site.amplitude ^ par.β) ≤ (u : ℝ)) :
    RoomHermiteOutput (N₀ := N₀) μ K par tensor count arityCap q_mom cap c grade degree initial
      floor R₀ angular spatial Rad cutCost bill t site T order rowFee inverseFee cutFee credit
      L_acc α freq right fee_h solution initial_h grade_h owner center u R mask cut sheets slots
      arity node trace data G pol rG := by
  unfold RoomHermiteOutput
  intro d step Kθ χ compact sites baseC _ _
  have hmf (a : Fin sheets) := physicalNativeMenu_fields (data.field a) (data.offset a) data.W
    data.openW (data.smooth_offset a) Kθ (data.read a) data.ρ (data.inside_guard a)
    gate hsg hgs (congrFun hmenu a)
  have hmsize (a : Fin sheets) : (G.menu a).size = 1 := (hmf a).1
  obtain ⟨cG, G₀, R₀', R_B, F₀', E₀', hsrcGeo⟩ := data.source_row_geo
  have h128 : 128 * (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) := by
    rw [roomWidth]; ring
  have hO_sub_dom : ball center (8 * (u : ℝ)) ⊆ R.domain :=
    (ball_eight_subset_closedBall_sixteen center u).trans data.collar
  have hO_sub_obs : ball center (8 * (u : ℝ)) ⊆ site.obs owner := hO_sub_dom.trans data.seen
  have hactive : ∀ a : Fin sheets, tsupport χ ⊆ (G.plan a).tube.centerWindow := by
    intro a z hz
    rw [flight_window_support] at hz
    exact (G.plan a).tube.centers (by rw [hcenters a]; exact subset_closure (data.collar hz))
  have hgeom_t : PurchasedNormalRowBounds R data.metric order R.domain
      (33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) rowFee inverseFee := by
    rw [← h128]; exact data.geometry
  have hmark_at (a : Fin sheets) (j : ↥sites) (l : Fin slots)
      (hz : physicalLatticeSite (step : ℝ) j.val ∈ tsupport χ) :
      let z := physicalLatticeSite (step : ℝ) j.val
      let θ := node a j l
      let v_sh := (data.field a).physicalShape (data.offset a) z (data.ρ • data.read a θ.val)
      singleHistoryMark ((G.menu a).mark θ ((d : ℝ), z)) (hmsize a) =
        (⟨(d : ℝ), 1, v_sh.1, v_sh.2.1, v_sh.2.2.1,
          fun _ => v_sh.2.2.2.1, fun _ => v_sh.2.2.2.2⟩ :
          PolynomialMark (Fin 1) n (criticalDim n)) := by
    have hzDom : physicalLatticeSite (step : ℝ) j.val ∈ R.domain := by
      rw [flight_window_support] at hz
      exact data.collar hz
    exact singleHistoryMark_native_eq (data.field a) (data.offset a) data.W data.openW
      (data.smooth_offset a) Kθ (data.read a) data.ρ (data.inside_guard a) gate hsg hgs
      (congrFun hmenu a) (hmsize a) (node a j l) (d : ℝ) _ (honeDom _ hzDom)
  have hplace := G.registered_room_placements pol T baseC (degree t) step d cut q_mom slots
    (coords Kθ) χ compact rG node hrG_node hcap hactive hmsize
    (fun a => (hmf a).2.2.2.1) (fun a => (hmf a).2.2.2.2) (fun a => (hmf a).2.1)
    par (grade t) order 2 credit L_acc α (bill t) le_rfl hradius
    need_h moments tensor rowFee inverseFee freq right c hc fee_h solution initial_h
    fnn snn zero_h grade_h hi_h lim_h many_h R data.metric data.stress R.domain Subset.rfl
    data.fixed center hh1 trace hcredit hbill
    (fun z _ hcut => by rw [← roomWidth]; exact data.cut_support z hcut)
    (by rw [← roomWidth]; exact hflight)
    (by rw [← roomWidth]; exact hO_sub_dom)
    (by rw [← roomWidth]; exact hO_sub_obs)
    hgeom_t
    (by rw [← roomWidth]; exact hsrcGeo)
    (by
      intro a j l z θ mk hz hcut hχ
      have hzDom : z ∈ R.domain := by
        rw [flight_window_support] at hz
        exact data.collar hz
      have hzW : z ∈ data.W := data.domain_in_W (subset_closure hzDom)
      have hmk_eq : mk = (⟨(d : ℝ), 1,
          ((data.field a).physicalShape (data.offset a) z (data.ρ • data.read a θ.val)).1,
          ((data.field a).physicalShape (data.offset a) z (data.ρ • data.read a θ.val)).2.1,
          ((data.field a).physicalShape (data.offset a) z (data.ρ • data.read a θ.val)).2.2.1,
          fun _ => ((data.field a).physicalShape (data.offset a) z (data.ρ • data.read a θ.val)).2.2.2.1,
          fun _ => ((data.field a).physicalShape (data.offset a) z (data.ρ • data.read a θ.val)).2.2.2.2⟩ :
          PolynomialMark (Fin 1) n (criticalDim n)) := hmark_at a j l hz
      obtain ⟨hfreq, hright, A₁, D₁, a₁, b₁, htr, hD0, hA0, hrows⟩ := data.profiles a j l hz hcut hχ
      rw [hmk_eq]
      refine ⟨?_, hfreq, (data.field a).right (z, data.offset a z + data.ρ • data.read a θ.val),
        hright, rfl, rfl, A₁, D₁, a₁, b₁, htr, hD0, hA0, hrows⟩
      intro y
      exact data.shape_damping a z hzW θ data.ρ ⟨data.ρ_nonneg, le_rfl⟩ y)
  intro p
  obtain ⟨f, g, sf, sg, tf, tg, ⟨j, a, b, hcode, hnode, hmass, hret⟩, hcol⟩ := hplace p
  refine ⟨f, g, sf, sg, tf, tg, ⟨j, a, b, hcode, hnode, hmass, ?_⟩, hcol⟩
  have ha_mem : physicalLatticeSite (step : ℝ) a.val ∈ tsupport χ :=
    (mem_physicalLatticeSites (tsupport χ) compact step a.val).mp a.property
  exact placedReturn_congr (by rw [roomWidth]) (hmark_at j a b ha_mem) hret

private theorem realize_room_normal_step
    {n k stage depth N₀ : ℕ} {idx : Type uIdx} {M : Type uM} {S : Type}
    [Fintype idx] [DecidableEq idx] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (positive : 0 < depth)
    (enough : ((N₀ + 3 : ℕ) : ℝ) * par.β ≤ par.η)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (count arityCap q_mom cap : ℕ) (mass c : ℝ) (hc : 0 < c)
    (grade degree : Fin depth → ℕ)
    (initial floor R₀ angular spatial Rad cutCost total atom normal : Fin depth → ℝ)
    (t : Fin depth)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (before order : ℕ) (target : ℝ)
    (sufficient : max (grade t + q_mom + n + 1) (N₀ + 3) + degree t ≤ before)
    (long : q_mom ≤ degree t + 1) (high : N₀ + 3 ≤ order) (ft : target ≤ initial t)
    (rowFee inverseFee cutFee : ℝ) (ni : 0 ≤ inverseFee)
    (hnormal : normal t = jointNormalCost tensor atlas win k N₀ (grade t) q_mom (degree t)
      count c (spatial t) (R₀ t) mass (initial t) (floor t) hc rowFee inverseFee cutFee)
    {ℓ : ℕ} (fee_h solution : Fin (ℓ + 1) → ℝ) (initial_h freq right : ℝ) (grade_h : ℕ → ℕ)
    (owner : idx) (center : E n) (u : Pos)
    (roomWidth : (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (R : NormalMeanChart S k site.reference (site.chart owner) site.σ)
    (mask : M → ℝ) (cut : E n → ℝ)
    (sheets slots : ℕ) (arity : Fin sheets → ℕ)
    (node : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots → ↥(Set.univ.pi fun a : Fin sheets => K (arity a)))
    (trace : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots →
      (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) ℂ) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop)
    (priced : Priced site T before
      ⟨bandWidth par depth site.amplitude t.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ target)
    (data : SingleRoomRealizationInput (N₀ := N₀) μ K par site tensor t (grade t) q_mom (degree t)
      order count arityCap cap c (R₀ t) (angular t) (spatial t) (Rad t) (cutCost t) (floor t)
      rowFee inverseFee cutFee fee_h solution initial_h freq right grade_h
      owner center u R mask cut sheets slots arity node trace)
    (gate : E n → ℝ) (hsg : ContDiff ℝ ∞ gate) (hgs : tsupport gate ⊆ data.W)
    (G : SpatialGaussianFamily (site := site) (i := owner) data.A (Fin sheets))
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (hmenu : G.menu = fun a => (data.field a).physicalNativeMenu (data.offset a) data.W data.openW
      (data.smooth_offset a) (Set.univ.pi fun b => K (arity b)) (data.read a) data.ρ
      (data.inside_guard a) gate hsg hgs)
    (hlaw₀ : G.law₀ = compactMaterialHaar (Set.univ.pi fun b => K (arity b))
      (Measure.pi fun a => μ (arity a)))
    (hcap : ∀ a, bandWidth par depth site.amplitude t.succ.val ≤ (G.plan a).cap)
    (hradius : ∀ a, G.radius a (bandWidth par depth site.amplitude t.succ.val) =
      site.amplitude ^ par.β)
    (htransport : ∀ a, G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (Kc : Set (E n)) (unit : ∀ a, G.Coefficients a unitIntensity)
    (hclInt : closure R.domain ⊆ interior Kc) (hKcW : Kc ⊆ data.W)
    (hubuf : ∀ a, (unit a).buffer = (Prod.snd : ℝ × E n → E n) ⁻¹' R.domain)
    (hudens : ∀ a, (unit a).density = fun _ => (productDensity μ K arity a : ℝ))
    (hucmp : ∀ a, (unit a).compactCenters = Kc)
    (hugerm : ∀ a, ∀ x ∈ Kc, ∀ θ : Set.univ.pi (fun b => K (arity b)), ∀ d₁ : ℝ,
      (unit a).raw =ᶠ[𝓝 (θ.val, (d₁, x))]
        fun s => nativeSheetEntry (G.menu a).size s.2.1
          ((data.field a).physicalShape (data.offset a) s.2.2 (data.ρ • data.read a s.1)))
    (hujet : ∀ a (m₀ : ℕ) (w₀ : Pos) (B₀ : ℝ) (mark : Fin (G.menu a).size),
      WeightedJetBound m₀ w₀
        {s : (∀ b, Y (arity b)) × (ℝ × E n) |
          s.1 ∈ Set.univ.pi (fun b => K (arity b)) ∧ s.2.2 ∈ R.domain}
        (fun s => (data.field a).physicalShape (data.offset a) s.2.2 (data.ρ • data.read a s.1)) B₀ →
      WeightedJetBound m₀ w₀
        {s : (∀ b, Y (arity b)) × (ℝ × E n) |
          s.1 ∈ Set.univ.pi (fun b => K (arity b)) ∧ s.2.2 ∈ R.domain}
        (flightRawShape mark (unit a).raw) B₀)
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (hgeo : ∀ a,
      ForcingJet (max (grade t + q_mom + n + 1) (N₀ + 3) + degree t)
        ⟨bandWidth par depth site.amplitude t.val,
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ R.domain R.domain (geo a).offset (R₀ t) ∧
      ForcingJet (max (grade t + q_mom + n + 1) (N₀ + 3) + degree t)
        ⟨bandWidth par depth site.amplitude t.val,
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ R.domain R.domain (geo a).response (R₀ t))
    (hlaw_mass : G.law₀.real univ ≤ mass)
    (hlaw_atom : G.law₀.real univ *
      max (max 1 (selectedDensityPrice (grade t + q_mom + n + 1)
          (historyPurchaseBase tensor (R₀ t) (initial t) (floor t)) (R₀ t) mass
        (fun j : Fin (degree t + 1) =>
          historyPurchaseFee tensor (degree t) (max (grade t + q_mom + n + 1) (N₀ + 3))
            count c (spatial t) (R₀ t) mass (initial t) (floor t) hc j.val)))
        (max (spatial t) (angular t *
          (max 1 ‖(euclidean (∀ b : Fin sheets, Y (arity b))).symm.toContinuousLinearMap‖) ^
            (grade t + q_mom + n + 1))) ≤ atom t)
    (hdens_pos : ∀ a, 0 < (productDensity μ K arity a : ℝ))
    (hdens_le : ∀ a, |(productDensity μ K arity a : ℝ)| ≤ mass)
    (price : ℝ) (hpriceLe : price ≤ total t)
    (draw : FixedJointHaarEstimate.{uIdx, 0} (M := M) depth par q_mom
      (Measure.pi fun a => μ (arity a)) (Set.univ.pi fun a => K (arity a))
      c hc (grade t) N₀ (degree t) count tensor (initial t) (floor t) (R₀ t) mass
      (angular t) (spatial t) (Rad t) (cutCost t) price)
    (hclCompact : IsCompact (closure R.domain))
    (hh1 : site.amplitude ≤ 1)
    (hdw : bandWidth par depth site.amplitude t.succ.val ≤ bandWidth par depth site.amplitude t.val)
    (hwv : bandWidth par depth site.amplitude t.val ≤ Real.sqrt (site.amplitude ^ blockExponent stage))
    (hv1 : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ 1)
    (hvu : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ (u : ℝ))
    (hflight : bandWidth par depth site.amplitude t.succ.val * (2 / site.amplitude ^ par.β) ≤ (u : ℝ))
    (hratio : bandWidth par depth site.amplitude t.succ.val / bandWidth par depth site.amplitude t.val ≤
      historyPurchaseRatio tensor (degree t) (max (grade t + q_mom + n + 1) (N₀ + 3))
        count c (spatial t) (R₀ t) mass (initial t) (floor t) hc)
    (rG : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      PositiveMomentRule (samplingProbability G.law₀)
        (polynomialMoments
          (polynomialMomentExponent (σ := Axes (∀ a : Fin sheets, Y (arity a))) q_mom)
          (coords (Set.univ.pi fun a : Fin sheets => K (arity a)))) slots)
    (hrG_node : ∀ a j, (rG a j).node = node a j) :
    RoomNormalOutput (N₀ := N₀) μ K atlas win par tensor count arityCap q_mom cap mass c hc
      grade degree initial floor R₀ angular spatial Rad cutCost total atom normal t site T order
      rowFee inverseFee cutFee fee_h solution initial_h freq right grade_h owner center u R mask
      cut sheets slots arity node trace data G pol rG := by
  unfold RoomNormalOutput
  intro h _ _ _ Kθ _ _ _ _ _ _ _
  let w : Pos := ⟨bandWidth par depth h t.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  have hmf (a : Fin sheets) := physicalNativeMenu_fields (data.field a) (data.offset a) data.W
    data.openW (data.smooth_offset a) Kθ (data.read a) data.ρ (data.inside_guard a)
    gate hsg hgs (congrFun hmenu a)
  have hmsize (a : Fin sheets) : (G.menu a).size = 1 := (hmf a).1
  let mkIdx : ∀ a : Fin sheets, Fin (G.menu a).size :=
    fun a => ⟨0, by rw [hmsize a]; exact zero_lt_one⟩
  have hrealize := realize_joint_room (N := N₀) R data.A G pol par enough positive hh1 t
    tensor data.stress atlas win sameAtlas sameWindow T (grade t) q_mom (degree t) before order
    count cap slots u sufficient long high (by simpa only [Fintype.card_fin] using data.sheets_le)
    data.slots_le data.seen data.source data.metric data.fixed rowFee inverseFee cutFee target ni
    c (spatial t) (R₀ t) mass (initial t) (floor t) hc hlaw_mass ft data.geometry mask
    data.reg_mask center data.subordinate data.outer data.collar cut data.agree data.smooth_cut
    data.jet_cut (Measure.pi fun a => μ (arity a)) hlaw₀ (angular t) (Rad t) (cutCost t)
    (total t) (atom t) price hpriceLe draw roomWidth hclCompact data.inside_target
    data.plateau data.guard_sq data.weight_bounds data.cutPrice data.rangeCut
    hlaw_atom hdw hwv hv1 hvu hflight hratio priced hcap
    data.ρ data.ρ_nonneg data.ρ_le mkIdx hmsize
    (fun a => (hmf a).2.1) (fun a => (hmf a).2.2.1 c _ hc)
    (fun a => (hmf a).2.2.2.1) (fun a => (hmf a).2.2.2.2)
    hradius unit (fun a => (productDensity μ K arity a : ℝ)) geo
    hubuf hudens hdens_pos hdens_le
    (fun a => by rw [hucmp a]; exact hclInt)
    htransport (fun a => (hgeo a).1) (fun a => (hgeo a).2)
    (fun a => Y (arity a)) data.read R data.basis data.ξ data.anchor data.field data.offset
    data.W data.read_norm data.openW (fun a => by rw [hucmp a]; exact hKcW)
    data.smooth_offset data.inside_guard
    (fun a x hx θ d₁ => hugerm a x (by rw [← hucmp a]; exact hx) θ d₁)
    (fun a x hx θ s hs j hj => data.shape_angular a x (hKcW (by rw [← hucmp a]; exact hx)) θ s hs j hj)
    (fun a x hx θ s hs y => data.shape_damping a x (hKcW (by rw [← hucmp a]; exact hx)) θ s hs y)
    (fun a => hujet a (max (grade t + q_mom + n + 1) (N₀ + 3) + degree t) w (spatial t)
      (mkIdx a) (data.shape_spatial a)) node
  obtain ⟨hsame, hmoments, hlive, P, hown, hmask, hreg, hpr, hcode, hrows, hacc⟩ :=
    hrealize.2.2.2 rG hrG_node
  rw [← hnormal] at hpr
  exact ⟨hsame, hmoments, hlive, P, hown, hmask, hreg, hpr, hcode, hrows, hacc⟩

private theorem realize_room_native_step
    {n k stage depth N₀ : ℕ} {idx : Type uIdx} {M : Type uM} {S : Type}
    [Fintype idx] [DecidableEq idx] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))
    (compactK : ∀ j, IsCompact (K j))
    (par : PhysicalFeedbackParameters n stage)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (t : Fin depth) (grade q_mom degree order count arityCap cap : ℕ)
    (c R₀ angular spatial Rad cutCost floor rowFee inverseFee cutFee : ℝ)
    {ℓ : ℕ} (fee_h solution : Fin (ℓ + 1) → ℝ) (initial_h freq right : ℝ) (grade_h : ℕ → ℕ)
    (owner : idx) (center : E n) (u : Pos)
    (R : NormalMeanChart S k site.reference (site.chart owner) site.σ)
    (mask : M → ℝ) (cut : E n → ℝ)
    (sheets slots : ℕ) (arity : Fin sheets → ℕ)
    (node : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots → ↥(Set.univ.pi fun a : Fin sheets => K (arity a)))
    (trace : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots →
      (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) ℂ) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop)
    (data : SingleRoomRealizationInput (N₀ := N₀) μ K par site tensor t grade q_mom degree
      order count arityCap cap c R₀ angular spatial Rad cutCost floor
      rowFee inverseFee cutFee fee_h solution initial_h freq right grade_h
      owner center u R mask cut sheets slots arity node trace)
    (hh1 : site.amplitude ≤ 1)
    (hshort : bandWidth par depth site.amplitude t.succ.val / site.amplitude ^ par.β ≤ (u : ℝ)) :
    let Kθ := Set.univ.pi fun a : Fin sheets => K (arity a)
    ∃ (gate : E n → ℝ) (hsg : ContDiff ℝ ∞ gate) (hgs : tsupport gate ⊆ data.W),
      (∀ z ∈ R.domain, gate z = 1) ∧
      ∃ G : SpatialGaussianFamily (site := site) (i := owner) data.A (Fin sheets),
        (∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a)) ∧
        G.menu = (fun a => (data.field a).physicalNativeMenu (data.offset a) data.W data.openW
          (data.smooth_offset a) Kθ (data.read a) data.ρ (data.inside_guard a) gate hsg hgs) ∧
        G.labels = data.labels ∧
        G.law₀ = compactMaterialHaar Kθ (Measure.pi fun a => μ (arity a)) ∧
        (∀ a, bandWidth par depth site.amplitude t.succ.val ≤ (G.plan a).cap) ∧
        (∀ a, G.radius a (bandWidth par depth site.amplitude t.succ.val) = site.amplitude ^ par.β) ∧
        (∀ a, G.centers a = closure R.domain) ∧
        (∀ a, G.transport a = ContinuousLinearEquiv.refl ℝ _) ∧
        ∃ (Kc : Set (E n)) (unit : ∀ a, G.Coefficients a unitIntensity),
          closure R.domain ⊆ interior Kc ∧
          Kc ⊆ data.W ∧
          (∀ a, (unit a).buffer = (Prod.snd : ℝ × E n → E n) ⁻¹' R.domain) ∧
          (∀ a, (unit a).density = fun _ => (productDensity μ K arity a : ℝ)) ∧
          (∀ a, (unit a).compactCenters = Kc) ∧
          (∀ a, ∀ x ∈ Kc, ∀ θ : Kθ, ∀ d₁ : ℝ,
            (unit a).raw =ᶠ[𝓝 (θ.val, (d₁, x))]
              fun s => nativeSheetEntry (G.menu a).size s.2.1
                ((data.field a).physicalShape (data.offset a) s.2.2 (data.ρ • data.read a s.1))) ∧
          (∀ a (m₀ : ℕ) (w₀ : Pos) (B₀ : ℝ) (mark : Fin (G.menu a).size),
            WeightedJetBound m₀ w₀
              {s : (∀ b, Y (arity b)) × (ℝ × E n) | s.1 ∈ Kθ ∧ s.2.2 ∈ R.domain}
              (fun s => (data.field a).physicalShape (data.offset a) s.2.2 (data.ρ • data.read a s.1)) B₀ →
            WeightedJetBound m₀ w₀
              {s : (∀ b, Y (arity b)) × (ℝ × E n) | s.1 ∈ Kθ ∧ s.2.2 ∈ R.domain}
              (flightRawShape mark (unit a).raw) B₀) := by
  intro Kθ
  let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  have hclCompact : IsCompact (closure R.domain) :=
    (isCompact_closedBall center (32 * (u : ℝ))).of_isClosed_subset isClosed_closure
      (closure_minimal (data.domain_ball.trans ball_subset_closedBall) isClosed_closedBall)
  obtain ⟨gate, _, hsg, _, hgs, _, _, hclV, honeV⟩ :=
    exists_buffer_cutoff hclCompact data.openW data.domain_in_W
  have honeDom : ∀ z ∈ R.domain, gate z = 1 := fun z hz => honeV (hclV (subset_closure hz))
  have hKθ : IsCompact Kθ := isCompact_univ_pi fun a => compactK (arity a)
  have hRadMem : site.amplitude ^ par.β ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos site.positive _, Real.rpow_le_one site.positive.le hh1 par.beta_pos.le⟩
  obtain ⟨G, pol, hmenu, hlabels, hlaw₀, _, hGspec⟩ :=
    SpatialGaussianFamily.physical_native_family (A := data.A)
      data.labels (Measure.pi fun a => μ (arity a)) inferInstance hKθ
      (productDensity μ K arity) data.law data.field data.offset data.read
      data.W data.openW data.smooth_offset data.ρ data.inside_guard
      gate hsg hgs honeDom (fun _ _ => rfl) data.column center u data.domain_ball
      data.collar_source d (site.amplitude ^ par.β) hRadMem hshort 0
  obtain ⟨Kc, unit, _, hclInt, hKcW, hubuf, hudens, hucmp, hugerm, hujet⟩ :=
    physical_native_unit_coefficients hKθ data.field data.offset data.read data.W data.openW
      data.smooth_offset data.ρ data.inside_guard gate hsg hgs honeDom center u data.domain_ball
      data.domain_in_W (productDensity μ K arity) G hmenu (fun a => (hGspec a).2.2.2.1)
      (fun a => (hGspec a).2.2.2.2.2.2.1) (fun a => (hGspec a).2.2.2.2.2.2.2)
  exact ⟨gate, hsg, hgs, honeDom, G, pol, hmenu, hlabels, hlaw₀,
    (fun a => (hGspec a).1.ge), (fun a => (hGspec a).2.2.1), (fun a => (hGspec a).2.2.2.1),
    (fun a => (hGspec a).2.2.2.2.2.1), Kc, unit, hclInt, hKcW, hubuf, hudens, hucmp, hugerm, hujet⟩

private theorem realize_room_scales_step
    {n stage depth N₀ : ℕ} {idx : Type uIdx} {M : Type uM} {S : Type}
    [Fintype idx] [DecidableEq idx] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (count q_mom cap : ℕ) (mass c : ℝ) (hc : 0 < c)
    (grade degree : Fin depth → ℕ)
    (initial floor R₀ spatial cutCost total atom : Fin depth → ℝ)
    (sizes : Fin depth → ℕ) (bill normal fee ratio : Fin depth → ℝ)
    (old : Fin depth → Pos) (limit : Pos)
    (t : Fin depth)
    (entry : EntryForRoomsWith.{0, 0, 0} atlas win par N₀ grade sizes (fun _ => count)
      (fun _ => cap) bill (fun _ => 2) atom
      (fun s => bandContinuumFee tensor c (spatial s) (R₀ s) mass
          (historyPurchaseBase tensor (R₀ s) (initial s) (floor s)) hc
          (historyPurchaseFee tensor (degree s) (max (grade s + q_mom + n + 1) (N₀ + 3))
            count c (spatial s) (R₀ s) mass (initial s) (floor s) hc)
          (degree s) (grade s) q_mom count (cutCost s) + (count : ℝ) * (mass * total s))
      normal fee ratio old limit)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (exponent : site.exponent = blockExponent stage + 2 * par.β)
    (small : site.amplitude ≤ (limit : ℝ))
    (hratio_eq : ratio t = historyPurchaseRatio tensor (degree t)
      (max (grade t + q_mom + n + 1) (N₀ + 3)) count c (spatial t) (R₀ t) mass
      (initial t) (floor t) hc)
    (u : Pos)
    (roomWidth : (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128) :
    site.amplitude ≤ 1 ∧
    bandWidth par depth site.amplitude t.succ.val ≤ bandWidth par depth site.amplitude t.val ∧
    bandWidth par depth site.amplitude t.val ≤ Real.sqrt (site.amplitude ^ blockExponent stage) ∧
    Real.sqrt (site.amplitude ^ blockExponent stage) ≤ 1 ∧
    Real.sqrt (site.amplitude ^ blockExponent stage) ≤ (u : ℝ) ∧
    bandWidth par depth site.amplitude t.succ.val * (2 / site.amplitude ^ par.β) ≤ (u : ℝ) ∧
    bandWidth par depth site.amplitude t.succ.val / site.amplitude ^ par.β ≤ (u : ℝ) ∧
    bandWidth par depth site.amplitude t.succ.val / bandWidth par depth site.amplitude t.val ≤
      historyPurchaseRatio tensor (degree t) (max (grade t + q_mom + n + 1) (N₀ + 3))
        count c (spatial t) (R₀ t) mass (initial t) (floor t) hc := by
  have hentry := entry site sameAtlas sameWindow exponent small
  have htSpec := hentry.2.2 t
  have hscales := htSpec.2.2.2.1
  refine ⟨hentry.1, hscales.1, hscales.2.1, hscales.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [roomWidth]; exact hscales.2.2.2.1
  · rw [roomWidth]; exact hscales.2.2.2.2.1
  · rw [roomWidth]; exact hscales.2.2.2.2.2.1
  · rw [← hratio_eq]; exact htSpec.2.1

private theorem realize_room_prep_step
    {n stage depth N₀ : ℕ} {M : Type uM} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))
    (par : PhysicalFeedbackParameters n stage)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (count arityCap q_mom : ℕ) (mass c : ℝ) (hc : 0 < c)
    (grade degree : ℕ)
    (initial floor R₀ angular spatial Rad cutCost total atom : ℝ)
    (prepared : PreparedLayout.{uIdx, 0} (M := M) μ K par depth count arityCap q_mom mass
      c hc grade N₀ degree tensor initial floor R₀ angular spatial Rad cutCost total atom)
    (sheets : ℕ) (hsheets : sheets ≤ count)
    (arity : Fin sheets → ℕ) (harity : ∀ a, arity a ≤ arityCap)
    (law₀ : Measure ↥(Set.univ.pi fun a : Fin sheets => K (arity a)))
    (hlaw₀ : law₀ = compactMaterialHaar (Set.univ.pi fun a : Fin sheets => K (arity a))
      (Measure.pi fun a => μ (arity a))) :
    law₀.real univ ≤ mass ∧
    law₀.real univ *
      max (max 1 (selectedDensityPrice (grade + q_mom + n + 1)
          (historyPurchaseBase tensor R₀ initial floor) R₀ mass
        (fun j : Fin (degree + 1) =>
          historyPurchaseFee tensor degree (max (grade + q_mom + n + 1) (N₀ + 3))
            count c spatial R₀ mass initial floor hc j.val)))
        (max spatial (angular *
          (max 1 ‖(euclidean (∀ b : Fin sheets, Y (arity b))).symm.toContinuousLinearMap‖) ^
            (grade + q_mom + n + 1))) ≤ atom ∧
    (∀ a, 0 < (productDensity μ K arity a : ℝ)) ∧
    (∀ a, |(productDensity μ K arity a : ℝ)| ≤ mass) ∧
    ∃ price, price ≤ total ∧
      FixedJointHaarEstimate.{uIdx, 0} (M := M) depth par q_mom
        (Measure.pi fun a => μ (arity a)) (Set.univ.pi fun a => K (arity a))
        c hc grade N₀ degree count tensor initial floor R₀ mass
        angular spatial Rad cutCost price := by
  have hprep := prepared sheets hsheets arity harity
  rcases hprep.2.2.2 with ⟨price, hpriceIcc, draw⟩
  refine ⟨?_, ?_, fun a => (hprep.2.2.1 a).1, fun a => (hprep.2.2.1 a).2.1,
    price, hpriceIcc.2, draw⟩
  · rw [hlaw₀]; exact hprep.1
  · rw [hlaw₀]; exact hprep.2.1

private theorem realize_room_rule_step
    {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {I J : Type*} {slots : ℕ}
    {μ₁ μ₂ : Measure Ω} {φ : Ω → V}
    {node : I → J → Fin slots → Ω}
    (hμ : μ₁ = μ₂)
    (rule : I → J → PositiveMomentRule (samplingProbability μ₂) φ slots)
    (hnode : ∀ a j, (rule a j).node = node a j) :
    ∃ rG : I → J → PositiveMomentRule (samplingProbability μ₁) φ slots,
      ∀ a j, (rG a j).node = node a j :=
  ⟨fun a j => transportMomentRule (congrArg samplingProbability hμ.symm) (rule a j),
    fun a j => by rw [transportMomentRule_node]; exact hnode a j⟩

private theorem realize_room_pack_step
    {n k stage depth N₀ : ℕ} {idx : Type uIdx} {M : Type uM} {S : Type}
    [Fintype idx] [DecidableEq idx] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (count arityCap q_mom cap : ℕ) (mass c : ℝ) (hc : 0 < c)
    (grade degree : Fin depth → ℕ)
    (initial floor R₀ angular spatial Rad cutCost total atom bill normal : Fin depth → ℝ)
    (t : Fin depth)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (order : ℕ) (rowFee inverseFee cutFee : ℝ)
    {ℓ : ℕ} (credit L_acc α freq right : ℝ)
    (fee_h solution : Fin (ℓ + 1) → ℝ) (initial_h : ℝ) (grade_h : ℕ → ℕ)
    (owner : idx) (center : E n) (u : Pos)
    (R : NormalMeanChart S k site.reference (site.chart owner) site.σ)
    (mask : M → ℝ) (cut : E n → ℝ)
    (sheets slots : ℕ) (arity : Fin sheets → ℕ)
    (node : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots → ↥(Set.univ.pi fun a : Fin sheets => K (arity a)))
    (trace : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots →
      (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) ℂ) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop)
    (data : SingleRoomRealizationInput (N₀ := N₀) μ K par site tensor t (grade t) q_mom (degree t)
      order count arityCap cap c (R₀ t) (angular t) (spatial t) (Rad t) (cutCost t) (floor t)
      rowFee inverseFee cutFee fee_h solution initial_h freq right grade_h
      owner center u R mask cut sheets slots arity node trace)
    (G : SpatialGaussianFamily (site := site) (i := owner) data.A (Fin sheets))
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (rG : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      PositiveMomentRule (samplingProbability G.law₀)
        (polynomialMoments
          (polynomialMomentExponent (σ := Axes (∀ a : Fin sheets, Y (arity a))) q_mom)
          (coords (Set.univ.pi fun a : Fin sheets => K (arity a)))) slots)
    (hlaw₀ : G.law₀ = compactMaterialHaar (Set.univ.pi fun a : Fin sheets => K (arity a))
      (Measure.pi fun a => μ (arity a)))
    (hnorm : RoomNormalOutput (N₀ := N₀) μ K atlas win par tensor count arityCap q_mom cap mass
      c hc grade degree initial floor R₀ angular spatial Rad cutCost total atom normal t site T
      order rowFee inverseFee cutFee fee_h solution initial_h freq right grade_h owner center u R
      mask cut sheets slots arity node trace data G pol rG)
    (hplace : RoomHermiteOutput (N₀ := N₀) μ K par tensor count arityCap q_mom cap c grade degree
      initial floor R₀ angular spatial Rad cutCost bill t site T order rowFee inverseFee cutFee
      credit L_acc α freq right fee_h solution initial_h grade_h owner center u R mask cut sheets
      slots arity node trace data G pol rG) :
    SingleRoomRealization (N₀ := N₀) μ K atlas win par tensor count arityCap q_mom cap mass c hc
      grade degree initial floor R₀ angular spatial Rad cutCost total atom bill normal t site T
      order rowFee inverseFee cutFee credit L_acc α freq right fee_h solution initial_h grade_h
      owner center u R mask cut sheets slots arity node trace data := by
  unfold RoomNormalOutput at hnorm
  unfold RoomHermiteOutput at hplace
  exact ⟨G, pol, rG, hlaw₀, hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2, hplace⟩

/-- Realize a single room completely from `PreparedLayout` + `EntryForRoomsWith`
+ `SingleRoomRealizationInput`: constructs `G`, `pol`, transported moment rules,
`NormalPlan`, quadrature accuracy, and per-point `PlacedReturn` + `SolvedColumn`
matching `PhysicalMeasuredStencils.measured_stencils` line-for-line. -/
theorem realize_single_joint_room_and_placements
    {n k stage depth N₀ : ℕ} {idx : Type uIdx} {M : Type uM} {S : Type}
    [Fintype idx] [DecidableEq idx] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))
    (compactK : ∀ j, IsCompact (K j))
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (positive : 0 < depth)
    (enough : ((N₀ + 3 : ℕ) : ℝ) * par.β ≤ par.η)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (count arityCap q_mom cap : ℕ) (mass : ℝ)
    (c : ℝ) (hc : 0 < c)
    (grade degree : Fin depth → ℕ)
    (initial floor R₀ angular spatial Rad cutCost total atom : Fin depth → ℝ)
    (sizes : Fin depth → ℕ) (bill normal fee ratio : Fin depth → ℝ)
    (old : Fin depth → Pos) (limit : Pos)
    (t : Fin depth)
    (prepared : PreparedLayout.{uIdx, 0} (M := M) μ K par depth count arityCap q_mom mass
      c hc (grade t) N₀ (degree t) tensor (initial t) (floor t) (R₀ t) (angular t)
      (spatial t) (Rad t) (cutCost t) (total t) (atom t))
    (entry : EntryForRoomsWith.{0, 0, 0} atlas win par N₀ grade sizes (fun _ => count)
      (fun _ => cap) bill (fun _ => 2) atom
      (fun s => bandContinuumFee tensor c (spatial s) (R₀ s) mass
          (historyPurchaseBase tensor (R₀ s) (initial s) (floor s)) hc
          (historyPurchaseFee tensor (degree s) (max (grade s + q_mom + n + 1) (N₀ + 3))
            count c (spatial s) (R₀ s) mass (initial s) (floor s) hc)
          (degree s) (grade s) q_mom count (cutCost s) + (count : ℝ) * (mass * total s))
      normal fee ratio old limit)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (exponent : site.exponent = blockExponent stage + 2 * par.β)
    (small : site.amplitude ≤ (limit : ℝ))
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (before order : ℕ) (target : ℝ)
    (sufficient : max (grade t + q_mom + n + 1) (N₀ + 3) + degree t ≤ before)
    (long : q_mom ≤ degree t + 1) (high : N₀ + 3 ≤ order) (ft : target ≤ initial t)
    (rowFee inverseFee cutFee : ℝ) (ni : 0 ≤ inverseFee)
    (hnormal : normal t = jointNormalCost tensor atlas win k N₀ (grade t) q_mom (degree t)
      count c (spatial t) (R₀ t) mass (initial t) (floor t) hc rowFee inverseFee cutFee)
    (hratio_eq : ratio t = historyPurchaseRatio tensor (degree t)
      (max (grade t + q_mom + n + 1) (N₀ + 3)) count c (spatial t) (R₀ t) mass
      (initial t) (floor t) hc)
    {ℓ : ℕ} (need_h moments : ℕ) (credit L_acc α freq right : ℝ)
    (fee_h solution : Fin (ℓ + 1) → ℝ) (initial_h : ℝ)
    (fnn : ∀ p, 0 ≤ fee_h p) (snn : ∀ p, 0 ≤ solution p) (zero_h : 0 ≤ initial_h)
    (grade_h : ℕ → ℕ) (hi_h : ∀ p, 8 * (grade t + 1) + 1 ≤ grade_h p)
    (lim_h : ∀ p, grade_h p ≤ need_h)
    (many_h : blockExponent stage / 1024 ≤ 2 * par.β * (moments : ℝ))
    (hcredit : solution 0 * initial_h ≤ credit)
    (hbill : coveredColumnCost par (grade t) k tensor fee_h solution initial_h L_acc α
      (historyVisitBound L_acc α rowFee inverseFee freq right
        (history_fine_masks n ℓ need_h).choose)
      rowFee inverseFee c (1 / 4) moments 1 hc ≤ bill t)
    (owner : idx) (center : E n) (u : Pos)
    (roomWidth : (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (R : NormalMeanChart S k site.reference (site.chart owner) site.σ)
    (mask : M → ℝ) (cut : E n → ℝ)
    (sheets slots : ℕ) (arity : Fin sheets → ℕ)
    (node : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots → ↥(Set.univ.pi fun a : Fin sheets => K (arity a)))
    (trace : Fin sheets →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin slots →
      (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) ℂ) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop)
    (priced : Priced site T before
      ⟨bandWidth par depth site.amplitude t.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ target)
    (data : SingleRoomRealizationInput (N₀ := N₀) μ K par site tensor t (grade t) q_mom (degree t)
      order count arityCap cap c (R₀ t) (angular t) (spatial t) (Rad t) (cutCost t) (floor t)
      rowFee inverseFee cutFee fee_h solution initial_h freq right grade_h
      owner center u R mask cut sheets slots arity node trace) :
    SingleRoomRealization (N₀ := N₀) μ K atlas win par tensor count arityCap q_mom cap mass c hc
      grade degree initial floor R₀ angular spatial Rad cutCost total atom bill normal t site T
      order rowFee inverseFee cutFee credit L_acc α freq right fee_h solution initial_h grade_h
      owner center u R mask cut sheets slots arity node trace data := by
  obtain ⟨hh1, hdw, hwv, hv1, hvu, hflight, hshort, hratio⟩ :=
    realize_room_scales_step (N₀ := N₀) atlas win par tensor count q_mom cap mass c hc
      grade degree initial floor R₀ spatial cutCost total atom sizes bill normal fee ratio old
      limit t entry site sameAtlas sameWindow exponent small hratio_eq u roomWidth
  have hclCompact : IsCompact (closure R.domain) :=
    (isCompact_closedBall center (32 * (u : ℝ))).of_isClosed_subset isClosed_closure
      (closure_minimal (data.domain_ball.trans ball_subset_closedBall) isClosed_closedBall)
  obtain ⟨gate, hsg, hgs, honeDom, G, pol, hmenu, hlabels, hlaw₀, hcap, hradius, hcenters,
      htransport, Kc, unit, hclInt, hKcW, hubuf, hudens, hucmp, hugerm, hujet⟩ :=
    realize_room_native_step μ K compactK par site tensor t (grade t) q_mom (degree t) order
      count arityCap cap c (R₀ t) (angular t) (spatial t) (Rad t) (cutCost t) (floor t)
      rowFee inverseFee cutFee fee_h solution initial_h freq right grade_h owner center u R
      mask cut sheets slots arity node trace data hh1 hshort
  obtain ⟨geo, hgeo⟩ := data.geo_from_labels G hlabels
  obtain ⟨hlaw_mass, hlaw_atom, hdens_pos, hdens_le, price, hpriceLe, draw⟩ :=
    realize_room_prep_step (N₀ := N₀) μ K par tensor count arityCap q_mom mass c hc
      (grade t) (degree t) (initial t) (floor t) (R₀ t) (angular t) (spatial t) (Rad t)
      (cutCost t) (total t) (atom t) prepared sheets data.sheets_le arity data.arity_le G.law₀ hlaw₀
  obtain ⟨rG, hrG_node⟩ := realize_room_rule_step hlaw₀ data.rule data.rule_node
  have hnorm := realize_room_normal_step μ K atlas win par positive
    enough tensor count arityCap q_mom cap mass c hc grade degree initial floor R₀ angular
    spatial Rad cutCost total atom normal t site sameAtlas sameWindow T before order target
    sufficient long high ft rowFee inverseFee cutFee ni hnormal fee_h solution initial_h freq
    right grade_h owner center u roomWidth R mask cut sheets slots arity node trace priced data
    gate hsg hgs G pol hmenu hlaw₀ hcap hradius htransport
    Kc unit hclInt hKcW hubuf hudens hucmp hugerm hujet
    geo hgeo hlaw_mass hlaw_atom hdens_pos hdens_le
    price hpriceLe draw hclCompact hh1 hdw hwv hv1 hvu hflight hratio rG hrG_node
  have hplace := realize_room_hermite_step μ K par tensor count arityCap q_mom cap c hc grade
    degree initial floor R₀ angular spatial Rad cutCost bill t site T order rowFee inverseFee
    cutFee need_h moments credit L_acc α freq right fee_h solution initial_h fnn snn zero_h
    grade_h hi_h lim_h many_h hcredit hbill owner center u roomWidth R mask cut sheets slots
    arity node trace data gate hsg hgs honeDom G pol hmenu hcap hradius
    hcenters rG hrG_node hh1 hflight
  exact realize_room_pack_step μ K atlas win par tensor count arityCap q_mom cap mass c hc
    grade degree initial floor R₀ angular spatial Rad cutCost total atom bill normal t site T
    order rowFee inverseFee cutFee credit L_acc α freq right fee_h solution initial_h grade_h
    owner center u R mask cut sheets slots arity node trace data G pol rG hlaw₀ hnorm hplace

/-! ## Section 3: Multi-Room Single-Band Generator -/

/-- Chain `realize_single_joint_room_and_placements` across a finite room covering
`Room` directly into `PhysicalMeasuredStencils.measured_stencils`, producing a
single `layer : PhysicalBand n M` together with:
- exact polynomial moment rules on the product Haar law,
- `HistoryLayerLabels` retained geometry (`body`, `wavelength = d ^ 2`, `m, f, g`,
  `cut ≠ 0`, `PlacedReturn`),
- `Nonempty (LocalNormals S site layer (N₀ + 2) v (fee t))`, and
- `SolvedGrid.{0, _, _, 0} S par (grade t) order 2 C L α quote site T d layer`. -/
theorem generate_measured_single_band
    {n k stage depth N₀ : ℕ} {idx : Type uIdx} {M : Type uM} {Room : Type uRoom} {S : Type}
    [Fintype idx] [DecidableEq idx] [Fintype Room]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))
    (compactK : ∀ j, IsCompact (K j))
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (positive : 0 < depth)
    (enough : ((N₀ + 3 : ℕ) : ℝ) * par.β ≤ par.η)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (count arityCap q_mom cap overlap : ℕ) (mass : ℝ)
    (c : ℝ) (hc : 0 < c)
    (grade degree : Fin depth → ℕ)
    (initial floor R₀ angular spatial Rad cutCost total atom : Fin depth → ℝ)
    (bill normal fee ratio : Fin depth → ℝ)
    (old : Fin depth → Pos) (limit : Pos)
    (t : Fin depth) (nn_atom : 0 ≤ atom t)
    (prepared : PreparedLayout.{uIdx, 0} (M := M) μ K par depth count arityCap q_mom mass
      c hc (grade t) N₀ (degree t) tensor (initial t) (floor t) (R₀ t) (angular t)
      (spatial t) (Rad t) (cutCost t) (total t) (atom t))
    (entry : EntryForRoomsWith.{0, 0, 0} atlas win par N₀ grade
      (fun _ => normalRegionCount n (Fintype.card idx) overlap) (fun _ => count)
      (fun _ => cap) bill (fun _ => 2) atom
      (fun s => bandContinuumFee tensor c (spatial s) (R₀ s) mass
          (historyPurchaseBase tensor (R₀ s) (initial s) (floor s)) hc
          (historyPurchaseFee tensor (degree s) (max (grade s + q_mom + n + 1) (N₀ + 3))
            count c (spatial s) (R₀ s) mass (initial s) (floor s) hc)
          (degree s) (grade s) q_mom count (cutCost s) + (count : ℝ) * (mass * total s))
      normal fee ratio old limit)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (exponent : site.exponent = blockExponent stage + 2 * par.β)
    (small : site.amplitude ≤ (limit : ℝ))
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (before order : ℕ) (target credit C L_acc α : ℝ) (funded : credit ≤ C)
    (sufficient : max (grade t + q_mom + n + 1) (N₀ + 3) + degree t ≤ before)
    (long : q_mom ≤ degree t + 1) (high : N₀ + 3 ≤ order) (ft : target ≤ initial t)
    (rowFee inverseFee cutFee : ℝ) (ni : 0 ≤ inverseFee)
    (hnormal : normal t = jointNormalCost tensor atlas win k N₀ (grade t) q_mom (degree t)
      count c (spatial t) (R₀ t) mass (initial t) (floor t) hc rowFee inverseFee cutFee)
    (hratio_eq : ratio t = historyPurchaseRatio tensor (degree t)
      (max (grade t + q_mom + n + 1) (N₀ + 3)) count c (spatial t) (R₀ t) mass
      (initial t) (floor t) hc)
    {ℓ : ℕ} (need_h moments : ℕ) (freq right : ℝ)
    (fee_h solution : Fin (ℓ + 1) → ℝ) (initial_h : ℝ)
    (fnn : ∀ p, 0 ≤ fee_h p) (snn : ∀ p, 0 ≤ solution p) (zero_h : 0 ≤ initial_h)
    (grade_h : ℕ → ℕ) (hi_h : ∀ p, 8 * (grade t + 1) + 1 ≤ grade_h p)
    (lim_h : ∀ p, grade_h p ≤ need_h)
    (many_h : blockExponent stage / 1024 ≤ 2 * par.β * (moments : ℝ))
    (hcredit : solution 0 * initial_h ≤ credit)
    (hbill : coveredColumnCost par (grade t) k tensor fee_h solution initial_h L_acc α
      (historyVisitBound L_acc α rowFee inverseFee freq right
        (history_fine_masks n ℓ need_h).choose)
      rowFee inverseFee c (1 / 4) moments 1 hc ≤ bill t)
    (owner : Room → idx) (center : Room → E n) (u : Pos)
    (roomWidth : (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (inside : ∀ i, ball (center i) (32 * (u : ℝ)) ⊆ (site.chart (owner i)).target)
    (mask : Room → M → ℝ) (partition : ∀ x, ∑ i, mask i x = 1)
    (many : ∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap)
    (R : ∀ i, NormalMeanChart S k site.reference (site.chart (owner i)) site.σ)
    (cut : Room → E n → ℝ)
    (sheets slots : Room → ℕ) (arity : ∀ i, Fin (sheets i) → ℕ)
    (node : ∀ i, Fin (sheets i) →
      ↥(physicalLatticeSites (tsupport (flightWindow (center i) u))
        (flight_window_compact (center i) u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin (slots i) → ↥(Set.univ.pi fun a : Fin (sheets i) => K (arity i a)))
    (trace : ∀ i, Fin (sheets i) →
      ↥(physicalLatticeSites (tsupport (flightWindow (center i) u))
        (flight_window_compact (center i) u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin (slots i) →
      (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) ℂ) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
      (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop)
    (priced : Priced site T before
      ⟨bandWidth par depth site.amplitude t.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ target)
    (rooms : ∀ i : Room, SingleRoomRealizationInput (N₀ := N₀) μ K par site tensor t
      (grade t) q_mom (degree t) order count arityCap cap c (R₀ t) (angular t) (spatial t)
      (Rad t) (cutCost t) (floor t) rowFee inverseFee cutFee fee_h solution initial_h
      freq right grade_h (owner i) (center i) u (R i) (mask i) (cut i)
      (sheets i) (slots i) (arity i) (node i) (trace i)) :
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨bandWidth par depth h t.succ.val * h ^ par.β,
      mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
        (Real.rpow_pos_of_pos site.positive _)⟩
    let err := bandContinuumFee tensor c (spatial t) (R₀ t) mass
      (historyPurchaseBase tensor (R₀ t) (initial t) (floor t)) hc
      (historyPurchaseFee tensor (degree t) (max (grade t + q_mom + n + 1) (N₀ + 3))
        count c (spatial t) (R₀ t) mass (initial t) (floor t) hc)
      (degree t) (grade t) q_mom count (cutCost t) + (count : ℝ) * (mass * total t)
    let quote := earlyLayerQuote atlas win (grade t) (bill t)
      (normalRegionCount n (Fintype.card idx) overlap) count cap 2 (atom t) err
    let K_win := fun i => tsupport (flightWindow (center i) u)
    let compact := fun i => flight_window_compact (center i) u
    ∃ layer : PhysicalBand n M,
      (∃ (locate : Fin layer.count ↪ HistoryLayerLabels K_win compact sheets slots step)
        (body : Fin layer.count → Set M), ∀ p,
        let y := locate p
        let z := physicalLatticeSite (step : ℝ) y.2.2.1.val
        let θ := node y.1 y.2.1 y.2.2.1 y.2.2.2
        let v_sh := ((rooms y.1).field y.2.1).physicalShape ((rooms y.1).offset y.2.1) z
          ((rooms y.1).ρ • (rooms y.1).read y.2.1 θ.val)
        let mk : PolynomialMark (Fin 1) n (criticalDim n) :=
          ⟨(d : ℝ), 1, v_sh.1, v_sh.2.1, v_sh.2.2.1,
            fun _ => v_sh.2.2.2.1, fun _ => v_sh.2.2.2.2⟩
        (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
          tsupport (layer.primary.realPosition p) ⊆ body p ∧
          tsupport (layer.primary.imagPosition p) ⊆ body p ∧
          z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
          ∀ x ∈ body p, ‖site.chart (owner y.1) x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
        layer.wavelength p = (d : ℝ) ^ 2 ∧
        ∃ (m_val : ℝ) (f g : M → E (criticalDim n)),
          m_val ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom t) ∧
          layer.primary.realPosition p = Real.sqrt m_val • f ∧
          layer.primary.imagPosition p = Real.sqrt m_val • g ∧
          tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧
          cut y.1 z ≠ 0 ∧
          PlacedReturn (site := site) (i := owner y.1) (R y.1) ℓ (h ^ par.β)
            (ball (center y.1) (8 * (u : ℝ))) z d mk (trace y.1 y.2.1 y.2.2.1 y.2.2.2) f g) ∧
      Nonempty (LocalNormals S site layer (N₀ + 2) v (fee t)) ∧
      SolvedGrid.{0, _, _, 0} S par (grade t) order 2 C L_acc α quote site T d layer := by
  intro h v d step err quote K_win compact
  have hroom := fun i : Room =>
    realize_single_joint_room_and_placements μ K compactK atlas win par positive enough tensor
      count arityCap q_mom cap mass c hc grade degree initial floor R₀ angular spatial Rad cutCost
      total atom (fun _ => normalRegionCount n (Fintype.card idx) overlap) bill normal fee ratio
      old limit t prepared entry site sameAtlas sameWindow exponent small T before order target
      sufficient long high ft rowFee inverseFee cutFee ni hnormal hratio_eq need_h moments credit
      L_acc α freq right fee_h solution initial_h fnn snn zero_h grade_h hi_h lim_h many_h
      hcredit hbill
      (owner i) (center i) u roomWidth (R i) (mask i) (cut i) (sheets i) (slots i) (arity i)
      (node i) (trace i) priced (rooms i)
  dsimp only [SingleRoomRealization] at hroom
  choose G pol rules hlaw hvalid using hroom
  let retained := fun (i : Room) (j : Fin (sheets i))
      (a : ↥(physicalLatticeSites (K_win i) (compact i) step)) (b : Fin (slots i)) =>
    let z := physicalLatticeSite (step : ℝ) a.val
    let θ := node i j a b
    let v_sh := ((rooms i).field j).physicalShape ((rooms i).offset j) z
      ((rooms i).ρ • (rooms i).read j θ.val)
    let mk : PolynomialMark (Fin 1) n (criticalDim n) :=
      ⟨(d : ℝ), 1, v_sh.1, v_sh.2.1, v_sh.2.2.1, fun _ => v_sh.2.2.2.1, fun _ => v_sh.2.2.2.2⟩
    PlacedReturn (site := site) (i := owner i) (R i) ℓ (h ^ par.β)
      (ball (center i) (8 * (u : ℝ))) z d mk (trace i j a b)
  obtain ⟨layer, _, ⟨locate, body, hret⟩, hnorm, hsol⟩ :=
    measured_stencils (S := S) (k := k) atlas win par N₀ count cap overlap grade bill atom
      (fun s => bandContinuumFee tensor c (spatial s) (R₀ s) mass
        (historyPurchaseBase tensor (R₀ s) (initial s) (floor s)) hc
        (historyPurchaseFee tensor (degree s) (max (grade s + q_mom + n + 1) (N₀ + 3))
          count c (spatial s) (R₀ s) mass (initial s) (floor s) hc)
        (degree s) (grade s) q_mom count (cutCost s) + (count : ℝ) * (mass * total s))
      normal fee ratio old limit entry site sameAtlas sameWindow exponent small t nn_atom
      owner center u inside mask partition many T before order target credit C L_acc α funded
      q_mom (degree t) (historyPurchaseBase tensor (R₀ t) (initial t) (floor t))
      sheets slots cut (fun i z hz => (rooms i).cut_support z hz)
      (fun i => ∀ a : Fin (sheets i), Y (arity i a))
      (fun i => Set.univ.pi fun a : Fin (sheets i) => K (arity i a))
      R (fun i => (rooms i).outer) (fun i => (rooms i).A) G pol node retained rules priced
      (fun i => by
        obtain ⟨hnode, hmom, hcut, ⟨P, hown, hmask, hreg, hpr, hcode, hrows, hacc⟩, hcol⟩ :=
          hvalid i
        refine ⟨hnode, hmom, hcut, P, hown, hmask, hreg, hpr, hcode, hrows, hacc, fun p => ?_⟩
        obtain ⟨f, g, sf, sg, tf, tg, hrec, hsc⟩ := hcol p
        refine ⟨f, g, sf, sg, tf, tg, hrec, fun W U j' l' h1 h2 h3 h4 => ?_⟩
        rw [hown]
        exact hsc W U j' l' h1 h2 h3 h4)
  refine ⟨layer, ⟨locate, body, fun p => ?_⟩, hnorm, hsol⟩
  obtain ⟨hgeom, hwave, m_val, f, g, hm, hre, him, htf, htg, hcut, _, _, hplaced⟩ := hret p
  exact ⟨hgeom, hwave, m_val, f, g, hm, hre, him, htf, htg, hcut, hplaced⟩

/-! ## Section 4: Full Wiring into `PhysicalOrderMean.installed_grid_mean_at` & `PhysicalPrimaryDraw.primary_draw_cover` -/

/-- Multi-band `PhysicalOrderMean.installed_grid_mean_at` output specification
generated from a finite room covering and per-room `SingleRoomRealizationInput`. -/
def InstalledGridMeanAtRooms
    {n k stage m q : ℕ} {idx : Type uIdx} {M : Type uM} {J : Type uJ} {F : Type uF} {S : Type}
    [Fintype idx] [DecidableEq idx] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ_haar : ∀ j, Measure (Y j)) [∀ j, (μ_haar j).IsAddHaarMeasure] (K_body : ∀ j, Set (Y j))
    (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos)
    (count arityCap q_mom cap overlap degree_unif : ℕ)
    (c_damp : ℝ) (hc : 0 < c_damp) (initialBound : ℝ)
    (floor R₀ angular spatial Rad cutCost bill : Fin (refinement_depth stage).choose → ℝ)
    (rowFee inverseFee cutFee C_err : ℝ) : Prop :=
  let depth := (refinement_depth stage).choose
  let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
  let cost := historyFirstBook N raw
  let par := pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) stress dual basis atlas win
    stage m rates cost
  let need := singleBandOrderNeed n N q_mom degree_unif
  let grade := historyGrade depth N need
  ∃ (mass : ℝ) (total atom : Fin depth → ℝ) (limit : Pos),
    1 ≤ mass ∧ (∀ t, 0 ≤ total t) ∧ (∀ t, 0 ≤ atom t) ∧
    (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := (ℕ ⊕ ℕ)) (q := q) stress dual basis atlas win
      stage m rates cost fraction ∧
    (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := (ℕ ⊕ ℕ)) (q := q) stress dual basis atlas win
      stage m rates (compactPhysicalBook cost) fraction ∧
    ∀ (centers : idx → E n) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → E (criticalDim n)) (sm : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F₀)
      (μ L_acc α ρ : ℝ) (mp : 0 < μ) (unit_μ : μ ≤ 1), 0 < α →
      ∀ (p : PhysicalIterationState (n := n) (M := M))
        (phase : idx → (ℕ ⊕ ℕ) → E n → ℝ) (tune : idx → (ℕ ⊕ ℕ) → ℝ),
      ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L_acc α ρ stage Q p →
      ∀ order : ℕ, order ≤ Q →
      PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ) stage p →
      (blocks stage).ε = blockExponent stage / 2048 → p.amplitude ≤ (limit : ℝ) →
      max 0 (exitGainPrice (n := n) (blocks stage) Q ρ) ≤ initialBound →
      grade 0 ≤ order →
      let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit_μ
        stage par.β par.beta_pos.le par.fine_width p phase tune
      let h := site.amplitude
      let r := h ^ (blockExponent stage / 4096)
      let s := fun i : Fin depth => r ^ i.val
      let d := fun i : Fin (depth + 1) => (⟨bandWidth par depth h i.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      let step := fun i : Fin depth => (⟨(d i.succ : ℝ) * h ^ par.β,
        mul_pos (d i.succ).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      let u : Pos := roomWidthPos stage site.positive
      ∀ (Room : Fin depth → Type uRoom) [∀ t, Fintype (Room t)]
        (owner : ∀ t, Room t → idx) (center : ∀ t, Room t → E n)
        (mask : ∀ t, Room t → M → ℝ) (cut : ∀ t, Room t → E n → ℝ)
        (R : ∀ t (i : Room t), NormalMeanChart S k site.reference (site.chart (owner t i)) site.σ)
        (sheets slots : ∀ t, Room t → ℕ)
        (arity : ∀ t (i : Room t), Fin (sheets t i) → ℕ),
        (∀ t i, ball (center t i) (32 * (u : ℝ)) ⊆ (site.chart (owner t i)).target) →
        (∀ t x, ∑ i : Room t, mask t i x = 1) →
        (∀ t x, (Finset.univ.filter (fun i : Room t => x ∈ tsupport
          (materialPhysicalBump (site.chart (owner t i)) (center t i) u))).card ≤ overlap) →
      ∀ {ℓ : ℕ} (need_h moments : ℕ) (credit freq right : ℝ), credit ≤ C_err →
      ∀ (fee_h solution : Fin (ℓ + 1) → ℝ) (initial_h : ℝ),
        (∀ a, 0 ≤ fee_h a) → (∀ a, 0 ≤ solution a) → 0 ≤ initial_h →
      ∀ (grade_h : Fin depth → ℕ → ℕ),
        (∀ t a, 8 * (grade t.succ + 1) + 1 ≤ grade_h t a) →
        (∀ t a, grade_h t a ≤ need_h) →
        blockExponent stage / 1024 ≤ 2 * par.β * (moments : ℝ) →
        solution 0 * initial_h ≤ credit →
        (∀ t, coveredColumnCost par (grade t.succ) k stress fee_h solution initial_h
          L_acc α (historyVisitBound L_acc α rowFee inverseFee freq right
            (history_fine_masks n ℓ need_h).choose)
          rowFee inverseFee c_damp (1 / 4) moments 1 hc ≤ bill t) →
      let K_win := fun t (i : Room t) => tsupport (flightWindow (center t i) u)
      let compact := fun t (i : Room t) => flight_window_compact (center t i) u
      ∀ (node : ∀ t (i : Room t), Fin (sheets t i) →
          ↥(physicalLatticeSites (K_win t i) (compact t i) (step t)) →
          Fin (slots t i) → ↥(Set.univ.pi fun a : Fin (sheets t i) => K_body (arity t i a)))
        (trace : ∀ t (i : Room t), Fin (sheets t i) →
          ↥(physicalLatticeSites (K_win t i) (compact t i) (step t)) →
          Fin (slots t i) →
          (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) ℂ) →
          (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
          (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop),
      (∀ t : Fin depth, ∀ T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M),
        Priced site T (grade t.castSucc) (d t.castSucc)
          (if t.val = 0 then max 0 (exitGainPrice (n := n) (blocks stage) Q ρ) else 1) →
        ∀ i : Room t, SingleRoomRealizationInput (N₀ := N) μ_haar K_body par site stress t
          (grade t.succ) q_mom degree_unif order count arityCap cap c_damp (R₀ t) (angular t)
          (spatial t) (Rad t) (cutCost t) (floor t) rowFee inverseFee cutFee fee_h solution
          initial_h freq right (grade_h t) (owner t i) (center t i) u (R t i) (mask t i)
          (cut t i) (sheets t i) (slots t i) (arity t i) (node t i) (trace t i)) →
      ∃ T : Fin (depth + 1) → SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M),
      ∃ family : Fin depth → PhysicalBand n M,
        T 0 = site.demand ∧
        (∀ t : Fin depth, T t.succ = renormalize ((family t).defect site (T t.castSucc)) r) ∧
        (∀ t : Fin depth,
          ∃ (locate : Fin (family t).count ↪
              HistoryLayerLabels (K_win t) (compact t) (sheets t) (slots t) (step t))
            (body : Fin (family t).count → Set M), ∀ p_idx,
            let y := locate p_idx
            let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
            (IsClosed (body p_idx) ∧ body p_idx ⊆ site.window (owner t y.1) ∧
              tsupport ((family t).primary.realPosition p_idx) ⊆ body p_idx ∧
              tsupport ((family t).primary.imagPosition p_idx) ⊆ body p_idx ∧
              z ∈ closedBall (center t y.1) (4 * (u : ℝ)) ∧
              ∀ x ∈ body p_idx,
                ‖site.chart (owner t y.1) x - z‖ ≤ (d t.succ : ℝ) * (2 / h ^ par.β)) ∧
            (family t).wavelength p_idx = (d t.succ : ℝ) ^ 2 ∧
            ∃ (m_val : ℝ) (f g : M → E (criticalDim n)),
              m_val ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t.succ) ^ n * atom t) ∧
              (family t).primary.realPosition p_idx = Real.sqrt m_val • f ∧
              (family t).primary.imagPosition p_idx = Real.sqrt m_val • g ∧
              tsupport f ⊆ body p_idx ∧ tsupport g ⊆ body p_idx ∧
              cut t y.1 z ≠ 0 ∧
              ∃ mk : PolynomialMark (Fin 1) n (criticalDim n),
                PlacedReturn (site := site) (i := owner t y.1) (R t y.1) ℓ (h ^ par.β)
                  (ball (center t y.1) (8 * (u : ℝ))) z (d t.succ) mk
                  (trace t y.1 y.2.1 y.2.2.1 y.2.2.2) f g) ∧
        let U := PhysicalBand.total family s
        ∀ (phase' : (ℕ ⊕ ℕ) → M → ℝ) (tune' : (ℕ ⊕ ℕ) → ℝ)
          (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M),
          Nonempty (MaterialGridMeanData (q := q) stress dual basis site phase' tune'
            stage m rates (compactPhysicalBook cost) U V Z (0 : Fin 2).castSucc)

/-- Wire `PhysicalJointLayers.joint_layer_entry` and `generate_measured_single_band`
directly into `PhysicalOrderMean.installed_grid_mean_at`: all pre-site parameters,
reserves, `PreparedLayout`, `EntryForRoomsWith`, `singleBandOrderNeed`,
`LocalNormals`, and `SolvedGrid` obligations are discharged automatically in
strict legal quantifier order. -/
theorem installed_grid_mean_of_room_generator
    {n k stage m q : ℕ} {idx : Type uIdx} {M : Type uM} {J : Type uJ} {F : Type uF} {S : Type}
    [Fintype idx] [DecidableEq idx] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ_haar : ∀ j, Measure (Y j)) [∀ j, (μ_haar j).IsAddHaarMeasure] (K_body : ∀ j, Set (Y j))
    (compactK : ∀ j, IsCompact (K_body j)) (convexK : ∀ j, Convex ℝ (K_body j))
    (insideK : ∀ j, (0 : Y j) ∈ interior (K_body j))
    (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos)
    (count arityCap q_mom cap overlap degree_unif : ℕ)
    (long_deg : q_mom ≤ degree_unif + 1)
    (c_damp : ℝ) (hc : 0 < c_damp)
    (initialBound : ℝ) (hinitBound : 0 ≤ initialBound)
    (floor R₀ angular spatial Rad cutCost bill : Fin (refinement_depth stage).choose → ℝ)
    (hfloor : ∀ t, 0 < floor t) (hR₀ : ∀ t, 0 ≤ R₀ t)
    (hRad : ∀ t, 0 ≤ Rad t) (hcutCost : ∀ t, 0 ≤ cutCost t)
    (rowFee inverseFee cutFee C_err : ℝ) (ni : 0 ≤ inverseFee) (cn : 0 ≤ C_err)
    (h_qmom : blockExponent stage / 640 ≤
      stepExponent (pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) stress dual basis atlas win
        stage m rates (historyFirstBook (quarticFeedbackBase m (nativeGridFeedbackDepth n stage)
          (0 : Fin 2).castSucc) raw))
        (refinement_depth stage).choose * (q_mom : ℝ)) :
    InstalledGridMeanAtRooms.{uIdx, uM, uRoom, uJ, uF} (k := k) (m := m) (q := q)
      μ_haar K_body stress dual basis atlas win rates raw fraction count arityCap q_mom cap
      overlap degree_unif c_damp hc initialBound floor R₀ angular spatial Rad cutCost bill
      rowFee inverseFee cutFee C_err := by
  dsimp only [InstalledGridMeanAtRooms]
  let depth := (refinement_depth stage).choose
  let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
  let cost := historyFirstBook N raw
  let par := pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) stress dual basis atlas win
    stage m rates cost
  let need := singleBandOrderNeed n N q_mom degree_unif
  let grade := historyGrade depth N need
  let initial_t : Fin depth → ℝ := fun t => if t.val = 0 then initialBound else 1
  obtain ⟨positive, _⟩ := (refinement_depth stage).choose_spec
  obtain ⟨angular_ok, enough_ok⟩ :=
    history_priced_reserve (κ := (ℕ ⊕ ℕ)) (q := q) stress dual basis atlas win stage m rates cost
  obtain ⟨_, _, _, hcost_ge, _, _, _, _⟩ := history_first_book N raw
  have hfee_pos : ∀ _ : Fin depth, 0 < ((cost.mean 0).coefficient : ℝ) / 2 :=
    fun _ => by linarith only [hcost_ge]
  have hinit_nn : ∀ t : Fin depth, 0 ≤ initial_t t := fun t => by
    dsimp only [initial_t]
    split_ifs <;> [exact hinitBound; exact zero_le_one]
  obtain ⟨mass, hmass1, atTensor⟩ :=
    joint_layer_entry.{uIdx} (M := M) (S := S) (idx := idx) μ_haar K_body par positive angular_ok
      count arityCap q_mom cap h_qmom compactK convexK insideK
  obtain ⟨total, atom, htotal_nn, hatom_nn, hprepared, _, _, atAtlas⟩ :=
    atTensor stress c_damp hc N (fun t => grade t.succ) (fun _ => degree_unif)
      initial_t floor R₀ angular spatial Rad cutCost hinit_nn hfloor hR₀ hRad hcutCost
  let normal_t : Fin depth → ℝ := fun t =>
    jointNormalCost stress atlas win k N (grade t.succ) q_mom degree_unif
      count c_damp (spatial t) (R₀ t) mass (initial_t t) (floor t) hc rowFee inverseFee cutFee
  let err_t : Fin depth → ℝ := fun t =>
    bandContinuumFee stress c_damp (spatial t) (R₀ t) mass
      (historyPurchaseBase stress (R₀ t) (initial_t t) (floor t)) hc
      (historyPurchaseFee stress degree_unif (max (grade t.succ + q_mom + n + 1) (N + 3))
        count c_damp (spatial t) (R₀ t) mass (initial_t t) (floor t) hc)
      degree_unif (grade t.succ) q_mom count (cutCost t) + (count : ℝ) * (mass * total t)
  let quote_t : Fin depth → ℝ := fun t =>
    earlyLayerQuote atlas win (grade t.succ) (bill t)
      (normalRegionCount n (Fintype.card idx) overlap) count cap 2 (atom t) (err_t t)
  obtain ⟨limit_rooms, entry_rooms, _⟩ :=
    atAtlas atlas win (fun _ => normalRegionCount n (Fintype.card idx) overlap)
      bill normal_t (fun _ => ((cost.mean 0).coefficient : ℝ) / 2) hfee_pos (fun _ => ⟨1, one_pos⟩)
  obtain ⟨limit_mean, hcap1, hcap2, hrun_mean⟩ :=
    installed_grid_mean_at (q := q) (m := m) (stage := stage) stress dual basis atlas win rates
      raw fraction need quote_t 2 C_err cn
  let limit : Pos := ⟨min (limit_mean : ℝ) (limit_rooms : ℝ),
    lt_min limit_mean.property limit_rooms.property⟩
  refine ⟨mass, total, atom, limit, hmass1, htotal_nn, hatom_nn,
    (min_le_left _ _).trans hcap1, (min_le_left _ _).trans hcap2, ?_⟩
  intro centers scale hs blocks g F₀ sm μ L_acc α ρ mp unit_μ hα p phase tune Q hcorr order
    hordQ hstd hexp hsmall hinitLe hgr0 Room _ owner center mask cut R
    sheets slots arity hinside hpart hmany ℓ need_h moments credit freq right hfunded fee_h
    solution initial_h fnn snn zero_h grade_h hi_h lim_h many_h hcredit hbill
    node trace hgen
  let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit_μ
    stage par.β par.beta_pos.le par.fine_width p phase tune
  let h := site.amplitude
  let r := h ^ (blockExponent stage / 4096)
  let s := fun i : Fin depth => r ^ i.val
  let d := fun i : Fin (depth + 1) => (⟨bandWidth par depth h i.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
  let step := fun i : Fin depth => (⟨(d i.succ : ℝ) * h ^ par.β,
    mul_pos (d i.succ).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
  let u : Pos := roomWidthPos stage site.positive
  let K_win := fun t (i : Room t) => tsupport (flightWindow (center t i) u)
  let compact := fun t (i : Room t) => flight_window_compact (center t i) u
  have hsmall_mean : p.amplitude ≤ (limit_mean : ℝ) := hsmall.trans (min_le_left _ _)
  have hsmall_rooms : site.amplitude ≤ (limit_rooms : ℝ) := hsmall.trans (min_le_right _ _)
  let keep : Fin depth → SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M) → PhysicalBand n M → Prop :=
    fun t _ layer =>
      ∃ (locate : Fin layer.count ↪
          HistoryLayerLabels (K_win t) (compact t) (sheets t) (slots t) (step t))
        (body : Fin layer.count → Set M), ∀ p_idx,
        let y := locate p_idx
        let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
        (IsClosed (body p_idx) ∧ body p_idx ⊆ site.window (owner t y.1) ∧
          tsupport (layer.primary.realPosition p_idx) ⊆ body p_idx ∧
          tsupport (layer.primary.imagPosition p_idx) ⊆ body p_idx ∧
          z ∈ closedBall (center t y.1) (4 * (u : ℝ)) ∧
          ∀ x ∈ body p_idx,
            ‖site.chart (owner t y.1) x - z‖ ≤ (d t.succ : ℝ) * (2 / h ^ par.β)) ∧
        layer.wavelength p_idx = (d t.succ : ℝ) ^ 2 ∧
        ∃ (m_val : ℝ) (f g : M → E (criticalDim n)),
          m_val ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t.succ) ^ n * atom t) ∧
          layer.primary.realPosition p_idx = Real.sqrt m_val • f ∧
          layer.primary.imagPosition p_idx = Real.sqrt m_val • g ∧
          tsupport f ⊆ body p_idx ∧ tsupport g ⊆ body p_idx ∧
          cut t y.1 z ≠ 0 ∧
          ∃ mk : PolynomialMark (Fin 1) n (criticalDim n),
            PlacedReturn (site := site) (i := owner t y.1) (R t y.1) ℓ (h ^ par.β)
              (ball (center t y.1) (8 * (u : ℝ))) z (d t.succ) mk
              (trace t y.1 y.2.1 y.2.2.1 y.2.2.2) f g
  obtain ⟨T_seq, family, hT0, hkeep, hTstep, hmean⟩ :=
    hrun_mean centers scale hs blocks g F₀ sm μ L_acc α ρ mp unit_μ hα p phase tune Q hcorr
      order hordQ hstd hexp hsmall_mean hgr0 keep (by
        intro t hN3 hneed _ hord T_curr hpriced
        have hft : (if t.val = 0 then max 0 (exitGainPrice (n := n) (blocks stage) Q ρ) else 1) ≤
            initial_t t := by
          dsimp only [initial_t]
          split_ifs <;> [exact hinitLe; exact le_rfl]
        obtain ⟨layer, ⟨locate, body, hret⟩, hnorm, hsol⟩ :=
          generate_measured_single_band μ_haar K_body compactK atlas win par positive enough_ok
            stress count arityCap q_mom cap overlap mass c_damp hc (fun i => grade i.succ)
            (fun _ => degree_unif) initial_t floor R₀ angular spatial Rad cutCost total atom
            bill normal_t (fun _ => ((cost.mean 0).coefficient : ℝ) / 2)
            (fun i => historyPurchaseRatio stress degree_unif
              (max (grade i.succ + q_mom + n + 1) (N + 3)) count c_damp (spatial i) (R₀ i)
              mass (initial_t i) (floor i) hc)
            (fun _ => ⟨1, one_pos⟩) limit_rooms t (hatom_nn t) (hprepared t) entry_rooms
            site rfl rfl rfl hsmall_rooms T_curr (grade t.castSucc) order
            (if t.val = 0 then max 0 (exitGainPrice (n := n) (blocks stage) Q ρ) else 1)
            credit C_err L_acc α hfunded hneed long_deg (hN3.trans hord) hft
            rowFee inverseFee cutFee ni rfl rfl need_h moments freq right fee_h solution initial_h
            fnn snn zero_h (grade_h t) (hi_h t) (lim_h t) many_h hcredit (hbill t)
            (owner t) (center t) u rfl (hinside t) (mask t) (hpart t) (hmany t)
            (R t) (cut t) (sheets t) (slots t) (arity t) (node t) (trace t) hpriced
            (hgen t T_curr hpriced)
        refine ⟨layer, ⟨locate, body, fun p_idx => ?_⟩, hnorm, hsol⟩
        obtain ⟨hgeom, hwave, m_val, f, g, hm, hre, him, htf, htg, hcut, hpl⟩ := hret p_idx
        exact ⟨hgeom, hwave, m_val, f, g, hm, hre, him, htf, htg, hcut, _, hpl⟩)
  exact ⟨T_seq, family, hT0, hTstep, hkeep, hmean⟩

/-- Simultaneous multi-band `MaterialGridMeanData` and `MixedPrimaryCover` output
specification on a shared finite room covering across bands `t : Fin depth`. -/
def InstalledGridMeanAndPrimaryCover
    {n k stage m q : ℕ} {idx : Type uIdx} {M : Type uM} {J : Type uJ} {F : Type uF}
    {Test : Type uTest} {S : Type}
    [Fintype idx] [DecidableEq idx] [Fintype J] [DecidableEq J] [Fintype Test]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ_haar : ∀ j, Measure (Y j)) [∀ j, (μ_haar j).IsAddHaarMeasure] (K_body : ∀ j, Set (Y j))
    (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos)
    (dv : Test → ℕ) (power : Test → Pos)
    (count arityCap q_mom cap overlap degree_unif : ℕ)
    (c_damp : ℝ) (hc : 0 < c_damp) (initialBound : ℝ)
    (floor R₀ angular spatial Rad cutCost bill : Fin (refinement_depth stage).choose → ℝ)
    (rowFee inverseFee cutFee C_err : ℝ) : Prop :=
  let depth := (refinement_depth stage).choose
  let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
  let cost := historyFirstBook N raw
  let par := pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) stress dual basis atlas win
    stage m rates cost
  let need := singleBandOrderNeed n N q_mom degree_unif
  let grade := historyGrade depth N need
  ∃ (mass : ℝ) (total atom : Fin depth → ℝ) (limit : Pos),
    1 ≤ mass ∧ (∀ t, 0 ≤ total t) ∧ (∀ t, 0 ≤ atom t) ∧
    (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := (ℕ ⊕ ℕ)) (q := q) stress dual basis atlas win
      stage m rates cost fraction ∧
    (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := (ℕ ⊕ ℕ)) (q := q) stress dual basis atlas win
      stage m rates (compactPhysicalBook cost) fraction ∧
    ∀ (centers : idx → E n) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → E (criticalDim n)) (sm : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F₀)
      (μ L_acc α ρ : ℝ) (mp : 0 < μ) (unit_μ : μ ≤ 1), 0 < α →
      ∀ (p : PhysicalIterationState (n := n) (M := M))
        (phase : idx → (ℕ ⊕ ℕ) → E n → ℝ) (tune : idx → (ℕ ⊕ ℕ) → ℝ),
      ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L_acc α ρ stage Q p →
      ∀ order : ℕ, order ≤ Q →
      PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ) stage p →
      (blocks stage).ε = blockExponent stage / 2048 → p.amplitude ≤ (limit : ℝ) →
      max 0 (exitGainPrice (n := n) (blocks stage) Q ρ) ≤ initialBound →
      grade 0 ≤ order →
      let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit_μ
        stage par.β par.beta_pos.le par.fine_width p phase tune
      let h := site.amplitude
      let r := h ^ (blockExponent stage / 4096)
      let s := fun i : Fin depth => r ^ i.val
      let d := fun i : Fin (depth + 1) => (⟨bandWidth par depth h i.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      let d_out := fun t : Fin depth => d t.succ
      let step := fun i : Fin depth => (⟨(d_out i : ℝ) * h ^ par.β,
        mul_pos (d_out i).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      let u : Pos := roomWidthPos stage site.positive
      ∀ {cnt : ℕ} {Room : Type uRoom} [Fintype Room] (index : Fin cnt ≃ Room)
        (owner : Room → idx) (center : Room → E n)
        (mask : Room → M → ℝ) (cut : Room → E n → ℝ)
        (R : ∀ i : Room, NormalMeanChart S k site.reference (site.chart (owner i)) site.σ)
        (sheets slots : Room → ℕ)
        (arity : ∀ i : Room, Fin (sheets i) → ℕ),
        (∀ i, sheets i ≤ count) → (∀ i, slots i ≤ cap) →
        (∀ i, ball (center i) (32 * (u : ℝ)) ⊆ (site.chart (owner i)).target) →
        (∀ x, ∑ i : Room, mask i x = 1) →
        (∀ x, (Finset.univ.filter (fun i : Room => x ∈ tsupport
          (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
      ∀ {ℓ : ℕ} (need_h moments : ℕ) (credit freq right : ℝ), credit ≤ C_err →
      ∀ (fee_h solution : Fin (ℓ + 1) → ℝ) (initial_h : ℝ),
        (∀ a, 0 ≤ fee_h a) → (∀ a, 0 ≤ solution a) → 0 ≤ initial_h →
      ∀ (grade_h : Fin depth → ℕ → ℕ),
        (∀ t a, 8 * (grade t.succ + 1) + 1 ≤ grade_h t a) →
        (∀ t a, grade_h t a ≤ need_h) →
        blockExponent stage / 1024 ≤ 2 * par.β * (moments : ℝ) →
        solution 0 * initial_h ≤ credit →
        (∀ t, coveredColumnCost par (grade t.succ) k stress fee_h solution initial_h
          L_acc α (historyVisitBound L_acc α rowFee inverseFee freq right
            (history_fine_masks n ℓ need_h).choose)
          rowFee inverseFee c_damp (1 / 4) moments 1 hc ≤ bill t) →
      let K_win := fun i : Room => tsupport (flightWindow (center i) u)
      let compact := fun i : Room => flight_window_compact (center i) u
      let label := fun t => HistoryLayerLabels K_win compact sheets slots (step t)
      let bank := fun t => HistoryLayerLabels (fun i => K_win (index i))
        (fun i => compact (index i)) (fun i => sheets (index i)) (fun i => slots (index i)) (step t)
      ∀ (node : ∀ t (i : Room), Fin (sheets i) →
          ↥(physicalLatticeSites (K_win i) (compact i) (step t)) →
          Fin (slots i) → ↥(Set.univ.pi fun a : Fin (sheets i) => K_body (arity i a)))
        (trace : ∀ t (i : Room), Fin (sheets i) →
          ↥(physicalLatticeSites (K_win i) (compact i) (step t)) →
          Fin (slots i) →
          (Fin 2 → StrongDual ℝ (E n)) → (ℕ → SchwartzMap (E n) ℂ) → (ℕ → SchwartzMap (E n) ℂ) →
          (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) →
          (ℕ → SchwartzMap (E n) (StrongDual ℝ (E n))) → Prop),
      (∀ t : Fin depth, ∀ T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M),
        Priced site T (grade t.castSucc) (d t.castSucc)
          (if t.val = 0 then max 0 (exitGainPrice (n := n) (blocks stage) Q ρ) else 1) →
        ∀ i : Room, SingleRoomRealizationInput (N₀ := N) μ_haar K_body par site stress t
          (grade t.succ) q_mom degree_unif order count arityCap cap c_damp (R₀ t) (angular t)
          (spatial t) (Rad t) (cutCost t) (floor t) rowFee inverseFee cutFee fee_h solution
          initial_h freq right (grade_h t) (owner i) (center i) u (R i) (mask i)
          (cut i) (sheets i) (slots i) (arity i) (node t i) (trace t i)) →
      ∃ T : Fin (depth + 1) → SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M),
      ∃ family : Fin depth → PhysicalBand n M,
        T 0 = site.demand ∧
        (∀ t : Fin depth, T t.succ = renormalize ((family t).defect site (T t.castSucc)) r) ∧
        (∀ t p_idx, (family t).wavelength p_idx = (d_out t : ℝ) ^ 2) ∧
        let U := PhysicalBand.total family s
        (∀ (phase' : (ℕ ⊕ ℕ) → M → ℝ) (tune' : (ℕ ⊕ ℕ) → ℝ)
          (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M),
          Nonempty (MaterialGridMeanData (q := q) stress dual basis site phase' tune'
            stage m rates (compactPhysicalBook cost) U V Z (0 : Fin 2).castSucc)) ∧
        ∃ slot : ∀ t, Fin (family t).count ↪ bank t,
          let ix := historyRetainedIndex family slot
          let room := fun i => index (ix i).2.1
          let src := fun i => owner (room i)
          let point := fun i => physicalLatticeSite (step (ix i).1 : ℝ) (ix i).2.2.2.1.val
          let roomCap := normalRegionCount n (Fintype.card idx) overlap
          let countRate := samplingGridCountRate n ((depth * roomCap) * count * cap) 2 dv power
          ∃ cover : MixedPrimaryCover site U, cover.source = src ∧
            (∀ i, cover.primary i = Sum.inl i.val) ∧
            cover.countRate = countRate.coefficient ∧
            (cover.loss : ℝ) = (countRate.loss : ℝ) * (par.β + par.η) ∧
            ∀ i,
              let y := ix i
              let body := (site.chart (cover.source i)).symm '' cover.body i
              let siteLabel : label y.1 := ⟨room i, y.2.2⟩
              point i ∈ closedBall (center (room i)) (4 * (u : ℝ)) ∧
              (∀ x ∈ body, x ∈ site.window (src i) ∧
                ‖site.chart (src i) x - point i‖ ≤ (d_out y.1 : ℝ) * (2 / h ^ par.β)) ∧
              U.weight.wavelength i = (d_out y.1 : ℝ) ^ 2 ∧
              U.label i = sampledPrimaryLabel i ∧
              ∃ (m_val : ℝ) (f g : M → E (criticalDim n)),
                m_val ∈ Ioc (0 : ℝ) (((step y.1 : ℝ) / d_out y.1) ^ n * atom y.1) ∧
                U.weight.realField i = Real.sqrt (s y.1) • Real.sqrt m_val • f ∧
                U.weight.imagField i = Real.sqrt (s y.1) • Real.sqrt m_val • g ∧
                tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
                cut (room i) (point i) ≠ 0 ∧
                ∃ mk : PolynomialMark (Fin 1) n (criticalDim n),
                  PlacedReturn (site := site) (i := src i) (R (room i)) ℓ (h ^ par.β)
                    (ball (center (room i)) (8 * (u : ℝ))) (point i) (d_out y.1) mk
                    (trace y.1 siteLabel.1 siteLabel.2.1 siteLabel.2.2.1 siteLabel.2.2.2) f g

/-- Grand single-band-to-primary-cover closure: on a shared finite room covering
`(Room, index : Fin cnt ≃ Room, owner, center, mask, cut, R, sheets, slots, arity)`
across bands `t : Fin depth`, produces SIMULTANEOUSLY on the VERY SAME
`U := PhysicalBand.total family s`:
1. `T : Fin (depth + 1) → Tensor` with `T 0 = site.demand` and
   `T t.succ = renormalize ((family t).defect site (T t.castSucc)) r`,
2. `∀ phase' tune' V Z, Nonempty (MaterialGridMeanData ... (compactPhysicalBook cost) U V Z 0)`
   (directly from `PhysicalOrderMean.installed_grid_mean_at`), AND
3. `slot : ∀ t, Fin (family t).count ↪ bank t` and `cover : MixedPrimaryCover site U`
   (directly from `PhysicalPrimaryDraw.primary_draw_cover`) with the exact
   `countRate`, `loss`, room-ball containment, `U.weight.wavelength i = (d y.1)^2`,
   `U.label i = sampledPrimaryLabel i`, unscaled `f, g`, and `PlacedReturn` witness
   consumed by `HistoryPaletteBound`, `HistoryObservedPrimary`, `HistoryVisibleCarrier`,
   and `PhysicalOwnerLayer`. -/
theorem installed_grid_mean_and_primary_cover_of_rooms
    {n k stage m q : ℕ} {idx : Type uIdx} {M : Type uM} {J : Type uJ} {F : Type uF}
    {Test : Type uTest} {S : Type}
    [Fintype idx] [DecidableEq idx] [Fintype J] [DecidableEq J] [Fintype Test]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ_haar : ∀ j, Measure (Y j)) [∀ j, (μ_haar j).IsAddHaarMeasure] (K_body : ∀ j, Set (Y j))
    (compactK : ∀ j, IsCompact (K_body j)) (convexK : ∀ j, Convex ℝ (K_body j))
    (insideK : ∀ j, (0 : Y j) ∈ interior (K_body j))
    (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos)
    (dv : Test → ℕ) (power : Test → Pos)
    (count arityCap q_mom cap overlap degree_unif : ℕ)
    (long_deg : q_mom ≤ degree_unif + 1)
    (c_damp : ℝ) (hc : 0 < c_damp)
    (initialBound : ℝ) (hinitBound : 0 ≤ initialBound)
    (floor R₀ angular spatial Rad cutCost bill : Fin (refinement_depth stage).choose → ℝ)
    (hfloor : ∀ t, 0 < floor t) (hR₀ : ∀ t, 0 ≤ R₀ t)
    (hRad : ∀ t, 0 ≤ Rad t) (hcutCost : ∀ t, 0 ≤ cutCost t)
    (rowFee inverseFee cutFee C_err : ℝ) (ni : 0 ≤ inverseFee) (cn : 0 ≤ C_err)
    (h_qmom : blockExponent stage / 640 ≤
      stepExponent (pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) stress dual basis atlas win
        stage m rates (historyFirstBook (quarticFeedbackBase m (nativeGridFeedbackDepth n stage)
          (0 : Fin 2).castSucc) raw))
        (refinement_depth stage).choose * (q_mom : ℝ)) :
    InstalledGridMeanAndPrimaryCover.{uIdx, uM, uRoom, uJ, uF, uTest} (k := k) (m := m) (q := q)
      μ_haar K_body stress dual basis atlas win rates raw fraction dv power count arityCap q_mom
      cap overlap degree_unif c_damp hc initialBound floor R₀ angular spatial Rad cutCost bill
      rowFee inverseFee cutFee C_err := by
  dsimp only [InstalledGridMeanAndPrimaryCover]
  let depth := (refinement_depth stage).choose
  let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
  let cost := historyFirstBook N raw
  let par := pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) stress dual basis atlas win
    stage m rates cost
  obtain ⟨positive, _⟩ := (refinement_depth stage).choose_spec
  have hmean_gen :=
    installed_grid_mean_of_room_generator.{uIdx, uM, uRoom, uJ, uF} (k := k) (q := q) (m := m)
      (stage := stage) μ_haar K_body compactK convexK insideK stress dual basis atlas win rates
      raw fraction count arityCap q_mom cap overlap degree_unif long_deg c_damp hc initialBound
      hinitBound floor R₀ angular spatial Rad cutCost bill hfloor hR₀ hRad hcutCost rowFee
      inverseFee cutFee C_err ni cn h_qmom
  dsimp only [InstalledGridMeanAtRooms] at hmean_gen
  obtain ⟨mass, total, atom, limit_mean, hmass1, htotal_nn, hatom_nn, hcap1, hcap2, hrun_mean⟩ :=
    hmean_gen
  obtain ⟨limit_cover, hcover⟩ :=
    primary_draw_cover.{uRoom} (M := M) (L := idx) par dv power positive count cap overlap
  let limit : Pos := ⟨min (limit_mean : ℝ) (limit_cover : ℝ),
    lt_min limit_mean.property limit_cover.property⟩
  refine ⟨mass, total, atom, limit, hmass1, htotal_nn, hatom_nn,
    (min_le_left _ _).trans hcap1, (min_le_left _ _).trans hcap2, ?_⟩
  intro centers scale hs blocks g F₀ sm μ L_acc α ρ mp unit_μ hα p phase tune Q hcorr order
    hordQ hstd hexp hsmall hinitLe hgr0 cnt Room _ index owner center
    mask cut R sheets slots arity hsh hsl hinside hpart hmany ℓ need_h moments credit freq right
    hfunded fee_h solution initial_h fnn snn zero_h grade_h hi_h lim_h many_h hcredit hbill
    node trace hgen
  let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit_μ
    stage par.β par.beta_pos.le par.fine_width p phase tune
  let h := site.amplitude
  let r := h ^ (blockExponent stage / 4096)
  let s := fun i : Fin depth => r ^ i.val
  let d := fun i : Fin (depth + 1) => (⟨bandWidth par depth h i.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
  let d_out := fun t : Fin depth => d t.succ
  let step := fun i : Fin depth => (⟨(d_out i : ℝ) * h ^ par.β,
    mul_pos (d_out i).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
  let u : Pos := roomWidthPos stage site.positive
  let K_win := fun i : Room => tsupport (flightWindow (center i) u)
  let compact := fun i : Room => flight_window_compact (center i) u
  let label := fun t => HistoryLayerLabels K_win compact sheets slots (step t)
  have hsmall_mean : p.amplitude ≤ (limit_mean : ℝ) := hsmall.trans (min_le_left _ _)
  have hsmall_cover : site.amplitude ≤ (limit_cover : ℝ) := hsmall.trans (min_le_right _ _)
  obtain ⟨T_seq, family, hT0, hTstep, hret, hmean⟩ :=
    hrun_mean centers scale hs blocks g F₀ sm μ L_acc α ρ mp unit_μ hα p phase tune Q hcorr
      order hordQ hstd hexp hsmall_mean hinitLe hgr0
      (fun _ => Room) (fun _ => owner) (fun _ => center) (fun _ => mask) (fun _ => cut)
      (fun _ => R) (fun _ => sheets) (fun _ => slots) (fun _ => arity)
      (fun _ => hinside) (fun _ => hpart) (fun _ => hmany)
      need_h moments credit freq right hfunded fee_h solution initial_h fnn snn zero_h
      grade_h hi_h lim_h many_h hcredit hbill node trace hgen
  have hinside4 : ∀ i : Room, closedBall (center i) (4 * (u : ℝ)) ⊆ (site.chart (owner i)).target :=
    fun i => (closedBall_four_subset_ball_thirtytwo (center i) u).trans (hinside i)
  have hs_nn : ∀ t : Fin depth, 0 ≤ s t := fun t => pow_nonneg (Real.rpow_nonneg site.positive.le _) _
  let keep_cov : ∀ t : Fin depth, label t → ℝ → (M → E (criticalDim n)) →
      (M → E (criticalDim n)) → Prop := fun t y _ f g =>
    let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
    cut y.1 z ≠ 0 ∧
    ∃ mk : PolynomialMark (Fin 1) n (criticalDim n),
      PlacedReturn (site := site) (i := owner y.1) (R y.1) ℓ (h ^ par.β)
        (ball (center y.1) (8 * (u : ℝ))) z (d_out t) mk
        (trace t y.1 y.2.1 y.2.2.1 y.2.2.2) f g
  obtain ⟨slot, hwave_all, cover, hsrc, hprim, hrate, hloss, hplaced⟩ :=
    hcover site hsmall_cover index owner center u rfl hinside4 hmany K_win compact sheets slots
      hsh hsl family s atom hs_nn keep_cov hret
  exact ⟨T_seq, family, hT0, hTstep, hwave_all, hmean,
    slot, cover, hsrc, hprim, hrate, hloss, hplaced⟩

end CriticalEmbedding.Feedback.PhysicalBand
