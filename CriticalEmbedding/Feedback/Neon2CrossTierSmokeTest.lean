import CriticalEmbedding.Feedback.Neon2TwoSchedule
import CriticalEmbedding.Feedback.BandSchedule
import CriticalEmbedding.Feedback.HistoryLayerNeighbors
import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection

/-!
# Cross-Tier Two-Schedule Smoke Test & 4-Step Joint LLL Unification

Directly consumes `CriticalEmbedding.TwoSchedule` (`Neon2TwoSchedule.lean`) to verify:

1. **Two-Schedule Disjoint-Union Wavelength Coefficients (`twoSchedule_band_coefficients`)**:
   Left (`Sum.inl`, `levelsL`, `parL`) and right (`Sum.inr`, `levelsR`, `parR`) bands under ONE
   common reference wavelength `ref = h ^ (e + 2 * B)` (`max parL.β parR.β ≤ B`).
2. **Concrete Left-Layer-0 × Right-Last-Layer Smoke Test (`crossTier_endpoint_pair_smoke_coefficients`)**:
   Explicit two-letter cross-tier word `mL • δ(left, layer 0) + mR • δ(right, last layer)` proving
   exact support, coefficient lower/upper bounds `h ^ (2 * B) ≤ |coeff| ≤ 4`, and sum bound `≤ 4`.
3. **Pairwise Bad-Event Measure Bound (`crossTier_twoSchedule_moment_word_cost` &
   `crossTier_endpoint_pair_smoke_measure`)**:
   Wires `TwoSchedule.band_coefficients` + `TwoSchedule.det_exponent` directly into
   `OriginalTerminalTemplates.registered_room_pair_cost` and `material_radial_moment_pair_price`
   on the SAME chart change `L`, SAME `OriginalSpatialSiteRoom` (`R₁, R₂`), SAME
   `OriginalRadialRoomTrace` (`tr₁, tr₂`), and SAME common sampling radius `r * h ^ par.β`
   (explicitly requiring `parL.β ≤ par.β ∧ parR.β ≤ par.β`, e.g., `parL = parR = par`).
4. **Relaxed-Origin Neighbor Count & Joint LLL Avoidance (`history_layer_neighbors_at_origin`,
   `twoSchedule_disjoint_zone_card`, `twoSchedule_quartic_joint_avoidance`)**:
   Relaxes `HistoryLayerNeighbors.history_layer_neighbors` to an arbitrary given chart center
   `origin : L → X`, bounds left and right neighbors separately via `TwoSchedule.sum_zone_card`
   to `m = m_L + m_R`, and runs ONE joint selection across `Left ⊕ Right` via
   `registered_quartic_test_prices` + `quartic_stratum_joint_avoidance` under
   `Real.exp 1 * p * (4 * 82 * (m_L + m_R) ^ 4 + 1) < 1`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2CrossTierSmokeTest

open CriticalEmbedding.TwoSchedule
open CriticalEmbedding.Feedback
open CriticalEmbedding.Convergence
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: Two-Schedule Disjoint-Union Coefficients & Left-0 × Right-Last Smoke Test -/

section TwoScheduleCoefficients

variable {n stage levelsL levelsR : ℕ}
  {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*}

/-- Exponent offset `θ_a ∈ [0, 2 * B]` on the disjoint union of left (`levelsL`, `parL`)
and right (`levelsR`, `parR`) layer banks. -/
def twoScheduleOffset
    (parL parR : PhysicalFeedbackParameters n stage)
    (a : (Σ t : Fin levelsL, BankL t) ⊕ (Σ t : Fin levelsR, BankR t)) : ℝ :=
  match a with
  | Sum.inl ⟨t, _⟩ => 2 * stepExponent parL levelsL * ((t.val + 1 : ℕ) : ℝ)
  | Sum.inr ⟨t, _⟩ => 2 * stepExponent parR levelsR * ((t.val + 1 : ℕ) : ℝ)

/-- Actual squared band wavelength `λ_a = (bandWidth ... (t.val + 1))^2` on the disjoint union
of left (`levelsL`, `parL`) and right (`levelsR`, `parR`) layer banks. -/
def twoScheduleWave
    (parL parR : PhysicalFeedbackParameters n stage) (h : ℝ)
    (a : (Σ t : Fin levelsL, BankL t) ⊕ (Σ t : Fin levelsR, BankR t)) : ℝ :=
  match a with
  | Sum.inl ⟨t, _⟩ => (bandWidth parL levelsL h (t.val + 1)) ^ 2
  | Sum.inr ⟨t, _⟩ => (bandWidth parR levelsR h (t.val + 1)) ^ 2

theorem twoSchedule_offset_range
    (parL parR : PhysicalFeedbackParameters n stage) {B : ℝ}
    (hLβ : parL.β ≤ B) (hRβ : parR.β ≤ B)
    (hLpos : 0 < levelsL) (hRpos : 0 < levelsR)
    (a : (Σ t : Fin levelsL, BankL t) ⊕ (Σ t : Fin levelsR, BankR t)) :
    0 ≤ twoScheduleOffset parL parR a ∧ twoScheduleOffset parL parR a ≤ 2 * B := by
  cases a with
  | inl u =>
    simpa only [twoScheduleOffset, stepExponent] using
      TwoSchedule.level_offset parL.beta_pos.le hLβ hLpos (Nat.succ_le_of_lt u.1.isLt)
  | inr u =>
    simpa only [twoScheduleOffset, stepExponent] using
      TwoSchedule.level_offset parR.beta_pos.le hRβ hRpos (Nat.succ_le_of_lt u.1.isLt)

theorem twoSchedule_wave_eq_sq_sqrt
    (parL parR : PhysicalFeedbackParameters n stage) (h : ℝ)
    (a : (Σ t : Fin levelsL, BankL t) ⊕ (Σ t : Fin levelsR, BankR t)) :
    twoScheduleWave parL parR h a =
      (Real.sqrt (h ^ (blockExponent stage + twoScheduleOffset parL parR a))) ^ 2 := by
  cases a <;> rfl

/-- **Step 1 & 2 Unified Coefficient Bounds**: any word of `ℓ¹`-mass `≤ 4` over the disjoint union
`Left ⊕ Right` satisfies `h ^ (2 * B) ≤ |coeff a| ≤ 4` and `∑ |coeff a| ≤ 4` against the common
reference wavelength `ref = h ^ (blockExponent stage + 2 * B)` whenever `max parL.β parR.β ≤ B`. -/
theorem twoSchedule_band_coefficients
    [DecidableEq ((Σ t : Fin levelsL, BankL t) ⊕ (Σ t : Fin levelsR, BankR t))]
    (parL parR : PhysicalFeedbackParameters n stage) {B h : ℝ}
    (hLβ : parL.β ≤ B) (hRβ : parR.β ≤ B)
    (hLpos : 0 < levelsL) (hRpos : 0 < levelsR)
    (hp : 0 < h) (hs : h ≤ 1)
    (word : ((Σ t : Fin levelsL, BankL t) ⊕ (Σ t : Fin levelsR, BankR t)) →₀ ℤ)
    (mass : (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4) :
    let ref := h ^ (blockExponent stage + 2 * B)
    let wave := twoScheduleWave (BankL := BankL) (BankR := BankR) parL parR h
    let coeff := fun a => (word a : ℝ) * (ref / wave a)
    (∀ a ∈ word.support, 0 < ref ∧ ref ≤ wave a ∧
        h ^ (2 * B) ≤ |coeff a| ∧ |coeff a| ≤ 4) ∧
    (∑ a ∈ word.support, |coeff a|) ≤ 4 :=
  TwoSchedule.band_coefficients hp hs word mass
    (twoScheduleOffset parL parR) (twoScheduleWave parL parR h)
    (fun a _ => twoSchedule_offset_range parL parR hLβ hRβ hLpos hRpos a)
    (fun a _ => twoSchedule_wave_eq_sq_sqrt parL parR h a)

/-- **Smoke Test 1 (Left Layer `0` × Right Last Layer `levelsR - 1`)**:
Explicit two-letter cross-tier word `mL • δ(aL) + mR • δ(aR)` pairing ONE actual node on the
leftmost band `0 : Fin levelsL` with ONE actual node on the rightmost band `levelsR - 1 : Fin levelsR`. -/
theorem crossTier_endpoint_pair_smoke_coefficients
    [DecidableEq ((Σ t : Fin levelsL, BankL t) ⊕ (Σ t : Fin levelsR, BankR t))]
    (parL parR : PhysicalFeedbackParameters n stage) {B h : ℝ}
    (hLβ : parL.β ≤ B) (hRβ : parR.β ≤ B)
    (hLpos : 0 < levelsL) (hRpos : 0 < levelsR)
    (hp : 0 < h) (hs : h ≤ 1)
    (uL : BankL ⟨0, hLpos⟩) (uR : BankR ⟨levelsR - 1, Nat.sub_lt hRpos Nat.one_pos⟩)
    (mL mR : ℤ) (hmL : mL ≠ 0) (hmR : mR ≠ 0) (hmass : |(mL : ℝ)| + |(mR : ℝ)| ≤ 4) :
    let Key := (Σ t : Fin levelsL, BankL t) ⊕ (Σ t : Fin levelsR, BankR t)
    let aL : Key := Sum.inl ⟨⟨0, hLpos⟩, uL⟩
    let aR : Key := Sum.inr ⟨⟨levelsR - 1, Nat.sub_lt hRpos Nat.one_pos⟩, uR⟩
    let word : Key →₀ ℤ := Finsupp.single aL mL + Finsupp.single aR mR
    let ref := h ^ (blockExponent stage + 2 * B)
    let wave := twoScheduleWave (BankL := BankL) (BankR := BankR) parL parR h
    let coeff := fun a => (word a : ℝ) * (ref / wave a)
    aL ≠ aR ∧
    aL ∈ word.support ∧ aR ∈ word.support ∧
    (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4 ∧
    (0 < ref ∧ ref ≤ wave aL ∧ h ^ (2 * B) ≤ |coeff aL| ∧ |coeff aL| ≤ 4) ∧
    (0 < ref ∧ ref ≤ wave aR ∧ h ^ (2 * B) ≤ |coeff aR| ∧ |coeff aR| ≤ 4) ∧
    |coeff aL| + |coeff aR| ≤ 4 := by
  intro Key aL aR word ref wave coeff
  have hne : aL ≠ aR := by simp [aL, aR]
  have hwL : word aL = mL := by
    simp [word, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]
  have hwR : word aR = mR := by
    simp [word, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
  have hsupp : word.support = {aL, aR} := by
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hnot
      push_neg at hnot
      apply hx
      simp [word, Finsupp.single_eq_of_ne (Ne.symm hnot.1), Finsupp.single_eq_of_ne (Ne.symm hnot.2)]
    · rintro (rfl | rfl)
      · rwa [hwL]
      · rwa [hwR]
  have haL : aL ∈ word.support := by rw [hsupp]; simp
  have haR : aR ∈ word.support := by rw [hsupp]; simp
  have hwordMass : (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4 := by
    rw [hsupp, Finset.sum_pair hne, hwL, hwR]
    exact hmass
  have hbounds := twoSchedule_band_coefficients parL parR hLβ hRβ hLpos hRpos hp hs word hwordMass
  have hsumPair : |coeff aL| + |coeff aR| ≤ 4 := by
    have hs4 := hbounds.2
    rw [hsupp, Finset.sum_pair hne] at hs4
    exact hs4
  exact ⟨hne, haL, haR, hwordMass, hbounds.1 aL haL, hbounds.1 aR haR, hsumPair⟩

end TwoScheduleCoefficients

/-! ## Section 2: Step 3 — Pairwise Bad-Event Measure Bound via `registered_room_pair_cost` -/

section CrossTierPairMeasure

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch09
open Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1
open scoped AtlasParameterInstances

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable {b : Module.Basis (Fin n) ℝ Model} {«D» : NativeInventory IM M n pos}
  {Nmin : Fin 2 → ℕ} {raw : «D».Inputs → M → ℝ} {z : NativeInteger n pos Nmin}
  {m : MasterChoices n} {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((«D».beforePulse + 1) * colors n) → ℝ}
  {lo hi : ℝ} {f : M → Amb} {seed : UnitReferenceSeed (E := Model) f}
  {g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _)}
  {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → Amb}
  {fields : ReferencePulseFields (f := f) weight weak}
  {B : M × ℝ → Arr}
  {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B}
  {q : Parameter}
  {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare Model} {basis₀ : Basis (Fin n) ℝ Model}
  {met : Vg ≃L[ℝ] StrongDual ℝ Vg} {eb : Basis (Fin n) ℝ Model} {chart : «ι» → M} {r : ℝ}

local notation "momentCore" idx =>
  nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx =>
  (fun (_ : momentCore idx) k => (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx =>
  (fun (_ : momentCore idx) k => nativeSamplingUnitBall k)

/-- **Step 3: Two-Schedule Pairwise Bad-Event Measure Bound**:
Direct two-schedule generalization of `OriginalTerminalTemplates.Anchors.registered_moment_word_cost`,
accepting arbitrary `(levelsL, parL)` on the left and `(levelsR, parR)` on the right under ONE
approved `par : PhysicalFeedbackParameters n stage` with `parL.β ≤ par.β ∧ parR.β ≤ par.β`
(in particular `parL = parR = par`, preserving `2 * par.β ≤ e / 4096` and `par.detLoss` verbatim),
with common sampling radius `r * h ^ par.β` and matching `OriginalRadialRoomTrace`. -/
theorem crossTier_twoSchedule_moment_word_cost
    {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb (fun i => ordinaryLaw i) (fun i => ordinaryBody i) r}
    {δ₁ : ℝ} {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
    (bank : cbk.Anchors δ₁ δpos δsmall)
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (rp : 0 < r) (spatial : 2 ≤ n) :
    let Idx := Σ i : «ι», Σ side : Bool, Σ room : cbk.rooms i side, (cbk.template i side room).centers
    let templ := fun u : Idx => cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∃ β : Idx → Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃ rowBasis : (u : Idx) → Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀ inverseBound gain : ℝ, 0 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
      ∀ stage : ℕ, ∀ par parL parR : PhysicalFeedbackParameters n stage,
      parL.β ≤ par.β → parR.β ≤ par.β →
      ∀ h : ℝ, 0 < h → h ≤ 1 → h ^ (par.η / 2) < ε₀ →
      let radius := r * h ^ par.β
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i₁ i₂ : «ι»} {xm₁ xm₂ : M}
        (R₁ : OriginalSpatialSiteRoom (h := qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂ : OriginalSpatialSiteRoom (h := qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₁ true)
        (tr₂ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₂ true)
        (j : Fin R₁.packet.count) (k : Fin R₂.packet.count),
      let A := tr₁.registered_sheet (anchors := bank) j
      let B₂ := tr₂.registered_sheet (anchors := bank) k
      ∀ z₁ ∈ R₁.packet.window, ∀ z₂ ∈ R₂.packet.window,
      ∀ (L : StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model), ‖L.symm.toContinuousLinearMap‖ ≤ inverseBound →
      ∀ (arity₁ : Fin R₁.packet.count → ℕ) (arity₂ : Fin R₂.packet.count → ℕ)
        (shape₁ : R₁.packet.arity = fun j => arity₁ j + 1)
        (shape₂ : R₂.packet.arity = fun j => arity₂ j + 1),
      ∀ {levelsL levelsR : ℕ} (_hLpos : 0 < levelsL) (_hRpos : 0 < levelsR)
        {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*},
      let Key := (Σ t : Fin levelsL, BankL t) ⊕ (Σ t : Fin levelsR, BankR t)
      ∀ [DecidableEq Key] (word : Key →₀ ℤ),
        (∑ l ∈ word.support, |(word l : ℝ)|) ≤ 4 →
        ∀ a ∈ word.support, ∀ b ∈ word.support, a ≠ b →
        let ref := h ^ (blockExponent stage + 2 * par.β)
        let wave := twoScheduleWave (BankL := BankL) (BankR := BankR) parL parR h
        let coeff := fun l => (word l : ℝ) * (ref / wave l)
        let raw₁ := frozen_mean_jet R₁.normal (A.frozen.mark, A.frozen.action) z₁
        let raw₂ := frozen_mean_jet R₂.normal (B₂.frozen.mark, B₂.frozen.action) z₂
        let idx : Idx := ⟨i₁, true, A.live.room, A.live.center⟩
        let rows := fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rowBasis idx l)
        let angle₁ := radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂ := radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁ := fun θ : radialMomentBody arity₁ =>
          let u := nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • A.live.directionAt (book := cbk) raw₁ radius u.1
        let f₂ := fun θ : radialMomentBody arity₂ =>
          let u := nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • L (B₂.live.directionAt (book := cbk) raw₂ radius u.1)
        ∀ shift : StrongDual ℝ Model,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(nativeRegisteredPencilMatrix j₀ (β idx) rows
              (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ gain * h ^ par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
              (fee * h ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀, hε, m₀, d₀, hm, hd, he, β₀, basis, menu⟩ :=
    OriginalTerminalTemplates.registered_room_pair_cost (book := cbk) (anchors := bank)
      windows (fun _ _ _ => inferInstance) (fun _ _ _ => nativeSamplingUnitBall_compact _) rp spatial
  refine ⟨ε₀, hε, m₀, d₀, hm, hd, he, β₀, basis, ?_⟩
  intro inverseBound gain nonneg gainNonnegative
  obtain ⟨fee, hfee, applyPrice⟩ := menu inverseBound gain nonneg gainNonnegative
  refine ⟨fee, hfee, ?_⟩
  intro stage par parL parR hLβ hRβ h hp one thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂
    z₁ h₁ z₂ h₂ L hL arity₁ arity₂ shape₁ shape₂ levelsL levelsR hLpos hRpos BankL BankR Key inst
    word mass a ha b hb _different ref wave coeff raw₁ raw₂ idx rows angle₁ angle₂ f₁ f₂ shift
  let ρ₀ := h ^ (2 * par.β)
  have magnitudes := (twoSchedule_band_coefficients (BankL := BankL) (BankR := BankR)
    parL parR hLβ hRβ hLpos hRpos hp one word mass).1
  have paid := applyPrice stage par h hp one thin R₁ R₂ tr₁ tr₂ j k z₁ h₁ z₂ h₂ L hL
    shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (magnitudes a ha).2.2.1 (magnitudes b hb).2.2.1
  let event : Set ((nativeRadialBodies (ordinaryBody i₁) (R₁.packet.sheet j) (R₁.packet.arity j)) ×
      (nativeRadialBodies (ordinaryBody i₂) (R₂.packet.sheet k) (R₂.packet.arity k))) := {u |
    let u₁ := nativeRadialSourceSplit _ (A.take u.1).val
    let u₂ := nativeRadialSourceSplit _ (B₂.take u.2).val
    |(nativeRegisteredPencilMatrix j₀ (β₀ idx) rows
      (shift + ((1 + radius * (u₁.2 + 1 / 2)) * coeff a) • A.live.directionAt (book := cbk) raw₁ radius u₁.1 +
        ((1 + radius * (u₂.2 + 1 / 2)) * coeff b) • L (B₂.live.directionAt (book := cbk) raw₂ radius u₂.1))).det| ≤
      gain * ρ₀ ^ n * h ^ par.η}
  have proj := material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have power : gain * ρ₀ ^ n * h ^ par.η = gain * h ^ par.detLoss := by
    simpa only [ρ₀, PhysicalFeedbackParameters.detLoss] using
      TwoSchedule.det_exponent hp n par.β par.η gain
  let key₁ := R₁.packet.key j ∘ angle₁
  let key₂ := R₂.packet.key k ∘ angle₂
  have same : {x : radialMomentBody arity₁ × radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (β₀ idx) rows
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ gain * h ^ par.detLoss} =
      Prod.map key₁ key₂ ⁻¹' event := by
    ext x
    simp only [event, Set.mem_preimage, Set.mem_setOf_eq, Prod.map_apply, f₁, f₂, smul_smul,
      mul_comm (coeff a), mul_comm (coeff b), power, key₁, key₂, Function.comp_apply]
  rw [same]
  exact proj.trans (mul_le_mul_of_nonneg_left paid
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))

/-- **Smoke Test 2 (Left Layer `0` × Right Last Layer `levelsR - 1` Pairwise Bad-Event Measure)**:
End-to-end verification on ONE actual left layer-0 node and ONE actual right last-layer node with
the same chart change `L`, same `OriginalSpatialSiteRoom` (`R₁, R₂`) / `OriginalRadialRoomTrace`,
and common sampling radius `r * h ^ par.β`, delivering BOTH coefficient bounds AND pairwise measure bound. -/
theorem crossTier_endpoint_pair_smoke_measure
    {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb (fun i => ordinaryLaw i) (fun i => ordinaryBody i) r}
    {δ₁ : ℝ} {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
    (bank : cbk.Anchors δ₁ δpos δsmall)
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (rp : 0 < r) (spatial : 2 ≤ n) :
    let Idx := Σ i : «ι», Σ side : Bool, Σ room : cbk.rooms i side, (cbk.template i side room).centers
    let templ := fun u : Idx => cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∃ β : Idx → Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃ rowBasis : (u : Idx) → Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀ inverseBound gain : ℝ, 0 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
      ∀ stage : ℕ, ∀ par parL parR : PhysicalFeedbackParameters n stage,
      parL.β ≤ par.β → parR.β ≤ par.β →
      ∀ h : ℝ, 0 < h → h ≤ 1 → h ^ (par.η / 2) < ε₀ →
      let radius := r * h ^ par.β
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i₁ i₂ : «ι»} {xm₁ xm₂ : M}
        (R₁ : OriginalSpatialSiteRoom (h := qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂ : OriginalSpatialSiteRoom (h := qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₁ true)
        (tr₂ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₂ true)
        (j : Fin R₁.packet.count) (k : Fin R₂.packet.count),
      let A := tr₁.registered_sheet (anchors := bank) j
      let B₂ := tr₂.registered_sheet (anchors := bank) k
      ∀ z₁ ∈ R₁.packet.window, ∀ z₂ ∈ R₂.packet.window,
      ∀ (L : StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model), ‖L.symm.toContinuousLinearMap‖ ≤ inverseBound →
      ∀ (arity₁ : Fin R₁.packet.count → ℕ) (arity₂ : Fin R₂.packet.count → ℕ)
        (shape₁ : R₁.packet.arity = fun j => arity₁ j + 1)
        (shape₂ : R₂.packet.arity = fun j => arity₂ j + 1),
      ∀ {levelsL levelsR : ℕ} (hLpos : 0 < levelsL) (hRpos : 0 < levelsR)
        {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*}
        (uL : BankL ⟨0, hLpos⟩) (uR : BankR ⟨levelsR - 1, Nat.sub_lt hRpos Nat.one_pos⟩)
        (mL mR : ℤ), mL ≠ 0 → mR ≠ 0 → |(mL : ℝ)| + |(mR : ℝ)| ≤ 4 →
        let ref := h ^ (blockExponent stage + 2 * par.β)
        let waveL := (bandWidth parL levelsL h 1) ^ 2
        let waveR := (bandWidth parR levelsR h levelsR) ^ 2
        let cL := (mL : ℝ) * (ref / waveL)
        let cR := (mR : ℝ) * (ref / waveR)
        let raw₁ := frozen_mean_jet R₁.normal (A.frozen.mark, A.frozen.action) z₁
        let raw₂ := frozen_mean_jet R₂.normal (B₂.frozen.mark, B₂.frozen.action) z₂
        let idx : Idx := ⟨i₁, true, A.live.room, A.live.center⟩
        let rows := fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rowBasis idx l)
        let angle₁ := radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂ := radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁ := fun θ : radialMomentBody arity₁ =>
          let u := nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • A.live.directionAt (book := cbk) raw₁ radius u.1
        let f₂ := fun θ : radialMomentBody arity₂ =>
          let u := nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • L (B₂.live.directionAt (book := cbk) raw₂ radius u.1)
        (h ^ (2 * par.β) ≤ |cL| ∧ |cL| ≤ 4 ∧ h ^ (2 * par.β) ≤ |cR| ∧ |cR| ≤ 4 ∧ |cL| + |cR| ≤ 4) ∧
        ∀ shift : StrongDual ℝ Model,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(nativeRegisteredPencilMatrix j₀ (β idx) rows
              (shift + cL • f₁ x.1 + cR • f₂ x.2)).det| ≤ gain * h ^ par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
              (fee * h ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀, hε, m₀, d₀, hm, hd, he, β₀, basis, hpair⟩ :=
    crossTier_twoSchedule_moment_word_cost bank windows rp spatial
  refine ⟨ε₀, hε, m₀, d₀, hm, hd, he, β₀, basis, ?_⟩
  intro inverseBound gain nonneg gainNonnegative
  obtain ⟨fee, hfee, hstep⟩ := hpair inverseBound gain nonneg gainNonnegative
  refine ⟨fee, hfee, ?_⟩
  intro stage par parL parR hLβ hRβ h hp one thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂
    z₁ h₁ z₂ h₂ L hL arity₁ arity₂ shape₁ shape₂ levelsL levelsR hLpos hRpos BankL BankR uL uR
    mL mR hmL hmR hmass ref waveL waveR cL cR raw₁ raw₂ idx rows angle₁ angle₂ f₁ f₂
  let Key := (Σ t : Fin levelsL, BankL t) ⊕ (Σ t : Fin levelsR, BankR t)
  let aL : Key := Sum.inl ⟨⟨0, hLpos⟩, uL⟩
  let aR : Key := Sum.inr ⟨⟨levelsR - 1, Nat.sub_lt hRpos Nat.one_pos⟩, uR⟩
  let word : Key →₀ ℤ := Finsupp.single aL mL + Finsupp.single aR mR
  obtain ⟨hne, haL, haR, hwordMass, hcoeffL, hcoeffR, hsumLR⟩ :=
    crossTier_endpoint_pair_smoke_coefficients (BankL := BankL) (BankR := BankR)
      parL parR hLβ hRβ hLpos hRpos hp one uL uR mL mR hmL hmR hmass
  have hcL_eq : (word aL : ℝ) * (ref / twoScheduleWave parL parR h aL) = cL := by
    have hwL : word aL = mL := by
      simp [word, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]
    rw [hwL]
    rfl
  have hcR_eq : (word aR : ℝ) * (ref / twoScheduleWave parL parR h aR) = cR := by
    have hwR : word aR = mR := by
      simp [word, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
    have hidx : levelsR - 1 + 1 = levelsR := Nat.sub_add_cancel hRpos
    rw [hwR]
    change (mR : ℝ) * (ref / (bandWidth parR levelsR h (levelsR - 1 + 1)) ^ 2) = _
    rw [hidx]
  refine ⟨?_, ?_⟩
  · rw [← hcL_eq, ← hcR_eq]
    exact ⟨hcoeffL.2.2.1, hcoeffL.2.2.2, hcoeffR.2.2.1, hcoeffR.2.2.2, hsumLR⟩
  · intro shift
    have hmeas := hstep stage par parL parR hLβ hRβ h hp one thin R₁ R₂ tr₁ tr₂ j k z₁ h₁ z₂ h₂
      L hL arity₁ arity₂ shape₁ shape₂ hLpos hRpos word hwordMass aL haL aR haR hne shift
    simpa only [hcL_eq, hcR_eq] using hmeas

end CrossTierPairMeasure

/-! ## Section 3: Step 4 — Relaxed-Origin Neighbor Count & Joint LLL Avoidance on `Left ⊕ Right` -/

section JointNeighborAndLLL

variable {n : ℕ} {Room L : Type*} [Fintype Room] [Fintype L]
local notation "X" => CriticalEmbedding.E n

/-- **Step 4a: Relaxed-Origin Layer Neighbor Bound**:
Relaxes `HistoryLayerNeighbors.history_layer_neighbors` from an anchor-indexed `origin : Key → L → X`
to ANY arbitrary given chart origin `origin : L → X`, so anchors on the left schedule can count
neighbors on the right schedule (and vice versa) at the exact same chart origin! -/
theorem history_layer_neighbors_at_origin {levels : ℕ}
    (owner : Room → L) (center : Room → X) (w : Pos) (overlap : ℕ)
    (bound : ∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : Room =>
      owner i = b ∧ dist x (center i) ≤ (w : ℝ))).card ≤ overlap)
    (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
    (inner : ∀ i, K i ⊆ closedBall (center i) (16 * (w : ℝ)))
    (sheets slots : Room → ℕ) (maxSheet maxSlot : ℕ)
    (hs : ∀ i, sheets i ≤ maxSheet) (ha : ∀ i, slots i ≤ maxSlot)
    (step : Fin levels → Pos) (halo : ℝ) (nn : 0 ≤ halo) (small : halo ≤ w)
    (origin : L → X) :
    let Bank := fun t => HistoryLayerLabels K compact sheets slots (step t)
    let Key := Σ t : Fin levels, Bank t
    let point := fun a : Key => physicalLatticeSite (step a.1 : ℝ) a.2.2.2.1.val
    let roomCap := Fintype.card L * (history_room_net n).choose.card * overlap
    ∀ (zone : Finset Key),
      (∀ b ∈ zone, dist (point b) (origin (owner b.2.1)) ≤ halo) →
      zone.card ≤ ⌈∑ t : Fin levels, ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) *
        (2 * (halo / (step t : ℝ)) + 5) ^ n⌉₊ := by
  intro Bank Key point roomCap zone visible
  by_cases hne : Nonempty Key
  · obtain ⟨a₀⟩ := hne
    exact history_layer_neighbors owner center w overlap bound K compact inner sheets slots
      maxSheet maxSlot hs ha step halo nn small (fun _ => origin) (fun _ => zone)
      (fun _ b hb => visible b hb) a₀
  · have hemp : zone = ∅ := by
      ext b
      exact False.elim (hne ⟨b⟩)
    simp [hemp]

/-- **Step 4b: Disjoint-Union Zone Cardinality (`m = m_L + m_R`)**:
Applies `history_layer_neighbors_at_origin` separately on left (`RoomL, levelsL, stepL`) and right
(`RoomR, levelsR, stepR`) at the SAME arbitrary chart origin `origin : L → X`, then joins via
`TwoSchedule.sum_zone_card` to obtain `(zoneL.disjSum zoneR).card ≤ m_L + m_R`. -/
theorem twoSchedule_disjoint_zone_card
    {RoomL RoomR : Type*} [Fintype RoomL] [Fintype RoomR] {levelsL levelsR : ℕ}
    (ownerL : RoomL → L) (centerL : RoomL → X) (wL : Pos) (overlapL : ℕ)
    (boundL : ∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : RoomL =>
      ownerL i = b ∧ dist x (centerL i) ≤ (wL : ℝ))).card ≤ overlapL)
    (KL : RoomL → Set X) (compactL : ∀ i, IsCompact (KL i))
    (innerL : ∀ i, KL i ⊆ closedBall (centerL i) (16 * (wL : ℝ)))
    (sheetsL slotsL : RoomL → ℕ) (maxSheetL maxSlotL : ℕ)
    (hsL : ∀ i, sheetsL i ≤ maxSheetL) (haL : ∀ i, slotsL i ≤ maxSlotL)
    (stepL : Fin levelsL → Pos)
    (ownerR : RoomR → L) (centerR : RoomR → X) (wR : Pos) (overlapR : ℕ)
    (boundR : ∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : RoomR =>
      ownerR i = b ∧ dist x (centerR i) ≤ (wR : ℝ))).card ≤ overlapR)
    (KR : RoomR → Set X) (compactR : ∀ i, IsCompact (KR i))
    (innerR : ∀ i, KR i ⊆ closedBall (centerR i) (16 * (wR : ℝ)))
    (sheetsR slotsR : RoomR → ℕ) (maxSheetR maxSlotR : ℕ)
    (hsR : ∀ i, sheetsR i ≤ maxSheetR) (haR : ∀ i, slotsR i ≤ maxSlotR)
    (stepR : Fin levelsR → Pos)
    (halo : ℝ) (nn : 0 ≤ halo) (smallL : halo ≤ wL) (smallR : halo ≤ wR)
    (origin : L → X) :
    let KeyL := Σ t : Fin levelsL, HistoryLayerLabels KL compactL sheetsL slotsL (stepL t)
    let KeyR := Σ t : Fin levelsR, HistoryLayerLabels KR compactR sheetsR slotsR (stepR t)
    let pointL := fun a : KeyL => physicalLatticeSite (stepL a.1 : ℝ) a.2.2.2.1.val
    let pointR := fun a : KeyR => physicalLatticeSite (stepR a.1 : ℝ) a.2.2.2.1.val
    let roomCapL := Fintype.card L * (history_room_net n).choose.card * overlapL
    let roomCapR := Fintype.card L * (history_room_net n).choose.card * overlapR
    let mL := ⌈∑ t : Fin levelsL, ((roomCapL * maxSheetL * maxSlotL : ℕ) : ℝ) *
      (2 * (halo / (stepL t : ℝ)) + 5) ^ n⌉₊
    let mR := ⌈∑ t : Fin levelsR, ((roomCapR * maxSheetR * maxSlotR : ℕ) : ℝ) *
      (2 * (halo / (stepR t : ℝ)) + 5) ^ n⌉₊
    ∀ (zoneL : Finset KeyL) (zoneR : Finset KeyR),
      (∀ b ∈ zoneL, dist (pointL b) (origin (ownerL b.2.1)) ≤ halo) →
      (∀ b ∈ zoneR, dist (pointR b) (origin (ownerR b.2.1)) ≤ halo) →
      (zoneL.disjSum zoneR).card ≤ mL + mR := by
  intro KeyL KeyR pointL pointR roomCapL roomCapR mL mR zoneL zoneR visL visR
  exact TwoSchedule.sum_zone_card
    (history_layer_neighbors_at_origin ownerL centerL wL overlapL boundL KL compactL innerL
      sheetsL slotsL maxSheetL maxSlotL hsL haL stepL halo nn smallL origin zoneL visL)
    (history_layer_neighbors_at_origin ownerR centerR wR overlapR boundR KR compactR innerR
      sheetsR slotsR maxSheetR maxSlotR hsR haR stepR halo nn smallR origin zoneR visR)

/-- Exact pattern count `Fintype.card (Option (Fin 4 → Fin 3)) = 82` appearing in the LLL
condition `exp(1) * p * (4 * 82 * m ^ 4 + 1) < 1`. -/
theorem card_option_fin4_fin3 : Fintype.card (Option (Fin 4 → Fin 3)) = 82 := by
  decide

/-- **Step 4c: Joint Lovász Local Lemma Selection on `Left ⊕ Right` with `m = m_L + m_R`**:
Combines `registered_quartic_test_prices` and `quartic_stratum_joint_avoidance` over the disjoint
union `Key := Left ⊕ Right` under the explicit combined dependency bound `4 * 82 * (mL + mR)^4 + 1`. -/
theorem twoSchedule_quartic_joint_avoidance
    {Left Right V I S₀ : Type*} [Fintype Left] [DecidableEq Left] [Fintype Right] [DecidableEq Right]
    [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (Θ : Left ⊕ Right → Type*) [∀ a, MeasurableSpace (Θ a)]
    (μ : ∀ a, Measure (Θ a)) [∀ a, IsFiniteMeasure (μ a)]
    (U : ∀ a, Set (Θ a)) (opened : ∀ a, MeasurableSet (U a))
    (reserve : ℝ≥0) (rp : 0 < reserve) (floor : ∀ a, (reserve : ℝ≥0∞) ≤ μ a (U a))
    (tensor : S₀ ≃ₗ[ℝ] SymmetricSquare V)
    (basis : QuarticStratumTest (Left ⊕ Right) → I → StrongDual ℝ V)
    (rows : QuarticStratumTest (Left ⊕ Right) → I → S₀)
    (ratio : ∀ a, Θ a → ℝ)
    (freq : ∀ e : QuarticStratumTest (Left ⊕ Right), ∀ a, Θ a → StrongDual ℝ V)
    (wave : Left ⊕ Right → ℝ) (fast : QuarticStratumTest (Left ⊕ Right) → ℝ)
    (ord tol : ℝ)
    (zoneL : Left ⊕ Right → Finset Left) (zoneR : Left ⊕ Right → Finset Right)
    (mL mR : ℕ) (hLcard : ∀ a, (zoneL a).card ≤ mL) (hRcard : ∀ a, (zoneR a).card ≤ mR)
    (mf : ∀ e a, Measurable (freq e a))
    (single pair : ℝ≥0)
    (ordinary : ∀ a, (μ a).real (spectralFailure (ratio a) ord) ≤ single)
    (mixed : ∀ (s : Fin 4 → Fin 3) (letters : Fin 4 → Left ⊕ Right),
      (some s, letters) ∈ registeredClusterTests (fun a => (zoneL a).disjSum (zoneR a)) →
      let e : QuarticStratumTest (Left ⊕ Right) := (some s, letters)
      let m := quarticOccurrenceWord s letters
      let c := fun i => (m i : ℝ) * (fast e / wave i)
      ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : StrongDual ℝ V,
        ((μ a).prod (μ b)).real {x : Θ a × Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
          (shift + c a • freq e a x.1 + c b • freq e b x.2)).det| ≤ tol} ≤ pair)
    (hLLL : Real.exp 1 * ((single : ℝ) / (reserve : ℝ) + (pair : ℝ) / (reserve : ℝ) ^ 2) *
      ((4 * (82 * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1) :
    let zone := fun a => (zoneL a).disjSum (zoneR a)
    ∃ ω : (a : Left ⊕ Right) → ↥(U a),
      ∀ e ∈ registeredClusterTests zone,
        (fun i => (ω (e.2 i)).val) ∉
          registeredQuarticFailure Θ tensor basis rows ratio freq wave fast ord tol e
            (fun a => toMeasurable (μ a) (spectralFailure (ratio a) ord)) := by
  classical
  intro zone
  let fiber (a : Left ⊕ Right) := (μ a).comap ((↑) : U a → Θ a)
  have total (a : Left ⊕ Right) : fiber a univ = μ a (U a) := by
    rw [show fiber a univ = μ a (Subtype.val '' (univ : Set (U a))) from
      Measure.comap_subtype_coe_apply (opened a) (μ a) univ]
    simp
  letI (a : Left ⊕ Right) : IsFiniteMeasure (fiber a) :=
    ⟨(total a).trans_lt (measure_lt_top (μ a) (U a))⟩
  have hr : (0 : ℝ≥0∞) < reserve := by exact_mod_cast rp
  letI (a : Left ⊕ Right) : IsProbabilityMeasure (samplingProbability (fiber a)) :=
    samplingProbability_univ (fiber a) ((total a).trans_ne ((hr.trans_le (floor a)).ne'))
  obtain ⟨hmeas, hmarg⟩ := registered_quartic_test_prices Θ μ U opened reserve rp floor tensor
    basis rows ratio freq wave fast ord tol zone mf single pair ordinary mixed
  have hwithin : ∀ e ∈ registeredClusterTests zone, ∀ j k, e.2 k ∈ zone (e.2 j) := by
    intro e he j k
    unfold registeredClusterTests at he
    rw [Finset.mem_filter] at he
    exact he.2.1 j k
  have hlocal : ∀ a, (zone a).card ≤ mL + mR := fun a =>
    TwoSchedule.sum_zone_card (hLcard a) (hRcard a)
  have hsmall : Real.exp 1 * ((single : ℝ) / (reserve : ℝ) + (pair : ℝ) / (reserve : ℝ) ^ 2) *
      ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1 := by
    rw [card_option_fin4_fin3]
    exact hLLL
  exact quartic_stratum_joint_avoidance (fun a => ↥(U a))
    (fun a => samplingProbability ((μ a).comap ((↑) : U a → Θ a)))
    (registeredClusterTests zone) zone hwithin (mL + mR) hlocal _ (fun e _ => hmeas e)
    ((single : ℝ) / (reserve : ℝ) + (pair : ℝ) / (reserve : ℝ) ^ 2) hmarg hsmall

end JointNeighborAndLLL

#print axioms twoSchedule_offset_range
#print axioms twoSchedule_wave_eq_sq_sqrt
#print axioms twoSchedule_band_coefficients
#print axioms crossTier_endpoint_pair_smoke_coefficients
#print axioms crossTier_twoSchedule_moment_word_cost
#print axioms crossTier_endpoint_pair_smoke_measure
#print axioms history_layer_neighbors_at_origin
#print axioms twoSchedule_disjoint_zone_card
#print axioms card_option_fin4_fin3
#print axioms twoSchedule_quartic_joint_avoidance

end CriticalEmbedding.Feedback.Neon2CrossTierSmokeTest
