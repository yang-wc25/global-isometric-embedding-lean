import CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn
import CriticalEmbedding.Feedback.HistoryPureSplit

/-!
# Two-Band Split Stage with Multi-Letter Germ Exposure (`Neon2TwoBandSplitWithGerm`)

Clean, minimal-dependency bridge connecting W2's two-band `MaterialGridCarrierSource`
(`x = blockExponent r` on Band 0 for Stages 0–1; `x = blockExponent r + 2 * par.β` on
Band 1 for Cross Stage & Stage 2) to:

1. **Section 1 — Arbitrary-Band Words & Point Tables**:
   - `twoBand_words_of_carrier`: generalizes `history_fine_words` to any target exponent `x : ℝ`.
   - `twoBand_tables_of_words`: generalizes `history_fine_tables` to any target exponent `x : ℝ`.
2. **Section 2 — Split Stage Exposing Multi-Letter Position Germs**:
   - `exists_twoBand_split_stage_with_germ`: constructs `A : RegisteredSplitStage` under
     `roomPaletteBound` (ZERO `live.uses` needed!), supporting BOTH `W.exponent = blockExponent r`
     and `W.exponent = blockExponent r + 2 * par.β`, and returning:
     * `A.output.carriedByRooms windows G.palette` (for enlarged harmonic windows!),
     * `TwoBandMixedReceipts` (for standard fine-width velocity return), AND
     * the exact multi-letter envelope germ `piece.position_germ` for every `2 ≤ (lab a).support.card`!
3. **Section 3 — Arbitrary-Order `J₂` Band-0 `Band0HighOrderMultiReceipts`**:
   - `band0_highOrder_multiReceipts_of_germ`: plugs `piece.position_germ` directly into
     `exists_rawWord_native_velocity_price_of_germ` at ANY post-`par` order `J₂ : ℕ` on Band 0
     (`base.exponent = blockExponent r`, `v = d₀`), producing `Band0HighOrderMultiReceipts` with
     `mixedRate.loss = sourceₛ.loss ≤ (sourceₛ.times offerₛ.2).loss` (ZERO `J₂`-loss in `h`!).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2TwoBandSplitWithGerm

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Arbitrary-Band Material Words & Point Tables -/

section BandWordsAndTables

variable {«ι» J S F Cut M : Type*} {n q : ℕ} [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [Fintype J] [DecidableEq J] [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
  {L : MixedPhysicalSite Reg «ι» n M} {U V Z : MixedPhysicalWeight Reg n M} {i : Fin 3}

local notation "X" => CriticalEmbedding.E n
local notation "Word" => MixedIntegerWord Reg «ι» S F n q

/-- Generalization of `history_fine_words` to any chosen word exponent `x : ℝ`
(in particular `x = blockExponent r` for Band-0 Stages 0–1, or `x = blockExponent r + 2 * P.β`
for Cross Stage and Stage 2). -/
theorem twoBand_words_of_carrier
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (cost : NativeGridSeedCosts) {r : ℕ} (P : PhysicalFeedbackParameters n r)
    (x : ℝ) (o : «ι» → X) (b : Pos) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody L.atlas L.center L.scale o b (G.origin t) (index t))
    (mask : ∀ t, (G.partition t : M → ℝ) = physicalGridMask L.atlas L.center L.scale o b (G.origin t) (index t))
    (carry : ∀ u, tsupport (L.atlas.part u) ⊆ L.window u)
    (collar : 2 * materialGridRadius n b ≤ L.atlas.radius)
    (size : ∀ Δ : ℝ, L.amplitude ^ P.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant : ℝ) * Δ →
      materialGridRadius n b ≤ (commonMaterialSpectralFraction
        (fun k => (kernel k).spectralFraction j β basis (inverse k)) : ℝ) * Δ)
    {N high : ℕ} (lower : N ≤ high) :
    let key := mixedGridLabel G.labels
    let cut := mixedGridCell G.labels
    let many := fun a : Fin G.count => 2 ≤ (key a).support.card
    let owner := fun a => G.origin (cut a)
    let center := fun a => nativeGridCenter (o (owner a)) b (index (cut a))
    (∀ a, many a → Metric.closedBall (center a) (materialGridRadius n b) ⊆ L.obs (owner a) →
      ∃ Δ : ℝ, Δ ≤ 1 ∧ L.amplitude ^ P.detLoss ≤ (cost.det i : ℝ) * Δ ∧
        Nonempty (MaterialGridCarrierSource (q := q) L j β basis (inverse i) (kernel i) high
          (owner a) (key a) (center a) (materialGridRadius n b) x Δ)) →
    (∀ a, (key a).support.card ≤ 1) ∨
    ∃ geometry : Cut → (Reg →₀ ℤ) → Word, ∀ a, many a →
      let W := mixedGridWord L G.labels G.origin geometry a
      (MaterialGridKernelCosts.rates basis (inverse i)).buffered.words j β basis
        ({W.blank with seed := 1} : Word) (L.chart (owner a)) L.G L.slope L.amplitude N ∧
      W.domain ∩ tsupport (fun y => G.partition (cut a) ((L.chart (owner a)).symm y)) ⊆ W.outerBody ∧
      G.body (cut a) ⊆ W.domain ∧ (L.chart (owner a)).symm '' W.outerBody ⊆ L.window (owner a) ∧
      W.exponent = x ∧
      L.amplitude ^ P.detLoss ≤ (cost.buffered.det i : ℝ) * W.determinant ∧
      W.samples = G.body (cut a) := by
  classical
  intro key cut many owner center source
  by_cases existsMixed : ∃ a, many a
  · right
    obtain ⟨first, hfirst⟩ := existsMixed
    have get (a : Fin G.count) (ha : many a) :
        ∃ W : Word, ({W with
          source := owner a
          label := key a
          phase := L.phase (owner a)
          wavelength := L.wavelength (owner a)} : Word) = W ∧
          (MaterialGridKernelCosts.rates basis (inverse i)).buffered.words j β basis
            ({W.blank with seed := 1} : Word) (L.chart (owner a)) L.G L.slope L.amplitude N ∧
          W.domain ∩ tsupport (fun y => G.partition (cut a) ((L.chart (owner a)).symm y)) ⊆ W.outerBody ∧
          G.body (cut a) ⊆ W.domain ∧ (L.chart (owner a)).symm '' W.outerBody ⊆ L.window (owner a) ∧
          W.exponent = x ∧
          L.amplitude ^ P.detLoss ≤ (cost.buffered.det i : ℝ) * W.determinant ∧
          W.samples = G.body (cut a) := by
      have selected : key a ∈ selectedReturnWordSet (G.palette (cut a)) (i.val + 2)
          (G.body (cut a)) (L.forcing U V Z i (owner a)) := (mixedGridIndex G.labels a).2.property
      obtain ⟨_, _, mass, z, hz, _⟩ := selectedReturnWordSet_spec selected
      rw [body] at hz
      have seen := physicalGrid_closedBall_observed L o b (owner a) (index (cut a)) ⟨z, hz⟩ collar
      obtain ⟨Δ, unit, floor, ⟨src⟩⟩ := source a ha seen
      have pos := pos_of_mul_pos_right ((Real.rpow_pos_of_pos L.positive _).trans_le floor) (cost.det i).2
      have fit := size Δ (floor.trans (mul_le_mul_of_nonneg_right
        (le_commonMaterialDeterminantPrice cost.determinant i) pos.le))
      let low : MaterialGridCarrierSource (q := q) L j β basis (inverse i) (kernel i) N
          (owner a) (key a) (center a) (materialGridRadius n b) x Δ :=
        { src with
          phaseJets := fun k hk bound => src.phaseJets k hk (bound.trans lower)
          material := src.material.lower lower }
      obtain ⟨W, receipt⟩ := exists_materialGridWordReceipt L j β basis (inverse i) (kernel i) N o b
        (owner a) (index (cut a)) (key a) x Δ pos unit
        (mass.trans (by exact_mod_cast (show i.val + 2 ≤ 4 by omega)))
        (fit.trans (mul_le_mul_of_nonneg_right (commonMaterialSpectralFraction_le
          (fun k => (kernel k).spectralFraction j β basis (inverse k)) i) pos.le)) low
      refine ⟨W, receipt.registered, receipt.raw, ?_, ?_, ?_, receipt.exponent, ?_, ?_⟩
      · have masks : (fun y => G.partition (cut a) ((L.chart (owner a)).symm y)) =
            physicalGridMask L.atlas L.center L.scale o b (owner a) (index (cut a)) ∘
              ((L.chart (owner a)).symm : X → M) := by
          funext y; exact congrFun (mask (cut a)) _
        rw [masks]; exact receipt.maskSupport
      · have sub := receipt.solving
        rw [receipt.samples] at sub
        rw [body]; exact sub
      · rw [receipt.physicalSupport]
        exact (physicalGridMask_tsupport L.atlas L.center L.scale o b _ _).trans (carry _)
      · rw [receipt.determinant]; exact cost.buffered_floor i floor
      · rw [body]; exact receipt.samples
    let pick := fun a ha => (get a ha).choose
    let tag := fun a => (cut a, key a)
    let geometry := fun (t : Cut) (l : Reg →₀ ℤ) =>
      if h : ∃ a, many a ∧ tag a = (t, l) then pick h.choose h.choose_spec.1 else pick first hfirst
    refine ⟨geometry, ?_⟩
    intro a ha W
    have hit : ∃ u, many u ∧ tag u = (cut a, key a) := ⟨a, ha, rfl⟩
    have eq : hit.choose = a := mixedGridCell_label_injective G.labels hit.choose_spec.2
    have same : geometry (cut a) (key a) = pick a ha := by
      simp only [geometry, dif_pos hit]
      have hsub : (⟨hit.choose, hit.choose_spec.1⟩ : {u : Fin G.count // many u}) = ⟨a, ha⟩ :=
        Subtype.ext eq
      exact congrArg (fun u : {u : Fin G.count // many u} => pick u.val u.property) hsub
    obtain ⟨reg, raw, supp, inside, window, kind, floor, samples⟩ := (get a ha).choose_spec
    have installed : W = pick a ha := by
      change ({geometry (cut a) (key a) with
        source := owner a, label := key a, phase := L.phase (owner a),
        wavelength := L.wavelength (owner a)} : Word) = pick a ha
      rw [same]; exact reg
    rw [installed]
    exact ⟨raw, supp, inside, window, kind, floor, samples⟩
  · left
    intro a
    exact Nat.le_of_not_gt (fun h => existsMixed ⟨a, h⟩)

/-- Build `MixedCellPointTables` at any word exponent `x : ℝ` matching `v = √(h ^ x)`. -/
theorem twoBand_tables_of_words
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (o : «ι» → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody L.atlas L.center L.scale o mesh (G.origin t) (index t))
    (mask : ∀ t, (G.partition t : M → ℝ) = physicalGridMask L.atlas L.center L.scale o mesh (G.origin t) (index t))
    (x : ℝ) (small : (mesh : ℝ) ≤ 1) (fits : Real.sqrt (L.amplitude ^ x) ≤ (mesh : ℝ))
    (shape : Cut → (Reg →₀ ℤ) → Word) (rates : MixedInverseRates) (rows : ℕ) :
    let base := mixedGridWord L G.labels G.origin shape
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    let cell := mixedGridCell G.labels
    let own := fun a => G.origin (cell a)
    let maskAt := fun (a : Fin G.count) (y : X) => G.partition (cell a) ((L.chart (own a)).symm y)
    (∀ a, keep a → rates.words j β basis ({(base a).blank with seed := 1} : Word)
      (L.chart (own a)) L.G L.slope L.amplitude rows) →
    (∀ a, keep a → (base a).exponent = x) →
    (∀ a, keep a → (base a).samples = G.body (cell a)) →
    ∀ (N : ℕ) (primary second third : ForcingSeedRate) (τ : ℝ),
    let v : Pos := ⟨Real.sqrt (L.amplitude ^ x),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos L.positive _)⟩
    let velocity := fun (Y : MixedPhysicalWeight Reg n M) (fee : ForcingSeedRate) (stage : ℕ) =>
      ∀ b z, z ∈ L.obs b → L.observedVelocityWindow Y b N v fee τ stage z
    velocity U primary 0 → (1 ≤ i.val → velocity V second 1) → (2 ≤ i.val → velocity Z third 2) →
    ∀ a, keep a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
      Nonempty (MixedCellPointTables (base a) L U V Z i N (maskAt a)
        (ForcingSeedRate.fixed (carrierObservationCutoffPrice L.atlas N)) primary second third τ z) := by
  intro base keep cell own maskAt paid exponent samples N primary second third τ v velocity
    pa pb pc a ha z hz
  have geom := paid a ha
  have source : z ∈ G.body (cell a) := by rw [← samples a ha]; exact hz.1
  rw [body] at source
  have seen := (physicalGridSourceBody_spec L.atlas L.center L.scale o mesh
    (own a) (index (cell a)) L.smallScale).2.1 source
  have native : maskAt a = physicalGridMask L.atlas L.center L.scale o mesh
      (own a) (index (cell a)) ∘ ((L.chart (own a)).symm : X → M) := by
    funext y; exact congrFun (mask (cell a)) ((L.chart (own a)).symm y)
  have fit : Real.sqrt (L.amplitude ^ (base a).exponent) ≤ (mesh : ℝ) := by
    rw [exponent a ha]; exact fits
  have hsrcEq : (base a).source = own a := rfl
  have hvEq : (⟨Real.sqrt (L.amplitude ^ (base a).exponent),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ : Pos) = v :=
    Subtype.ext (by simp only [v, exponent a ha])
  rw [native]
  apply (base a).observedGridPointTable L o mesh (index (cell a)) N small fit
    geom.openDomain geom.inChart z (geom.sample hz.1) source U V Z i primary second third τ
  · rw [hsrcEq, hvEq]; exact pa _ _ seen
  · intro h; rw [hsrcEq, hvEq]; exact pb h _ _ seen
  · intro h; rw [hsrcEq, hvEq]; exact pc h _ _ seen

end BandWordsAndTables

/-! ## Section 2: Split Stage Exposing Multi-Letter Position Germs -/

section SplitStageWithGerm

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => CriticalEmbedding.E n
local notation "Word" => MixedIntegerWord Reg «ι» S (CriticalEmbedding.E n) n q
local notation "Weight" => MixedPhysicalWeight Reg n M

private theorem filtered_charges_local {N : ℕ} (I : Finset (Fin N)) (W : Fin N → Word)
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (chart : «ι» → OpenPartialHomeomorph M X) (L m : ℕ) {μ h C K T v c g : ℝ}
    (hh : 0 < h) (hμ : |μ| ≤ 1) (hv : 0 < v) (hC : 1 ≤ C) (hK : 0 ≤ K) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (small : C * (c * h ^ g) ≤ 1) (seed : ∀ a ∈ I, 0 ≤ (W a).seed)
    (band : ∀ a ∈ I, let w := h ^ (W a).exponent
      v ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧ v ^ (1 / 2 : ℝ) ≤ c * (W a).determinant ∧
        w / (Real.sqrt w * (W a).determinant) ≤ c * h ^ g)
    (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ) (b : «ι») (z : X) :
    let D_comp := mixedComponentData W j chart L m μ h C K T v meanValue meanError
    let active := I.filter (fun a => (chart b).symm z ∈ (chart (W a).source).symm '' (W a).body)
    (∑ a ∈ I, D_comp.packetValue b z a) ≤ mixedMovementPrice T c K m L * v ^ (-3 / 2 : ℝ) * (∑ a ∈ active, (W a).seed) ∧
    ∀ k ≤ m, (∑ a ∈ I, D_comp.packetError b z k a) ≤
      mixedLastPrice T C c K m L * h ^ (g * ((L + 1 : ℕ) : ℝ)) * (∑ a ∈ active, (W a).seed) := by
  classical
  intro D_comp active
  have pos : 0 ≤ packetTransitionPrice T (m + 2) := by unfold packetTransitionPrice; positivity
  have tensor (k : ℕ) : 0 ≤ packetTransportPrice T k := by unfold packetTransportPrice; positivity
  have charges (a : Fin N) (ha : a ∈ I) := (W a).charges L hh hv hC hK hc (seed a ha) (band a ha).1
    (band a ha).2.1 (band a ha).2.2.1 (band a ha).2.2.2.1 (band a ha).2.2.2.2 small (μ := μ)
  have width (a : Fin N) (ha : a ∈ I) := integerModeWidthCost_of_le (hv.trans_le (band a ha).1) (band a ha).1 (m + 2)
  have unit : |μ| * K + K ≤ 2 * K := by nlinarith [mul_le_mul_of_nonneg_right hμ hK]
  dsimp only [D_comp, mixedComponentData, integerPacketComponentData]
  constructor
  · rw [← Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a hit
    have ha := (Finset.mem_filter.mp hit).1
    rw [integerModeNativePrice, width a ha, one_mul, max_self]
    apply (mul_le_mul_of_nonneg_left (charges a ha).1 pos).trans
    unfold mixedMovementPrice
    calc
      _ = |μ| * K * ((W a).seed * (packetTransitionPrice T (m + 2) * ((L + 1 : ℕ) : ℝ) * c * v ^ (-3 / 2 : ℝ))) +
          K * ((W a).seed * (packetTransitionPrice T (m + 2) * ((L + 1 : ℕ) : ℝ) * c * v ^ (-3 / 2 : ℝ))) := by ring
      _ ≤ (2 * K) * ((W a).seed * (packetTransitionPrice T (m + 2) * ((L + 1 : ℕ) : ℝ) * c * v ^ (-3 / 2 : ℝ))) := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right unit (mul_nonneg (seed a ha) (by positivity))
      _ = _ := by ring
  · intro k hk
    rw [← Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a hit
    have ha := (Finset.mem_filter.mp hit).1
    rw [width a ha, one_mul]
    have upto : packetTransportPrice T k ≤ ∑ d ∈ Finset.range (m + 1), packetTransportPrice T d :=
      Finset.single_le_sum (fun d _ => tensor d) (Finset.mem_range.mpr (by omega))
    apply (mul_le_mul_of_nonneg_left (charges a ha).2 (tensor k)).trans
    simpa only [mixedLastPrice, mul_assoc] using mul_le_mul_of_nonneg_right upto
      (mul_nonneg (mul_nonneg (mul_nonneg hK (pow_nonneg (mul_nonneg (zero_le_one.trans hC) hc) _))
        (Real.rpow_nonneg hh.le _)) (seed a ha))

private theorem spatial_mode_sums_unit_local {h A g B K E₀ S₀ velocity error loss : ℝ} {L r : ℕ}
    (hh : 0 < h) (h1 : h ≤ 1) (hA : 0 ≤ A) (smallA : A ≤ 1 / 100)
    (hr : r ≤ 2) (hB : 0 ≤ B) (hK : 0 ≤ K) (hE : 0 ≤ E₀)
    (reserve : loss ≤ 1 / 160) (depth : 3 ≤ g * ((L + 1 : ℕ) : ℝ))
    (move : K * B * h ^ (3 / 160 : ℝ) ≤ 1) (last : E₀ * B * h ^ (3 / 160 : ℝ) ≤ 1) :
    let v := h ^ A
    let i := r + 1
    S₀ ≤ B * h ^ (-loss) * v ^ (-3 * (r : ℝ) / 2) →
    velocity ≤ K * v ^ (-3 / 2 : ℝ) * S₀ →
    error ≤ E₀ * h ^ (g * ((L + 1 : ℕ) : ℝ)) * S₀ →
    (Real.sqrt h) ^ (i + 1) * velocity ≤ 1 * (h ^ (((i : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (i : ℝ) / 2)) ∧
    (Real.sqrt h) ^ (i + 1) * error ≤ 1 * h ^ (2 + 1 / 8 : ℝ) := by
  intro v i active movement residual
  have charged : S₀ ≤ (B * h ^ (3 / 160 : ℝ)) * h ^ (-(loss + 3 / 160)) * v ^ (-3 * (r : ℝ) / 2) := by
    rw [mul_assoc B, ← Real.rpow_add hh, show (3 : ℝ) / 160 + -(loss + 3 / 160) = -loss by ring]
    exact active
  have entered : loss + 3 / 160 ≤ 1 / 40 := by linarith only [reserve]
  have paid := integerReturn_quartic_purchase (r := r) (L := L) hh h1 hA smallA hr
    (mul_nonneg hB (Real.rpow_nonneg hh.le _)) hK hE entered depth charged movement residual
  rw [mul_assoc] at move last
  have vv : 0 < v := Real.rpow_pos_of_pos hh _
  exact ⟨paid.1.trans (mul_le_mul_of_nonneg_right move
      (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg vv.le _))),
    paid.2.trans (mul_le_mul_of_nonneg_right last (Real.rpow_nonneg hh.le _))⟩

private theorem transfer_bill_local {N : ℕ} {L : MixedPhysicalSite Reg «ι» n M}
    {k : Fin 4} {g : ℕ} {A B : QuarticComponentData n «ι» N}
    {p : Fin N → Prop} [DecidablePred p] (bill : quarticModeBill L k g A p)
    (values : ∀ b z a, p a → B.packetValue b z a = A.packetValue b z a)
    (errors : ∀ b z d a, p a → B.packetError b z d a = A.packetError b z d a) :
    quarticModeBill L k g B p := by
  intro b z hz
  constructor
  · refine le_trans (le_of_eq (congrArg (fun s : ℝ => (Real.sqrt L.amplitude) ^ (k.val + 1) * s) ?_)) (bill b z hz).1
    exact Finset.sum_congr rfl fun a ha => values b z a (Finset.mem_filter.mp ha).2
  · intro d hd
    refine le_trans (le_of_eq (congrArg (fun s : ℝ => (Real.sqrt L.amplitude) ^ (k.val + 1) * s) ?_)) ((bill b z hz).2 d hd)
    exact Finset.sum_congr rfl fun a ha => errors b z d a (Finset.mem_filter.mp ha).2

theorem exists_twoBand_split_stage_with_germ
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    {U V Z : MixedPhysicalWeight Reg n M} {i : Fin 3} (site : MixedPhysicalSite Reg «ι» n M)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (geometry : Cut → (Reg →₀ ℤ) → Word)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (mean : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i)
    (move : (cost.meanMovement i : ℝ) ≤ 3) (last : (cost.meanError i : ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i) a (p a))
    (one : quarticModeBill (site.withMaterialPhases phase wave) i.succ (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i)
      harm (fun a => (mixedGridLabel G.labels a).support.card ≤ 1))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β +
       (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).η))
    {cap u : ℝ} (hu : u ≤ 1)
    (paid : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ u)
    (fits :
      let depthₛ := nativeGridFeedbackDepth n r
      let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
      let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
      let ratesAtₛ := prepaidGridRates (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        r m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n) parsₛ
      let earlyₛ := earlyMixedWeightPrices (κ := Reg) (q := q) j β basis site.atlas windowsₛ
        m₀ depthₛ ratesₛ ratesAtₛ cost.primaryCount.coefficient
      (∑ a, ((earlyₛ a).1 ^ 2 + (earlyₛ a).2 ^ 2)) ≤ cap)
    (width : site.exponent = blockExponent r +
      2 * (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)
    (fraction : Pos)
    (small : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost fraction)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ i
    let orderₛ := quarticFeedbackSourceOrder m₀ depthₛ i
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
    let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ i) grade₀ depthₛ (pricesₛ.det i)
    let cell := mixedGridCell G.labels
    let baseWord := mixedGridWord live G.labels G.origin geometry
    let maskAt := fun (a : Fin G.count) (y : X) => G.partition (cell a) ((live.chart (G.origin (cell a))).symm y)
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → (ratesₛ i).words j β basis ({(baseWord a).blank with seed := 1} : Word)
      (site.chart (baseWord a).source) site.G site.slope site.amplitude orderₛ) →
    (∀ a, keep a → (baseWord a).domain ∩ tsupport (maskAt a) ⊆ (baseWord a).outerBody) →
    (∀ a, keep a → ∀ z ∈ (baseWord a).samples ∩ tsupport (maskAt a),
      Nonempty (MixedCellPointTables (baseWord a) live U V Z i orderₛ (maskAt a) (pricesₛ.mask i)
        (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ z)) →
    (∀ a, keep a → G.body (cell a) ⊆ (baseWord a).domain) →
    (∀ a, keep a → (site.chart (baseWord a).source).symm '' (baseWord a).outerBody ⊆ site.window (baseWord a).source) →
    (∀ a, keep a → (baseWord a).exponent = blockExponent r ∨ (baseWord a).exponent = blockExponent r + 2 * parsₛ.β) →
    (∀ a, keep a → site.amplitude ^ parsₛ.detLoss ≤ (pricesₛ.det i : ℝ) * (baseWord a).determinant) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut,
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (i.val + 2) ∧
      (∀ windows : Cut → Set M, (∀ t, tsupport (G.partition t) ⊆ windows t) →
        (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windows (cell a)) →
        A.output.carriedByRooms windows G.palette) ∧
      (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
        ∃ t : Fin G.count, mixedGridCell A.spectrum.labels a = cell t ∧
          mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels t ∧
          A.modes a = p t ∧ A.data.wavelength a = harm.wavelength t) ∧
      ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
        let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
        let mask := fun y : X => A.spectrum.partition (mixedGridCell A.spectrum.labels a)
          ((site.chart base.source).symm y)
        let D₀ := base.prepaidMaterialCell j live U V Z i mask orderₛ
          (pricesₛ.mask i) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
        let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase D₀.source) (live.wavelength D₀.source)
        tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
        (∀ y ∈ D₀.domain, ∀ c : Fin (criticalDim n),
          let geo := D₀.geometry j (site.chart D₀.source) site.G site.slope site.amplitude
          let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).1
          let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).2
          (fun x => ((A.modes a).realField ((site.chart D₀.source).symm x) c : ℂ) +
            Complex.I * ((A.modes a).imagField ((site.chart D₀.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
            fun x => materialIntegerPhase D₀.label D₀.phase D₀.wavelength x *
              integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) ∧
        ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offerₛ.2.value site.amplitude site.δ 0 1 ∧
          ∀ N ≤ grade₀ + 2, ∀ v : Pos,
            let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
            let e := site.chart D₀.source
            ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
            ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).2) fee := by
  classical
  intro live depthₛ grade₀ orderₛ ratesₛ windowsₛ pricesₛ parsₛ tauₛ bookₛ offerₛ
    cell baseWord maskAt keep shape support points inside inWindow kind floor
  let L := live
  let countₛ := nativeGridCountRate «ι» n
  let ratesAtₛ := prepaidGridRates (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    r m₀ depthₛ ratesₛ pricesₛ countₛ parsₛ
  let tariff := ratesAtₛ i
  let fees := mixedUnitFees (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ i) grade₀ depthₛ
  let charge := (foldedPhysicalSeedRate j orderₛ 1 (pricesₛ.mask i) (bookₛ.2 0) (bookₛ.2 1)
    (bookₛ.2 2) i).positiveRate.value site.amplitude site.δ tauₛ i.val
  let priced : Cut → (Reg →₀ ℤ) → Word := fun t l => {geometry t l with seed := charge}
  let base := mixedGridWord L G.labels G.origin priced
  let W := fun a => (base a).withFoldedSource j L U V Z i (maskAt a)
  have delta : site.δ = site.amplitude ^ (blockExponent r + 2 * parsₛ.β) :=
    congrArg (fun x : ℝ => site.amplitude ^ x) width
  have band (a : Fin G.count) (ha : keep a) :=
    prepaid_nativeGrid_band parsₛ site.positive site.small (pricesₛ.determinant i).property (floor a ha) (kind a ha)
  have gains := (prepaidGridCap_spec (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis r m₀ depthₛ ratesₛ pricesₛ).2.2 i site.amplitude site.positive
    (small.trans (pricedGridAmplitudeCap_spec (κ := Reg) (q := q)
      j β basis site.atlas windowsₛ r m₀ rawRates cost fraction).2.2.2)
  have geom (a : Fin G.count) (ha : keep a) :
      (ratesₛ i).words j β basis (W a) (L.chart (W a).source) L.G L.slope site.amplitude orderₛ := by
    have off (y : X) (hy : y ∈ (baseWord a).domain) (miss : y ∉ (baseWord a).outerBody) : maskAt a y = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => miss (support a ha ⟨hy, h⟩))).eq_of_nhds
    exact (baseWord a).prepaid_geometry_of_mask_samples j β basis L (ratesₛ i) U V Z i orderₛ (maskAt a)
      (pricesₛ.mask i) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ (add_nonneg parsₛ.beta_pos.le parsₛ.eta_pos.le)
      (shape a ha) off (band a ha).2.1 (fun z hz => (points a ha z hz).some)
  have seedBound (a : Fin G.count) (_ : keep a) :
      (base a).seed ≤ (tariff.seed : ℝ) * site.amplitude ^ (-tariff.seedLoss) * site.δ ^ (-3 * (i.val : ℝ) / 2) := by
    have receipt := ((baseWord a).prepaidMaterialCell_seed_value j L U V Z i orderₛ (maskAt a)
      (pricesₛ.mask i) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ (prepaidGridBase r pricesₛ countₛ i)).le
    change charge ≤ (((bookₛ.1 i).stageRates (prepaidGridBase r pricesₛ countₛ i) tauₛ).seed : ℝ) *
      site.amplitude ^ (-((bookₛ.1 i).stageRates (prepaidGridBase r pricesₛ countₛ i) tauₛ).seedLoss) *
      site.δ ^ (-3 * (i.val : ℝ) / 2)
    rw [prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ pricesₛ countₛ i]
    exact receipt
  have cuts (x : M) : ((G.partition.fintsupport x).card : ℝ) ≤ (tariff.cut : ℝ) * site.amplitude ^ (-tariff.cutLoss) := by
    change _ ≤ (countₛ : ℝ) * site.amplitude ^ (-(0 : ℝ))
    rw [neg_zero, Real.rpow_zero, mul_one]
    have h : ((G.partition.fintsupport x).card : ℝ) ≤ (Fintype.card «ι» : ℝ) * 2 ^ n := by
      exact_mod_cast overlap x
    simpa only [countₛ, nativeGridCountRate, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat] using h
  have price := mixed_bill_of_installed_schedule (q := q) (i := i) j β basis site phase wave r m₀ rawRates cost
    cover move last many loss hu paid fits
  have depthGain : 3 ≤ tariff.gap * ((depthₛ + 1 : ℕ) : ℝ) := (nativeGridFeedbackDepth_spec n r).2
  have bandW (a : Fin G.count) (ha : keep a) :
      let w := site.amplitude ^ (W a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧
      site.δ ^ (1 / 2 : ℝ) ≤ (tariff.determinant : ℝ) * (W a).determinant ∧
      w / (Real.sqrt w * (W a).determinant) ≤ (tariff.determinant : ℝ) * site.amplitude ^ tariff.gap :=
    ⟨delta.trans_le (band a ha).1, (band a ha).2.1, (band a ha).2.2.1,
      by change site.δ ^ (1 / 2 : ℝ) ≤ _; rw [delta]; exact (band a ha).2.2.2.1,
      (band a ha).2.2.2.2⟩
  have outer (a : Fin G.count) (ha : keep a) : (W a).body ⊆ (W a).outerBody :=
    mixedWordBody_subset (W a).forcing (geom a ha).compact.isClosed (geom a ha).input.2.2.1
  have target (a : Fin G.count) (ha : keep a) : (W a).body ⊆ (L.chart (W a).source).target :=
    (outer a ha).trans ((geom a ha).sampledBody.trans ((geom a ha).sample.trans (geom a ha).inChart))
  have carried (a : Fin G.count) (ha : keep a) :
      (L.chart (W a).source).symm '' (W a).body ⊆ tsupport (G.partition (cell a)) :=
    mixedFoldedBody_subset_partition (base a) j L U V Z i G.partition (cell a) (maskAt a)
      (fun _ _ h => h) (target a ha)
  -- Purchase each multi-letter mode directly via `mixedUnitFees_spec`, keeping `piece.position_germ`!
  have spec := mixedUnitFees_spec (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ i) grade₀ depthₛ
  have hplaced (a : Fin G.count) (ha : keep a) :
      (W a).sourcePlaced j (L.chart (W a).source) L.G grade₀ depthₛ L.slope L.amplitude fees.1 fees.2 :=
    spec.2.2 (W a) (L.chart (W a).source) (nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) _ _) L.G
      (contMDiff_const_rescale L.reference L.smooth (L.scale : ℝ)⁻¹) L.slope L.amplitude L.slope_ne L.positive
      (bandW a ha).2.2.1 (bandW a ha).2.1 (geom a ha)
  let pieceOf (a : Fin G.count) (ha : keep a) :=
    (W a).purchasedPiece j (L.chart (W a).source) L.G grade₀ depthₛ L.slope L.amplitude fees.1 fees.2
      (geom a ha).openDomain (geom a ha).inChart (hplaced a ha)
  let mixed := mixedComponentData W j L.chart depthₛ grade₀ site.slope site.amplitude fees.1 fees.2
    (site.transition grade₀) site.δ mean.value mean.error
  have hmixedReads (a : Fin G.count) (ha : keep a) : G.reads mixed a := by
    intro b z hz u v
    refine mixedGrid_observed_principal L j U V Z i G.partition G.labels G.origin priced a ?_ b z u v hz
    intro x hx
    obtain ⟨inChart, inBody⟩ := G.carries (cell a) x hx
    exact ⟨inChart, inside a ha inBody⟩
  have hmixedReady (a : Fin G.count) (ha : keep a) :
      mixed.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (pieceOf a ha).paid.mode := by
    have cc : 0 ≤ fees.1 := zero_le_one.trans spec.1
    have kk : 0 ≤ fees.2 := spec.2.1
    have hw : 0 < L.amplitude ^ (W a).exponent := Real.rpow_pos_of_pos L.positive _
    have hd : 0 < (W a).determinant := (bandW a ha).2.2.1
    have hs : 0 ≤ (W a).seed := (geom a ha).seed_pos.le
    have hvel : 0 ≤ (W a).velocity depthₛ L.slope L.amplitude fees.1 fees.2 := by
      dsimp [MixedIntegerWord.velocity, integerReturnRawVelocity]; positivity
    have herr : 0 ≤ (W a).error depthₛ L.amplitude fees.1 fees.2 := by
      dsimp [MixedIntegerWord.error, integerReturnRawError]; positivity
    exact (mixedPurchasedPiece_ready W j L.atlas L.window L.closed L.inside L.center L.scale L.smallScale
      L.reference L.smooth grade₀ depthₛ L.slope L.amplitude fees.1 fees.2 L.δ (Real.rpow_pos_of_pos L.positive _)
      (Real.rpow_le_one L.positive.le L.small L.exponent_nonneg) mean.value mean.error a
      (geom a ha).openDomain (geom a ha).inChart
      ((geom a ha).compact.of_isClosed_subset isClosed_closure (outer a ha))
      ((outer a ha).trans (geom a ha).sampledBody) (geom a ha).sample
      ((Set.image_mono (outer a ha)).trans (inWindow a ha)) hvel herr (hplaced a ha)).1
  have hmixedBill : quarticModeBill L i.succ grade₀ mixed keep := by
    intro b z hz
    let I := Finset.univ.filter fun a : Fin G.count => keep a
    let active := I.filter fun a => (L.chart b).symm z ∈ (L.chart (W a).source).symm '' (W a).body
    have kept {a} (ha : a ∈ I) : keep a := (Finset.mem_filter.mp ha).2
    obtain ⟨P, hPcount, hPsub⟩ := rooms ((L.chart b).symm z)
    have seeds : (∑ a ∈ active, (W a).seed) ≤
        ((tariff.cut : ℝ) * (1 + 2 * (cover.countRate : ℝ)) ^ (i.val + 2) * (tariff.seed : ℝ)) *
        L.amplitude ^ (-(tariff.cutLoss + ((i.val + 2 : ℕ) : ℝ) * (cover.loss : ℝ) + tariff.seedLoss)) *
        L.δ ^ (-3 * (i.val : ℝ) / 2) := by
      refine mixedWord_active_source_price active (G.partition.fintsupport ((L.chart b).symm z)) cell
        (fun a => (W a).label) P (i.val + 2) i.val (fun a => (W a).seed)
        L.positive L.small (Real.rpow_pos_of_pos L.positive _) cover.countRate.2 tariff.seed.2 tariff.cut.2 cover.loss.2
        hPcount (cuts _) ?_ ?_ (mixedGridCell_label_injective G.labels).injOn
        (fun a ha => seedBound a (kept (Finset.mem_filter.mp ha).1))
      · intro a ha
        obtain ⟨mem, hit⟩ := Finset.mem_filter.mp ha
        exact (G.partition.mem_fintsupport_iff _ _).mpr (carried a (kept mem) hit)
      · intro a ha
        obtain ⟨mem, hit⟩ := Finset.mem_filter.mp ha
        have h := kept mem
        have ownerP : G.palette (cell a) ⊆ P := hPsub _ (carried a h hit)
        have sub : G.labels (cell a) ⊆ integerPrimaryWords (G.palette (cell a)) (i.val + 2) := by
          unfold RegisteredGridSpectrum.labels selectedReturnWordSet
          exact integerPatchActive_subset _ _ _ _
        exact integerPrimaryWords_mono_palette ownerP _ (sub (mixedGridIndex G.labels a).2.property)
    obtain ⟨tight, _, _, discount⟩ := price
    have sums (k : ℕ) (hk : k ≤ grade₀) :
        (Real.sqrt L.amplitude) ^ (i.succ.val + 1) * (∑ a ∈ I, mixed.packetValue b z a) ≤
          1 * (L.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) * L.δ ^ (-3 * (i.succ.val : ℝ) / 2)) ∧
        (Real.sqrt L.amplitude) ^ (i.succ.val + 1) * (∑ a ∈ I, mixed.packetError b z k a) ≤
          1 * L.amplitude ^ (2 + 1 / 8 : ℝ) := by
      have C₀ : 0 ≤ fees.1 := zero_le_one.trans spec.1
      have K₀ : 0 ≤ fees.2 := spec.2.1
      have hT : 0 ≤ L.transition grade₀ :=
        zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside grade₀).1
      have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
      have nonnegM : 0 ≤ mixedMovementPrice (L.transition grade₀) tariff.determinant fees.2 grade₀ depthₛ := by
        dsimp only [mixedMovementPrice, packetTransitionPrice]; positivity
      have nonnegE : 0 ≤ mixedLastPrice (L.transition grade₀) fees.1 tariff.determinant fees.2 grade₀ depthₛ := by
        dsimp only [mixedLastPrice, packetTransportPrice]; positivity
      have bound := filtered_charges_local I W j L.chart depthₛ grade₀ L.positive L.slope_le hv spec.1 K₀
        tariff.determinant.2 hT gains.1 (fun a ha => (geom a (kept ha)).seed_pos.le)
        (fun a ha => bandW a (kept ha)) mean.value mean.error b z
      let B := (tariff.cut : ℝ) * (1 + 2 * (cover.countRate : ℝ)) ^ (i.val + 2) * (tariff.seed : ℝ)
      have discounted (a x : ℝ) (ha : 0 ≤ a) (hf : (a + x) * L.amplitude ^ (3 / 160 : ℝ) ≤ 1) :
          x * L.amplitude ^ (3 / 160 : ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
          (Real.rpow_nonneg L.positive.le _)).trans hf
      exact spatial_mode_sums_unit_local (r := i.val) (L := depthₛ) L.positive L.small
        L.exponent_nonneg L.exponent_small (by omega)
        (show 0 ≤ B by dsimp only [B]; positivity)
        nonnegM nonnegE tight depthGain
        (discounted _ _ tariff.meanMovement.property discount.1)
        (discounted _ _ tariff.meanError.property discount.2)
        seeds bound.1 (bound.2 k hk)
    exact ⟨(sums 0 (Nat.zero_le grade₀)).1.trans_eq (one_mul _),
      fun k hk => (sums k hk).2.trans_eq (one_mul _)⟩
  let data : QuarticComponentData n «ι» G.count := {
    wavelength := fun a => if keep a then mixed.wavelength a else harm.wavelength a
    carrier := fun b a => if keep a then mixed.carrier b a else harm.carrier b a
    principal := fun b a => if keep a then mixed.principal b a else harm.principal b a
    meanValue := mean.value
    meanError := mean.error
    packetValue := fun b z a => if keep a then mixed.packetValue b z a else harm.packetValue b z a
    packetError := fun b z k a => if keep a then mixed.packetError b z k a else harm.packetError b z k a }
  let modes : Fin G.count → QuarticModeField n M := fun a => if h : keep a then (pieceOf a h).paid.mode else p a
  have smallCard {a : Fin G.count} (h : ¬keep a) : (mixedGridLabel G.labels a).support.card ≤ 1 := by
    change ¬2 ≤ (mixedGridLabel G.labels a).support.card at h; omega
  have largeCard {a : Fin G.count} (h : (mixedGridLabel G.labels a).support.card ≤ 1) : ¬keep a :=
    Nat.not_le.mpr (Nat.lt_succ_of_le h)
  have read (a : Fin G.count) : G.reads data a := by
    by_cases h : keep a
    · simpa only [RegisteredGridSpectrum.reads, data, if_pos h] using hmixedReads a h
    · simpa only [RegisteredGridSpectrum.reads, data, if_neg h] using (single a (smallCard h)).1
  have ready (a : Fin G.count) :
      data.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (modes a) := by
    by_cases h : keep a
    · simpa only [QuarticComponentData.ModeReady, data, modes, if_pos h, dif_pos h] using hmixedReady a h
    · simpa only [QuarticComponentData.ModeReady, data, modes, if_neg h, dif_neg h] using (single a (smallCard h)).2
  have p₁ : quarticModeBill L i.succ grade₀ data (fun a => (mixedGridLabel G.labels a).support.card ≤ 1) :=
    transfer_bill_local one (fun _ _ _ h => if_neg (largeCard h)) (fun _ _ _ _ h => if_neg (largeCard h))
  have p₂ : quarticModeBill L i.succ grade₀ data keep :=
    transfer_bill_local hmixedBill (fun _ _ _ h => if_pos h) (fun _ _ _ _ h => if_pos h)
  let A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut :=
    ⟨G, mean, data, modes, read, rfl, rfl, move, last, fun a _ => ready a, fun a _ => ready a, p₁, p₂⟩
  let P := finiteNormalMean Finset.univ mean.summands
  refine ⟨A, rfl, rfl, G.hasLetterOrder data.wavelength P modes, ?_, ?_, ?_⟩
  · intro windows sub hp
    refine G.output_carried data.wavelength P modes windows G.palette (fun _ _ hit => hit) ?_
    intro a
    by_cases h : keep a
    · rw [show modes a = (pieceOf a h).paid.mode from dif_pos h]
      exact (union_subset (pieceOf a h).paid.realSupport (pieceOf a h).paid.imagSupport).trans
        ((carried a h).trans (sub _))
    · rw [show modes a = p a from dif_neg h]
      exact hp a (smallCard h)
  · intro a h
    have neg : ¬keep a := largeCard h
    exact ⟨a, rfl, rfl, show modes a = p a from dif_neg neg, show data.wavelength a = harm.wavelength a from if_neg neg⟩
  · intro a ha base₀ mask D₀ T
    have hD₀eq : D₀ = W a := rfl
    have hModeEq : A.modes a = (pieceOf a ha).paid.mode := dif_pos ha
    refine ⟨?_, ?_, ?_⟩
    · rw [hModeEq]
      exact union_subset (pieceOf a ha).paid.realSupport (pieceOf a ha).paid.imagSupport
    · intro y hy c
      rw [hModeEq]
      exact (pieceOf a ha).position_germ y hy c
    · let buy := exists_purchasedWord_velocity_proportional (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis (ratesₛ i) grade₀ depthₛ (pricesₛ.det i)
      have hgain : offerₛ.1 * ((L.amplitude ^ D₀.exponent) / (Real.sqrt (L.amplitude ^ D₀.exponent) * D₀.determinant)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (bandW a ha).2.2.2.2 (zero_le_one.trans buy.choose_spec.choose_spec.1)).trans gains.2
      obtain ⟨f, fr, fi, le⟩ := buy.choose_spec.choose_spec.2.2 D₀ (L.chart D₀.source)
        (nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) _ _) L.G
        (contMDiff_const_rescale L.reference L.smooth (L.scale : ℝ)⁻¹) L.slope L.amplitude L.δ
        D₀.exponent 0 0 D₀.exponent L.slope_le L.positive L.small (Real.rpow_pos_of_pos L.positive _)
        le_rfl le_rfl (Or.inl rfl) (Or.inl rfl) (bandW a ha).1 (bandW a ha).2.1 (bandW a ha).2.2.1
        (bandW a ha).2.2.2.1 hgain (geom a ha) fees.1 fees.2 (hplaced a ha)
        A.output.weight T a (by change (A.modes a).realField = _; rw [hModeEq]; rfl)
        (by change (A.modes a).imagField = _; rw [hModeEq]; rfl) rfl
      rw [add_zero] at le
      refine ⟨f, fr.budget.2.1, le, fun N hN v =>
        ⟨fr.change_width hN Subset.rfl Subset.rfl, fi.change_width hN Subset.rfl Subset.rfl⟩⟩

end SplitStageWithGerm

/-! ## Section 3: Arbitrary-Order `J₂` Band-0 `Band0HighOrderMultiReceipts` from Germ -/

section HighOrderMultiReceipts

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => CriticalEmbedding.E n
local notation "Word" => MixedIntegerWord Reg «ι» S (CriticalEmbedding.E n) n q
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Order-independent loss formula for `foldedPhysicalSeedRate` at Stage 0 (`i = 0`). -/
theorem foldedPhysicalSeedRate_loss_zero
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (T : ℝ≥0)
    (maskRate P₁ P₂ P₃ : ForcingSeedRate) :
    (foldedPhysicalSeedRate j N T maskRate P₁ P₂ P₃ 0).loss =
      maskRate.loss + (P₁.loss + P₁.loss) := by
  change (0 + maskRate.loss) + max (0 + P₁.loss + P₁.loss) (0 + P₁.loss + P₁.loss) = _
  simp

/-- Order-independent loss formula for `foldedPhysicalSeedRate` at Stage 1 (`i = 1`). -/
theorem foldedPhysicalSeedRate_loss_one
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (T : ℝ≥0)
    (maskRate P₁ P₂ P₃ : ForcingSeedRate) :
    (foldedPhysicalSeedRate j N T maskRate P₁ P₂ P₃ 1).loss =
      maskRate.loss + (P₁.loss + P₂.loss) := by
  change (0 + maskRate.loss) +
    max (max (0 + P₁.loss + P₂.loss) (0 + P₂.loss + P₁.loss))
        (max (0 + P₁.loss + P₂.loss) (0 + P₂.loss + P₁.loss)) = _
  simp [add_comm P₂.loss P₁.loss]

/-- **Arbitrary-Order `J₂` Band-0 Multi-Letter Receipts from Position Germ**:
Given `A : RegisteredSplitStage` whose multi-letter modes carry the exact position germ
from `exists_twoBand_split_stage_with_germ`, accepts ANY high-order folded source rates
`(maskRate, P₁, P₂, P₃)` at `N_src := J₂ + 3 + depthₛ` (`D₀_high := base.prepaidMaterialCell ...
(J₂ + 3 + depthₛ) maskRate P₁ P₂ P₃ tauₛ`, which shares identical `forcing`, `domain`, `samples`,
`body`, `geometry`, and `envelopes` with `D₀` by `rfl`!) and produces
`Band0HighOrderMultiReceipts ... A J₂ mixedRate` with:
- **`mixedRate.loss = (foldedPhysicalSeedRate j (J₂ + 3 + depthₛ) 1 maskRate P₁ P₂ P₃ t.castSucc).loss`**
  (**100% independent of `J₂` — ZERO `J₂`-growth in `h`-exponent!**), and
- pure pre-state gain cap `gain * (det : ℝ) * h ^ (physicalFeedbackGain r) ≤ 1`! -/
theorem band0_highOrder_multiReceipts_of_germ
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {U V Z : Weight} {t : Fin 2}
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (geometry : Cut → (Reg →₀ ℤ) → Word) (R_high : MixedInverseRates) (J₂ : ℕ)
    (maskRate P₁ P₂ P₃ : ForcingSeedRate) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let N_src := J₂ + 3 + depthₛ
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let seedRate := (foldedPhysicalSeedRate j N_src 1 maskRate P₁ P₂ P₃ t.castSucc).positiveRate
    let buy := exists_rawWord_native_velocity_price_of_germ (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis R_high J₂ depthₛ (pricesₛ.det t.castSucc)
    let gain := buy.choose
    let slotCoeff := buy.choose_spec.choose.coefficient
    let mixedRate : ForcingSeedRate := seedRate.times (ForcingSeedRate.fixed slotCoeff)
    site.exponent = blockExponent r + 2 * parsₛ.β →
    gain * ((pricesₛ.det t.castSucc : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
    (∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
      let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
      let mask := fun y : X => A.spectrum.partition (mixedGridCell A.spectrum.labels a)
        ((site.chart base.source).symm y)
      let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask N_src maskRate P₁ P₂ P₃ tauₛ
      R_high.words j β basis D₀ (site.chart D₀.source) site.G site.slope site.amplitude N_src ∧
      base.domain ∩ tsupport mask ⊆ base.outerBody ∧
      (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
      base.exponent = blockExponent r ∧
      site.amplitude ^ parsₛ.detLoss ≤ (pricesₛ.det t.castSucc : ℝ) * base.determinant ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
      (∀ y ∈ D₀.domain, ∀ c : Fin (criticalDim n),
        let geo := D₀.geometry j (site.chart D₀.source) site.G site.slope site.amplitude
        let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).1
        let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).2
        (fun x => ((A.modes a).realField ((site.chart D₀.source).symm x) c : ℂ) +
          Complex.I * ((A.modes a).imagField ((site.chart D₀.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
          fun x => materialIntegerPhase D₀.label D₀.phase D₀.wavelength x *
            integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x)) →
    mixedRate.loss = (foldedPhysicalSeedRate j N_src 1 maskRate P₁ P₂ P₃ t.castSucc).loss ∧
    Band0HighOrderMultiReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A J₂ mixedRate := by
  intro live depthₛ N_src windowsₛ pricesₛ parsₛ tauₛ seedRate buy gain slotCoeff
    mixedRate width hgainCap hwords
  have hlossEq : mixedRate.loss = (foldedPhysicalSeedRate j N_src 1 maskRate P₁ P₂ P₃ t.castSucc).loss := by
    change (foldedPhysicalSeedRate j N_src 1 maskRate P₁ P₂ P₃ t.castSucc).loss + 0 = _
    exact add_zero _
  refine ⟨hlossEq, ?_⟩
  intro a ha
  let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
  let c := mixedGridCell A.spectrum.labels a
  let e := site.chart base.source
  let mask := fun y : X => A.spectrum.partition c (e.symm y)
  let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask N_src maskRate P₁ P₂ P₃ tauₛ
  let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase D₀.source) (live.wavelength D₀.source)
  obtain ⟨hraw, houter, hinside, hexp, hfloor, hcarried, hgerm⟩ := hwords a ha
  have hdelta : site.δ = site.amplitude ^ (blockExponent r + 2 * parsₛ.β) :=
    congrArg (fun x : ℝ => site.amplitude ^ x) width
  have hband := prepaid_nativeGrid_band parsₛ site.positive site.small
    (pricesₛ.determinant t.castSucc).property hfloor (Or.inl hexp)
  have hdp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hdw : site.δ ≤ site.amplitude ^ D₀.exponent := hdelta.trans_le hband.1
  have hw1 : site.amplitude ^ D₀.exponent ≤ 1 := hband.2.1
  have hdetFloor : site.δ ^ (1 / 2 : ℝ) ≤ (pricesₛ.det t.castSucc : ℝ) * D₀.determinant := by
    rw [hdelta]; exact hband.2.2.2.1
  have hsmall : gain * (site.amplitude ^ D₀.exponent / (Real.sqrt (site.amplitude ^ D₀.exponent) * D₀.determinant)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hband.2.2.2.2 (zero_le_one.trans buy.choose_spec.choose_spec.1)).trans hgainCap
  have heMax := nativeChart_mem_maximalAtlas (site.atlas.smoothChart D₀.source) (site.center D₀.source) site.scale
  obtain ⟨fee, hfeeNN, hfeeLe, hread⟩ := buy.choose_spec.choose_spec.2.2 D₀ e heMax site.G
    (contMDiff_const_rescale site.reference site.smooth (site.scale : ℝ)⁻¹)
    site.slope site.amplitude site.δ site.slope_le site.positive hdp hdw hw1 hdetFloor hsmall hraw
  have hsamePhase : T.phase a = materialIntegerPhase D₀.label D₀.phase D₀.wavelength := rfl
  obtain ⟨hRe2, hIm2⟩ := hread A.output.weight T a hsamePhase (fun y hy coord => hgerm y hy coord)
  have hellEq : (⟨Real.sqrt (site.amplitude ^ D₀.exponent),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = d₀ :=
    Subtype.ext (show Real.sqrt (site.amplitude ^ base.exponent) = Real.sqrt (site.amplitude ^ blockExponent r) by
      rw [hexp])
  have hReJ₂ : ForcingJet J₂ d₀ D₀.domain D₀.samples
      (fun x => (fullIntegerVelocityOperators T e x (some a)).1) fee := by
    have h1 := (hellEq ▸ hRe2).change_width (v := d₀) (k := J₂) (Nat.le_add_right J₂ 2) Subset.rfl Subset.rfl
    simpa only [div_self d₀.property.ne', max_self, one_pow, one_mul] using h1
  have hImJ₂ : ForcingJet J₂ d₀ D₀.domain D₀.samples
      (fun x => (fullIntegerVelocityOperators T e x (some a)).2) fee := by
    have h1 := (hellEq ▸ hIm2).change_width (v := d₀) (k := J₂) (Nat.le_add_right J₂ 2) Subset.rfl Subset.rfl
    simpa only [div_self d₀.property.ne', max_self, one_pow, one_mul] using h1
  have killed (y : X) (dead : mask y = 0) : D₀.forcing.1 y = 0 ∧ D₀.forcing.2 y = 0 := by
    simp only [D₀, MixedIntegerWord.prepaidMaterialCell, MixedIntegerWord.withFoldedSource,
      quarticFoldedSourceRows, dead, zero_smul, and_self]
  have placed : D₀.body ⊆ D₀.outerBody := by
    apply mixedWordBody_subset D₀.forcing hraw.compact.isClosed
    intro y hy outside
    exact killed y (notMem_tsupport_iff_eventuallyEq.mp (fun h => outside (houter ⟨hy, h⟩))).eq_of_nhds
  have target : D₀.body ⊆ e.target :=
    placed.trans (hraw.sampledBody.trans (hraw.sample.trans hraw.inChart))
  have hseedPays : seedRate.Pays site.amplitude site.δ tauₛ t.val D₀.seed :=
    ⟨seedRate.value_nonneg site.positive.le hdp.le tauₛ t.val, le_rfl⟩
  have hfeePays : mixedRate.Pays site.amplitude site.δ tauₛ (t.val + 1) fee := by
    refine hseedPays.mul_slot site.positive hdp hfeeNN ?_
    calc
      fee ≤ (slotCoeff : ℝ) * site.δ ^ (-3 / 2 : ℝ) * D₀.seed := hfeeLe
      _ = D₀.seed * (ForcingSeedRate.fixed slotCoeff).value site.amplitude site.δ tauₛ 1 := by
            unfold ForcingSeedRate.value ForcingSeedRate.fixed
            simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one, Nat.cast_one]
            ring
  refine ⟨D₀.source, D₀.domain, D₀.samples, D₀.body, fee,
    ⟨hraw.openDomain, placed.trans hraw.sampledBody, hraw.sample, hraw.inChart,
      (Set.image_mono placed).trans hinside⟩,
    hcarried,
    mixedWordBody_subset_material_support e D₀ (A.spectrum.partition c) target (fun y _ zero => killed y zero),
    hfeePays, hReJ₂, hImJ₂⟩

end HighOrderMultiReceipts

#print axioms twoBand_words_of_carrier
#print axioms twoBand_tables_of_words
#print axioms exists_twoBand_split_stage_with_germ
#print axioms foldedPhysicalSeedRate_loss_zero
#print axioms foldedPhysicalSeedRate_loss_one
#print axioms band0_highOrder_multiReceipts_of_germ

end CriticalEmbedding.Feedback.Neon2TwoBandSplitWithGerm
