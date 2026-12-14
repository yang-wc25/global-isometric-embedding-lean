import CriticalEmbedding.Convergence.PhysicalSpatialLocalReturns

/-!
# Physical modes for a locally counted mixed return

Use the raw chart geometry and the derivatives of the incoming velocities
to form the signed source. Place its two real fields in the original chart
and read the symmetric principal in every observing chart. The final two
sums use the same list of retained modes and the same width as the solver.
-/

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]

/-- Reindexing two lists preserves the order of their letters and the
local union of their alphabets. Repetitions and discarded slots are allowed.
To concatenate, use the inverse finite enumeration of the disjoint sum. -/
theorem MixedPhysicalWeight.order_and_letters_of_sum
    (A B joined : MixedPhysicalWeight κ n M) {k : ℕ}
    (left : A.hasLetterOrder k) (right : B.hasLetterOrder k)
    (pick : Fin joined.weight.count → Fin A.weight.count ⊕ Fin B.weight.count)
    (labels : ∀ a, joined.label a = Sum.elim A.label B.label (pick a))
    (re : ∀ a, joined.weight.realField a = Sum.elim A.weight.realField B.weight.realField (pick a))
    (im : ∀ a, joined.weight.imagField a = Sum.elim A.weight.imagField B.weight.imagField (pick a)) :
    joined.hasLetterOrder k ∧
      ∀ x, joined.occupiedLetters {x} ⊆ A.occupiedLetters {x} ∪ B.occupiedLetters {x} := by
  classical
  constructor
  · intro a
    rw [labels a]
    cases pick a with
    | inl i => exact left i
    | inr i => exact right i
  intro x l hl
  obtain ⟨a, ha, letter⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨_, y, hy, active⟩ := Finset.mem_filter.mp ha
  rw [labels a] at letter
  rw [re a, im a] at active
  apply Finset.mem_union.mpr
  revert active
  revert letter
  cases pick a with
  | inl i =>
    intro letter active
    exact Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, y, hy, active⟩, letter⟩)
  | inr i =>
    intro letter active
    exact Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, y, hy, active⟩, letter⟩)

/-- The added primary is a legal input of order two. -/
theorem MixedPrimaryCover.hasSecondOrder
    {L : MixedPhysicalSite κ idx n M} {W : MixedPhysicalWeight κ n M}
    (cover : MixedPrimaryCover L W) : W.hasLetterOrder 2 := by
  intro a
  obtain ⟨P, word⟩ := cover.hasLetterOrder a
  refine ⟨P, ?_⟩
  simpa only [add_zero] using integerPrimaryWords_add word (integerPrimaryWords_zero_mem P 1)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {S F J : Type*} {q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Fintype J] [DecidableEq J] [Fintype idx] [T2Space M]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)

/-- Purchase one actual mode. Both quadratures are supported in the
image of the same closed body used to count this mode. -/
theorem MixedPhysicalSite.local_return_mode
    (L : MixedPhysicalSite κ idx n M) (R : MixedInverseRates) (m depth : ℕ)
    {N : ℕ} (W : Fin N → MixedIntegerWord κ idx S F n q) (a : Fin N)
    (geom : R.words j dual basis (W a) (L.chart (W a).source) L.G L.slope L.amplitude
      (m+3+depth))
    (inWindow : (L.chart (W a).source).symm '' (W a).outerBody ⊆ L.window (W a).source)
    (det : 0 < (W a).determinant) (upper : L.amplitude ^ (W a).exponent ≤ 1) :
    let fees := mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth
    let data := mixedComponentData W j L.chart depth m L.slope L.amplitude
      fees.1 fees.2 (L.transition m) L.δ (fun _ _ => 0) (fun _ _ _ => 0)
    ∃ P : QuarticModeField n M,
      data.ModeReady L.chart L.obs L.reference L.σ L.δ m a P ∧
      (∀ b z, z ∈ L.obs b → NativePacketBound (L.chart b) z (m+2) L.δ P.imagField
        (data.packetValue b z a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ (L.chart (W a).source).symm '' (W a).body := by
  intro fees data
  let slot := W a
  have outer : slot.body ⊆ slot.outerBody :=
    mixedWordBody_subset slot.forcing geom.compact.isClosed geom.input.2.2.1
  have unit := mixedUnitFees_spec (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth
  have cc : 0 ≤ fees.1 := zero_le_one.trans unit.1
  have kk : 0 ≤ fees.2 := unit.2.1
  have width : 0 < L.amplitude ^ slot.exponent := Real.rpow_pos_of_pos L.positive _
  have positive : 0 < slot.determinant := det
  have seed : 0 ≤ slot.seed := geom.seed_pos.le
  have movement : 0 ≤ slot.velocity depth L.slope L.amplitude fees.1 fees.2 := by
    dsimp [MixedIntegerWord.velocity, integerReturnRawVelocity]
    positivity
  have residual : 0 ≤ slot.error depth L.amplitude fees.1 fees.2 := by
    dsimp [MixedIntegerWord.error, integerReturnRawError]
    positivity
  have paid := unit.2.2 slot (L.chart slot.source)
    (nativeChart_mem_maximalAtlas (L.atlas.smoothChart slot.source) (L.center slot.source) L.scale) L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale : ℝ)⁻¹)
    L.slope L.amplitude L.slope_ne L.positive positive upper geom
  have ready := mixedPurchasedPiece_ready W j L.atlas L.window L.closed L.inside L.center
    L.scale L.smallScale L.reference L.smooth m depth L.slope L.amplitude fees.1 fees.2 L.δ
    (Real.rpow_pos_of_pos L.positive _) (Real.rpow_le_one L.positive.le L.small L.exponent_nonneg)
    (fun _ _ => 0) (fun _ _ _ => 0) a geom.openDomain geom.inChart
    (geom.compact.of_isClosed_subset isClosed_closure outer)
    (outer.trans geom.sampledBody) geom.sample ((Set.image_mono outer).trans inWindow)
    movement residual paid
  exact ⟨paid.some.mode, ready.1, fun b z hz => (ready.2 b z hz).2,
    union_subset paid.some.realSupport paid.some.imagSupport⟩

namespace RegisteredGridSpectrum

variable [Fintype Cut] [DecidableEq Cut]
  (site : MixedPhysicalSite κ idx n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
  (shape : Cut → (κ →₀ ℤ) → MixedIntegerWord κ idx S F n q)
  (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ)

/-- Supply the signed forcing rows from the actual incoming fields and
their slow estimates. The width and seed on the geometric record are kept. -/
theorem local_return_geometry (a : Fin G.count) :
    let L := site.withMaterialPhases phase wave
    let raw := mixedGridWord L G.labels G.origin shape a
    let mask := fun y => G.partition (mixedGridCell G.labels a) ((L.chart raw.source).symm y)
    let W := localReturnWord j site phase wave G shape a
    R.words j dual basis raw.blank (L.chart raw.source) L.G L.slope L.amplitude (m+3+depth) →
    MixedWordNativeSource j raw L U V Z i (m+3+depth) mask →
    site.amplitude ^ raw.exponent ≤ 1 →
    R.words j dual basis W (L.chart W.source) L.G L.slope L.amplitude (m+3+depth) := by
  intro L raw mask W blank slow upper
  obtain ⟨cutoff, off, first, second, third, paid⟩ := slow.bounds
  exact raw.withFoldedSource_geometry j dual basis L U V Z i R (m+3+depth) mask
    slow.cutoffPrice upper blank slow.first slow.second slow.third cutoff off first second third paid

/-- Price data on all labels. The single-letter labels receive no
geometric certification here and will be replaced by their own solver. -/
def localReturnData : QuarticComponentData n idx G.count :=
  let W := localReturnWord j site phase wave G shape
  let fees := mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth
  mixedComponentData W j site.chart depth m site.slope site.amplitude
    fees.1 fees.2 (site.transition m) site.δ (fun _ _ => 0) (fun _ _ _ => 0)

/-- Read and place the actual mode on one slot. Its two quadratures stay
in the support of the original partition and its price uses the same
body on which the signed source was counted. -/
theorem local_return_entry (a : Fin G.count) :
    let W := localReturnWord j site phase wave G shape
    let data := localReturnData j dual basis site phase wave G shape R m depth
    R.words j dual basis (W a) (site.chart (W a).source)
      site.G site.slope site.amplitude (m+3+depth) →
    G.body (mixedGridCell G.labels a) ⊆ (W a).domain →
    (site.chart (W a).source).symm '' (W a).outerBody ⊆ site.window (W a).source →
    0 < (W a).determinant → site.amplitude ^ (W a).exponent ≤ 1 →
    G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ P.imagField
        (data.packetValue b z a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆
        tsupport (G.partition (mixedGridCell G.labels a)) := by
  intro W data geom inside inWindow det upper
  let L := site.withMaterialPhases phase wave
  let t := mixedGridCell G.labels a
  let raw := mixedGridWord L G.labels G.origin shape a
  let mask := fun y => G.partition t ((L.chart raw.source).symm y)
  constructor
  · intro b z hz u v
    refine mixedGrid_observed_principal L j U V Z i G.partition G.labels G.origin shape a
      ?_ b z u v hz
    intro x hx
    obtain ⟨inChart, inBody⟩ := G.carries t x hx
    exact ⟨inChart, inside inBody⟩
  obtain ⟨P, ready, imag, body⟩ := MixedPhysicalSite.local_return_mode j dual basis site
    R m depth W a geom inWindow det upper
  have outer : (W a).body ⊆ (W a).outerBody :=
    mixedWordBody_subset (W a).forcing geom.compact.isClosed geom.input.2.2.1
  have target : (W a).body ⊆ (site.chart (W a).source).target :=
    outer.trans (geom.sampledBody.trans (geom.sample.trans geom.inChart))
  exact ⟨P, ready, imag, body.trans (mixedFoldedBody_subset_partition raw j L U V Z i
    G.partition t mask (fun _ _ h => h) target)⟩

/-- Give the mixed portion of the grid to the solver, retaining the
exact finite sums for its spatial value and for every transport jet.
The letter count is computed at the observation in the original chart. -/
theorem mixed_modes_of_local_price
    (one : U.hasLetterOrder 1) (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3)
    (rate loss : ℝ≥0)
    (price : mixedModeFitsFour (q:=q) j dual basis site R c m depth i rate loss)
    (long : 3 ≤ c.gap * ((depth+1 : ℕ) : ℝ))
    (small : (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth).1 *
      ((c.determinant : ℝ) * site.amplitude ^ c.gap) ≤ 1)
    (letters : ∀ b z, z ∈ site.obs b →
      ((occupiedFeedbackPalette U V Z i {(site.chart b).symm z}).card : ℝ) ≤
        (rate : ℝ) * site.amplitude ^ (-(loss : ℝ)))
    (cuts : (Fintype.card Cut : ℝ) ≤ (c.cut : ℝ) * site.amplitude ^ (-c.cutLoss)) :
    let L := site.withMaterialPhases phase wave
    let raw := mixedGridWord L G.labels G.origin shape
    let mask := fun (a : Fin G.count) y =>
      G.partition (mixedGridCell G.labels a) ((L.chart (raw a).source).symm y)
    let data := localReturnData j dual basis site phase wave G shape R m depth
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j dual basis (raw a).blank (L.chart (raw a).source)
      L.G L.slope L.amplitude (m+3+depth)) →
    (∀ a, keep a → MixedWordNativeSource j (raw a) L U V Z i (m+3+depth) (mask a)) →
    (∀ a, keep a → G.body (mixedGridCell G.labels a) ⊆ (raw a).domain) →
    (∀ a, keep a → (L.chart (raw a).source).symm '' (raw a).outerBody ⊆ L.window (raw a).source) →
    (∀ a, keep a → let w := L.amplitude ^ (raw a).exponent
      L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (raw a).determinant ∧
      L.δ ^ (1/2 : ℝ) ≤ c.determinant * (raw a).determinant ∧
      w / (Real.sqrt w * (raw a).determinant) ≤ c.determinant * L.amplitude ^ c.gap) →
    (∀ a, keep a → (raw a).seed ≤ (c.seed : ℝ) * L.amplitude ^ (-c.seedLoss) *
      L.δ ^ (-3 * (i.val : ℝ) / 2)) →
    (∀ a, keep a → G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ P.imagField
        (data.packetValue b z a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆
        tsupport (G.partition (mixedGridCell G.labels a))) ∧
    quarticModeBill L i.succ m data keep := by
  intro L raw mask data keep blank slow inside inWindow band seed
  let W := localReturnWord j site phase wave G shape
  have geom (a : Fin G.count) (ha : keep a) :
      R.words j dual basis (W a) (site.chart (W a).source)
        site.G site.slope site.amplitude (m+3+depth) :=
    local_return_geometry j dual basis site phase wave G shape R m depth a
      (blank a ha) (slow a ha) (band a ha).2.1
  constructor
  · intro a ha
    exact local_return_entry j dual basis site phase wave G shape R m depth a
      (geom a ha) (inside a ha) (inWindow a ha) (band a ha).2.2.1 (band a ha).2.1
  · exact mixed_bill_of_local_mode_price j dual basis site phase wave G shape one two three
      R c m depth rate loss price long small letters cuts geom band seed

/-- Use the same estimate when the full return price is available. -/
theorem mixed_modes_of_local_letters
    (one : U.hasLetterOrder 1) (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3)
    (rate loss : ℝ≥0)
    (price : mixedReturnFitsFour (q:=q) j dual basis site R c m depth i rate loss)
    (long : 3 ≤ c.gap * ((depth+1 : ℕ) : ℝ))
    (small : (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth).1 *
      ((c.determinant : ℝ) * site.amplitude ^ c.gap) ≤ 1)
    (letters : ∀ b z, z ∈ site.obs b →
      ((occupiedFeedbackPalette U V Z i {(site.chart b).symm z}).card : ℝ) ≤
        (rate : ℝ) * site.amplitude ^ (-(loss : ℝ)))
    (cuts : (Fintype.card Cut : ℝ) ≤ (c.cut : ℝ) * site.amplitude ^ (-c.cutLoss)) :
    let L := site.withMaterialPhases phase wave
    let raw := mixedGridWord L G.labels G.origin shape
    let mask := fun (a : Fin G.count) y =>
      G.partition (mixedGridCell G.labels a) ((L.chart (raw a).source).symm y)
    let data := localReturnData j dual basis site phase wave G shape R m depth
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j dual basis (raw a).blank (L.chart (raw a).source)
      L.G L.slope L.amplitude (m+3+depth)) →
    (∀ a, keep a → MixedWordNativeSource j (raw a) L U V Z i (m+3+depth) (mask a)) →
    (∀ a, keep a → G.body (mixedGridCell G.labels a) ⊆ (raw a).domain) →
    (∀ a, keep a → (L.chart (raw a).source).symm '' (raw a).outerBody ⊆ L.window (raw a).source) →
    (∀ a, keep a → let w := L.amplitude ^ (raw a).exponent
      L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (raw a).determinant ∧
      L.δ ^ (1/2 : ℝ) ≤ c.determinant * (raw a).determinant ∧
      w / (Real.sqrt w * (raw a).determinant) ≤ c.determinant * L.amplitude ^ c.gap) →
    (∀ a, keep a → (raw a).seed ≤ (c.seed : ℝ) * L.amplitude ^ (-c.seedLoss) *
      L.δ ^ (-3 * (i.val : ℝ) / 2)) →
    (∀ a, keep a → G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ P.imagField
        (data.packetValue b z a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆
        tsupport (G.partition (mixedGridCell G.labels a))) ∧
    quarticModeBill L i.succ m data keep :=
  mixed_modes_of_local_price j dual basis site phase wave G shape
    R c m depth one two three rate loss (mixedReturnFitsFour.modes j dual basis price) long small letters cuts

end RegisteredGridSpectrum

/-- A change of observer width or of phase coordinates preserves the
cover whenever it leaves the native charts, observation sets, and
amplitude unchanged. In particular the price is unchanged. -/
def MixedPrimaryCover.on_same_observations
    {L : MixedPhysicalSite κ idx n M} {U : MixedPhysicalWeight κ n M}
    (cover : MixedPrimaryCover L U) (next : MixedPhysicalSite κ idx n M)
    (charts : next.chart = L.chart) (obs : next.obs = L.obs) (amplitude : next.amplitude = L.amplitude) :
    MixedPrimaryCover next U where
  source := cover.source
  body := cover.body
  primary := cover.primary
  closed := by
    rw [charts]
    exact cover.closed
  realBody := by
    rw [charts]
    exact cover.realBody
  imagBody := by
    rw [charts]
    exact cover.imagBody
  label := cover.label
  countRate := cover.countRate
  loss := cover.loss
  count := by
    rw [obs, charts, amplitude]
    exact cover.count

/-- The original and the added registers may have different exponents.
A mode at any intermediate exponent pays the same gain. The lower
determinant estimate itself implies strict positivity. -/
theorem MixedPhysicalSite.local_return_band
    (L : MixedPhysicalSite κ idx n M) (r : ℕ) (det : ℝ≥0) {p Δ : ℝ}
    (kind : blockExponent r ≤ p ∧ p ≤ L.exponent)
    (floor : L.amplitude ^ (physicalFeedbackMargin r / 4) ≤ (det : ℝ) * Δ) :
    let w := L.amplitude ^ p
    L.δ ≤ w ∧ w ≤ 1 ∧ 0 < Δ ∧ L.δ ^ (1/2 : ℝ) ≤ (det : ℝ) * Δ ∧
      w / (Real.sqrt w * Δ) ≤ (det : ℝ) * L.amplitude ^ (physicalFeedbackGain r) := by
  intro w
  have pos : 0 < Δ := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos L.positive _).trans_le floor) det.property
  have margin : physicalFeedbackMargin r ≤ blockExponent r / 2 := by
    unfold physicalFeedbackMargin
    linarith only [blockExponent_pos r]
  have gain : physicalFeedbackGain r ≤ p / 2 - physicalFeedbackMargin r / 4 := by
    unfold physicalFeedbackGain
    linarith only [margin, kind.1]
  have half : physicalFeedbackMargin r / 4 ≤ L.exponent * (1/2) := by
    linarith only [margin, physicalFeedbackMargin_pos r, kind.1, kind.2]
  refine ⟨Real.rpow_le_rpow_of_exponent_ge L.positive L.small kind.2,
    Real.rpow_le_one L.positive.le L.small ((blockExponent_pos r).le.trans kind.1), pos, ?_, ?_⟩
  · change (L.amplitude ^ L.exponent) ^ (1/2 : ℝ) ≤ _
    rw [← Real.rpow_mul L.positive.le]
    exact (Real.rpow_le_rpow_of_exponent_ge L.positive L.small half).trans floor
  · have root : Real.sqrt w = L.amplitude ^ (p/2) := by
      unfold w
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul L.positive.le]
      congr 1 <;> ring
    rw [root]
    exact integerReturn_slow_gain L.positive L.small pos floor gain

/-- Fix the atlas multiplicity and the fourth gain before choosing a
failure state or its two primary registers. -/
def mixedFourthLocalRates (I : Type*) [Fintype I] (r : ℕ)
    (source det : ℝ≥0) (loss : ℝ) : MixedStageRates where
  cut := Fintype.card I
  seed := source
  determinant := det
  cutLoss := 0
  seedLoss := loss
  gap := physicalFeedbackGain r
  meanMovement := 0
  meanError := 0

namespace RegisteredGridSpectrum

variable [DecidableEq idx]
  (site : MixedPhysicalSite κ idx n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
  {U V Z W C V' Z' : MixedPhysicalWeight κ n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V' Z' 2 idx)
  (shape : idx → (κ →₀ ℤ) → MixedIntegerWord κ idx S F n q)
  (R : MixedInverseRates) (r m : ℕ) (source det : ℝ≥0) (loss : ℝ)
  (first : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
  (extra : MixedPrimaryCover (site.withMaterialPhases phase wave) W)

/-- At the fourth return, the previous grid has already paid the joint
old alphabet. The new primary cover pays the only additional letters.
The cubic cross term is charged through its certified source. -/
theorem mixed_fourth_modes_of_local_price
    (cross : (site.withMaterialPhases phase wave).uses C
      ((site.withMaterialPhases phase wave).forcing U W U 1))
    (second : V'.hasLetterOrder 2 ∧ ∀ x,
      V'.occupiedLetters {x} ⊆ V.occupiedLetters {x} ∪ W.occupiedLetters {x})
    (third : Z'.hasLetterOrder 3 ∧ ∀ x,
      Z'.occupiedLetters {x} ⊆ Z.occupiedLetters {x} ∪ C.occupiedLetters {x})
    (prior : ∀ x, ((occupiedFeedbackPalette U V Z 2 {x}).card : ℝ) ≤
      (first.countRate : ℝ) * site.amplitude ^ (-(first.loss : ℝ)))
    (price : mixedModeFitsFour (q:=q) j dual basis site R (mixedFourthLocalRates idx r source det loss)
      m (nativeGridFeedbackDepth n r) 2 ((first.countRate : ℝ) + extra.countRate)
      (max (first.loss : ℝ) (extra.loss : ℝ)))
    (small : (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis
      R m (nativeGridFeedbackDepth n r)).1 *
        ((det : ℝ) * site.amplitude ^ physicalFeedbackGain r) ≤ 1) :
    let L := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let raw := mixedGridWord L G.labels G.origin shape
    let mask := fun (a : Fin G.count) y =>
      G.partition (mixedGridCell G.labels a) ((L.chart (raw a).source).symm y)
    let data := localReturnData j dual basis site phase wave G shape R m depth
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j dual basis (raw a).blank (L.chart (raw a).source)
      L.G L.slope L.amplitude (m+3+depth)) →
    (∀ a, keep a → MixedWordNativeSource j (raw a) L U V' Z' 2 (m+3+depth) (mask a)) →
    (∀ a, keep a → G.body (mixedGridCell G.labels a) ⊆ (raw a).domain) →
    (∀ a, keep a → (L.chart (raw a).source).symm '' (raw a).outerBody ⊆ L.window (raw a).source) →
    (∀ a, keep a → blockExponent r ≤ (raw a).exponent ∧ (raw a).exponent ≤ L.exponent) →
    (∀ a, keep a → L.amplitude ^ (physicalFeedbackMargin r / 4) ≤
      (det : ℝ) * (raw a).determinant) →
    (∀ a, keep a → (raw a).seed ≤ (source : ℝ) * L.amplitude ^ (-loss) *
      L.δ ^ (-3 * ((2 : Fin 3).val : ℝ) / 2)) →
    (∀ a, keep a → G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P) ∧
    quarticModeBill L 3 m data keep := by
  intro L depth raw mask data keep blank slow inside inWindow kind floor seed
  let c := mixedFourthLocalRates idx r source det loss
  let rate := first.countRate + extra.countRate
  let spent := max first.loss extra.loss
  have maximum : (spent : ℝ) = max (first.loss : ℝ) (extra.loss : ℝ) := by
    unfold spent
    rcases le_total first.loss extra.loss with h | h
    · rw [max_eq_right h, max_eq_right (show (first.loss : ℝ) ≤ (extra.loss : ℝ) from h)]
    · rw [max_eq_left h, max_eq_left (show (extra.loss : ℝ) ≤ (first.loss : ℝ) from h)]
  have bought : mixedModeFitsFour (q:=q) j dual basis site R c m depth 2 rate spent := by
    unfold rate
    rw [NNReal.coe_add, maximum]
    exact price
  have letters (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ site.obs b) :
      ((occupiedFeedbackPalette U V' Z' 2 {(site.chart b).symm z}).card : ℝ) ≤
        (rate : ℝ) * site.amplitude ^ (-(spent : ℝ)) := by
    unfold rate
    rw [NNReal.coe_add, maximum]
    exact mixed_fourth_return_price first extra cross second.2 third.2 prior b z hz
  have cuts : (Fintype.card idx : ℝ) ≤ (c.cut : ℝ) * site.amplitude ^ (-c.cutLoss) := by
    simp only [c, mixedFourthLocalRates, NNReal.coe_natCast, neg_zero, Real.rpow_zero,
      mul_one, le_refl]
  obtain ⟨entries, bill⟩ := mixed_modes_of_local_price j dual basis site phase wave G shape
    R c m depth first.hasLetterOrder (fun _ => second.1) (fun _ => third.1)
    rate spent bought (nativeGridFeedbackDepth_spec n r).2 small letters cuts
    blank slow inside inWindow (fun a ha => L.local_return_band r det (kind a ha) (floor a ha)) seed
  refine ⟨?_, bill⟩
  intro a ha
  obtain ⟨read, P, ready, _, _⟩ := entries a ha
  exact ⟨read, P, ready⟩

/-- Use the same estimate when the full return price is available. -/
theorem mixed_fourth_modes_of_covers
    (cross : (site.withMaterialPhases phase wave).uses C
      ((site.withMaterialPhases phase wave).forcing U W U 1))
    (second : V'.hasLetterOrder 2 ∧ ∀ x,
      V'.occupiedLetters {x} ⊆ V.occupiedLetters {x} ∪ W.occupiedLetters {x})
    (third : Z'.hasLetterOrder 3 ∧ ∀ x,
      Z'.occupiedLetters {x} ⊆ Z.occupiedLetters {x} ∪ C.occupiedLetters {x})
    (prior : ∀ x, ((occupiedFeedbackPalette U V Z 2 {x}).card : ℝ) ≤
      (first.countRate : ℝ) * site.amplitude ^ (-(first.loss : ℝ)))
    (price : mixedReturnFitsFour (q:=q) j dual basis site R (mixedFourthLocalRates idx r source det loss)
      m (nativeGridFeedbackDepth n r) 2 ((first.countRate : ℝ) + extra.countRate)
      (max (first.loss : ℝ) (extra.loss : ℝ)))
    (small : (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis
      R m (nativeGridFeedbackDepth n r)).1 *
        ((det : ℝ) * site.amplitude ^ physicalFeedbackGain r) ≤ 1) :
    let L := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let raw := mixedGridWord L G.labels G.origin shape
    let mask := fun (a : Fin G.count) y =>
      G.partition (mixedGridCell G.labels a) ((L.chart (raw a).source).symm y)
    let data := localReturnData j dual basis site phase wave G shape R m depth
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j dual basis (raw a).blank (L.chart (raw a).source)
      L.G L.slope L.amplitude (m+3+depth)) →
    (∀ a, keep a → MixedWordNativeSource j (raw a) L U V' Z' 2 (m+3+depth) (mask a)) →
    (∀ a, keep a → G.body (mixedGridCell G.labels a) ⊆ (raw a).domain) →
    (∀ a, keep a → (L.chart (raw a).source).symm '' (raw a).outerBody ⊆ L.window (raw a).source) →
    (∀ a, keep a → blockExponent r ≤ (raw a).exponent ∧ (raw a).exponent ≤ L.exponent) →
    (∀ a, keep a → L.amplitude ^ (physicalFeedbackMargin r / 4) ≤
      (det : ℝ) * (raw a).determinant) →
    (∀ a, keep a → (raw a).seed ≤ (source : ℝ) * L.amplitude ^ (-loss) *
      L.δ ^ (-3 * ((2 : Fin 3).val : ℝ) / 2)) →
    (∀ a, keep a → G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P) ∧
    quarticModeBill L 3 m data keep :=
  mixed_fourth_modes_of_local_price j dual basis site phase wave G shape
    R r m source det loss first extra cross second third prior (mixedReturnFitsFour.modes j dual basis price) small

end RegisteredGridSpectrum

/-- Fix the fourth return entry on the installed atlas before choosing
the failure state, the phases, either register, or any of the retained
labels. The cost of the separately purchased terminal mean is absent. -/
theorem exists_mixed_fourth_local_modes [DecidableEq idx]
    (ag : BufferedScalarAtlas idx n M) (windows : MixedPriceGeometry ag)
    (R : MixedInverseRates) (r m : ℕ) (source det : ℝ≥0) (loss : ℝ)
    (count₁ count₂ loss₁ loss₂ : ℝ≥0)
    (reserve : 4 * max (loss₁ : ℝ) (loss₂ : ℝ) + loss ≤ 1/160) :
    ∃ entry : ℝ, 0 < entry ∧ entry < 1 ∧
    ∀ (site : MixedPhysicalSite κ idx n M), site.atlas = ag → site.window = windows.window →
      site.amplitude ≤ entry →
    ∀ (phase : κ → M → ℝ) (wave : κ → ℝ)
      (U V Z W C V' Z' : MixedPhysicalWeight κ n M)
      (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V' Z' 2 idx)
      (shape : idx → (κ →₀ ℤ) → MixedIntegerWord κ idx S F n q)
      (first : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
      (extra : MixedPrimaryCover (site.withMaterialPhases phase wave) W),
    first.countRate ≤ count₁ → extra.countRate ≤ count₂ →
    first.loss ≤ loss₁ → extra.loss ≤ loss₂ →
    (site.withMaterialPhases phase wave).uses C
      ((site.withMaterialPhases phase wave).forcing U W U 1) →
    (V'.hasLetterOrder 2 ∧ ∀ x, V'.occupiedLetters {x} ⊆ V.occupiedLetters {x} ∪ W.occupiedLetters {x}) →
    (Z'.hasLetterOrder 3 ∧ ∀ x, Z'.occupiedLetters {x} ⊆ Z.occupiedLetters {x} ∪ C.occupiedLetters {x}) →
    (∀ x, ((occupiedFeedbackPalette U V Z 2 {x}).card : ℝ) ≤
      (first.countRate : ℝ) * site.amplitude ^ (-(first.loss : ℝ))) →
    let L := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let raw := mixedGridWord L G.labels G.origin shape
    let mask := fun (a : Fin G.count) y =>
      G.partition (mixedGridCell G.labels a) ((L.chart (raw a).source).symm y)
    let data := RegisteredGridSpectrum.localReturnData j dual basis site phase wave G shape R m depth
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j dual basis (raw a).blank (L.chart (raw a).source)
      L.G L.slope L.amplitude (m+3+depth)) →
    (∀ a, keep a → MixedWordNativeSource j (raw a) L U V' Z' 2 (m+3+depth) (mask a)) →
    (∀ a, keep a → G.body (mixedGridCell G.labels a) ⊆ (raw a).domain) →
    (∀ a, keep a → (L.chart (raw a).source).symm '' (raw a).outerBody ⊆ L.window (raw a).source) →
    (∀ a, keep a → blockExponent r ≤ (raw a).exponent ∧ (raw a).exponent ≤ L.exponent) →
    (∀ a, keep a → L.amplitude ^ (physicalFeedbackMargin r / 4) ≤
      (det : ℝ) * (raw a).determinant) →
    (∀ a, keep a → (raw a).seed ≤ (source : ℝ) * L.amplitude ^ (-loss) *
      L.δ ^ (-3 * ((2 : Fin 3).val : ℝ) / 2)) →
    (∀ a, keep a → G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P) ∧
    quarticModeBill L 3 m data keep := by
  let c := mixedFourthLocalRates idx r source det loss
  have fit : c.cutLoss + 4 * max (loss₁ : ℝ) (loss₂ : ℝ) + c.seedLoss ≤ 1/160 := by
    simpa only [c, mixedFourthLocalRates, zero_add] using reserve
  obtain ⟨entry, pos, tiny, sold⟩ := exists_mixed_fourth_mode_entry (κ:=κ) (q:=q)
    j dual basis ag windows R c m (nativeGridFeedbackDepth n r) count₁ count₂ loss₁ loss₂
    (nativeGridFeedbackDepth_spec n r).2 fit
  refine ⟨entry, pos, tiny, ?_⟩
  intro site atlas window early phase wave U V Z W C V' Z' G shape first extra
    countU countW lossU lossW cross second third prior
  obtain ⟨price, small⟩ := sold site atlas window early first.countRate extra.countRate
    first.loss extra.loss countU countW lossU lossW
  exact RegisteredGridSpectrum.mixed_fourth_modes_of_local_price j dual basis site phase wave G shape
    R r m source det loss first extra cross second third prior price small

#print axioms MixedPhysicalWeight.order_and_letters_of_sum
#print axioms MixedPrimaryCover.hasSecondOrder
#print axioms MixedPhysicalSite.local_return_mode
#print axioms RegisteredGridSpectrum.local_return_geometry
#print axioms RegisteredGridSpectrum.local_return_entry
#print axioms RegisteredGridSpectrum.mixed_modes_of_local_price
#print axioms RegisteredGridSpectrum.mixed_modes_of_local_letters
#print axioms MixedPrimaryCover.on_same_observations
#print axioms MixedPhysicalSite.local_return_band
#print axioms RegisteredGridSpectrum.mixed_fourth_modes_of_local_price
#print axioms RegisteredGridSpectrum.mixed_fourth_modes_of_covers
#print axioms exists_mixed_fourth_local_modes

end CriticalEmbedding.Convergence
end
