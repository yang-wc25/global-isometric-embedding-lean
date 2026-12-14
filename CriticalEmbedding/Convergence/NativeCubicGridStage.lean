import CriticalEmbedding.Convergence.NativeHarmonicGridStage

/-!
# A cubic component on the actual quadratic output

The signed quadratic labels determine the zero cubic mean. On mixed
entries, the two measured velocity windows are evaluated inside the
actual mask and feed the selected cubic solve. The pure branch has
no need for an auxiliary mixed word.
-/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

namespace RegisteredGridSpectrum

set_option quotPrecheck false

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype J] [DecidableEq J] [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
  [DecidableEq Cut]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)
local notation "X" => E n
local notation "Word" => MixedIntegerWord κ «ι» S F n q
variable {U : MixedPhysicalWeight κ n M} (site : MixedPhysicalSite κ «ι» n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)
local notation "live" => site.withMaterialPhases phase wave
variable {Cells : Type*} [Fintype Cells]
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
  (second : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U U U 0 Cells)
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U second.output U 1 Cut)
local notation "cell" => mixedGridCell G.labels
local notation "maskAt" => (fun (a : Fin G.count) (y : X) ↦ G.partition (cell a) (((live).chart (G.origin (cell a))).symm y))
local notation "grade₀" => quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 1
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "orderₛ" => (quarticFeedbackSourceOrder m₀ depthₛ 1)
local notation "ratesₛ" => (fun t : Fin 3 ↦ (rawRates t).buffered)
local notation "windowsₛ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "pricesₛ" => (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
local notation "countₛ" => (nativeGridCountRate «ι» n)
local notation "parsₛ" => (pricedGridParameters (κ:=κ) (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates cost)
local notation "tauₛ" => ((parsₛ).β+(parsₛ).η)
local notation "bookₛ" => (prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m₀ depthₛ ratesₛ pricesₛ countₛ)
local notation "ratesAtₛ" => (prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis r m₀ depthₛ ratesₛ pricesₛ countₛ parsₛ)

local notation "earlyₛ" => (earlyMixedWeightPrices (κ:=κ) (q:=q) j β basis site.atlas windowsₛ
  m₀ depthₛ ratesₛ ratesAtₛ cost.primaryCount.coefficient)
local notation "offerₛ" => (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis (ratesₛ 1) grade₀ depthₛ ((pricesₛ).det 1))

private theorem harmonic_mean_of_no_summands {k : ℕ} (terms : Fin k → QuarticMeanField n M)
    (empty : k = 0) : (finiteNormalMean Finset.univ terms).field = 0 := by
  subst k
  simp [finiteNormalMean]

/-- The domain, original grid samples and both allowable exponents of
each mixed word. The same geometry is used in every point table. -/
abbrev NativeCubicContact (geometry : Cut → (κ →₀ ℤ) → Word) : Prop :=
  ∀ a : Fin G.count, 2 ≤ (mixedGridLabel G.labels a).support.card →
    let W := mixedGridWord (live) G.labels G.origin geometry a
    (ratesₛ 1).words j β basis ({W.blank with seed := 1} : Word)
      (site.chart (G.origin (cell a))) site.G site.slope site.amplitude orderₛ ∧
    W.domain ∩ tsupport (maskAt a) ⊆ W.outerBody ∧ G.body (cell a) ⊆ W.domain ∧
    (site.chart (G.origin (cell a))).symm '' W.outerBody ⊆ site.window (G.origin (cell a)) ∧
    (W.exponent = blockExponent r ∨ W.exponent = blockExponent r+2*(parsₛ).β) ∧
    site.amplitude^(parsₛ).detLoss ≤ (cost.buffered.det 1:ℝ)*W.determinant ∧
    W.samples = G.body (cell a)

/-- The two actual jets remain attached to their assembled carrier.
If all terms are pure there is no need to choose any mixed geometry. -/
abbrev NativeCubicVelocity
    (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U second.output U 1 Cut) : Prop :=
  ((∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) ∨
   ∃ geometry : Cut → (κ →₀ ℤ) → Word,
  ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
    let base := mixedGridWord (live) A.spectrum.labels A.spectrum.origin geometry a
    let mask := fun y : X ↦ A.spectrum.partition (mixedGridCell A.spectrum.labels a)
      ((site.chart base.source).symm y)
    let D₀ := base.prepaidMaterialCell j (live) U second.output U 1 mask orderₛ
      ((pricesₛ).mask 1) ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ
    let T := WeightCarrierTable.integer A.output.weight A.output.label ((live).phase D₀.source) ((live).wavelength D₀.source)
    tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
    ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed*(offerₛ).2.value site.amplitude site.δ 0 1 ∧
      ∀ N ≤ grade₀+2, ∀ v : {t : ℝ // 0 < t},
        let fee := (max 1 ((v:ℝ)/Real.sqrt (site.amplitude^D₀.exponent)))^N*f
        let e := site.chart D₀.source
        ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
        ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee)

/-- Retain the original single-word witnesses, including their
frequencies, and the two mixed velocity prices of this same output. -/
abbrev NativeCubicStageResult
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M) : Prop :=
  ∃ A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U second.output U 1 Cut,
    A.spectrum = G ∧ A.mean.count = 0 ∧ A.output.weight.mean = 0 ∧ A.output.hasLetterOrder ((1 : Fin 3).val+2) ∧
    (∀ windows : Cut → Set M, (∀ t, tsupport (G.partition t) ⊆ windows t) →
      (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
        tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windows (cell a)) →
      A.output.carriedByRooms windows G.palette) ∧
    ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
        tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ closure
          (localSourceSet (U:=U) (V:=second.output) (Z:=U) (i:=1) site phase wave G a)) →
      (live).uses A.output ((live).forcing U second.output U 1)) ∧
    ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 → ∀ b z, z ∈ site.obs b →
      NativePacketBound (site.chart b) z (grade₀+2) site.δ (p a).imagField (harm.packetValue b z a)) →
      Nonempty (A.output.Native site.chart site.obs (grade₀+2) site.δ)) ∧
    (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ t : Fin G.count, mixedGridCell A.spectrum.labels a = cell t ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels t ∧
        A.modes a = p t ∧ A.data.wavelength a = harm.wavelength t) ∧
    NativeCubicVelocity (q:=q) j β basis site phase wave r m₀ rawRates cost second A

private theorem native_cubic_point_tables
    (geometry : Cut → (κ →₀ ℤ) → Word)
    (bought : NativeCubicContact (q:=q) j β basis site phase wave r m₀ rawRates cost second G geometry)
    (o : «ι» → X) (b : {t : ℝ // 0 < t}) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody site.atlas site.center site.scale o b (G.origin t) (index t))
    (maskOn : ∀ t, (G.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o b (G.origin t) (index t))
    (size : (b:ℝ) ≤ 1)
    (fits : ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r+2*(parsₛ).β) → Real.sqrt (site.amplitude^y) ≤ b)
    (primary : ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r+2*(parsₛ).β) →
      ∀ a z, z ∈ site.obs a →
      let w : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (live).observedVelocityWindow U a orderₛ w ((bookₛ).2 0) tauₛ 0 z)
    (returned : ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r+2*(parsₛ).β) →
      ∀ a z, z ∈ site.obs a →
      let w : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (live).observedVelocityWindow second.output a orderₛ w ((bookₛ).2 1) tauₛ 1 z) :
    let W := mixedGridWord (live) G.labels G.origin geometry
    ∀ a : Fin G.count, 2 ≤ (mixedGridLabel G.labels a).support.card →
    ∀ z : X, z ∈ (W a).samples ∩ tsupport (maskAt a) →
      Nonempty (MixedCellPointTables (W a) (live) U second.output U 1 orderₛ (maskAt a)
        ((pricesₛ).mask 1) ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ z) := by
  intro W a ha z hz
  have shape := (bought a ha).1
  have band := (bought a ha).2.2.2.2.1
  have samples : (W a).samples = G.body (cell a) := (bought a ha).2.2.2.2.2.2
  have inBody : z ∈ physicalGridSourceBody site.atlas site.center site.scale o b (G.origin (cell a))
      (index (cell a)) := by
    rw [← body,← samples]
    exact hz.1
  have seen := (physicalGridSourceBody_spec site.atlas site.center site.scale o b
    (G.origin (cell a)) (index (cell a)) site.smallScale).2.1 inBody
  have native : maskAt a = physicalGridMask site.atlas site.center site.scale o b
      (G.origin (cell a)) (index (cell a)) ∘ ((site.chart (G.origin (cell a))).symm : X → M) := by
    funext y
    exact congrFun (maskOn (cell a)) ((site.chart (G.origin (cell a))).symm y)
  rw [native]
  exact (W a).observedGridPointTable (live) o b (index (cell a)) orderₛ size (fits _ band)
    shape.openDomain shape.inChart z (shape.sample hz.1) inBody U second.output U 1
    ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ (primary _ band _ z seen)
    (fun _ ↦ returned _ band _ z seen) (by simp)

/-- The selected second weight occurs unchanged in the cubic forcing,
the primary and return windows, and the zero-mean computation. -/
theorem native_cubic_grid_stage
    (zero : U.weight.mean = 0)
    (move : (cost.meanMovement 1:ℝ) ≤ 3) (last : (cost.meanError 1:ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a))
    (one : quarticModeBill (live) (1 : Fin 3).succ grade₀ harm (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (cover : MixedPrimaryCover (live) U)
    (source : (live).uses second.output ((live).forcing U U U 0) ∨ roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tauₛ)
    {cap u : ℝ} (hu : u ≤ 1)
    (paid : ∀ coeff gain : ℝ, coeff ≤ cap → 1/40 ≤ gain → coeff*site.amplitude^gain ≤ u)
    (budget : (∑ a, ((earlyₛ a).1^2 + (earlyₛ a).2^2)) ≤ cap)
    (width : site.exponent = blockExponent r+2*(parsₛ).β)
    (fraction : {t : ℝ // 0 < t})
    (small : site.amplitude ≤ pricedGridAmplitudeCap (κ:=κ) (q:=q) j β basis site.atlas windowsₛ
      r m₀ rawRates cost fraction)
    (o : «ι» → X) (b : {t : ℝ // 0 < t}) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody site.atlas site.center site.scale o b (G.origin t) (index t))
    (maskOn : ∀ t, (G.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o b (G.origin t) (index t))
    (size : (b:ℝ) ≤ 1)
    (fits : ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r+2*(parsₛ).β) → Real.sqrt (site.amplitude^y) ≤ b)
    (primary : ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r+2*(parsₛ).β) →
      ∀ a z, z ∈ site.obs a →
      let w : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (live).observedVelocityWindow U a orderₛ w ((bookₛ).2 0) tauₛ 0 z)
    (returned : ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r+2*(parsₛ).β) →
      ∀ a z, z ∈ site.obs a →
      let w : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (live).observedVelocityWindow second.output a orderₛ w ((bookₛ).2 1) tauₛ 1 z)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n) :
    let label := mixedGridLabel G.labels
    let selected := fun a : Fin G.count ↦ 2 ≤ (label a).support.card
    ((∀ a, (label a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (κ →₀ ℤ) → Word,
        NativeCubicContact (q:=q) j β basis site phase wave r m₀ rawRates cost second G geometry) →
    NativeCubicStageResult (q:=q) j β basis site phase wave r m₀ rawRates cost second G harm p := by
  intro label selected split
  obtain ⟨mean,empty,_,_⟩ := second.exists_zero_cubic_mean cover zero
  have noMean (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost
      U second.output U 1 Cut) (same : A.mean = mean) :
      A.mean.count = 0 ∧ A.output.weight.mean = 0 := by
    have noTerms : A.mean.count = 0 := by rw [same, empty]
    exact ⟨noTerms,harmonic_mean_of_no_summands A.mean.summands noTerms⟩
  rcases split with pure | ⟨geometry,bought⟩
  · obtain ⟨A,same,matched,order,rooms,uses,native,fields,alone⟩ :=
      native_harmonic_stage (q:=q) (U:=U) (V:=second.output) (Z:=U) (i:=1)
        j β basis site phase wave G r m₀ rawRates cost mean
        move last harm p single one pure
    exact ⟨A,same,(noMean A matched).1,(noMean A matched).2,order,rooms,uses,native,fields,Or.inl alone⟩
  · have points := native_cubic_point_tables (q:=q) j β basis site phase wave r m₀ rawRates cost second G geometry bought
      o b index body maskOn size fits primary returned
    obtain ⟨A,same,matched,order,rooms,uses,native,fields,velocity⟩ :=
      exists_prepaid_split_stage (q:=q) (U:=U) (V:=second.output) (Z:=U) (i:=1)
        j β basis site phase wave G geometry
        r m₀ rawRates cost mean move last harm p single one cover
        (source.imp (fun h ↦ ⟨fun _ ↦ h, by simp⟩) id)
        many loss hu paid budget width fraction small overlap
        (fun a ha ↦ (bought a ha).1)
        (fun a ha ↦ (bought a ha).2.1)
        points
        (fun a ha ↦ (bought a ha).2.2.1)
        (fun a ha ↦ (bought a ha).2.2.2.1)
        (fun a ha ↦ (bought a ha).2.2.2.2.1)
        (fun a ha ↦ (bought a ha).2.2.2.2.2.1)
    exact ⟨A,same,(noMean A matched).1,(noMean A matched).2,order,rooms,uses,native,fields,
      Or.inr ⟨geometry,velocity⟩⟩

#print axioms native_cubic_grid_stage

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
