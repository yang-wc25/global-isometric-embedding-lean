import CriticalEmbedding.Convergence.PhysicalMixedWeightAssembly
import CriticalEmbedding.Convergence.PhysicalQuarticFeedbackOrders
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-! A successive physical quartic in chart-dependent material phases. The
same finite positions, their two quadratures and their exact incoming
stress rows are retained when the next weight is formed. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
set_option synthInstance.maxHeartbeats 120000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance pmqcDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pmqcDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance pmqcChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pmqcChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
local notation "Word" => MixedIntegerWord κ «ι» S F n q
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Row" => κ →₀ ℤ

/-- Numerical raw geometric bounds for the inverse, prior to any label
choice, wavelength, determinant or source. -/
structure MixedInverseRates where
  phase : ℝ≥0
  phaseJet : ℝ≥0
  shapeJet : ℝ≥0
  kernel : ℝ≥0
  rightInverse : ℝ≥0
  frame : ℝ≥0
  strength : ℝ≥0
  immersion : {r : ℝ // 0 < r}
  position : ℝ≥0

variable [Fintype J] [DecidableEq J]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

abbrev MixedInverseRates.words (R : MixedInverseRates) («D» : Word) (e : OpenPartialHomeomorph M X)
    (G : M → Y) (μ h : ℝ) (N : ℕ) := «D».Raw j β basis e G μ h R.phase R.phaseJet R.shapeJet R.kernel
  R.rightInverse R.frame R.strength R.immersion R.position N

/-- This pair is elected from the actual integer inverse at unit source.
It does not read the physical atlas, the state or the number of words. -/
def mixedUnitFees [T2Space M] (R : MixedInverseRates) (m L : ℕ) : ℝ × ℝ :=
  let buy := exists_mixedWord_supplier (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m L
    R.phase R.phaseJet R.shapeJet R.kernel R.rightInverse R.frame R.strength R.immersion R.position
    R.phase.2 R.phaseJet.2 R.shapeJet.2 R.kernel.2 R.rightInverse.2 R.frame.2 R.strength.2 R.immersion.2 R.position.2
  (buy.choose,buy.choose_spec.choose)

theorem mixedUnitFees_spec [T2Space M] (R : MixedInverseRates) (m L : ℕ) :
    let P := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m L
    1 ≤ P.1 ∧ 0 ≤ P.2 ∧ ∀ («D» : Word) (e : OpenPartialHomeomorph M X)
      (he : e ∈ maximalAtlas IM ∞ M) (G : M → Y), ContMDiff IM IY ∞ G →
      ∀ μ h, μ ≠ 0 → 0 < h → 0 < «D».determinant → h^«D».exponent ≤ 1 →
      R.words j β basis «D» e G μ h (m+3+L) → «D».sourcePlaced j e G m L μ h P.1 P.2 := by
  let buy := exists_mixedWord_supplier (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m L
    R.phase R.phaseJet R.shapeJet R.kernel R.rightInverse R.frame R.strength R.immersion R.position
    R.phase.2 R.phaseJet.2 R.shapeJet.2 R.kernel.2 R.rightInverse.2 R.frame.2 R.strength.2 R.immersion.2 R.position.2
  exact buy.choose_spec.choose_spec

/-- A single material character is read in the native coordinates of
the current observer; the underlying positions and integer labels do
not change with the observer. -/
structure MixedPhysicalWeight (κ : Type*) (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] where
  weight : QuarticWeight n M
  label : Fin weight.count → κ →₀ ℤ

local notation "Weight" => MixedPhysicalWeight κ n M

def MixedPhysicalWeight.carriers (U : Weight) (φ : κ → X → ℝ) («λ₀» : κ → ℝ) :=
  LiftedWeightCarriers.integer U.weight U.label φ «λ₀»

def mixedChartSelection (T : SymmetricTensorSection (I := IM) (M := M)) (U V Z : Weight)
    (φ : «ι» → κ → X → ℝ) («λ₀» : «ι» → κ → ℝ) : Fin 3 → SelectedMeanForcing n M «ι»
  | 0 => .second T U.weight (fun b ↦ WeightCarrierTable.integer U.weight U.label (φ b) («λ₀» b))
  | 1 => .third U.weight V.weight (fun b ↦ WeightCarrierTable.integer U.weight U.label (φ b) («λ₀» b))
      (fun b ↦ WeightCarrierTable.integer V.weight V.label (φ b) («λ₀» b))
  | 2 => .fourth U.weight V.weight Z.weight (fun b ↦ WeightCarrierTable.integer U.weight U.label (φ b) («λ₀» b))
      (fun b ↦ WeightCarrierTable.integer V.weight V.label (φ b) («λ₀» b))
      (fun b ↦ WeightCarrierTable.integer Z.weight Z.label (φ b) («λ₀» b))

theorem mixedChartSelection_tensor (T : SymmetricTensorSection (I := IM) (M := M)) (U V Z : Weight)
    (φ : «ι» → κ → X → ℝ) («λ₀» : «ι» → κ → ℝ) (i : Fin 3) :
    (mixedChartSelection T U V Z φ «λ₀» i).tensor = mixedLowerForcing T U.weight V.weight Z.weight i := by
  fin_cases i <;> rfl

/-- The two quadratures paid by the actual observer. No estimate of
a demodulated slow amplitude is inferred from these oscillatory bounds. -/
structure MixedPhysicalWeight.Native (U : Weight) (chart : «ι» → OpenPartialHomeomorph M X)
    (obs : «ι» → Set X) (grade : ℕ) (δ : ℝ) where
  meanPrice : «ι» → X → ℝ
  wordPrice : «ι» → X → Fin U.weight.count → ℝ
  mean : ∀ b z, z ∈ obs b → NativePacketBound (chart b) z grade δ U.weight.mean (meanPrice b z)
  both : ∀ b z, z ∈ obs b → ∀ a,
    NativePacketBound (chart b) z grade δ (U.weight.realField a) (wordPrice b z a) ∧
    NativePacketBound (chart b) z grade δ (U.weight.imagField a) (wordPrice b z a)

def MixedPhysicalWeight.Native.lower {U : Weight} {chart : «ι» → OpenPartialHomeomorph M X}
    {obs : «ι» → Set X} {N d : ℕ} {δ : ℝ} (v : U.Native chart obs N δ) (hd : d ≤ N) :
    U.Native chart obs d δ where
  meanPrice := v.meanPrice
  wordPrice := v.wordPrice
  mean := fun b z hz ↦ (v.mean b z hz).lower_order hd
  both := fun b z hz a ↦ ⟨(v.both b z hz a).1.lower_order hd,(v.both b z hz a).2.lower_order hd⟩

/-- Folded tests of the two initial covectors, with the actual Jacobians
in both slots. This is the identity of the physical source of each word. -/
def MixedIntegerWord.reads («D» : Word) (e ob : OpenPartialHomeomorph M X) (mask : X → ℝ)
    (source : X → X → X → (Row →₀ ℝ) × (Row →₀ ℝ)) : Prop :=
  ∀ y ∈ «D».domain, e.symm y ∈ ob.source → ∀ a b : X,
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let f := fun u v ↦ foldedIntegerSource (source (fderiv ℝ R y u) (fderiv ℝ R y v) (R y)) «D».label
    integerReturnPrincipal j «D».forcing a b y = (mask y : ℂ)*(f a b+f b a)/2

theorem MixedIntegerWord.reads_of_folded_rows («D» : Word) {U V Z : Weight} (e ob : OpenPartialHomeomorph M X)
    (φ : κ → X → ℝ) («λ₀» : κ → ℝ) (i : Fin 3) (mask : X → ℝ)
    (source : «D».forcing = quarticFoldedSourceRows j (U.carriers φ «λ₀») (V.carriers φ «λ₀») (Z.carriers φ «λ₀»)
      e ob «D».label i mask) :
    «D».reads j e ob mask (fun u v y ↦ integerQuarticForcingTable (U.carriers φ «λ₀») (V.carriers φ «λ₀»)
      (Z.carriers φ «λ₀») ob u v y i) := by
  intro y hy inside u v
  rw [source]
  exact quarticFoldedSourceRows_principal j _ _ _ e ob «D».label i mask y u v

/-- The support of either returned quadrature meets the first source
in every sufficiently small observation neighborhood, also at a boundary
where the value of that source vanishes. -/
theorem mixedReturn_uses_forcing {N : ℕ} (W : Fin N → Word) (chart : «ι» → OpenPartialHomeomorph M X)
    (b : «ι») (φ : κ → X → ℝ) («λ₀» : κ → ℝ) (P : QuarticMeanField n M) (modes : Fin N → QuarticModeField n M)
    (h : ℝ) (source : X → X → X → (Row →₀ ℝ) × (Row →₀ ℝ)) (mask : Fin N → X → ℝ)
    (domainIn : ∀ a, (W a).domain ⊆ (chart (W a).source).target)
    (bodyIn : ∀ a, (W a).body ⊆ (chart (W a).source).target)
    (realBody : ∀ a, tsupport (modes a).realField ⊆ (chart (W a).source).symm '' (W a).body)
    (imagBody : ∀ a, tsupport (modes a).imagField ⊆ (chart (W a).source).symm '' (W a).body)
    (reads : ∀ a, (W a).reads j (chart (W a).source) (chart b) (mask a) source)
    (O : Set X) (openO : IsOpen O) (inside : O ⊆ (chart b).target) :
    let U : Weight := ⟨QuarticWeight.fromComponents (fun a ↦ h^(W a).exponent) P modes,fun a ↦ (W a).label⟩
    PhysicalReturnUsesSource (U.carriers φ «λ₀») (chart b) O source := by
  intro U z hz a active
  right
  change (chart b).symm z ∈ tsupport (modes a).realField ∨
    (chart b).symm z ∈ tsupport (modes a).imagField at active
  have charged : (chart b).symm z ∈ (chart (W a).source).symm '' (W a).body :=
    active.elim (fun hr ↦ realBody a hr) (fun hi ↦ imagBody a hi)
  obtain ⟨y,hy,hit,hnear,nonzero⟩ := mixedWordBody_overlap (chart (W a).source) (chart b) openO (inside hz) hz
    (domainIn a) (W a).forcing (bodyIn a) charged
  refine ⟨chart b ((chart (W a).source).symm y),hnear,?_⟩
  by_contra none
  have vanish (u v : X) : foldedIntegerSource (source u v (chart b ((chart (W a).source).symm y))) (W a).label = 0 := by
    by_contra seen
    exact none ⟨u,v,(foldedIntegerSource_ne_zero_iff _ _).1 seen⟩
  have zero := integerReturnPrincipal_zero_at j (W a).forcing y (fun u v ↦ by
    rw [reads a y hy hit u v]
    simp only [Function.comp_apply,vanish,add_zero,mul_zero,zero_div])
  exact nonzero.elim (fun bad ↦ bad zero.1) (fun bad ↦ bad zero.2)

/-- Fix the chart normalization and the physical state once for the
three nonlinear weights. Each chart has its own reading of every
material phase of this one state. -/
structure MixedPhysicalSite (κ «ι» : Type*) (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] where
  atlas : BufferedScalarAtlas «ι» n M
  window : «ι» → Set M
  closed : ∀ b, IsClosed (window b)
  inside : ∀ b, window b ⊆ (atlas.chart b).source
  center : «ι» → E n
  scale : {r : ℝ // 0 < r}
  smallScale : (scale : ℝ) ≤ 1
  reference : M → E (criticalDim n)
  smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ reference
  demand : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M)
  slope : ℝ
  amplitude : ℝ
  exponent : ℝ
  slope_ne : slope ≠ 0
  slope_le : |slope| ≤ 1
  positive : 0 < amplitude
  small : amplitude ≤ 1
  exponent_nonneg : 0 ≤ exponent
  exponent_small : exponent ≤ 1/100
  phase : «ι» → κ → E n → ℝ
  wavelength : «ι» → κ → ℝ

local notation "Site" => MixedPhysicalSite κ «ι» n M
abbrev MixedPhysicalSite.chart (L : Site) := L.atlas.nativeCharts L.center L.scale
abbrev MixedPhysicalSite.obs (L : Site) := L.atlas.observationSet L.center L.scale
abbrev MixedPhysicalSite.δ (L : Site) := L.amplitude^L.exponent
abbrev MixedPhysicalSite.G (L : Site) := (L.scale:ℝ)⁻¹ • L.reference
abbrev MixedPhysicalSite.σ (L : Site) := (L.scale:ℝ)*L.slope
abbrev MixedPhysicalSite.transition [Fintype «ι»] (L : Site) (m : ℕ) :=
  L.atlas.integerPacketTransitionCost L.window L.closed L.inside m

def MixedPhysicalSite.forcing (L : Site) (U V Z : Weight) (i : Fin 3) (b : «ι») (u v y : X) :=
  integerQuarticForcingTable (U.carriers (L.phase b) (L.wavelength b)) (V.carriers (L.phase b) (L.wavelength b))
    (Z.carriers (L.phase b) (L.wavelength b)) (L.chart b) u v y i

def MixedPhysicalSite.uses (L : Site) (U : Weight)
    (f : «ι» → X → X → X → (Row →₀ ℝ) × (Row →₀ ℝ)) : Prop :=
  ∀ b (O : Set X), IsOpen O → O ⊆ (L.chart b).target →
    PhysicalReturnUsesSource (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) O (f b)

structure MixedPrimaryCover (L : Site) (U : Weight) where
  source : Fin U.weight.count → «ι»
  body : Fin U.weight.count → Set X
  primary : Fin U.weight.count → κ
  closed : ∀ a, IsClosed ((L.chart (source a)).symm '' body a)
  realBody : ∀ a, tsupport (U.weight.realField a) ⊆ (L.chart (source a)).symm '' body a
  imagBody : ∀ a, tsupport (U.weight.imagField a) ⊆ (L.chart (source a)).symm '' body a
  label : ∀ a, U.label a = Finsupp.single (primary a) 1 ∨ U.label a = Finsupp.single (primary a) (-1)
  countRate : ℝ≥0
  loss : ℝ≥0
  count : ∀ b z, z ∈ L.obs b →
    ((activeIntegerPacketModes L.chart source body b z).card:ℝ) ≤ (countRate:ℝ)*L.amplitude^(-(loss:ℝ))

/-- Positive rates payable by the cutoff family and the initial slow duals,
and the prefixed width gap paying for the inner returns. -/
structure MixedStageRates where
  cut : ℝ≥0
  seed : ℝ≥0
  determinant : ℝ≥0
  cutLoss : ℝ
  seedLoss : ℝ
  gap : ℝ
  meanMovement : ℝ≥0
  meanError : ℝ≥0

variable [Fintype «ι»] [T2Space M]

/-- Raw inputs for one weight. The last source estimate is at sqrt(w)
and order m+3+depth, before solving this weight. The two Fourier mean
errors and the scalar and tensor geometry can therefore have different
producers without assuming the global nonzero fields. -/
structure MixedStageInput (L : Site) (R : MixedInverseRates) (c : MixedStageRates)
    (m depth : ℕ) (U V Z : Weight) (i : Fin 3) (cover : MixedPrimaryCover L U) where
  count : ℕ
  words : Fin count → Word
  cut : Fin count → Cut
  unique : Injective (fun a ↦ (cut a,(words a).label))
  mask : Fin count → X → ℝ
  reads : ∀ b a, (words a).reads j (L.chart (words a).source) (L.chart b) (mask a) (L.forcing U V Z i b)
  geometry : ∀ a, R.words j β basis (words a) (L.chart (words a).source) L.G L.slope L.amplitude (m+3+depth)
  inWindow : ∀ a, (L.chart (words a).source).symm '' (words a).outerBody ⊆ L.window (words a).source
  band : ∀ a, let w := L.amplitude^(words a).exponent
    L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (words a).determinant ∧ L.δ^(1/2:ℝ) ≤ c.determinant*(words a).determinant ∧
      w/(Real.sqrt w*(words a).determinant) ≤ c.determinant*L.amplitude^c.gap
  depthGain : 3 ≤ c.gap*((depth+1:ℕ):ℝ)
  smallGain : (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth).1*
    ((c.determinant:ℝ)*L.amplitude^c.gap) ≤ 1
  reserve : c.cutLoss+((i.val+2:ℕ):ℝ)*cover.loss+c.seedLoss ≤ 1/40
  seedBound : ∀ a, (words a).seed ≤ (c.seed:ℝ)*L.amplitude^(-c.seedLoss)*L.δ^(-3*(i.val:ℝ)/2)
  cutCount : ∀ b z, z ∈ L.obs b →
    (((activeIntegerPacketModes L.chart (fun a ↦ (words a).source) (fun a ↦ (words a).body) b z).image cut).card:ℝ) ≤
      (c.cut:ℝ)*L.amplitude^(-c.cutLoss)
  meanCount : ℕ
  summands : Fin meanCount → QuarticMeanField n M
  meanValue : «ι» → X → ℝ
  meanError : «ι» → X → ℕ → ℝ
  meanPosition : ∀ b z, z ∈ L.obs b →
    meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘ ((L.chart b).symm : X → M)) z m L.δ ≤ meanValue b z
  meanBook : let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
    let «D» := mixedComponentData words j L.chart depth m L.slope L.amplitude fees.1 fees.2 (L.transition m) L.δ meanValue meanError
    FourierMeanErrorBounds (mixedChartSelection L.demand U V Z L.phase L.wavelength i)
      «D» L.chart L.obs L.G L.slope L.δ m Finset.univ summands
  meanMovement : ∀ b z, z ∈ L.obs b → (Real.sqrt L.amplitude)^(i.succ.val+1)*meanValue b z ≤
    c.meanMovement*(L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2))
  meanLast : ∀ b z, z ∈ L.obs b → ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.succ.val+1)*meanError b z k ≤
    c.meanError*L.amplitude^(2+1/8:ℝ)

def mixedChainPrices (L : Site) (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ)
    (degree : ℕ) (primaryRate : ℝ) : ℝ × ℝ :=
  let f := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  let B := (c.cut:ℝ)*(1+2*primaryRate)^degree*c.seed
  (c.meanMovement+mixedMovementPrice (L.transition m) c.determinant f.2 m depth*B,
    c.meanError+mixedLastPrice (L.transition m) f.1 c.determinant f.2 m depth*B)

private theorem mixed_source_word_jets {U : Weight} {p : WeightCarrierTable U.weight}
    (lift : LiftedWeightCarriers p Row) (P : Finset κ) (degree : ℕ) (e : OpenPartialHomeomorph M X) (O : Set X)
    (f : X → X → X → (Row →₀ ℝ) × (Row →₀ ℝ)) (uses : PhysicalReturnUsesSource lift e O f)
    (supported : ∀ z ∈ O, ∀ u v, IntegerTableOn P degree (f u v z)) :
    ∀ z ∈ O, ∀ u, IntegerVelocityWordsAt lift P degree e z u := by
  intro z hz u
  apply integerVelocityWords_of_closed_carriers lift P degree e z u
    (fun a ↦ tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a))
    (fun _ ↦ Set.subset_union_left) (fun _ ↦ Set.subset_union_right)
  intro a active
  rcases uses z hz a active with zero | ⟨w,hw,d,v,nonzero⟩
  · rw [zero]; exact integerPrimaryWords_zero_mem P degree
  · by_contra absent
    have opposite : -lift.label a ∉ integerPrimaryWords P degree := fun yes ↦ absent (by simpa using integerPrimaryWords_neg yes)
    obtain ⟨p₁,q₁⟩ := supported w hw d v _ absent
    obtain ⟨p₂,q₂⟩ := supported w hw d v _ opposite
    simp [p₁,p₂,q₁,q₂] at nonzero

/-- One realized quartic stage, with the two native quadratures, the source
of its active characters, and the prices of the same output weight. -/
structure PaidQuarticStage (L : Site) (m : ℕ) (U V Z : Weight) (i : Fin 3) (price : ℝ × ℝ) where
  output : Weight
  native : output.Native L.chart L.obs (m+2) L.δ
  usesSource : L.uses output (L.forcing U V Z i)
  weightPrices : (1 ≤ i.val → L.uses V (L.forcing U U U 0)) →
    (2 ≤ i.val → L.uses Z (L.forcing U V U 1)) →
    ∀ b z, z ∈ L.obs b → Nonempty (QuarticWeightPrices i.succ
      (mixedLowerForcing L.demand U.weight V.weight Z.weight i) output.weight L.reference (L.chart b) z m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ price.1 price.2)

/-- Native estimates for a fixed mean and both quadratures of each labeled mode. -/
def MixedPhysicalWeight.nativeOfComponents {N grade : ℕ} {chart : «ι» → OpenPartialHomeomorph M X}
    {obs : «ι» → Set X} {δ : ℝ} («D» : QuarticComponentData n «ι» N) (P : QuarticMeanField n M)
    (modes : Fin N → QuarticModeField n M) (label : Fin N → Row)
    (mean : ∀ b z, z ∈ obs b → NativePacketBound (chart b) z grade δ P.field («D».meanValue b z))
    (both : ∀ b z, z ∈ obs b → ∀ a,
      NativePacketBound (chart b) z grade δ (modes a).realField («D».packetValue b z a) ∧
      NativePacketBound (chart b) z grade δ (modes a).imagField («D».packetValue b z a)) :
    (⟨QuarticWeight.fromComponents «D».wavelength P modes,label⟩ : Weight).Native chart obs grade δ where
  meanPrice := «D».meanValue
  wordPrice := «D».packetValue
  mean := mean
  both := both

/-- The paid finite sums and component germs give the price of their fixed weight at any quartic slot. -/
def QuarticComponentData.weightPricesOfComponents {N m : ℕ} {i : Fin 4}
    {chart : «ι» → OpenPartialHomeomorph M X} {obs : «ι» → Set X} {H : Tensor} {Fstar : M → Y}
    {t σ h δ K E₀ : ℝ} («D» : QuarticComponentData n «ι» N) (P : QuarticMeanField n M)
    (modes : Fin N → QuarticModeField n M) (mean : «D».MeanReady chart obs H Fstar σ δ m P)
    (mode : ∀ a, «D».ModeReady chart obs Fstar σ δ m a (modes a))
    (sums : ∀ b z, z ∈ obs b →
      |t|^(i.val+1)*(«D».meanValue b z+∑ a, «D».packetValue b z a) ≤
        K*(h^(((i.val:ℝ)+1)/2-1/40)*δ^(-3*(i.val:ℝ)/2)) ∧
      ∀ k ≤ m, |t|^(i.val+1)*(«D».meanError b z k+∑ a, «D».packetError b z k a) ≤ E₀*h^(2+1/8:ℝ))
    (b : «ι») (z : X) (hz : z ∈ obs b) :
    QuarticWeightPrices i H (QuarticWeight.fromComponents «D».wavelength P modes) Fstar (chart b) z m t σ h δ K E₀ where
  meanPrice := «D».meanValue b z
  packetPrice := «D».packetValue b z
  errorPrice := fun k ↦ «D».meanError b z k+∑ a, «D».packetError b z k a
  mean := (mean b z hz).1
  packet := fun a ↦ (mode a b z hz).1
  degree := (sums b z hz).1
  error := (sums b z hz).2
  slot := fun k hk u v ↦ ⟨quarticWeightSlot_of_componentGerms «D» b H Fstar (chart b) σ δ u v z k P modes
    ((mean b z hz).2 k hk u v).some (fun a ↦ ((mode a b z hz).2 k hk u v).some)⟩

/-- Assemble a fixed mean and labeled modes using their actual germs and the
two finite price sums. The imaginary estimate is on the same mode as the real one. -/
def PaidQuarticStage.ofComponents {L : Site} {m N : ℕ} {U V Z : Weight} {i : Fin 3} {price : ℝ × ℝ}
    («D» : QuarticComponentData n «ι» N) (P : QuarticMeanField n M) (modes : Fin N → QuarticModeField n M)
    (label : Fin N → Row)
    (mean : «D».MeanReady L.chart L.obs (mixedLowerForcing L.demand U.weight V.weight Z.weight i)
      L.reference L.σ L.δ m P)
    (mode : ∀ a, «D».ModeReady L.chart L.obs L.reference L.σ L.δ m a (modes a))
    (imag : ∀ a b z, z ∈ L.obs b →
      NativePacketBound (L.chart b) z (m+2) L.δ (modes a).imagField («D».packetValue b z a))
    (uses : L.uses ⟨QuarticWeight.fromComponents «D».wavelength P modes,label⟩ (L.forcing U V Z i))
    (sums : (1 ≤ i.val → L.uses V (L.forcing U U U 0)) →
      (2 ≤ i.val → L.uses Z (L.forcing U V U 1)) → ∀ b z, z ∈ L.obs b →
      |Real.sqrt L.amplitude|^(i.succ.val+1)*(«D».meanValue b z+∑ a, «D».packetValue b z a) ≤
        price.1*(L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2)) ∧
      ∀ k ≤ m, |Real.sqrt L.amplitude|^(i.succ.val+1)*(«D».meanError b z k+∑ a, «D».packetError b z k a) ≤
        price.2*L.amplitude^(2+1/8:ℝ)) : PaidQuarticStage L m U V Z i price where
  output := ⟨QuarticWeight.fromComponents «D».wavelength P modes,label⟩
  native := MixedPhysicalWeight.nativeOfComponents «D» P modes label (fun b z hz ↦ (mean b z hz).1)
    (fun b z hz a ↦ ⟨(mode a b z hz).1,imag a b z hz⟩)
  usesSource := uses
  weightPrices := fun priorB priorC b z hz ↦
    ⟨«D».weightPricesOfComponents (i := i.succ) P modes mean mode (sums priorB priorC) b z hz⟩

namespace MixedStageInput
variable {L : MixedPhysicalSite κ «ι» n M} {R : MixedInverseRates} {c : MixedStageRates} {m depth : ℕ}
  {U V Z : MixedPhysicalWeight κ n M}
  {i : Fin 3} {cover : MixedPrimaryCover L U}
variable (S₀ : MixedStageInput (Cut := Cut) (q := q) j β basis L R c m depth U V Z i cover)
local notation "fees" => mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth

def piece (a : Fin S₀.count) : PhysicalReturnWordPiece S q L.G (L.chart (S₀.words a).source)
    (S₀.words a).label (S₀.words a).phase (S₀.words a).wavelength :=
  let «D» := S₀.words a
  let geom := S₀.geometry a
  let buy := (mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth).2.2
  let paid := buy «D» (L.chart «D».source) (nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) _ _) L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale:ℝ)⁻¹) L.slope L.amplitude L.slope_ne L.positive
    (S₀.band a).2.2.1 (S₀.band a).2.1 geom
  «D».purchasedPiece j (L.chart «D».source) L.G m depth L.slope L.amplitude fees.1 fees.2 geom.openDomain geom.inChart paid

def output : Weight :=
  ⟨QuarticWeight.fromComponents (fun a ↦ L.amplitude^(S₀.words a).exponent) (finiteNormalMean Finset.univ S₀.summands)
    (fun a ↦ (S₀.piece j β basis a).paid.mode),fun a ↦ (S₀.words a).label⟩

def data := mixedComponentData S₀.words j L.chart depth m L.slope L.amplitude fees.1 fees.2 (L.transition m)
  L.δ S₀.meanValue S₀.meanError

private theorem subset_outer (a : Fin S₀.count) : (S₀.words a).body ⊆ (S₀.words a).outerBody :=
  mixedWordBody_subset (S₀.words a).forcing (S₀.geometry a).compact.isClosed (S₀.geometry a).input.2.2.1

private theorem body_in_chart (a : Fin S₀.count) : (S₀.words a).body ⊆ (L.chart (S₀.words a).source).target :=
  (S₀.subset_outer j β basis a).trans
    ((S₀.geometry a).sampledBody.trans ((S₀.geometry a).sample.trans (S₀.geometry a).inChart))

theorem uses_source : L.uses (S₀.output j β basis) (L.forcing U V Z i) := by
  intro b O op inside
  exact mixedReturn_uses_forcing j S₀.words L.chart b (L.phase b) (L.wavelength b)
    (finiteNormalMean Finset.univ S₀.summands) (fun a ↦ (S₀.piece j β basis a).paid.mode) L.amplitude _
    S₀.mask (fun a ↦ (S₀.geometry a).inChart) (S₀.body_in_chart j β basis)
    (fun a ↦ (S₀.piece j β basis a).paid.realSupport) (fun a ↦ (S₀.piece j β basis a).paid.imagSupport)
    (S₀.reads b) O op inside

theorem paidMean :
    (S₀.data j β basis).MeanReady L.chart L.obs (mixedLowerForcing L.demand U.weight V.weight Z.weight i)
      L.G L.slope L.δ m (finiteNormalMean Finset.univ S₀.summands) := by
  rw [← mixedChartSelection_tensor L.demand U V Z L.phase L.wavelength i]
  apply meanReady_of_actual_fourier_sampling _ _ L.chart L.obs L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale:ℝ)⁻¹)
    (fun b ↦ nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) _ _)
    (fun b ↦ nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _)
    L.slope_ne (Real.rpow_nonneg L.positive.le _) m Finset.univ S₀.summands S₀.meanPosition S₀.meanBook

theorem paidModes (a : Fin S₀.count) :
    let «D» := S₀.data j β basis
    let word := S₀.piece j β basis a
    «D».ModeReady L.chart L.obs L.reference L.σ L.δ m a word.paid.mode ∧ ∀ b z, z ∈ L.obs b →
      NativePacketBound (L.chart b) z (m+2) L.δ word.paid.mode.realField («D».packetValue b z a) ∧
      NativePacketBound (L.chart b) z (m+2) L.δ word.paid.mode.imagField («D».packetValue b z a) := by
  let «D» := S₀.words a
  have E := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have cc : 0 ≤ fees.1 := zero_le_one.trans E.1
  have kk : 0 ≤ fees.2 := E.2.1
  have hw : 0 < L.amplitude^«D».exponent := Real.rpow_pos_of_pos L.positive _
  have hd : 0 < «D».determinant := (S₀.band a).2.2.1
  have hs : 0 ≤ «D».seed := (S₀.geometry a).seed_pos.le
  have hvel : 0 ≤ «D».velocity depth L.slope L.amplitude fees.1 fees.2 := by
    dsimp [MixedIntegerWord.velocity,integerReturnRawVelocity]; positivity
  have herr : 0 ≤ «D».error depth L.amplitude fees.1 fees.2 := by
    dsimp [MixedIntegerWord.error,integerReturnRawError]; positivity
  have paid := E.2.2 «D» (L.chart «D».source) (nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) _ _) L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale:ℝ)⁻¹) L.slope L.amplitude L.slope_ne L.positive hd
    (S₀.band a).2.1 (S₀.geometry a)
  exact mixedPurchasedPiece_ready S₀.words j L.atlas L.window L.closed L.inside L.center L.scale L.smallScale
    L.reference L.smooth m depth L.slope L.amplitude fees.1 fees.2 L.δ (Real.rpow_pos_of_pos L.positive _)
    (Real.rpow_le_one L.positive.le L.small L.exponent_nonneg) S₀.meanValue S₀.meanError a
    (S₀.geometry a).openDomain (S₀.geometry a).inChart
    ((S₀.geometry a).compact.of_isClosed_subset isClosed_closure (S₀.subset_outer j β basis a))
    ((S₀.subset_outer j β basis a).trans (S₀.geometry a).sampledBody) (S₀.geometry a).sample
    ((Set.image_mono (S₀.subset_outer j β basis a)).trans (S₀.inWindow a)) hvel herr paid

def native : (S₀.output j β basis).Native L.chart L.obs (m+2) L.δ where
  meanPrice := S₀.meanValue
  wordPrice := (S₀.data j β basis).packetValue
  mean := fun b z hz ↦ (S₀.paidMean j β basis b z hz).1
  both := fun b z hz a ↦ (S₀.paidModes j β basis a).2 b z hz

theorem seedSum (b : «ι») (z : X) (hz : z ∈ L.obs b)
    (priorB : 1 ≤ i.val → L.uses V (L.forcing U U U 0))
    (priorC : 2 ≤ i.val → L.uses Z (L.forcing U V U 1)) :
    let active := activeIntegerPacketModes L.chart (fun a ↦ (S₀.words a).source) (fun a ↦ (S₀.words a).body) b z
    (∑ a ∈ active, (S₀.words a).seed) ≤ ((c.cut:ℝ)*(1+2*(cover.countRate:ℝ))^(i.val+2)*c.seed)*
      L.amplitude^(-(c.cutLoss+((i.val+2:ℕ):ℝ)*cover.loss+c.seedLoss))*L.δ^(-3*(i.val:ℝ)/2) := by
  classical
  intro active
  have ht : z ∈ (L.chart b).target := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  obtain ⟨U₀,openU,center,hnear⟩ := exists_primary_patch_at_observation L.chart cover.source cover.body cover.closed b z ht
  let O := U₀ ∩ (L.chart b).target
  have oo : IsOpen O := openU.inter (L.chart b).open_target
  have zo : z ∈ O := ⟨center,ht⟩
  let P := integerObservedPrimaries L.chart cover.source cover.body cover.primary b z
  let ka := U.carriers (L.phase b) (L.wavelength b)
  let kb := V.carriers (L.phase b) (L.wavelength b)
  let kc := Z.carriers (L.phase b) (L.wavelength b)
  have w₁ (y : X) (hy : y ∈ O) (u : X) : IntegerVelocityWordsAt ka P 1 (L.chart b) y u := by
    apply integerVelocityWords_of_closed_carriers ka P 1 _ y u _ cover.realBody cover.imagBody
    intro a hit
    have mem : a ∈ activeIntegerPacketModes L.chart cover.source cover.body b y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
    exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters P _).2 (Or.inr
      ⟨cover.primary a,Finset.mem_image.mpr ⟨a,hnear y hy.1 mem,rfl⟩,cover.label a⟩))
  have w₂ (need : 1 ≤ i.val) : ∀ y ∈ O, ∀ u, IntegerVelocityWordsAt kb P 2 (L.chart b) y u := by
    apply mixed_source_word_jets (U := V) kb P 2 (L.chart b) O (L.forcing U U U 0 b)
      (priorB need b O oo Set.inter_subset_right)
    intro y hy a d
    exact (physicalGram_integerTableOn ka ka P 1 1 _ y a d (w₁ y hy a) (w₁ y hy d)).neg
  have w₃ (need : 2 ≤ i.val) : ∀ y ∈ O, ∀ u, IntegerVelocityWordsAt kc P 3 (L.chart b) y u := by
    apply mixed_source_word_jets (U := Z) kc P 3 (L.chart b) O (L.forcing U V U 1 b)
      (priorC need b O oo Set.inter_subset_right)
    intro y hy a d
    exact ((physicalGram_integerTableOn ka kb P 1 2 _ y a d (w₁ y hy a) (w₂ (by omega) y hy d)).add
      (physicalGram_integerTableOn kb ka P 2 1 _ y a d (w₂ (by omega) y hy a) (w₁ y hy d))).neg
  have count : (P.card:ℝ) ≤ cover.countRate*L.amplitude^(-(cover.loss:ℝ)) :=
    (show (P.card:ℝ) ≤ ((activeIntegerPacketModes L.chart cover.source cover.body b z).card:ℝ) by
      exact_mod_cast integerObservedPrimaries_card L.chart cover.source cover.body cover.primary b z).trans (cover.count b z hz)
  apply mixedWord_active_source_price active (active.image S₀.cut) S₀.cut (fun a ↦ (S₀.words a).label)
    P (i.val+2) i.val (fun a ↦ (S₀.words a).seed) L.positive L.small (Real.rpow_pos_of_pos L.positive _)
    cover.countRate.2 c.seed.2 c.cut.2 cover.loss.2 count (S₀.cutCount b z hz)
    (fun a ha ↦ Finset.mem_image_of_mem _ ha) _ S₀.unique.injOn (fun a _ ↦ S₀.seedBound a)
  intro a ha
  exact (S₀.words a).body_character j (L.chart (S₀.words a).source) (L.chart b) (S₀.geometry a).inChart
    (S₀.body_in_chart j β basis a) ka kb kc i P oo zo ht (Finset.mem_filter.mp ha).2 w₁ w₂ w₃ (S₀.mask a)
    (fun y hy hit _ ↦ S₀.reads b a y hy hit)

/-- Keep the chosen output and both estimates obtained from its placed modes. -/
def paidStage : PaidQuarticStage L m U V Z i
    (mixedChainPrices (q := q) j β basis L R c m depth (i.val+2) cover.countRate) := by
  classical
  let «D» := S₀.data j β basis
  let H := mixedLowerForcing L.demand U.weight V.weight Z.weight i
  let P := finiteNormalMean Finset.univ S₀.summands
  let modes := fun a ↦ (S₀.piece j β basis a).paid.mode
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference «D» L.chart L.obs H L.scale L.reference
    L.smooth L.slope L.δ m P (S₀.paidMean j β basis)
  refine PaidQuarticStage.ofComponents (L := L) (U := U) (V := V) (Z := Z) (i := i)
    «D» P modes (fun a ↦ (S₀.words a).label) physicalMean
    (fun a ↦ (S₀.paidModes j β basis a).1) (fun a b z hz ↦ ((S₀.paidModes j β basis a).2 b z hz).2)
    (S₀.uses_source j β basis) ?_
  intro priorB priorC b z hz
  have E := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have C₀ : 0 ≤ fees.1 := zero_le_one.trans E.1
  have K₀ : 0 ≤ fees.2 := E.2.1
  have hT : 0 ≤ L.transition m := zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
  have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
    dsimp [mixedMovementPrice,packetTransitionPrice]; positivity
  have nonnegE : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
    dsimp [mixedLastPrice,packetTransportPrice]; positivity
  have bound := mixedComponentData_charges S₀.words j L.chart depth m L.positive L.slope_le hv E.1 K₀
    c.determinant.2 hT S₀.smallGain (fun a ↦ (S₀.geometry a).seed_pos.le) S₀.band S₀.meanValue S₀.meanError b z
  have pay (k : ℕ) (hk : k ≤ m) := integerReturn_quartic_purchase (r := i.val) (L := depth) L.positive L.small
    L.exponent_nonneg L.exponent_small (by omega)
    (show 0 ≤ (c.cut:ℝ)*(1+2*(cover.countRate:ℝ))^(i.val+2)*c.seed by positivity)
    nonnegM nonnegE S₀.reserve S₀.depthGain (S₀.seedSum j β basis b z hz priorB priorC) bound.1 (bound.2 k hk)
  constructor
  · rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (S₀.meanMovement b z hz) (pay 0 (Nat.zero_le m)).1).trans_eq (add_mul _ _ _).symm
  · intro k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (S₀.meanLast b z hz k hk) (pay k hk).2).trans_eq (add_mul _ _ _).symm

/-- The complete prices for the mean and every mode of this particular
weight, including the physical reference rescaling. Only previously
realized source-use statements occur on the right of the recursion. -/
theorem weightPrices (priorB : 1 ≤ i.val → L.uses V (L.forcing U U U 0))
    (priorC : 2 ≤ i.val → L.uses Z (L.forcing U V U 1)) (b : «ι») (z : X) (hz : z ∈ L.obs b) :
    let prices := mixedChainPrices (q := q) j β basis L R c m depth (i.val+2) cover.countRate
    Nonempty (QuarticWeightPrices i.succ (mixedLowerForcing L.demand U.weight V.weight Z.weight i)
      (S₀.output j β basis).weight L.reference (L.chart b) z m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ prices.1 prices.2) :=
  (S₀.paidStage j β basis).weightPrices priorB priorC b z hz

end MixedStageInput

/-- Assemble three realized stages in order. Each later forcing reads the
very weights whose estimates supply the preceding slots of the packet. -/
theorem quarticPacketPrices_of_paidStages (L : Site) (m d : ℕ) (block : TransferBlock)
    (U : Weight) (price : Fin 3 → ℝ × ℝ)
    (second : PaidQuarticStage L (quarticFeedbackBase m d 0) U U U 0 (price 0))
    (third : PaidQuarticStage L (quarticFeedbackBase m d 1) U second.output U 1 (price 1))
    (fourth : PaidQuarticStage L (quarticFeedbackBase m d 2) U second.output third.output 2 (price 2))
    (K₀ E₀ : ℝ) (primaryPrice : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 0 0 U.weight L.reference (L.chart b) z m
        (Real.sqrt L.amplitude) L.σ L.amplitude L.δ K₀ E₀))
    (K E₁ : ℝ) (pos : 0 ≤ K) (baseK : K₀ ≤ K) (baseE : E₀ ≤ E₁)
    (budget : 4*K ≤ block.velocityPrice ∧ 4*E₁+2^m*(10*K^2) ≤ block.comparisonPrice)
    (caps : ∀ i, (price i).1 ≤ K ∧ (price i).2 ≤ E₁) :
    let ws : Fin 4 → QuarticWeight n M := ![U.weight,second.output.weight,third.output.weight,fourth.output.weight]
    ∀ b z, z ∈ L.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws) L.demand
      L.reference (L.chart b) z block m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ) := by
  classical
  intro ws b z hz
  refine ⟨quarticPacketPrices_of_weightPrices ws L.demand L.reference (L.chart b) z block m
    (Real.sqrt L.amplitude) L.σ L.amplitude L.δ K E₁ pos budget.1 budget.2 ?_⟩
  intro r
  have hv : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
  rcases r with ⟨_ | _ | _ | _ | k, hk⟩
  · exact (primaryPrice b z hz).some.enlarge L.positive.le hv baseK baseE
  · have w := (second.weightPrices (fun no ↦ by omega) (fun no ↦ by omega) b z hz).some
    exact (w.lower_order (quarticFeedbackBase_ge m d 0)).enlarge L.positive.le hv (caps 0).1 (caps 0).2
  · have w := (third.weightPrices (fun _ ↦ second.usesSource) (fun no ↦ by omega) b z hz).some
    exact (w.lower_order (quarticFeedbackBase_ge m d 1)).enlarge L.positive.le hv (caps 1).1 (caps 1).2
  · have w := (fourth.weightPrices (fun _ ↦ second.usesSource) (fun _ ↦ third.usesSource) b z hz).some
    exact (w.lower_order (quarticFeedbackBase_ge m d 2)).enlarge L.positive.le hv (caps 2).1 (caps 2).2
  · omega

/-- Assemble the physical primary and the three sequential graded
integer returns. Each new raw producer sees the already installed word
geometry, first sources, finite envelopes and exact derivative grades.
The mean and sampling inputs remain those of the Fourier mean producer. -/
theorem exists_quarticPackets_of_mixedStages (L : Site) (m d : ℕ) (block : TransferBlock)
    (R : Fin 3 → MixedInverseRates) (rates : Fin 3 → MixedStageRates)
    (U : Weight) (cover : MixedPrimaryCover L U)
    (primaryNative : U.Native L.chart L.obs (quarticFeedbackOrder m d) L.δ)
    (K₀ E₀ : ℝ) (primaryPrice : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 0 0 U.weight L.reference (L.chart b) z m
        (Real.sqrt L.amplitude) L.σ L.amplitude L.δ K₀ E₀))
    (K E₀' : ℝ) (pos : 0 ≤ K) (baseK : K₀ ≤ K) (baseE : E₀ ≤ E₀')
    (budget : 4*K ≤ block.velocityPrice ∧ 4*E₀'+2^m*(10*K^2) ≤ block.comparisonPrice)
    (mixedCap : ∀ i : Fin 3,
      let price := mixedChainPrices (q := q) j β basis L (R i) (rates i)
        (quarticFeedbackBase m d i) d (i.val+2) cover.countRate
      price.1 ≤ K ∧ price.2 ≤ E₀') :
    let stage := fun (i : Fin 3) (V Z : Weight) ↦ MixedStageInput (Cut := Cut) (q := q) j β basis L
      (R i) (rates i) (quarticFeedbackBase m d i) d U V Z i cover
    (U.Native L.chart L.obs (quarticFeedbackSourceOrder m d 0) L.δ → Nonempty (stage 0 U U)) →
    (∀ first : stage 0 U U, let B := first.output j β basis
      U.Native L.chart L.obs (quarticFeedbackSourceOrder m d 1) L.δ →
      B.Native L.chart L.obs (quarticFeedbackSourceOrder m d 1) L.δ →
      Nonempty (stage 1 B U)) →
    (∀ (first : stage 0 U U) (second : stage 1 (first.output j β basis) U),
      let B := first.output j β basis
      let C := second.output j β basis
      U.Native L.chart L.obs (quarticFeedbackSourceOrder m d 2) L.δ →
      B.Native L.chart L.obs (quarticFeedbackSourceOrder m d 2) L.δ →
      C.Native L.chart L.obs (quarticFeedbackSourceOrder m d 2) L.δ →
      Nonempty (stage 2 B C)) →
    ∃ Q : QuarticPacketFamily n M, Q.field 0 = U.weight.field ∧ ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticPacketPrices Q L.demand L.reference (L.chart b) z block m
        (Real.sqrt L.amplitude) L.σ L.amplitude L.δ) := by
  classical
  intro stage secondData thirdData fourthData
  have previous (i : Fin 3) := primaryNative.lower (quarticFeedbackSourceOrder_le m d i)
  obtain ⟨second⟩ := secondData (previous 0)
  let B := second.paidStage j β basis
  obtain ⟨third⟩ := thirdData second (previous 1) (B.native.lower (quarticFeedback_earlier_order m d 0 1 (by decide)))
  let C := third.paidStage j β basis
  obtain ⟨fourth⟩ := fourthData second third (previous 2)
    (B.native.lower (quarticFeedback_earlier_order m d 0 2 (by decide)))
    (C.native.lower (quarticFeedback_earlier_order m d 1 2 (by decide)))
  let «D» := fourth.paidStage j β basis
  let price := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β basis L (R i) (rates i)
    (quarticFeedbackBase m d i) d (i.val+2) cover.countRate
  refine ⟨QuarticPacketFamily.ofWeights ![U.weight,B.output.weight,C.output.weight,«D».output.weight],rfl,?_⟩
  exact quarticPacketPrices_of_paidStages L m d block U price B C «D» K₀ E₀ primaryPrice
    K E₀' pos baseK baseE budget mixedCap

/-- Reuse geometry that was priced before the incoming rows were
selected. The zero input in this copy is the canonical zero test of
that geometry and contributes no cost to the actual solve. -/
def MixedIntegerWord.blank («D» : Word) : Word := {«D» with forcing := (0,0)}

/-- The raw geometry and the actual folded slow velocity tables imply
the complete input for the integer inverse on the very same word.
The scalar allowance checks the finite resonance sum for both signs. -/
theorem MixedInverseRates.words_of_folded_tables (R : MixedInverseRates) («D» : Word) (L : Site)
    (ob : «ι») (U V Z : Weight) (stage : Fin 3) (N : ℕ) (mask : X → ℝ) (patch : Set X)
    (openPatch : IsOpen patch) (hwidth : L.amplitude^«D».exponent ≤ 1)
    (geom : R.words j β basis «D».blank (L.chart «D».source) L.G L.slope L.amplitude N)
    (source : «D».forcing = quarticFoldedSourceRows j (U.carriers (L.phase ob) (L.wavelength ob))
      (V.carriers (L.phase ob) (L.wavelength ob)) (Z.carriers (L.phase ob) (L.wavelength ob))
      (L.chart «D».source) (L.chart ob) «D».label stage mask)
    (a : Option (Fin U.weight.count) → ℝ) (b : Option (Fin V.weight.count) → ℝ) (c : Option (Fin Z.weight.count) → ℝ)
    (T P : ℝ) (hT : 0 ≤ T) :
    let ell : {t : ℝ // 0 < t} := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    let transition := (L.chart ob : M → X) ∘ ((L.chart «D».source).symm : X → M)
    let ku := U.carriers (L.phase ob) (L.wavelength ob)
    let kv := V.carriers (L.phase ob) (L.wavelength ob)
    let kz := Z.carriers (L.phase ob) (L.wavelength ob)
    let Q := quarticSourcePrice ku kv kz N a b c
    ForcingJet N ell «D».domain «D».samples mask P → (∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0) →
    ContDiffOn ℝ ∞ transition «D».domain → MapsTo transition «D».domain patch →
    (∀ y ∈ «D».samples, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k transition y‖ ≤ T^k) →
    FullVelocityJetTable (WeightCarrierTable.integer U.weight U.label (L.phase ob) (L.wavelength ob))
      (L.chart ob) N ell patch (transition '' «D».samples) a →
    (1 ≤ stage.val → FullVelocityJetTable (WeightCarrierTable.integer V.weight V.label (L.phase ob) (L.wavelength ob))
      (L.chart ob) N ell patch (transition '' «D».samples) b) →
    (2 ≤ stage.val → FullVelocityJetTable (WeightCarrierTable.integer Z.weight Z.label (L.phase ob) (L.wavelength ob))
      (L.chart ob) N ell patch (transition '' «D».samples) c) →
    2^N*P*(‖integerFeedbackStressRead j‖*(forcingTransitionPrice T N*(Q «D».label stage+Q (-«D».label) stage))) ≤ «D».seed →
    R.words j β basis «D» (L.chart «D».source) L.G L.slope L.amplitude N := by
  intro ell transition ku kv kz Q cut off reg maps jets first second third canPay
  have one : (ell:ℝ) ≤ 1 := by
    change Real.sqrt (L.amplitude^«D».exponent) ≤ 1
    simpa using Real.sqrt_le_sqrt hwidth
  have raw := quarticFoldedSourceRows_input j ku kv kz (L.chart «D».source) (L.chart ob) «D».label stage mask
    N ell one patch «D».domain «D».samples «D».outerBody openPatch geom.openDomain geom.sample a b c T P hT cut off
    reg maps jets first second third
  have incoming : IntegerReturnInput «D».domain «D».samples «D».outerBody ell N «D».seed «D».forcing := by
    rw [source]
    exact ⟨raw.1,raw.2.1,raw.2.2.1,fun k hk y hy ↦
      ⟨(raw.2.2.2 k hk y hy).1.trans canPay,(raw.2.2.2 k hk y hy).2.trans canPay⟩⟩
  exact { geom with input := incoming }

/-- One block price can be selected before any of its three actual
input tables, including when the mean and nonzero-mode fees differ. -/
theorem mixedChain_uniform_prices (L : Site) (m d : ℕ) (rates : Fin 3 → MixedStageRates)
    (R : Fin 3 → MixedInverseRates) {p K₀ E₀ : ℝ} (hp : 0 ≤ p) :
    let prices := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β basis L (R i) (rates i)
      (quarticFeedbackBase m d i) d (i.val+2) p
    let K := max 0 K₀+∑ i, (prices i).1
    let E₀' := max 0 E₀+∑ i, (prices i).2
    0 ≤ K ∧ K₀ ≤ K ∧ E₀ ≤ E₀' ∧ ∀ i, (prices i).1 ≤ K ∧ (prices i).2 ≤ E₀' := by
  intro prices K E₀'
  have pos (i : Fin 3) : 0 ≤ (prices i).1 ∧ 0 ≤ (prices i).2 := by
    let grade := quarticFeedbackBase m d i
    have params := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) grade d
    have C₀ := zero_le_one.trans params.1
    have K₁ := params.2.1
    have atlas : 0 ≤ L.transition grade := zero_le_one.trans
      (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside grade).1
    change 0 ≤ (mixedChainPrices (q := q) j β basis L (R i) (rates i) grade d (i.val+2) p).1 ∧
      0 ≤ (mixedChainPrices (q := q) j β basis L (R i) (rates i) grade d (i.val+2) p).2
    constructor <;> dsimp only [mixedChainPrices,mixedMovementPrice,mixedLastPrice,packetTransitionPrice,packetTransportPrice] <;> positivity
  have p1 : 0 ≤ ∑ i, (prices i).1 := Finset.sum_nonneg (fun i _ ↦ (pos i).1)
  have p2 : 0 ≤ ∑ i, (prices i).2 := Finset.sum_nonneg (fun i _ ↦ (pos i).2)
  refine ⟨add_nonneg (le_max_left _ _) p1,(le_max_right _ _).trans (le_add_of_nonneg_right p1),
    (le_max_right _ _).trans (le_add_of_nonneg_right p2),?_⟩
  intro i
  exact ⟨(Finset.single_le_sum (fun a _ ↦ (pos a).1) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (le_max_left _ _)),
    (Finset.single_le_sum (fun a _ ↦ (pos a).2) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (le_max_left _ _))⟩

theorem MixedInverseRates.words_lower (R : MixedInverseRates) {«D» : Word} {e : OpenPartialHomeomorph M X}
    {G : M → Y} {μ h : ℝ} {g N : ℕ} (below : g ≤ N) (raw : R.words j β basis «D» e G μ h N) :
    R.words j β basis «D» e G μ h g :=
  MixedIntegerWord.Raw.forcingOrder raw below

/-- Elect all feedback and slow-envelope coefficients before the physical
word and its forcing. The genuine finite row recursion supplies every
incoming stress. The result exposes the two separate costs for each
actual envelope, down through the last pass, at the full output order. -/
theorem exists_mixed_feedback_envelope_table (R : MixedInverseRates) (m d : ℕ) :
    ∃ C Ct Cn : ℝ, 1 ≤ C ∧ 0 ≤ Ct ∧ 0 ≤ Cn ∧ ∀ («D» : Word) (e : OpenPartialHomeomorph M X),
      e ∈ maximalAtlas IM ∞ M → ∀ G : M → Y, ContMDiff IM IY ∞ G →
      ∀ (μ h : ℝ) (hh : 0 < h), 0 < «D».determinant → h^«D».exponent ≤ 1 →
      R.words j β basis «D» e G μ h (m+3+d) →
      let w := h^«D».exponent
      let ell : {t : ℝ // 0 < t} := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh «D».exponent)⟩
      let geo := «D».geometry j e G μ h
      let gain := C*(w/((ell:ℝ)*«D».determinant))
      ∀ a : Fin (d+1),
        let pq := geo.envelopes «D».forcing a.val
        let E₀ := (gain^a.val*«D».seed)*((|μ| *w*Ct+Cn)/«D».determinant)
        ForcingEnvelopePrices (m+2) ell «D».domain «D».samples w pq.1 pq.2 (w⁻¹*E₀) ((ell:ℝ)⁻¹*E₀) := by
  exact exists_mixedWord_feedback_forcing_envelopes (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d
    R.phase R.phaseJet R.shapeJet R.kernel R.rightInverse R.frame R.strength R.immersion R.position
    R.phase.2 R.phaseJet.2 R.shapeJet.2 R.kernel.2 R.rightInverse.2 R.frame.2 R.strength.2 R.immersion.2 R.position.2

/-- Compare two slow widths explicitly at order N. An enlarged width
can consume a factor per derivative; a smaller width uses the same
coins. This applies uniformly to the two quadratures and their jets. -/
theorem ForcingJet.change_width_of_le_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ}
    {ell delta : {v : ℝ // 0 < v}} {U Z : Set X} {f : X → V} {C B : ℝ} (raw : ForcingJet N ell U Z f C)
    (hB : 1 ≤ B) (compare : (delta:ℝ) ≤ B*(ell:ℝ)) : ForcingJet N delta U Z f (B^N*C) := by
  have b := zero_le_one.trans hB
  refine ⟨raw.smooth,raw.budget.1,mul_nonneg (pow_nonneg b _) raw.budget.2.1,?_⟩
  intro k hk z hz
  have ineq : (delta:ℝ)^k ≤ B^k*(ell:ℝ)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ delta.property.le compare k
  calc
    _ ≤ (B^k*(ell:ℝ)^k)*‖iteratedFDeriv ℝ k f z‖ := mul_le_mul_of_nonneg_right ineq (norm_nonneg _)
    _ ≤ B^k*C := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (raw.budget.2.2 k hk z hz) (pow_nonneg b _)
    _ ≤ B^N*C := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hk) raw.budget.2.1

#print axioms MixedInverseRates.words_of_folded_tables
#print axioms exists_mixed_feedback_envelope_table
#print axioms MixedStageInput.uses_source
#print axioms MixedStageInput.native
#print axioms MixedStageInput.weightPrices
#print axioms MixedPhysicalWeight.nativeOfComponents
#print axioms QuarticComponentData.weightPricesOfComponents
#print axioms PaidQuarticStage.ofComponents
#print axioms MixedStageInput.paidStage
#print axioms quarticPacketPrices_of_paidStages
#print axioms exists_quarticPackets_of_mixedStages
#print axioms mixedChain_uniform_prices

end CriticalEmbedding.Convergence
end

