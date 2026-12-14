import CriticalEmbedding.Convergence.NativeCubicGridStage
import CriticalEmbedding.Convergence.NativeQuadraticHarmonicReturn

/-!
# Cubic return on the purchased harmonic balls

The primary and the quadratic velocity windows are read at both elected
scales. The harmonic fields retain their actual frequencies. A single
positive ceiling discounts the fixed total of mixed prices.
-/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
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
  (G : RegisteredGridSpectrum (live) U second.output U 1 Cut)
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

local notation "IM" => 𝓘(ℝ,X)
local notation "lossₕ" => ((cost.primaryCount.loss : ℝ)*tauₛ)
local notation "widthₕ" => (blockExponent r+2*(parsₛ).β)
local notation:max "singleₕ" a:arg => ((mixedGridLabel G.labels a).support.card ≤ 1)

local notation "mixedₕ" => (∑ a, ((earlyₛ a).1^2 + (earlyₛ a).2^2))

/-- Use the actual second output in every cubic source. The same room
receipt both counts the closed harmonic windows and proves the mixed
stage support bound. The prescribed cubic mean is computed as zero. -/
theorem native_cubic_harmonic_return
    (zero : U.weight.mean = 0)
    (move : (cost.meanMovement 1:ℝ) ≤ 3) (last : (cost.meanError 1:ℝ) ≤ 3)
    (cover : MixedPrimaryCover (live) U)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tauₛ)
    (early : site.amplitude ≤ registeredQuadraticCeiling mixedₕ (1/40))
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
    (unique : Injective (fun c ↦ (G.origin c,index c)))
    (collar : 2 * materialGridRadius n b ≤ site.atlas.radius)
    (rooms : roomPaletteBound site phase wave G cover)
    (p : Fin G.count → QuarticModeField n M)
    (freq : Fin G.count → ℝ) (bound growth decay : ℝ) (hb : 0 ≤ bound)
    (strict : 0 < registeredHarmonicSlack (1 : Fin 3).succ widthₕ lossₕ growth decay)
    (tiny : site.amplitude ≤ registeredQuadraticCeiling
      ((nativeHarmonicMultiplicity «ι» n * 8 * (cost.primaryCount.coefficient : ℝ)) * bound)
      (registeredHarmonicSlack (1 : Fin 3).succ widthₕ lossₕ growth decay))
    (placed : ∀ a, singleₕ a →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
        nativeHarmonicBall site o b (G.origin (cell a)) (index (cell a)))
    (nonzero : ∀ a, singleₕ a → freq a ≠ 0)
    (localCost : ∀ a, singleₕ a → ∀ d z, z ∈ site.obs d →
      (site.chart d).symm z ∈ nativeHarmonicBall site o b (G.origin (cell a)) (index (cell a)) →
      let fee := bound * site.amplitude^(-growth - site.exponent*((1 : Fin 3).succ.val:ℝ))
      NativePacketBound (site.chart d) z (grade₀+2) site.δ (p a).realField fee ∧
      NativePacketBound (site.chart d) z (grade₀+2) site.δ (p a).imagField fee ∧
      ∀ k ≤ grade₀, ∀ u v : X, Nonempty (QuarticComponentJet (fun y ↦
        deriv (fun t : ℝ ↦ quarticPacketComponent (site.chart d) u v
          (inducedMetric (I:=IM) (fun x ↦ site.reference x + t • (p a).realField x)) y) 0 / site.σ -
        (G.entry a d y u v + G.entry a d y v u)/2)
          z k site.δ ((bound * site.amplitude^decay) * (‖u‖*‖v‖))))
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n) :
    let label := mixedGridLabel G.labels
    let selected := fun a : Fin G.count ↦ 2 ≤ (label a).support.card
    ((∀ a, (label a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (κ →₀ ℤ) → Word, ∀ a, selected a →
        let W := mixedGridWord (live) G.labels G.origin geometry a
        (ratesₛ 1).words j β basis ({W.blank with seed := 1} : Word)
          (site.chart (G.origin (cell a))) site.G site.slope site.amplitude orderₛ ∧
        W.domain ∩ tsupport (maskAt a) ⊆ W.outerBody ∧ G.body (cell a) ⊆ W.domain ∧
        (site.chart (G.origin (cell a))).symm '' W.outerBody ⊆ site.window (G.origin (cell a)) ∧
        (W.exponent = blockExponent r ∨ W.exponent = blockExponent r+2*(parsₛ).β) ∧
        site.amplitude^(parsₛ).detLoss ≤ (cost.buffered.det 1:ℝ)*W.determinant ∧
        W.samples = G.body (cell a)) →
    ∃ A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U second.output U 1 Cut,
      A.spectrum = G ∧ A.mean.count = 0 ∧ A.output.weight.mean = 0 ∧ A.output.hasLetterOrder ((1 : Fin 3).val+2) ∧
      A.output.carriedByRooms
        (fun c ↦ nativeJointGridWindow site o b (G.origin c) (index c)) G.palette ∧
      Nonempty (A.output.Native site.chart site.obs (grade₀+2) site.δ) ∧
      (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
        ∃ t : Fin G.count, mixedGridCell A.spectrum.labels a = cell t ∧
          mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels t ∧
          A.modes a = p t ∧ A.data.wavelength a = freq t) ∧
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
            ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee) := by
  intro label selected split
  obtain ⟨harm,wavelength,single,bill,imag⟩ :=
    native_harmonic_observed_slots site o b phase wave G index body maskOn unique collar
      cover rooms cost.primaryCount.coefficient lossₕ many loss p freq grade₀ bound growth decay hb
      (by rw [width]; exact strict) (by rw [width]; exact tiny) placed nonzero localCost
  have discount := native_mixed_unit_discount site.positive site.small (by norm_num : (0:ℝ)<1/40) early
  obtain ⟨A,same,empty,noMean,order,carried,_,native,fields,velocity⟩ :=
    native_cubic_grid_stage (q:=q) j β basis site phase wave r m₀ rawRates cost second G
      zero move last harm p single bill cover (Or.inr rooms) many loss
      (cap:=mixedₕ) (u:=1) le_rfl discount le_rfl width fraction small
      o b index body maskOn size fits primary returned overlap split
  rw [wavelength] at fields
  refine ⟨A,same,empty,noMean,order,carried _ ?_ ?_,native imag,fields,velocity⟩
  · intro c
    rw [maskOn]
    exact native_joint_grid_covers site o b (G.origin c) (index c)
  · intro a ha
    exact (placed a ha).trans (native_joint_grid_ball site o b (G.origin (cell a)) (index (cell a)))

#print axioms native_cubic_harmonic_return

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
