import CriticalEmbedding.Convergence.NativeQuadraticGridStage
import CriticalEmbedding.Convergence.NativeHarmonicWindows

/-!
# Local quadratic harmonics and the actual mixed return

Use the same primary cover to pay the observed harmonic slots and the
mixed spectrum. The resulting mode positions and frequencies are those
of the purchased packets. Their output is supported in the common
rooms used to price the next two forcing spectra.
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
/-- This is the room used in the two subsequent palette counts. The
source and the new harmonic ball use the same origin and index. -/
def nativeJointGridWindow (o : «ι» → X) (b : {s : ℝ // 0 < s}) (a : «ι») (v : Fin n → ℤ) : Set M :=
  (site.chart a).symm '' (nativeGridPaletteWindow site o b a v ∪
    Metric.closedBall (nativeGridCenter (o a) b v) (materialGridRadius n b))

theorem native_joint_grid_covers (o : «ι» → X) (b : {s : ℝ // 0 < s})
    (a : «ι») (v : Fin n → ℤ) :
    tsupport (physicalGridMask site.atlas site.center site.scale o b a v) ⊆
      nativeJointGridWindow site o b a v := by
  rw [← physicalGridSourceBody_inverse_image site o b a v]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,Or.inl ((nativeGridPaletteWindow_spec site o b a v).2.2 hz),rfl⟩

theorem native_joint_grid_ball (o : «ι» → X) (b : {s : ℝ // 0 < s})
    (a : «ι») (v : Fin n → ℤ) :
    nativeHarmonicBall site o b a v ⊆ nativeJointGridWindow site o b a v := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,Or.inr hz,rfl⟩

/-- The coefficient may be any partial charge bounded by the ordered
total. There is no sign restriction on a partial charge. -/
theorem native_mixed_unit_discount {a C gap : ℝ}
    (positive : 0 < a) (small : a ≤ 1) (strict : 0 < gap)
    (tiny : a ≤ registeredQuadraticCeiling C gap)
    (coeff gain : ℝ) (below : coeff ≤ C) (above : gap ≤ gain) :
    coeff*a^gain ≤ 1 := by
  have pay := registered_quadratic_discount (t:=0) (q:=gain) positive small strict tiny
    ((zero_add gap).trans_le above)
  rw [Real.rpow_zero] at pay
  exact (mul_le_mul_of_nonneg_right below (Real.rpow_nonneg positive.le gain)).trans pay

#print axioms native_joint_grid_covers
#print axioms native_joint_grid_ball
#print axioms native_mixed_unit_discount

variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
local notation "cell" => mixedGridCell G.labels
local notation "maskAt" => (fun (a : Fin G.count) (y : X) ↦ G.partition (cell a) (((live).chart (G.origin (cell a))).symm y))
variable (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
local notation "grade₀" => quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "orderₛ" => (quarticFeedbackSourceOrder m₀ depthₛ 0)
local notation "ratesₛ" => (fun t : Fin 3 ↦ (rawRates t).buffered)
local notation "windowsₛ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "pricesₛ" => (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
local notation "countₛ" => (nativeGridCountRate «ι» n)
local notation "parsₛ" => (pricedGridParameters (κ:=κ) (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates cost)
local notation "tauₛ" => ((parsₛ).β+(parsₛ).η)
local notation "bookₛ" => (prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m₀ depthₛ ratesₛ pricesₛ countₛ)
local notation "ratesAtₛ" => (prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis r m₀ depthₛ ratesₛ pricesₛ countₛ parsₛ)

local notation "shortₛ" => (depthₛ-520)
local notation "rowsₛ" => (grade₀+3+shortₛ)
local notation "tariffₛ" => ({(ratesAtₛ 0) with gap := 2*physicalFeedbackGain r} : MixedStageRates)
local notation "early₀" => (earlyMixedPrice (κ:=κ) (q:=q) j β basis site.atlas windowsₛ
  (ratesₛ 0) tariffₛ grade₀ shortₛ 2 cost.primaryCount.coefficient)
local notation "fastₛ" => (mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis (ratesₛ 0) grade₀ shortₛ)
local notation "offerₛ" => (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis (ratesₛ 0) grade₀ shortₛ ((pricesₛ).det 0))

local notation "IM" => 𝓘(ℝ,X)
local notation "lossₕ" => ((cost.primaryCount.loss : ℝ)*tauₛ)
local notation "widthₕ" => (blockExponent r+2*(parsₛ).β)
local notation:max "singleₕ" a:arg => ((mixedGridLabel G.labels a).support.card ≤ 1)

/-- The reference strain and both local packet components are measured
only on purchased balls. No ready-made harmonic component or mode bill
is requested. The mixed branch retains its measured velocity jets. -/
theorem native_quadratic_harmonic_return
    (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m₀ rawRates cost U U U 0)
    (move : (cost.meanMovement 0:ℝ) ≤ 3) (last : (cost.meanError 0:ℝ) ≤ 3)
    (cover : MixedPrimaryCover (live) U)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tauₛ)
    (early : site.amplitude ≤ registeredQuadraticCeiling (max (early₀).1 (early₀).2) (3/160))
    (width : site.exponent = blockExponent r+2*(parsₛ).β)
    (small : site.amplitude ≤ physicalFeedbackEntryCap r ((pricesₛ).det 0) (max (fastₛ).1 (offerₛ).1))
    (o : «ι» → X) (b : {t : ℝ // 0 < t}) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody site.atlas site.center site.scale o b (G.origin t) (index t))
    (maskOn : ∀ t, (G.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o b (G.origin t) (index t))
    (size : (b:ℝ) ≤ 1)
    (fits : ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r+2*(parsₛ).β) → Real.sqrt (site.amplitude^y) ≤ b)
    (primary : ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r+2*(parsₛ).β) →
      ∀ a z, z ∈ site.obs a →
      let w : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (live).observedVelocityWindow U a orderₛ w ((bookₛ).2 0) tauₛ 0 z)
    (unique : Injective (fun c ↦ (G.origin c,index c)))
    (collar : 2 * materialGridRadius n b ≤ site.atlas.radius)
    (rooms : roomPaletteBound site phase wave G cover)
    (p : Fin G.count → QuarticModeField n M)
    (freq : Fin G.count → ℝ) (bound growth decay : ℝ) (hb : 0 ≤ bound)
    (strict : 0 < registeredHarmonicSlack (0 : Fin 3).succ widthₕ lossₕ growth decay)
    (tiny : site.amplitude ≤ registeredQuadraticCeiling
      ((nativeHarmonicMultiplicity «ι» n * 8 * (cost.primaryCount.coefficient : ℝ)) * bound)
      (registeredHarmonicSlack (0 : Fin 3).succ widthₕ lossₕ growth decay))
    (placed : ∀ a, singleₕ a →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
        nativeHarmonicBall site o b (G.origin (cell a)) (index (cell a)))
    (nonzero : ∀ a, singleₕ a → freq a ≠ 0)
    (localCost : ∀ a, singleₕ a → ∀ d z, z ∈ site.obs d →
      (site.chart d).symm z ∈ nativeHarmonicBall site o b (G.origin (cell a)) (index (cell a)) →
      let fee := bound * site.amplitude^(-growth - site.exponent*((0 : Fin 3).succ.val:ℝ))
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
        (ratesₛ 0).words j β basis ({W.blank with seed := 1} : Word)
          (site.chart (G.origin (cell a))) site.G site.slope site.amplitude rowsₛ ∧
        W.domain ∩ tsupport (maskAt a) ⊆ W.outerBody ∧ G.body (cell a) ⊆ W.domain ∧
        (site.chart (G.origin (cell a))).symm '' W.outerBody ⊆ site.window (G.origin (cell a)) ∧
        (W.exponent = blockExponent r ∨ W.exponent = blockExponent r+2*(parsₛ).β) ∧
        site.amplitude^(parsₛ).detLoss ≤ (cost.buffered.det 0:ℝ)*W.determinant ∧
        W.samples = G.body (cell a)) →
    ∃ A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U U U 0 Cut,
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder ((0 : Fin 3).val+2) ∧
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
        let D₀ := base.prepaidMaterialCell j (live) U U U 0 mask orderₛ
          ((pricesₛ).mask 0) ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ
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
  have discount := native_mixed_unit_discount site.positive site.small (by norm_num : (0:ℝ)<3/160) early
  have earlyMove := discount (early₀).1 (3/160) (le_max_left _ _) le_rfl
  have earlyLast := discount (early₀).2 (3/160) (le_max_right _ _) le_rfl
  obtain ⟨A,same,paid,order,carried,_,native,fields,velocity⟩ :=
    native_quadratic_grid_stage (q:=q) j β basis site phase wave G r m₀ rawRates cost
      mean move last harm p single bill cover many loss earlyMove earlyLast width small
      o b index body maskOn size fits primary overlap split
  rw [wavelength] at fields
  refine ⟨A,same,paid,order,carried _ ?_ ?_,native imag,fields,velocity⟩
  · intro c
    rw [maskOn]
    exact native_joint_grid_covers site o b (G.origin c) (index c)
  · intro a ha
    exact (placed a ha).trans (native_joint_grid_ball site o b (G.origin (cell a)) (index (cell a)))

#print axioms native_quadratic_harmonic_return

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
