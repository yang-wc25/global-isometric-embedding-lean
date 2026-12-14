import CriticalEmbedding.Feedback.SpatialFoldedSupport
import CriticalEmbedding.Feedback.SpatialModeReturn

/-! Solve a chosen family on the original spectrum. The raw inverse is
needed only at those indices. Both closed supports are retained for the
next order, together with the pointwise charge on the native partition. -/

noncomputable section
open Set Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

variable {Test M idx S F J : Type*} {n q : ℕ} [Fintype Test]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {price : ℕ → SamplingPrices Test}
  {minimum : ℕ → ℝ} {rawFee : ℕ → Pos} {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

variable {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
  (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
  {U V Z W C V' Z' : MixedPhysicalWeight Key n M} {i : Fin 3}

/-- An index may be rejected for the mixed solver even if it has two
letters. In particular a two-letter resonant direction may lack
the blank inverse required on an independent pair. -/
theorem ModeEntry.selected_modes
    (entry : ModeEntry (q:=q) j dual basis ag geometry collar
      orders loss price minimum rawFee metric r plan)
    (atlas : site.atlas = ag) (window : site.window = geometry.window)
    (tiny : site.amplitude ≤ fundedCap (q:=q) j dual basis ag geometry collar plan r)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card idx*2^n)
    (shape : Cut → (Key →₀ ℤ) → MixedIntegerWord Key idx S F n q)
    (keep : Fin G.count → Prop) [DecidablePred keep]
    (one : U.hasLetterOrder 1) (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3) :
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    (∀ b z, z ∈ site.obs b →
      ((occupiedFeedbackPalette U V Z i {(site.chart b).symm z}).card:ℝ) ≤
        ((price r).multiplicity*(price r).nodes:ℕ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n) →
    let L := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let g := quarticFeedbackBase (samplingGrade r) depth i
    let R := (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered
    let c := modeRates (q:=q) j dual basis ag geometry plan r i
    let raw := mixedGridWord L G.labels G.origin shape
    let mask := fun (a : Fin G.count) y =>
      G.partition (mixedGridCell G.labels a) ((L.chart (raw a).source).symm y)
    let data := RegisteredGridSpectrum.localReturnData j dual basis site phase wave G shape R g depth
    (∀ a, keep a → R.words j dual basis (raw a).blank (L.chart (raw a).source)
      L.G L.slope L.amplitude (g+3+depth)) →
    (∀ a, keep a → MixedWordNativeSource j (raw a) L U V Z i (g+3+depth) (mask a)) →
    (∀ a, keep a → G.body (mixedGridCell G.labels a) ⊆ (raw a).domain) →
    (∀ a, keep a → (L.chart (raw a).source).symm '' (raw a).outerBody ⊆ L.window (raw a).source) →
    (∀ a, keep a → blockExponent r ≤ (raw a).exponent ∧ (raw a).exponent ≤ L.exponent) →
    (∀ a, keep a → L.amplitude ^ (physicalFeedbackMargin r / 4) ≤
      (c.determinant : ℝ) * (raw a).determinant) →
    (∀ a, keep a → (raw a).seed ≤ (c.seed : ℝ) * L.amplitude ^ (-c.seedLoss) *
      L.δ ^ (-3 * (i.val : ℝ) / 2)) →
    (∀ a, keep a → G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ g a P ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (g+2) site.δ P.imagField
        (data.packetValue b z a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆
        tsupport (G.partition (mixedGridCell G.labels a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆
        closure (RegisteredGridSpectrum.localSourceSet site phase wave G a)) ∧
    quarticModeBill L i.succ g data keep := by
  intro P active
  let count := (plan.seed r).primaryCount
  let growth : ℝ≥0 := ⟨(count.loss:ℝ)*(P.β+P.η),
    mul_nonneg count.loss.2 (add_nonneg P.beta_pos.le P.eta_pos.le)⟩
  have letters (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ site.obs b) :
      ((occupiedFeedbackPalette U V Z i {(site.chart b).symm z}).card:ℝ) ≤
        (count.coefficient:ℝ)*site.amplitude^(-(growth:ℝ)) :=
    ModeEntry.letters (q:=q) j dual basis ag geometry collar entry _ site.amplitude
      site.positive site.small (active b z hz)
  obtain ⟨bought,small⟩ := entry.2 site atlas window tiny i count.coefficient growth le_rfl le_rfl
  intro L depth g R c raw mask data blank slow inside inWindow kind floor seed
  let installed := RegisteredGridSpectrum.localReturnWord j site phase wave G shape
  have cuts (x : M) : ((G.partition.fintsupport x).card:ℝ) ≤
      (c.cut:ℝ)*site.amplitude^(-c.cutLoss) := by
    change _ ≤ (nativeGridCountRate idx n:ℝ)*site.amplitude^(-(0:ℝ))
    rw [neg_zero, Real.rpow_zero, mul_one]
    have h : ((G.partition.fintsupport x).card:ℝ) ≤ (Fintype.card idx:ℝ)*2^n := by
      exact_mod_cast overlap x
    simpa only [nativeGridCountRate, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat] using h
  have band (a : Fin G.count) (ha : keep a) :=
    L.local_return_band r c.determinant (kind a ha) (floor a ha)
  have geom (a : Fin G.count) (ha : keep a) :
      R.words j dual basis (installed a) (site.chart (installed a).source)
        site.G site.slope site.amplitude (g+3+depth) :=
    RegisteredGridSpectrum.local_return_geometry j dual basis site phase wave G shape R g depth a
      (blank a ha) (slow a ha) (band a ha).2.1
  constructor
  · intro a ha
    exact RegisteredGridSpectrum.local_return_on_source j dual basis site phase wave G shape R g depth a
      (geom a ha) (inside a ha) (inWindow a ha) (band a ha).2.2.1 (band a ha).2.1
  · exact RegisteredGridSpectrum.bill_of_local_mode_price j dual basis site phase wave G shape
      one two three R c g depth count.coefficient growth keep bought
      (nativeGridFeedbackDepth_spec n r).2 small letters cuts
      (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) geom band seed

#print axioms ModeEntry.selected_modes
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
