import CriticalEmbedding.Feedback.Neon2TwoBandSplitWithGerm
import CriticalEmbedding.Feedback.Neon2CoarseFourthJet
import CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure
import CriticalEmbedding.Feedback.Neon2LeftRightPhases

/-!
# Enlarged-Room, Germ-Aware Two-Band Driven Closure (`Neon2TwoBandDrivenClosure`)

Closes the orchestration seam connecting `Neon2TwoBandRootEntrance`, `Neon2TwoBandSplitWithGerm`,
`Neon2Band0HighOrderReturn`, `Neon2CoarseHighOrderFourthBridge`, `Neon2TwoScaleCrossResponse`,
and `Neon2DrivenPhaseClosure`:

1. **Zero `live.uses` / Zero `hloc` (`carriedByRooms` + `on_rooms`)**:
   - Uses `RegisteredGridSpectrum.secondPriceGrid`, `thirdPriceGrid`, and `fourthPriceGrid`
     (`PhysicalSpatialQuarticAssembly.on_rooms`) together with `A.output.carriedByRooms windows G.palette`
     and `roomPaletteBound`, completely removing `tsupport (p a) ⊆ closure (localSourceSet G a)` and
     `live.uses A₀ / A₁` (which cannot hold for enlarged `bχ = O(d₀ * h^(-par.β))` Hermite rooms!).
2. **Enlarged Harmonic Cell Counting (`enlargedHistoryCellRate`, `R_harm * d₀ * h^(-par.β)`)**:
   - Replaces `historyFineCellRate` (`materialGridRadius n d₀`) by `enlargedHistoryCellRate «ι» n R_harm`,
     fitting cleanly inside `many.loss` (`enlarged_history_fine_return_loss`) whenever
     `(n : ℝ≥0) + (depthₛ : ℝ≥0) ≤ L_cnt`, with **ZERO change** to `par`, `book` losses, or `A_tight`!
3. **Band-0 (`x = e`, `v = d₀`) for Stages 0–1 & Uniform Fine (`x = fine`, `v = meshFine`) for Stage 2**:
   - Stage 0 (`A₀`) and Stage 1 (`A₁`) run via `exists_twoBand_split_stage_with_germ` at `x = e`,
     returning BOTH standard `d₀` / `meshFine` velocity windows (`enlarged_band0_coarse_return_read` +
     `observedVelocityWindow_mono_width`) AND arbitrary post-`par` order `J₂` Band-0 `d₀` velocity
     windows via `band0_highOrder_multiReceipts_of_germ` + `enlarged_band0_highOrder_return_modeVelocityWindow`.
   - Feeds `(hUvel_J₂, hYvel_J₂, hZmode_J₂)` straight into
     `Neon2CoarseHighOrderFourth.smul_mixedFourthZeroTensor_forcingJet_at_coarse` (with
     `coarseFourthTightScale = A_tight` by `rfl`!) to hand `hstage2Producer` the global unit
     `ForcingJet J₂ d₀` on `A_tight⁻¹ • E_40`!
   - Cross Stage (`A_R`) and Stage 2 (`A_{U_4}`) run at uniform `x = fine`, `v = meshFine`,
     closing `PhysicalQuarticPacketSolve` inside the `16`-book!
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

namespace CriticalEmbedding.Feedback.Neon2TwoBandDrivenClosure

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2CoarseHighOrderFourth
open CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn
open CriticalEmbedding.Feedback.Neon2TwoBandSplitWithGerm

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Width Downscaling & Enlarged-Cell Coarse Return Readers -/

section CoarseReturnReaders

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => CriticalEmbedding.E n
local notation "Word" => MixedIntegerWord Reg «ι» S (CriticalEmbedding.E n) n q
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Downscale `observedVelocityWindow` from a coarser width `v₂` to any finer width `v₁ ≤ v₂`
with ZERO change in rate (`max 1 (v₁ / v₂) = 1`). -/
theorem observedVelocityWindow_mono_width
    {κ : Type*} [DecidableEq κ]
    (L : MixedPhysicalSite κ «ι» n M) (W : MixedPhysicalWeight κ n M)
    (a : «ι») (N : ℕ) {v₁ v₂ : Pos} (hle : (v₁ : ℝ) ≤ (v₂ : ℝ))
    (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) (z : X)
    (hobs : L.observedVelocityWindow W a N v₂ rate τ prior z) :
    L.observedVelocityWindow W a N v₁ rate τ prior z := by
  obtain ⟨O, fees, opO, memO, subO, htab, hpays⟩ := hobs
  have hrat : max 1 ((v₁ : ℝ) / (v₂ : ℝ)) = 1 :=
    max_eq_left ((div_le_one v₂.property).mpr hle)
  refine ⟨O, fees, opO, memO, subO, fun p => ?_, hpays⟩
  have h1 := (htab p).1.change_width (v := v₁) le_rfl Subset.rfl Subset.rfl
  have h2 := (htab p).2.change_width (v := v₁) le_rfl Subset.rfl Subset.rfl
  rw [hrat, one_pow, one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- Lower the derivative order `N₁ ≤ N₂` of an `observedVelocityWindow` with ZERO change in rate. -/
theorem observedVelocityWindow_lower_order
    {κ : Type*} [DecidableEq κ]
    {L : MixedPhysicalSite κ «ι» n M} {W : MixedPhysicalWeight κ n M}
    {a : «ι»} {N₁ N₂ : ℕ} {v : Pos} {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ} {z : X}
    (hle : N₁ ≤ N₂) (hobs : L.observedVelocityWindow W a N₂ v rate τ prior z) :
    L.observedVelocityWindow W a N₁ v rate τ prior z := by
  obtain ⟨O, fees, opO, memO, subO, htab, hpays⟩ := hobs
  refine ⟨O, fees, opO, memO, subO, fun p => ?_, hpays⟩
  have h1 := (htab p).1.change_width (v := v) hle Subset.rfl Subset.rfl
  have h2 := (htab p).2.change_width (v := v) hle Subset.rfl Subset.rfl
  rw [div_self v.property.ne', max_self, one_pow, one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- Opaque parameter transport for `observedVelocityWindow`, avoiding `whnf` unfolding of
large `ForcingSeedRate` / `NativeGridSeedCosts` `let` bindings. -/
theorem observedVelocityWindow_congr_params
    {κ : Type*} [DecidableEq κ]
    {L : MixedPhysicalSite κ «ι» n M} {W : MixedPhysicalWeight κ n M}
    {a : «ι»} {N : ℕ} {v₁ v₂ : Pos} {r₁ r₂ : ForcingSeedRate} {τ₁ τ₂ : ℝ} {prior : ℕ} {z : X}
    (hv : v₁ = v₂) (hr : r₁ = r₂) (hτ : τ₁ = τ₂)
    (h : L.observedVelocityWindow W a N v₁ r₁ τ₁ prior z) :
    L.observedVelocityWindow W a N v₂ r₂ τ₂ prior z := by
  subst hv; subst hr; subst hτ; exact h

/-- Opaque parameter transport for `ModeVelocityWindow`, avoiding `whnf` unfolding. -/
theorem modeVelocityWindow_congr_params
    {κ : Type*} [DecidableEq κ]
    {L : MixedPhysicalSite κ «ι» n M} {W : MixedPhysicalWeight κ n M}
    {a : «ι»} {N : ℕ} {v₁ v₂ : Pos} {r₁ r₂ : ForcingSeedRate} {τ₁ τ₂ : ℝ} {prior : ℕ} {z : X}
    (hv : v₁ = v₂) (hr : r₁ = r₂) (hτ : τ₁ = τ₂)
    (h : ModeVelocityWindow L W a N v₁ r₁ τ₁ prior z) :
    ModeVelocityWindow L W a N v₂ r₂ τ₂ prior z := by
  subst hv; subst hr; subst hτ; exact h

/-- Opaque `τ` transport for the multi-letter prepaid slot support + velocity bound, preventing
Lean from unfolding `twoTierCost₁Padded` / `twoTierMiddle₁Padded` during `rw`. -/
theorem prepaid_slot_bound_congr_tau
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {K_c : NativeGridSeedCosts} {U V Z : Weight} {i : Fin 3}
    {site : MixedPhysicalSite Reg «ι» n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates}
    {A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_c U V Z i Cut}
    {base : Word} {mask : X → ℝ} {ord : ℕ}
    {mR r0 r1 r2 : ForcingSeedRate} {τ₁ τ₂ : ℝ} (hτ : τ₁ = τ₂)
    {a : Fin A.spectrum.count} {offer : ForcingSeedRate} {grade : ℕ}
    (h :
      let live := site.withMaterialPhases phase wave
      let D₀ := base.prepaidMaterialCell j live U V Z i mask ord mR r0 r1 r2 τ₁
      let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase D₀.source) (live.wavelength D₀.source)
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
      ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offer.value site.amplitude site.δ 0 1 ∧
        ∀ N ≤ grade + 2, ∀ v : Pos,
          let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
          let e_ch := site.chart D₀.source
          ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).1) fee ∧
          ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).2) fee) :
    let live := site.withMaterialPhases phase wave
    let D₀ := base.prepaidMaterialCell j live U V Z i mask ord mR r0 r1 r2 τ₂
    let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase D₀.source) (live.wavelength D₀.source)
    tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
    ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offer.value site.amplitude site.δ 0 1 ∧
      ∀ N ≤ grade + 2, ∀ v : Pos,
        let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
        let e_ch := site.chart D₀.source
        ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).1) fee ∧
        ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).2) fee := by
  subst hτ; exact h

/-- Opaque `τ` transport for the full multi-letter prepaid slot support + germ + velocity triple. -/
theorem prepaid_slot_germ_bound_congr_tau
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {K_c : NativeGridSeedCosts} {U V Z : Weight} {i : Fin 3}
    {site : MixedPhysicalSite Reg «ι» n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates}
    {A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_c U V Z i Cut}
    {base : Word} {mask : X → ℝ} {ord : ℕ}
    {mR r0 r1 r2 : ForcingSeedRate} {τ₁ τ₂ : ℝ} (hτ : τ₁ = τ₂)
    {a : Fin A.spectrum.count} {offer : ForcingSeedRate} {grade depthₛ : ℕ}
    (h :
      let live := site.withMaterialPhases phase wave
      let D₀ := base.prepaidMaterialCell j live U V Z i mask ord mR r0 r1 r2 τ₁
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
      ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offer.value site.amplitude site.δ 0 1 ∧
        ∀ N ≤ grade + 2, ∀ v : Pos,
          let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
          let e_ch := site.chart D₀.source
          ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).1) fee ∧
          ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).2) fee) :
    let live := site.withMaterialPhases phase wave
    let D₀ := base.prepaidMaterialCell j live U V Z i mask ord mR r0 r1 r2 τ₂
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
    ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offer.value site.amplitude site.δ 0 1 ∧
      ∀ N ≤ grade + 2, ∀ v : Pos,
        let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
        let e_ch := site.chart D₀.source
        ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).1) fee ∧
        ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).2) fee := by
  subst hτ; exact h

/-- Band-0 coarse (`v = d₀ = √(h ^ blockExponent r)`) multi-letter slot return when every
multi-letter word sits on Band 0 (`base.exponent = blockExponent r`). -/
theorem band0_coarse_return_slots
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : Weight} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (actual :
      let live := site.withMaterialPhases phase wave
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
      let orderₛ := quarticFeedbackSourceOrder m₀ depthₛ t.castSucc
      let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
      let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
      let tauₛ := parsₛ.β + parsₛ.η
      let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
      let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
      ((∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → Word,
        ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
          let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
          let mask := fun y : X => A.spectrum.partition (mixedGridCell A.spectrum.labels a)
            ((site.chart base.source).symm y)
          ((ratesₛ t.castSucc).words j β basis ({base.blank with seed := 1} : Word)
              (site.chart base.source) site.G site.slope site.amplitude orderₛ ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = blockExponent r) ∧
          let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask orderₛ
            (pricesₛ.mask t.castSucc) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
          let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase D₀.source) (live.wavelength D₀.source)
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
          ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offerₛ.2.value site.amplitude site.δ 0 1 ∧
            ∀ N ≤ grade₀ + 2, ∀ v : Pos,
              let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
              let e := site.chart D₀.source
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).2) fee))
    (k : Fin 3) (later : t.castSucc < k) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
    let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
    let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
    let N := quarticFeedbackSourceOrder m₀ depthₛ k
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
    ∃ (src : «ι») (domain samples body : Set X) (f : ℝ),
      let e := site.chart src
      let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase src) (live.wavelength src)
      (IsOpen domain ∧ body ⊆ samples ∧ samples ⊆ domain ∧
        domain ⊆ e.target ∧ e.symm '' body ⊆ site.window src) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body ∧
      e.symm '' body ⊆ tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a)) ∧
      (sourceₛ.times offerₛ.2).Pays site.amplitude site.δ tauₛ (t.val + 1) f ∧
      ForcingJet N d₀ domain samples (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet N d₀ domain samples (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f := by
  intro live depthₛ grade₀ ratesₛ windowsₛ pricesₛ parsₛ tauₛ bookₛ offerₛ sourceₛ N d₀ a ha
  rcases actual with pure | ⟨geometry, rows⟩
  · exact False.elim (Nat.not_succ_le_self 1 (ha.trans (pure a)))
  let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
  let c := mixedGridCell A.spectrum.labels a
  let e := site.chart base.source
  let mask := fun y : X => A.spectrum.partition c (e.symm y)
  let orderₛ := quarticFeedbackSourceOrder m₀ depthₛ t.castSucc
  let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask orderₛ
    (pricesₛ.mask t.castSucc) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
  obtain ⟨⟨geom, outer, inside, width⟩, carried, f, nn, bound, read⟩ := rows a ha
  have killed (y : X) (dead : mask y = 0) : D₀.forcing.1 y = 0 ∧ D₀.forcing.2 y = 0 := by
    simp only [D₀, MixedIntegerWord.prepaidMaterialCell, MixedIntegerWord.withFoldedSource,
      quarticFoldedSourceRows, dead, zero_smul, and_self]
  have placed : D₀.body ⊆ D₀.outerBody := by
    apply mixedWordBody_subset D₀.forcing geom.compact.isClosed
    intro y hy outside
    exact killed y (notMem_tsupport_iff_eventuallyEq.mp (fun h => outside (outer ⟨hy, h⟩))).eq_of_nhds
  have target : D₀.body ⊆ e.target :=
    placed.trans (geom.sampledBody.trans (geom.sample.trans geom.inChart))
  refine ⟨D₀.source, D₀.domain, D₀.samples, D₀.body, f,
    ⟨geom.openDomain, placed.trans geom.sampledBody, geom.sample, geom.inChart,
      (Set.image_mono placed).trans inside⟩, carried, ?_, ?_, ?_⟩
  · exact mixedWordBody_subset_material_support e D₀ (A.spectrum.partition c) target
      (fun y _ zero => killed y zero)
  · have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have paid : sourceₛ.Pays site.amplitude site.δ tauₛ t.val (sourceₛ.value site.amplitude site.δ tauₛ t.val) :=
      ⟨sourceₛ.value_nonneg site.positive.le dp.le _ _, le_rfl⟩
    have proportional : f ≤ sourceₛ.value site.amplitude site.δ tauₛ t.val *
        offerₛ.2.value site.amplitude site.δ 0 1 := by
      dsimp only [sourceₛ, bookₛ]
      rw [prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n) t.castSucc]
      exact bound
    apply paid.mul_slot site.positive dp nn
    refine proportional.trans (mul_le_mul_of_nonneg_left ?_ paid.nonneg)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dp.le _)
    apply mul_le_mul_of_nonneg_left _ offerₛ.2.coefficient.2
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (mul_le_mul_of_nonpos_left (add_nonneg parsₛ.beta_pos.le parsₛ.eta_pos.le)
        (neg_nonpos.mpr offerₛ.2.loss.2))
  · have below : N ≤ grade₀ + 2 := quarticFeedback_earlier_order m₀ depthₛ t.castSucc k later
    have hD₀exp : D₀.exponent = blockExponent r := width
    have ratio : max 1 ((d₀ : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent)) = 1 := by
      rw [hD₀exp]
      change max 1 ((d₀ : ℝ) / (d₀ : ℝ)) = 1
      rw [div_self d₀.property.ne', max_self]
    have jets := read N below d₀
    dsimp only at jets
    rw [ratio, one_pow, one_mul] at jets
    exact jets

/-- **Enlarged-Cell Band-0 Coarse (`v = d₀`) Return Reader**:
Combines `band0_coarse_return_slots` + `EnlargedBand0HighOrderHarmonicReceipts` (at `grade₀ + 2`,
where `band0HighOrderSingleRate sourceₛ (grade₀ + 2) = historyFineSingleRate sourceₛ grade₀` by `rfl`!)
+ `A.mean.jets` (already at `d₀`!) into `live.observedVelocityWindow A.output b N d₀ fee tauₛ (t.val + 1) z`,
whose rate `fee` equals `((bookOf (historyFineReturnBook cost t extra_enlarged)).2 t.succ)`! -/
theorem enlarged_band0_coarse_return_read
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : Weight} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (actual :
      let live := site.withMaterialPhases phase wave
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
      let orderₛ := quarticFeedbackSourceOrder m₀ depthₛ t.castSucc
      let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
      let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
      let tauₛ := parsₛ.β + parsₛ.η
      let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
      let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
      ((∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → Word,
        ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
          let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
          let mask := fun y : X => A.spectrum.partition (mixedGridCell A.spectrum.labels a)
            ((site.chart base.source).symm y)
          ((ratesₛ t.castSucc).words j β basis ({base.blank with seed := 1} : Word)
              (site.chart base.source) site.G site.slope site.amplitude orderₛ ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = blockExponent r) ∧
          let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask orderₛ
            (pricesₛ.mask t.castSucc) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
          let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase D₀.source) (live.wavelength D₀.source)
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
          ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offerₛ.2.value site.amplitude site.δ 0 1 ∧
            ∀ N ≤ grade₀ + 2, ∀ v : Pos,
              let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
              let e := site.chart D₀.source
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).2) fee))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β +
       (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).η))
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (A.spectrum.origin c, idx c)))
    (sourceBody : ∀ c, A.spectrum.body c =
      site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c))
    (width : site.exponent = blockExponent r +
      2 * (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)
    (R_harm fixed growth : ℝ≥0)
    (one : EnlargedBand0HighOrderHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A
      origin mesh idx R_harm (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc + 2) fixed growth) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
    let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
    let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cellCount := enlargedHistoryCellRate «ι» n R_harm pricesₛ.primaryCount
    let rate := historyFineSingleRate sourceₛ grade₀ fixed growth
    let manyₛ := mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount
      (ForcingSeedRate.fixed (nativeGridCountRate «ι» n)) (sourceₛ.times offerₛ.2)
    let combined := (cellCount.times rate).plus manyₛ
    let fee := (cost.mean t).plus ((ForcingSeedRate.fixed (pricesₛ.chart t)).times combined)
    ∀ k : Fin 3, t.castSucc < k → ∀ b z, z ∈ site.obs b →
      live.observedVelocityWindow A.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
        d₀ fee tauₛ (t.val + 1) z := by
  classical
  intro live depthₛ grade₀ ratesₛ windowsₛ pricesₛ parsₛ tauₛ bookₛ offerₛ sourceₛ d₀
    cellCount rate manyₛ combined fee k later b z hz
  let N := quarticFeedbackSourceOrder m₀ depthₛ k
  let p := (site.chart b).symm z
  let rad := (R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-parsₛ.β)
  let cells := Finset.univ.filter (fun c : Cut =>
    (tsupport (A.spectrum.partition c)).Nonempty ∧
    site.chart (A.spectrum.origin c) p ∈ closedBall
      (nativeGridCenter (origin (A.spectrum.origin c)) mesh (idx c)) rad)
  have bill := enlarged_history_fine_return_cells (t := t) site phase wave cover rooms
    parsₛ.β tauₛ parsₛ.beta_pos.le (le_add_of_nonneg_right parsₛ.eta_pos.le) R_harm
    pricesₛ.primaryCount charged loss origin mesh idx unique p
  have below : N ≤ grade₀ + 2 := quarticFeedback_earlier_order m₀ depthₛ t.castSucc k later
  have mixed := band0_coarse_return_slots j β basis site phase wave r m₀ rawRates cost A actual k later
  have hd₀SqPos : 0 < site.amplitude ^ blockExponent r := Real.rpow_pos_of_pos site.positive _
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hδLe : site.δ ≤ site.amplitude ^ blockExponent r := by
    change site.amplitude ^ site.exponent ≤ site.amplitude ^ blockExponent r
    rw [width]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) parsₛ.beta_pos.le))
  have hd₀Le1 : (d₀ : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le)).trans_eq
      Real.sqrt_one
  have per (a : Fin A.spectrum.count) :
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        let e := site.chart o
        let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase o) (live.wavelength o)
        ((IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
          domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body) ∧
        (ForcingJet N d₀ domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
          ForcingJet N d₀ domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f) ∧
        ((mixedGridLabel A.spectrum.labels a).support.card ≤ 1 → p ∈ e.symm '' body →
          mixedGridCell A.spectrum.labels a ∈ cells ∧ rate.Pays site.amplitude site.δ tauₛ (t.val + 1) f) ∧
        (2 ≤ (mixedGridLabel A.spectrum.labels a).support.card → p ∈ e.symm '' body →
          p ∈ tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a)) ∧
          (sourceₛ.times offerₛ.2).Pays site.amplitude site.δ tauₛ (t.val + 1) f) := by
    by_cases hs : (mixedGridLabel A.spectrum.labels a).support.card ≤ 1
    · let c := mixedGridCell A.spectrum.labels a
      have active : (tsupport (A.spectrum.partition c)).Nonempty := by
        have selected : mixedGridLabel A.spectrum.labels a ∈ A.spectrum.labels c :=
          (mixedGridIndex A.spectrum.labels a).2.property
        unfold RegisteredGridSpectrum.labels at selected
        obtain ⟨_, _, _, w, hw, _⟩ := selectedReturnWordSet_spec selected
        rw [sourceBody] at hw
        obtain ⟨x, hx, _⟩ := hw
        exact ⟨x, hx⟩
      obtain ⟨owner, D₀, B₀, u, f, op, inside, target, window, ball, carried, span, re, im, amount⟩ :=
        one a hs
      let e := site.chart owner
      let held := tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField
      let body := B₀ ∩ e.symm ⁻¹' held
      have supported : held ⊆ e.symm '' body := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := carried hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      obtain ⟨pay, first, second, spent⟩ :=
        band0_highOrder_home site.positive hδPos hd₀SqPos hδLe span sourceₛ fixed growth re im amount
      have hfirstN : ForcingJet N d₀ D₀ B₀ (fun x => (fullIntegerVelocityOperators
          (WeightCarrierTable.integer A.output.weight A.output.label (live.phase owner) (live.wavelength owner))
          e x (some a)).1) pay := by
        have h := first.change_width (v := d₀) below Subset.rfl Subset.rfl
        rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h
        exact h
      have hsecondN : ForcingJet N d₀ D₀ B₀ (fun x => (fullIntegerVelocityOperators
          (WeightCarrierTable.integer A.output.weight A.output.label (live.phase owner) (live.wavelength owner))
          e x (some a)).2) pay := by
        have h := second.change_width (v := d₀) below Subset.rfl Subset.rfl
        rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h
        exact h
      refine ⟨owner, D₀, B₀, body, pay,
        ⟨⟨op, inter_subset_left, inside, target, (Set.image_mono inter_subset_left).trans window⟩, supported⟩,
        ⟨hfirstN, hsecondN⟩, ?_, fun h => False.elim (Nat.not_succ_le_self 1 (h.trans hs))⟩
      intro _ touched
      obtain ⟨x, hx, eq⟩ := touched
      have present : p ∈ held := by rw [← eq]; exact hx.2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, active, ball p present⟩, spent⟩
    · obtain ⟨o, D₀, S₀, B₀, f, geo, supp, mask, paid, rows⟩ := mixed a (Nat.lt_of_not_ge hs)
      exact ⟨o, D₀, S₀, B₀, f, ⟨geo, supp⟩, rows,
        fun h => False.elim (hs h), fun _ h => ⟨mask h, paid⟩⟩
  choose owner domain samples body feeA rows using per
  let active := activeIntegerPacketModes site.chart owner body b z
  have occupied (a) (ha : a ∈ active) : p ∈ (site.chart (owner a)).symm '' body a :=
    (Finset.mem_filter.mp ha).2
  have tauNN : 0 ≤ tauₛ := add_nonneg parsₛ.beta_pos.le parsₛ.eta_pos.le
  have spent : combined.Pays site.amplitude site.δ tauₛ (t.val + 1) (∑ a ∈ active, feeA a) :=
    history_fine_return_active site phase wave A.spectrum cover rooms overlap
      tauₛ tauNN pricesₛ.primaryCount cellCount rate (sourceₛ.times offerₛ.2) charged loss
      p active feeA cells bill (fun a ha h => (rows a).2.2.1 h (occupied a ha))
        (fun a ha h => (rows a).2.2.2 h (occupied a ha))
  have transition := (cost.physicalAtlasPrices_spec live r m₀).2.2 t k
  obtain ⟨O, f, op, hit, target, observed, total⟩ :=
    MixedPhysicalWeight.returned_velocity_mode_window A.output site phase wave N d₀ hd₀Le1
      owner domain samples body (fun a => (rows a).1.1) (fun a => (rows a).1.2)
      feeA (fun a => (rows a).2.1) (pricesₛ.chart t) transition combined tauₛ (t.val + 1) b z hz spent
  obtain ⟨meanFee, paidMean, derivatives⟩ := A.mean.jets t rfl b z hz
  obtain ⟨fees, table, price⟩ := MixedPhysicalWeight.returned_velocity_window_of_modes
    A.output site phase wave N d₀ (cost.mean t) ((ForcingSeedRate.fixed (pricesₛ.chart t)).times combined)
    tauNN (t.val + 1) b z (∑ u, meanFee u) paidMean
    (fun l hl => finiteNormalMean_observed_jet live A.mean.summands b z hz l _ _
      d₀.property.le le_rfl meanFee (fun u => derivatives u l (hl.trans below)))
    O f op hit target observed total
  exact ⟨O, fees, op, hit, target, table, price⟩

/-- **Unpadded Zero-Mean Stage-1 Return (`A₁.mean.count = 0`)**:
Because `A₁.mean.count = 0`, `A₁.output.weight.mean = 0`, so Stage-1's velocity window is paid by
the UNPADDED rate `((bookOf last₁).2 2)` (`last₁ := historyFineReturnBook middle₁ 1 extra₁`) even
though `A₁` was constructed on the padded cost book `mid₁p`! -/
theorem enlarged_zeroMean_stage1_return_window
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : Weight}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K_actual K_unpad : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    (hsrcEq :
      (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ (nativeGridFeedbackDepth n r)
        (fun s => (rawRates s).buffered)
        (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
        (nativeGridCountRate «ι» n)).1 1 =
      (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ (nativeGridFeedbackDepth n r)
        (fun s => (rawRates s).buffered)
        (K_unpad.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
        (nativeGridCountRate «ι» n)).1 1)
    (hpcEq : K_actual.primaryCount = K_unpad.primaryCount)
    (hdetEq : (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).det 1 =
      (K_unpad.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).det 1)
    (hchEq : (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).chart 1 =
      (K_unpad.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).chart 1)
    (hCnt : (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0) ≤ K_unpad.primaryCount.loss)
    (R_harm fixed₁ growth₁ : ℝ≥0)
    (hgrowth₁ : growth₁ ≤ ((2 * nativeGridFeedbackDepth n r + 3 : ℕ) : ℝ≥0))
    (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U V Z 1 Cut)
    (hcount : A₁.mean.count = 0)
    (actual :
      let live := site.withMaterialPhases phase wave
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₁ := quarticFeedbackBase m₀ depthₛ 1
      let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
      let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
      let pricesₛ := K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let tauₛ := samp.β + samp.η
      let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
      let offer₁ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        (ratesₛ 1) grade₁ depthₛ (pricesₛ.det 1)
      ((∀ a : Fin A₁.spectrum.count, (mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → Word,
        ∀ a : Fin A₁.spectrum.count, 2 ≤ (mixedGridLabel A₁.spectrum.labels a).support.card →
          let base := mixedGridWord live A₁.spectrum.labels A₁.spectrum.origin geometry a
          let mask := fun y : X => A₁.spectrum.partition (mixedGridCell A₁.spectrum.labels a)
            ((site.chart base.source).symm y)
          ((ratesₛ 1).words j β basis ({base.blank with seed := 1} : Word)
              (site.chart base.source) site.G site.slope site.amplitude order₁ ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = blockExponent r) ∧
          let D₀ := base.prepaidMaterialCell j live U V Z 1 mask order₁
            (pricesₛ.mask 1) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
          let T := WeightCarrierTable.integer A₁.output.weight A₁.output.label (live.phase D₀.source) (live.wavelength D₀.source)
          tsupport (A₁.modes a).realField ∪ tsupport (A₁.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
          ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offer₁.2.value site.amplitude site.δ 0 1 ∧
            ∀ N ≤ grade₁ + 2, ∀ v : Pos,
              let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
              let e := site.chart D₀.source
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).2) fee))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave A₁.spectrum cover)
    (overlap : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (charged : cover.countRate ≤ K_unpad.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (K_unpad.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (A₁.spectrum.origin c, idx c)))
    (sourceBody : ∀ c, A₁.spectrum.body c =
      site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c))
    (width : site.exponent = blockExponent r + 2 * samp.β)
    (one : EnlargedBand0HighOrderHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave
      r m₀ rawRates K_actual A₁ origin mesh idx R_harm
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 1 + 2) fixed₁ growth₁) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        m₀ depthₛ ratesₛ (pricesOf K) (nativeGridCountRate «ι» n)
    let cellCount := enlargedHistoryCellRate «ι» n R_harm (pricesOf K_unpad).primaryCount
    let src₁ := ((bookOf K_unpad).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ growth₁
    let extra₁ := (pricesOf K_unpad).chart 1 * (cellCount.times rate₁).coefficient
    let last₁ := historyFineReturnBook K_unpad 1 extra₁
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ b z, z ∈ site.obs b →
      live.observedVelocityWindow A₁.output b (quarticFeedbackSourceOrder m₀ depthₛ 2)
        d₀ ((bookOf last₁).2 2) (samp.β + samp.η) 2 z := by
  classical
  intro live depthₛ ratesₛ pricesOf bookOf cellCount src₁ rate₁ extra₁ last₁ d₀ b z hz
  let N := quarticFeedbackSourceOrder m₀ depthₛ 2
  let grade₁ := quarticFeedbackBase m₀ depthₛ 1
  let offer₁ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    (ratesₛ 1) grade₁ depthₛ ((pricesOf K_unpad).det 1)
  let many₁ := mixedActiveSeedRate 3 (pricesOf K_unpad).primaryCount
    (ForcingSeedRate.fixed (nativeGridCountRate «ι» n)) (src₁.times offer₁.2)
  let combined₁ := (cellCount.times rate₁).plus many₁
  -- 1. Build mode-only velocity window on `d₀` paid by `(chart 1) * combined₁`
  have hbelow : N ≤ grade₁ + 2 := quarticFeedback_earlier_order m₀ depthₛ 1 2 (by decide)
  have hactual :
      ((∀ a : Fin A₁.spectrum.count, (mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → Word,
        ∀ a : Fin A₁.spectrum.count, 2 ≤ (mixedGridLabel A₁.spectrum.labels a).support.card →
          let base := mixedGridWord live A₁.spectrum.labels A₁.spectrum.origin geometry a
          let mask := fun y : X => A₁.spectrum.partition (mixedGridCell A₁.spectrum.labels a)
            ((site.chart base.source).symm y)
          ((ratesₛ 1).words j β basis ({base.blank with seed := 1} : Word)
              (site.chart base.source) site.G site.slope site.amplitude
              (quarticFeedbackSourceOrder m₀ depthₛ 1) ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = blockExponent r) ∧
          let D₀ := base.prepaidMaterialCell j live U V Z 1 mask (quarticFeedbackSourceOrder m₀ depthₛ 1)
            ((pricesOf K_actual).mask 1) ((bookOf K_actual).2 0) ((bookOf K_actual).2 1) ((bookOf K_actual).2 2)
            ((pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
              ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual).β +
             (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
              ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual).η)
          let T := WeightCarrierTable.integer A₁.output.weight A₁.output.label (live.phase D₀.source) (live.wavelength D₀.source)
          tsupport (A₁.modes a).realField ∪ tsupport (A₁.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
          ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
              (ratesₛ 1) grade₁ depthₛ ((pricesOf K_actual).det 1)).2.value site.amplitude site.δ 0 1 ∧
            ∀ N' ≤ grade₁ + 2, ∀ v : Pos,
              let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N' * f
              let e := site.chart D₀.source
              ForcingJet N' v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
              ForcingJet N' v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).2) fee) := by
    simpa only [hparEq] using actual
  have hτnn : 0 ≤ samp.β + samp.η := add_nonneg samp.beta_pos.le samp.eta_pos.le
  have hmixed := band0_coarse_return_slots (q := q) (t := (1 : Fin 2)) j β basis site phase wave
    r m₀ rawRates K_actual A₁ hactual 2 (by decide)
  let p := (site.chart b).symm z
  let rad := (R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-samp.β)
  let cells := Finset.univ.filter (fun c : Cut =>
    (tsupport (A₁.spectrum.partition c)).Nonempty ∧
    site.chart (A₁.spectrum.origin c) p ∈ closedBall
      (nativeGridCenter (origin (A₁.spectrum.origin c)) mesh (idx c)) rad)
  have hbill := enlarged_history_fine_return_cells (t := (1 : Fin 2)) site phase wave cover rooms
    samp.β (samp.β + samp.η) samp.beta_pos.le (le_add_of_nonneg_right samp.eta_pos.le) R_harm
    (pricesOf K_unpad).primaryCount charged loss origin mesh idx unique p
  have hd₀SqPos : 0 < site.amplitude ^ blockExponent r := Real.rpow_pos_of_pos site.positive _
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hδLe : site.δ ≤ site.amplitude ^ blockExponent r := by
    change site.amplitude ^ site.exponent ≤ site.amplitude ^ blockExponent r
    rw [width]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) samp.beta_pos.le))
  have hd₀Le1 : (d₀ : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le)).trans_eq
      Real.sqrt_one
  have hsrcPos : ((bookOf K_actual).1 1).positiveRate = src₁ := by dsimp only [src₁]; rw [hsrcEq]
  have hofferEq : prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) grade₁ depthₛ ((pricesOf K_actual).det 1) = offer₁ := by
    dsimp only [offer₁]; rw [hdetEq]
  have per (a : Fin A₁.spectrum.count) :
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        let e := site.chart o
        let T := WeightCarrierTable.integer A₁.output.weight A₁.output.label (live.phase o) (live.wavelength o)
        ((IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
          domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
          tsupport (A₁.modes a).realField ∪ tsupport (A₁.modes a).imagField ⊆ e.symm '' body) ∧
        (ForcingJet N d₀ domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
          ForcingJet N d₀ domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f) ∧
        ((mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1 → p ∈ e.symm '' body →
          mixedGridCell A₁.spectrum.labels a ∈ cells ∧ rate₁.Pays site.amplitude site.δ (samp.β + samp.η) 2 f) ∧
        (2 ≤ (mixedGridLabel A₁.spectrum.labels a).support.card → p ∈ e.symm '' body →
          p ∈ tsupport (A₁.spectrum.partition (mixedGridCell A₁.spectrum.labels a)) ∧
          (src₁.times offer₁.2).Pays site.amplitude site.δ (samp.β + samp.η) 2 f) := by
    by_cases hs : (mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1
    · let c := mixedGridCell A₁.spectrum.labels a
      have active : (tsupport (A₁.spectrum.partition c)).Nonempty := by
        have selected : mixedGridLabel A₁.spectrum.labels a ∈ A₁.spectrum.labels c :=
          (mixedGridIndex A₁.spectrum.labels a).2.property
        unfold RegisteredGridSpectrum.labels at selected
        obtain ⟨_, _, _, w, hw, _⟩ := selectedReturnWordSet_spec selected
        rw [sourceBody] at hw
        obtain ⟨x, hx, _⟩ := hw
        exact ⟨x, hx⟩
      obtain ⟨owner, D₀, B₀, u, f, op, inside, target, window, ball, carried, span, re, im, amount⟩ :=
        one a hs
      let e := site.chart owner
      let held := tsupport (A₁.modes a).realField ∪ tsupport (A₁.modes a).imagField
      let body := B₀ ∩ e.symm ⁻¹' held
      have supported : held ⊆ e.symm '' body := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := carried hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      have hamount : (u : ℝ) ^ 3 * f ≤ src₁.value site.amplitude site.δ (samp.β + samp.η) 1 *
          site.amplitude ^ (-(growth₁ : ℝ) * (samp.β + samp.η)) * (fixed₁ : ℝ) := by
        dsimp only [Fin.castSucc_one] at amount
        rw [hparEq, hsrcPos] at amount
        exact amount
      obtain ⟨pay, first, second, spent⟩ :=
        band0_highOrder_home site.positive hδPos hd₀SqPos hδLe span src₁ fixed₁ growth₁ re im hamount
      have hfirstN : ForcingJet N d₀ D₀ B₀ (fun x => (fullIntegerVelocityOperators
          (WeightCarrierTable.integer A₁.output.weight A₁.output.label (live.phase owner) (live.wavelength owner))
          e x (some a)).1) pay := by
        have h := first.change_width (v := d₀) hbelow Subset.rfl Subset.rfl
        rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h
        exact h
      have hsecondN : ForcingJet N d₀ D₀ B₀ (fun x => (fullIntegerVelocityOperators
          (WeightCarrierTable.integer A₁.output.weight A₁.output.label (live.phase owner) (live.wavelength owner))
          e x (some a)).2) pay := by
        have h := second.change_width (v := d₀) hbelow Subset.rfl Subset.rfl
        rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h
        exact h
      refine ⟨owner, D₀, B₀, body, pay,
        ⟨⟨op, inter_subset_left, inside, target, (Set.image_mono inter_subset_left).trans window⟩, supported⟩,
        ⟨hfirstN, hsecondN⟩, ?_, fun h => False.elim (Nat.not_succ_le_self 1 (h.trans hs))⟩
      intro _ touched
      obtain ⟨x, hx, eq⟩ := touched
      have present : p ∈ held := by rw [← eq]; exact hx.2
      have hball' : site.chart (A₁.spectrum.origin c) p ∈
          closedBall (nativeGridCenter (origin (A₁.spectrum.origin c)) mesh (idx c)) rad := by
        have hb := ball p present
        rw [hparEq] at hb
        exact hb
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, active, hball'⟩, spent⟩
    · obtain ⟨o, D₀, S₀, B₀, f, geo, supp, mask, paid, rows⟩ := hmixed a (Nat.lt_of_not_ge hs)
      have hpaid' : (src₁.times offer₁.2).Pays site.amplitude site.δ (samp.β + samp.η) 2 f := by
        dsimp only [Fin.castSucc_one] at paid
        rw [hparEq, hsrcPos, hofferEq] at paid
        exact paid
      exact ⟨o, D₀, S₀, B₀, f, ⟨geo, supp⟩, rows,
        fun h => False.elim (hs h), fun _ h => ⟨mask h, hpaid'⟩⟩
  choose owner domain samples body feeA rows using per
  let active := activeIntegerPacketModes site.chart owner body b z
  have occupied (a) (ha : a ∈ active) : p ∈ (site.chart (owner a)).symm '' body a :=
    (Finset.mem_filter.mp ha).2
  have spent : combined₁.Pays site.amplitude site.δ (samp.β + samp.η) 2 (∑ a ∈ active, feeA a) :=
    history_fine_return_active site phase wave A₁.spectrum cover rooms overlap
      (samp.β + samp.η) hτnn (pricesOf K_unpad).primaryCount cellCount rate₁ (src₁.times offer₁.2)
      charged loss p active feeA cells hbill (fun a ha h => (rows a).2.2.1 h (occupied a ha))
        (fun a ha h => (rows a).2.2.2 h (occupied a ha))
  have transition := (K_unpad.physicalAtlasPrices_spec live r m₀).2.2 1 2
  obtain ⟨O, f, op, hit, target, observed, total⟩ :=
    MixedPhysicalWeight.returned_velocity_mode_window A₁.output site phase wave N d₀ hd₀Le1
      owner domain samples body (fun a => (rows a).1.1) (fun a => (rows a).1.2)
      feeA (fun a => (rows a).2.1) ((pricesOf K_unpad).chart 1) transition combined₁ (samp.β + samp.η) 2 b z hz spent
  have hzeroMean : A₁.output.weight.mean = 0 := by
    change (∑ u ∈ (Finset.univ : Finset (Fin A₁.mean.count)), (A₁.mean.summands u).field) = 0
    exact Finset.sum_eq_zero (fun u _ => False.elim (Nat.not_lt_zero u.val (lt_of_lt_of_eq u.isLt hcount)))
  have hzeroPays : (K_unpad.mean 1).Pays site.amplitude site.δ (samp.β + samp.η) 2 0 :=
    ⟨le_rfl, (K_unpad.mean 1).value_nonneg site.positive.le hδPos.le _ _⟩
  have hzeroJets : ∀ l ≤ N, (d₀ : ℝ) ^ l *
      ‖iteratedFDeriv ℝ (l + 1) (A₁.output.weight.mean ∘ ((live.chart b).symm : X → M)) z‖ ≤ 0 := by
    intro l _
    have hcomp : A₁.output.weight.mean ∘ ((live.chart b).symm : X → M) = fun _ => (0 : CriticalEmbedding.E (criticalDim n)) := by
      funext y; simp [hzeroMean]
    rw [hcomp, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l), Pi.zero_apply, norm_zero, mul_zero]
  obtain ⟨fees, table, price⟩ := MixedPhysicalWeight.returned_velocity_window_of_modes
    A₁.output site phase wave N d₀ (K_unpad.mean 1)
    ((ForcingSeedRate.fixed ((pricesOf K_unpad).chart 1)).times combined₁)
    hτnn 2 b z 0 hzeroPays hzeroJets O f op hit target observed total
  -- Rewrite fee rate to `(bookOf last₁).2 2` via `history_fine_return_book` + `enlarged_history_fine_return_loss`!
  have hbookUp := history_fine_return_book (q := q) j β basis site.atlas
    ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_unpad 1 cellCount rate₁
  have hlossLe := enlarged_history_fine_return_loss (q := q) (t := (1 : Fin 2)) j β basis site
    r m₀ rawRates K_unpad hCnt R_harm hgrowth₁
  have hbookEq : (bookOf last₁).2 2 =
      (K_unpad.mean 1).plus ((ForcingSeedRate.fixed ((pricesOf K_unpad).chart 1)).times combined₁) :=
    hbookUp.2.2.2 hlossLe
  rw [hbookEq]
  exact ⟨O, fees, op, hit, target, table, price⟩

end CoarseReturnReaders

/-! ## Section 2: `on_rooms` Grid Helpers, Letter Orders & Enlarged Driven Stage Packaging -/

section OnRoomsAndPackaging

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => CriticalEmbedding.E n
local notation "Weight" => MixedPhysicalWeight Reg n M

theorem physicalGridPartition_in_chart
    (L : MixedPhysicalSite Reg «ι» n M) (origin : «ι» → X) (mesh : Pos)
    (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (origin i) mesh x) ⊆ box)
    (c : (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))) :
    tsupport (physicalGridPartition L.atlas L.center L.scale origin mesh box enough c) ⊆
      (L.chart c.val.1).source := by
  intro x hx
  exact L.atlas.subordinate c.val.1
    (physicalGridMask_tsupport L.atlas L.center L.scale origin mesh c.val.1 c.val.2 hx)

theorem hasLetterOrder_mono {κ : Type*} [DecidableEq κ] {W : MixedPhysicalWeight κ n M}
    {k₁ k₂ : ℕ} (h : W.hasLetterOrder k₁) (hle : k₁ ≤ k₂) : W.hasLetterOrder k₂ := by
  intro a
  obtain ⟨P, word⟩ := h a
  refine ⟨P, ?_⟩
  have hadd := integerPrimaryWords_add word (integerPrimaryWords_zero_mem P (k₂ - k₁))
  rw [add_zero, Nat.add_sub_of_le hle] at hadd
  exact hadd

theorem hasLetterOrder_append_mono {κ : Type*} [DecidableEq κ] {W₁ W₂ : MixedPhysicalWeight κ n M}
    {k₁ k₂ k : ℕ} (h₁ : W₁.hasLetterOrder k₁) (h₂ : W₂.hasLetterOrder k₂)
    (hle₁ : k₁ ≤ k) (hle₂ : k₂ ≤ k) : (appendMixedWeight W₁ W₂).hasLetterOrder k := by
  intro a
  dsimp only [appendMixedWeight]
  cases finSumFinEquiv.symm a with
  | inl a₁ => exact hasLetterOrder_mono h₁ hle₁ a₁
  | inr a₂ => exact hasLetterOrder_mono h₂ hle₂ a₂

theorem hasOnlyLeftLabels_of_stage_palette
    {L : MixedPhysicalSite Reg «ι» n M} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (hpalLeft : ∀ c, ∀ l ∈ G.palette c, ∃ k, l = Sum.inl k)
    (W : Weight) (hcnt : W.weight.count = G.count)
    (hlab : ∀ a : Fin W.weight.count, W.label a = mixedGridLabel G.labels ⟨a.val, lt_of_lt_of_eq a.isLt hcnt⟩) :
    Neon2TwoScale.HasOnlyLeftLabels W := by
  intro a k
  let a' : Fin G.count := ⟨a.val, lt_of_lt_of_eq a.isLt hcnt⟩
  have hsel : mixedGridLabel G.labels a' ∈
      selectedReturnWordSet (G.palette (mixedGridCell G.labels a')) (i.val + 2)
        (G.body (mixedGridCell G.labels a')) (L.forcing U V Z i (G.origin (mixedGridCell G.labels a'))) :=
    (mixedGridIndex G.labels a').2.property
  have hsupp := (selectedReturnWordSet_spec hsel).2.1
  rw [hlab a]
  by_contra hne
  have hmem : Sum.inr k ∈ (mixedGridLabel G.labels a').support := Finsupp.mem_support_iff.mpr hne
  obtain ⟨k', hk'⟩ := hpalLeft (mixedGridCell G.labels a') (Sum.inr k) (hsupp hmem)
  exact Sum.inr_ne_inl hk'

theorem occupiedLetters_left_of_hasOnlyLeftLabels {W : Weight}
    (hL : Neon2TwoScale.HasOnlyLeftLabels W) (B : Set M) :
    ∀ l ∈ W.occupiedLetters B, ∃ k, l = Sum.inl k := by
  intro l hl
  obtain ⟨a, _, hmem⟩ := Finset.mem_biUnion.mp hl
  cases l with
  | inl k => exact ⟨k, rfl⟩
  | inr k => exact False.elim ((Finsupp.mem_support_iff.mp hmem) (hL a k))

/-- Single-letter harmonic stage for Stage 2 (`i = 2`) with enlarged support containment
`tsupport (p a) ⊆ windows (cell a)` — ZERO `localSourceSet` / `live.uses` required! -/
structure EnlargedDrivenStage
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (windows : Cut → Set M) where
  harm : QuarticComponentData n «ι» G.count
  p : Fin G.count → QuarticModeField n M
  hsingle : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
    G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i) a (p a)
  hbill : quarticModeBill (site.withMaterialPhases phase wave) i.succ
    (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i) harm
    (fun a => (mixedGridLabel G.labels a).support.card ≤ 1)
  hwin : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
    tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windows (mixedGridCell G.labels a)

/-- Single-letter harmonic stage for Band-0 Stages 0–1 (`t : Fin 2`) supplying BOTH:
- enlarged support containment in `windows (cell a)` (for `carriedByRooms`),
- standard Band-0 `EnlargedBand0HighOrderHarmonicReceipts` at `grade₀ + 2`, AND
- arbitrary post-`par` order `J₂` `EnlargedBand0HighOrderHarmonicReceipts` at `J₂`! -/
structure EnlargedBand0ReceiptStage
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (K_actual : NativeGridSeedCosts)
    (origin : «ι» → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (R_harm : ℝ≥0) (J₂ : ℕ) (fixedStd fixedJ₂ growth : ℝ≥0)
    {U V Z : Weight} {t : Fin 2}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (windows : Cut → Set M)
    extends EnlargedDrivenStage site phase wave r m₀ G windows where
  hreceiptStd : ∀ (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U V Z t.castSucc Cut),
    A.spectrum = G →
    (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b) →
    EnlargedBand0HighOrderHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A
      origin mesh cellIdx R_harm (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc + 2)
      fixedStd growth
  hreceiptJ₂ : ∀ (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U V Z t.castSucc Cut),
    A.spectrum = G →
    (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b) →
    EnlargedBand0HighOrderHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A
      origin mesh cellIdx R_harm J₂ fixedJ₂ growth

end OnRoomsAndPackaging

/-! ## Section 3: Complete Enlarged-Room Two-Band Driven Closure -/

section TwoBandDrivenClosure

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "X" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Weight" => MixedPhysicalWeight Reg n M

private theorem tb_quarticWeightPrices_of_stage
    {Cut : Type*} [Fintype Cut]
    {site : MixedPhysicalSite Reg «ι» n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {r m₀ m_exit : ℕ} (hm : m_exit ≤ m₀)
    {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U V Z : Weight} {i : Fin 3}
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut) :
    ∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices i.succ
        (mixedLowerForcing site.demand U.weight V.weight Z.weight i)
        A.output.weight site.reference (site.chart a) z m_exit
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5) := by
  obtain ⟨W, hW, hprice⟩ := QuarticComponentSolve.exists_weight A.solve
  have hWeq : W = A.output.weight := hW
  subst hWeq
  intro a z hz
  exact ⟨(hprice a z hz).some.lower_order hm⟩

private lemma tb_blanks_of_carrier
    {Cut : Type*} [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r : ℕ) (rawRates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    {i : Fin 3} (hstable : MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
    (cost : NativeGridSeedCosts) (par : PhysicalFeedbackParameters n r) (x : ℝ) (N : ℕ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    {U V Z : Weight}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (hcells : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hmasks : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hcollar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (hdetRadius : ∀ Δ : ℝ,
      site.amplitude ^ par.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant : ℝ) * Δ →
      materialGridRadius n mesh ≤
        (commonMaterialSpectralFraction
          (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdetCharge : 2 * fee ≤ (cost.det i : ℝ))
    {high : ℕ} (hOrder : N ≤ high)
    (hcarrier : ∀ c : Cut,
      let z := nativeGridCenter (origin (G.origin c)) mesh (idx c)
      closedBall z (materialGridRadius n mesh) ⊆ site.obs (G.origin c) →
      ∀ l ∈ G.labels c, 2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases phase wave)
        j β basis (rawRates i) (kernels i) high (G.origin c) l z (materialGridRadius n mesh)
        x (materialCenterReserve site.amplitude par.detLoss fee))) :
    let live := site.withMaterialPhases phase wave
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
    ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
      let W := mixedGridWord live G.labels G.origin geometry a
      let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
        ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
      (rawRates i).buffered.words j β basis ({W.blank with seed := 1})
        (site.chart W.source) site.G site.slope site.amplitude N ∧
      W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
      G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
      (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
      W.exponent = x ∧
      site.amplitude ^ par.detLoss ≤ (cost.buffered.det i : ℝ) * W.determinant ∧
      W.samples = G.body (mixedGridCell G.labels a) := by
  intro live keep
  have hwords := twoBand_words_of_carrier (q := q) G j β basis rawRates kernels cost par x
    origin mesh idx hcells hmasks hcarry hcollar hdetRadius hOrder
  have hres := materialCenterReserve_spec site.positive site.small
    (show 0 ≤ par.detLoss from add_nonneg par.eta_pos.le
      (mul_nonneg (by positivity) par.beta_pos.le)) hfee
  have hfloor : site.amplitude ^ par.detLoss ≤
      (cost.det i : ℝ) * materialCenterReserve site.amplitude par.detLoss fee :=
    hres.2.2.1.le.trans (mul_le_mul_of_nonneg_right hdetCharge hres.1.le)
  have hraw := hwords (by
    intro a ha hseen
    have hsel : mixedGridLabel G.labels a ∈ G.labels (mixedGridCell G.labels a) :=
      (mixedGridIndex G.labels a).2.property
    refine ⟨materialCenterReserve site.amplitude par.detLoss fee, hres.2.1, hfloor, ?_⟩
    exact hcarrier (mixedGridCell G.labels a) hseen (mixedGridLabel G.labels a) hsel ha)
  rcases hraw with hpure | ⟨shape, hshape⟩
  · exact Or.inl hpure
  · refine Or.inr ⟨shape, fun a ha => ?_⟩
    have hrow := hshape a ha
    refine ⟨?_, hrow.2⟩
    have h1 := hrow.1
    rw [hstable] at h1
    exact h1

/-- Pure pre-state entry limit for the Enlarged-Room Two-Band Driven Closure:
combines `exists_twoTier_full_entry_limit` (at `extra₀_enlarged, extra₁_enlarged`) with
the post-`par`, pre-state `J₂`-order ladder caps (`J₂₁ := J₂ + 3 + depthₛ`, `J₂`):
- multi-letter Band-0 germ velocity return (`gain₀` at `J₂₁`, `gain₁` at `J₂`), and
- global unit `ForcingJet J₂ d₀` normalization of `A_tight⁻¹ • E_40`!
Depends **strictly on pre-state quantities** (ZERO dependence on `p : PhysicalIterationState`!). -/
theorem exists_twoBand_enlarged_entry_limit
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (cost₁ : NativeGridSeedCosts)
    (R_harm fixed₀ fixed₁ C_P C_M E₀ : ℝ≥0) (fraction : Pos)
    (J₂ : ℕ) (P₁_J₂ P₂_J₂ P₃_J₂ : ForcingSeedRate) :
    let depthₛ := nativeGridFeedbackDepth n r
    let J₂₁ := J₂ + 3 + depthₛ
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let cellCount₀ := enlargedHistoryCellRate «ι» n R_harm (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ twoBandDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (cellCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let cellCount₁ := enlargedHistoryCellRate «ι» n R_harm (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ twoBandDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (cellCount₁.times rate₁).coefficient
    let samp := twoTierSampling (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let fullLim : Pos := (exists_twoTier_full_entry_limit (q := q) j β basis atlas win r m₀ rawRates
      kernels cost₁ extra₀ extra₁ C_P fraction C_M E₀).choose
    let gain₀ := (exists_rawWord_native_velocity_price_of_germ (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ 0) J₂₁ depthₛ ((pricesOf cost₁).det 0)).choose
    let gain₁ := (exists_rawWord_native_velocity_price_of_germ (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ 1) J₂ depthₛ ((pricesOf middle₁).det 1)).choose
    ∃ limit : Pos,
      (limit : ℝ) ≤ (fullLim : ℝ) ∧ (limit : ℝ) ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        gain₀ * (((pricesOf cost₁).det 0 : ℝ) * h ^ (physicalFeedbackGain r)) ≤ 1 ∧
        gain₁ * (((pricesOf middle₁).det 1 : ℝ) * h ^ (physicalFeedbackGain r)) ≤ 1 ∧
        ((quarticGramSeedRate J₂ P₁_J₂ P₂_J₂ P₃_J₂ 2).coefficient : ℝ) * h ^ (2 * τ) ≤ 1 := by
  intro depthₛ J₂₁ ratesₛ cutsₛ pricesOf bookOf cellCount₀ src₀ rate₀ extra₀ middle₁
    cellCount₁ src₁ rate₁ extra₁ samp τ fullLim gain₀ gain₁
  have hgainPos : 0 < physicalFeedbackGain r := physicalFeedbackGain_pos r
  have h2τPos : 0 < 2 * τ := mul_pos (by norm_num) (add_pos samp.beta_pos samp.eta_pos)
  obtain ⟨c0, hc0Pos, _, h0⟩ := exists_rpow_absorb_cap (gain₀ * ((pricesOf cost₁).det 0 : ℝ))
    (physicalFeedbackGain r) hgainPos
  obtain ⟨c1, hc1Pos, _, h1⟩ := exists_rpow_absorb_cap (gain₁ * ((pricesOf middle₁).det 1 : ℝ))
    (physicalFeedbackGain r) hgainPos
  obtain ⟨cg, hcgPos, _, hg⟩ := exists_rpow_absorb_cap
    ((quarticGramSeedRate J₂ P₁_J₂ P₂_J₂ P₃_J₂ 2).coefficient : ℝ) (2 * τ) h2τPos
  let limVal := min (min (fullLim : ℝ) 1) (min c0 (min c1 cg))
  have hlimPos : 0 < limVal := lt_min (lt_min fullLim.property zero_lt_one) (lt_min hc0Pos (lt_min hc1Pos hcgPos))
  refine ⟨⟨limVal, hlimPos⟩, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  intro h hp hle
  have hle0 : h ≤ c0 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle1 : h ≤ c1 := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hleg : h ≤ cg := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨?_, ?_, hg h hp hleg⟩
  · calc
      gain₀ * (((pricesOf cost₁).det 0 : ℝ) * h ^ physicalFeedbackGain r)
          = (gain₀ * ((pricesOf cost₁).det 0 : ℝ)) * h ^ physicalFeedbackGain r := by ring
      _ ≤ 1 := h0 h hp hle0
  · calc
      gain₁ * (((pricesOf middle₁).det 1 : ℝ) * h ^ physicalFeedbackGain r)
          = (gain₁ * ((pricesOf middle₁).det 1 : ℝ)) * h ^ physicalFeedbackGain r := by ring
      _ ≤ 1 := h1 h hp hle1

private lemma tb_historyFineReturnBook_loss_eq
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K : NativeGridSeedCosts) (t : Fin 2) (extra : ℝ≥0) (i : Fin 3) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let pricesOf := fun K' : NativeGridSeedCosts =>
      K'.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let bookOf := fun K' : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K') cutsₛ
    ((bookOf (historyFineReturnBook K t extra)).1 i).loss = ((bookOf K).1 i).loss ∧
    ((bookOf (historyFineReturnBook K t extra)).2 i).loss = ((bookOf K).2 i).loss := by
  have hm (u : Fin 2) : ((historyFineReturnBook K t extra).mean u).loss = (K.mean u).loss := by
    unfold historyFineReturnBook
    by_cases h : u = t <;> simp [h]
  exact Coefficients.FlagStarRows.SmallPaths.original_prepaid_grid_book_losses
    (Key₁ := Reg) (Atlas₁ := «ι») (codim₁ := q) (Manifold₁ := M)
    j β basis m₀ (nativeGridFeedbackDepth n r) (fun s => (rawRates s).buffered) (fun s => (rawRates s).buffered)
    ((historyFineReturnBook K t extra).physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
    (K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
    (nativeGridCountRate «ι» n) (nativeGridCountRate «ι» n)
    (fun _ => rfl) rfl rfl hm i

private lemma tb_band0_multiReceipts_of_split_germ
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    {site : MixedPhysicalSite Reg «ι» n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U V Z : Weight} {t : Fin 2}
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (hspec : A.spectrum = G)
    (geom : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q)
    (origin : «ι» → X) (coarse : Pos) (idx : Cut → Fin n → ℤ)
    (hbody : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G.origin c) (idx c))
    (hmask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G.origin c) (idx c))
    (hmeshSize : (coarse : ℝ) ≤ 1)
    (J₂ : ℕ) (P₁ P₂ P₃ : ForcingSeedRate) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let N_src := J₂ + 3 + depthₛ
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let e := blockExponent r
    let maskRate := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N_src)
    let seedRate := (foldedPhysicalSeedRate j N_src 1 maskRate P₁ P₂ P₃ t.castSucc).positiveRate
    let buy := exists_rawWord_native_velocity_price_of_germ (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ t.castSucc) J₂ depthₛ (pricesₛ.det t.castSucc)
    let mixedRate := seedRate.times (ForcingSeedRate.fixed buy.choose_spec.choose.coefficient)
    site.exponent = e + 2 * parsₛ.β →
    buy.choose * ((pricesₛ.det t.castSucc : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
    (coarse : ℝ) = Real.sqrt (site.amplitude ^ e) →
    (∀ a : Fin G.count, 2 ≤ (mixedGridLabel G.labels a).support.card →
      let W := mixedGridWord live G.labels G.origin geom a
      let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
        ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
      (ratesₛ t.castSucc).words j β basis ({W.blank with seed := 1})
        (site.chart W.source) site.G site.slope site.amplitude N_src ∧
      W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
      (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
      W.exponent = e ∧
      site.amplitude ^ parsₛ.detLoss ≤ (pricesₛ.det t.castSucc : ℝ) * W.determinant ∧
      W.samples = G.body (mixedGridCell G.labels a)) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a N_src coarse P₁ tauₛ 0 z) →
    (1 ≤ t.val → ∀ a z, z ∈ site.obs a → live.observedVelocityWindow V a N_src coarse P₂ tauₛ 1 z) →
    (∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
      let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geom a
      let mask := fun y : X => A.spectrum.partition (mixedGridCell A.spectrum.labels a)
        ((site.chart base.source).symm y)
      let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask N_src maskRate P₁ P₂ P₃ tauₛ
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
      ∀ y ∈ D₀.domain, ∀ c : Fin (criticalDim n),
        let geo := D₀.geometry j (site.chart D₀.source) site.G site.slope site.amplitude
        let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).1
        let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).2
        (fun x => ((A.modes a).realField ((site.chart D₀.source).symm x) c : ℂ) +
          Complex.I * ((A.modes a).imagField ((site.chart D₀.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
          fun x => materialIntegerPhase D₀.label D₀.phase D₀.wavelength x *
            integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) →
    Band0HighOrderMultiReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A J₂ mixedRate := by
  intro live depthₛ N_src ratesₛ windowsₛ pricesₛ parsₛ tauₛ e maskRate seedRate buy mixedRate
    hwidth hgainCap hcoarseEq hblanks hvelU hvelV hgerms
  have hfits : Real.sqrt (site.amplitude ^ e) ≤ (coarse : ℝ) := hcoarseEq.ge
  have hpts_G := twoBand_tables_of_words (q := q) j β basis G origin coarse idx
    hbody hmask e hmeshSize hfits geom (ratesₛ t.castSucc) N_src
    (fun a ha => (hblanks a ha).1) (fun a ha => (hblanks a ha).2.2.2.1) (fun a ha => (hblanks a ha).2.2.2.2.2)
    N_src P₁ P₂ P₃ tauₛ
    (fun a z hz => by
      have hposEq : (⟨Real.sqrt (live.amplitude ^ e),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos live.positive _)⟩ : Pos) = coarse :=
        Subtype.ext hcoarseEq.symm
      rw [hposEq]; exact hvelU a z hz)
    (fun ht a z hz => by
      have hposEq : (⟨Real.sqrt (live.amplitude ^ e),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos live.positive _)⟩ : Pos) = coarse :=
        Subtype.ext hcoarseEq.symm
      rw [hposEq]; exact hvelV ht a z hz)
    (fun ht => by have := t.isLt; simp only [Fin.val_castSucc] at ht; omega)
  have htrans : ∀ (G' : RegisteredGridSpectrum live U V Z t.castSucc Cut), G' = G →
      ∀ a : Fin G'.count, 2 ≤ (mixedGridLabel G'.labels a).support.card →
        let base := mixedGridWord live G'.labels G'.origin geom a
        let mask := fun y : X => G'.partition (mixedGridCell G'.labels a)
          ((site.chart base.source).symm y)
        let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask N_src maskRate P₁ P₂ P₃ tauₛ
        (ratesₛ t.castSucc).words j β basis D₀ (site.chart D₀.source) site.G site.slope site.amplitude N_src ∧
        base.domain ∩ tsupport mask ⊆ base.outerBody ∧
        (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
        base.exponent = e ∧
        site.amplitude ^ parsₛ.detLoss ≤ (pricesₛ.det t.castSucc : ℝ) * base.determinant := by
    rintro _ rfl a ha base mask D₀
    obtain ⟨hraw, houter, hwin, hexp, hfloor, _⟩ := hblanks a ha
    have hoff (y : X) (hy : y ∈ base.domain) (miss : y ∉ base.outerBody) : mask y = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => miss (houter ⟨hy, h⟩))).eq_of_nhds
    have hw1 : site.amplitude ^ base.exponent ≤ 1 := by
      rw [hexp]; exact Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le
    have hD₀raw := base.prepaid_geometry_of_mask_samples j β basis live (ratesₛ t.castSucc) U V Z t.castSucc
      N_src mask maskRate P₁ P₂ P₃ tauₛ (add_nonneg parsₛ.beta_pos.le parsₛ.eta_pos.le)
      hraw hoff hw1 (fun z hz => (hpts_G a ha z hz).some)
    exact ⟨hD₀raw, houter, hwin, hexp, hfloor⟩
  exact (band0_highOrder_multiReceipts_of_germ (q := q) j β basis site phase wave r m₀ rawRates cost
    A geom (ratesₛ t.castSucc) J₂ maskRate P₁ P₂ P₃ hwidth hgainCap (fun a ha => by
      have h1 := htrans A.spectrum hspec a ha
      have h2 := hgerms a ha
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.1, h2.2⟩)).2

/-- Stage-0 split + ALL three Stage-0 velocity returns (`order₁` coarse, `order₂` fine, and
arbitrary-order `J₂₁` coarse with `P₂_J₂₁.loss ≤ ((bookOf cost₁).2 1).loss`). -/
private theorem tb_stage0_split_and_velocities
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable0 : MaterialGridKernelCosts.rates basis (rawRates 0) = rawRates 0)
    (cost₁ : NativeGridSeedCosts)
    (hCnt : (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0) ≤ cost₁.primaryCount.loss)
    (hmove0 : (cost₁.meanMovement 0 : ℝ) ≤ 3) (herr0 : (cost₁.meanError 0 : ℝ) ≤ 3)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet0 : 2 * fee ≤ (cost₁.det 0 : ℝ))
    (R_harm fixed₀ fixed₁ fixed₀_J₂₁ C_P : ℝ≥0) (fraction : Pos) (J₂ : ℕ)
    (P₁_J₂₀ meanRate₀_J₂₁ : ForcingSeedRate)
    (hP1Loss : P₁_J₂₀.loss ≤ cost₁.primary.loss) (hMean0Loss : meanRate₀_J₂₁.loss = 0)
    (origin : «ι» → X) (coarse : Pos) (idx : Cut → Fin n → ℤ)
    {U : Weight} (coverU : MixedPrimaryCover (site.withMaterialPhases φ_L tune_L) U)
    (hleftLabelsU : Neon2TwoScale.HasOnlyLeftLabels U)
    {C L' : ℝ≥0} (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hmany : C ≤ cost₁.primaryCount.coefficient) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let J₂₁ := J₂ + 3 + depthₛ
    let J₂₀ := J₂₁ + 3 + depthₛ
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let cellCount₀ := enlargedHistoryCellRate «ι» n R_harm (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ twoBandDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (cellCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let cellCount₁ := enlargedHistoryCellRate «ι» n R_harm (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ twoBandDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (cellCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let fine := e + 2 * samp.β
    let live_L := site.withMaterialPhases φ_L tune_L
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let mask₀ := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas J₂₀)
    let seedRate₀ := (foldedPhysicalSeedRate j J₂₀ 1 mask₀ P₁_J₂₀ ((bookOf K₁p).2 1) ((bookOf K₁p).2 2) 0).positiveRate
    let slotCoeff₀ := (exists_rawWord_native_velocity_price_of_germ (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ 0) J₂₁ depthₛ ((pricesOf cost₁).det 0)).choose_spec.choose.coefficient
    let mixedRate₀_J₂₁ := seedRate₀.times (ForcingSeedRate.fixed slotCoeff₀)
    let modeRate₀_J₂₁ := enlargedBand0HighOrderModeRatePre (q := q) j β basis site.atlas win r m₀ rawRates
      K₁p 0 R_harm J₂₁ fixed₀_J₂₁ twoBandDrivenGrowth mixedRate₀_J₂₁
    let P₂_J₂₁ := meanRate₀_J₂₁.plus modeRate₀_J₂₁
    let gain₀ := (exists_rawWord_native_velocity_price_of_germ (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ 0) J₂₁ depthₛ ((pricesOf cost₁).det 0)).choose
    ∀ (G₀ : RegisteredGridSpectrum live_L U U U 0 Cut) (win₀ : Cut → Set M)
      (mean₀ : MaterialGridMeanData (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0)
      (pkg₀ : EnlargedBand0ReceiptStage (q := q) (t := 0) j β basis site φ_L tune_L r m₀
        rawRates K₁p origin coarse idx R_harm J₂₁ fixed₀ fixed₀_J₂₁ twoBandDrivenGrowth G₀ win₀),
      (L' : ℝ) ≤ (cost₁.primaryCount.loss : ℝ) * τ →
      site.exponent = fine →
      (coarse : ℝ) = Real.sqrt (site.amplitude ^ e) →
      (coarse : ℝ) ≤ 1 →
      Real.sqrt (site.amplitude ^ fine) ≤ (coarse : ℝ) →
      (∀ a, tsupport (site.atlas.part a) ⊆ site.window a) →
      2 * materialGridRadius n coarse ≤ site.atlas.radius →
      (∀ Δ : ℝ, site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice K₁p.determinant : ℝ) * Δ →
        materialGridRadius n coarse ≤
          (commonMaterialSpectralFraction (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ) →
      ∀ {cap : ℝ},
        (∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1) →
        historyFineWeightQuote (q := q) j β basis site.atlas win r m₀ rawRates K₁p ≤ cap →
        site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas win r m₀ rawRates K₁p fraction →
        gain₀ * (((pricesOf cost₁).det 0 : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
        Injective (fun c => (G₀.origin c, idx c)) →
        (∀ x, (G₀.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) →
        (∀ c, G₀.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G₀.origin c) (idx c)) →
        (∀ c, (G₀.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G₀.origin c) (idx c)) →
        (∀ c, G₀.body c = site.chart (G₀.origin c) '' tsupport (G₀.partition c)) →
        (∀ c, G₀.palette c = U.occupiedLetters (tsupport (G₀.partition c))) →
        (∀ c, tsupport (G₀.partition c) ⊆ win₀ c) →
        roomPaletteBound site φ_L tune_L G₀ (enlargePrimaryCover live_L coverU C L' hCU hLU) →
        (∀ c : Cut,
          let z := nativeGridCenter (origin (G₀.origin c)) coarse (idx c)
          closedBall z (materialGridRadius n coarse) ⊆ site.obs (G₀.origin c) →
          ∀ l ∈ G₀.labels c, 2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 0) (kernels 0)
            (max order₀ J₂₀) (G₀.origin c) l z (materialGridRadius n coarse) e
            (materialCenterReserve site.amplitude samp.detLoss fee))) →
        (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₀ coarse ((bookOf cost₁).2 0) τ 0 z) →
        (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a J₂₀ coarse P₁_J₂₀ τ 0 z) →
        (∀ a z, z ∈ site.obs a → ∃ mf : ℝ, meanRate₀_J₂₁.Pays site.amplitude site.δ τ 1 mf ∧
          ∀ k ≤ J₂₁, (coarse : ℝ) ^ k *
            ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ mean₀.summands).field ∘
              ((live_L.chart a).symm : X → M)) z‖ ≤ mf) →
        ∃ A₀ : RegisteredSplitStage (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0 Cut,
          A₀.spectrum = G₀ ∧
          A₀.output.hasLetterOrder 2 ∧
          A₀.output.carriedByRooms win₀ G₀.palette ∧
          Neon2TwoScale.HasOnlyLeftLabels A₀.output ∧
          (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow A₀.output a order₁ coarse ((bookOf middle₁).2 1) τ 1 z) ∧
          (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow A₀.output a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z) ∧
          (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow A₀.output a J₂₁ coarse P₂_J₂₁ τ 1 z) ∧
          P₂_J₂₁.loss ≤ ((bookOf cost₁).2 1).loss := by
  intro depthₛ order₀ order₁ order₂ J₂₁ J₂₀ ratesₛ cutsₛ win pricesOf bookOf
    cellCount₀ src₀ rate₀ extra₀ middle₁ cellCount₁ src₁ rate₁ extra₁ K₁p samp τ e fine live_L meshFine
    mask₀ seedRate₀ slotCoeff₀ mixedRate₀_J₂₁ modeRate₀_J₂₁ P₂_J₂₁ gain₀
    G₀ win₀ mean₀ pkg₀ hloss hwidth hcoarseEq hmeshSize hfitsFine hcarry hcollar hdetAll cap hGate hQuote hsmall
    hgain0Cap hinj₀ hov₀ hbody₀ hmask₀ hsrcBody₀ hpal₀ hpartWin₀ hrooms₀ hcarrier0 hvelU₀ hvelU_J₂₀ hMean0_J₂₁
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hearly := twoTier_padded_preserves_early_stages (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hgrowth : twoBandDrivenGrowth ≤ ((2 * depthₛ + 3 : ℕ) : ℝ≥0) := twoBandDrivenGrowth_le_budget n r
  have hτnn : 0 ≤ τ := add_nonneg samp.beta_pos.le samp.eta_pos.le
  let coverXP_L := enlargePrimaryCover live_L coverU C L' hCU hLU
  have hblanks₀ := tb_blanks_of_carrier (q := q) j β basis site φ_L tune_L r rawRates
    kernels hstable0 K₁p samp e (max order₀ J₂₀) origin coarse idx G₀
    hbody₀ hmask₀ hcarry hcollar hdetAll hfee hdet0 le_rfl hcarrier0
  have hvelU₀_K1p : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow U a order₀ coarse ((bookOf K₁p).2 0) τ 0 z := by
    rw [hearly.1]; exact hvelU₀
  have hfitsCoarse : Real.sqrt (site.amplitude ^ e) ≤ (coarse : ℝ) := hcoarseEq.ge
  have hA₀pack :
      ∃ A₀ : RegisteredSplitStage (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0 Cut,
        A₀.spectrum = G₀ ∧
        A₀.mean = mean₀ ∧
        A₀.output.hasLetterOrder 2 ∧
        A₀.output.carriedByRooms win₀ G₀.palette ∧
        (∀ a : Fin A₀.spectrum.count, (mixedGridLabel A₀.spectrum.labels a).support.card ≤ 1 →
          ∃ t : Fin G₀.count, mixedGridCell A₀.spectrum.labels a = mixedGridCell G₀.labels t ∧
            mixedGridLabel A₀.spectrum.labels a = mixedGridLabel G₀.labels t ∧
            A₀.modes a = pkg₀.p t ∧ A₀.data.wavelength a = pkg₀.harm.wavelength t) ∧
        ((∀ a : Fin A₀.spectrum.count, (mixedGridLabel A₀.spectrum.labels a).support.card ≤ 1) ∨
        ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q,
          ∀ a : Fin A₀.spectrum.count, 2 ≤ (mixedGridLabel A₀.spectrum.labels a).support.card →
            let base := mixedGridWord live_L A₀.spectrum.labels A₀.spectrum.origin geometry a
            let mask := fun y : X => A₀.spectrum.partition (mixedGridCell A₀.spectrum.labels a)
              ((site.chart base.source).symm y)
            let D₀ := base.prepaidMaterialCell j live_L U U U 0 mask order₀
              ((pricesOf K₁p).mask 0) ((bookOf K₁p).2 0) ((bookOf K₁p).2 1) ((bookOf K₁p).2 2) τ
            let T := WeightCarrierTable.integer A₀.output.weight A₀.output.label (live_L.phase D₀.source) (live_L.wavelength D₀.source)
            ((ratesₛ 0).words j β basis ({base.blank with seed := 1})
                (site.chart base.source) site.G site.slope site.amplitude order₀ ∧
              base.domain ∩ tsupport mask ⊆ base.outerBody ∧
              (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
              base.exponent = e) ∧
            tsupport (A₀.modes a).realField ∪ tsupport (A₀.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
            ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
                (ratesₛ 0) (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesOf K₁p).det 0)).2.value site.amplitude site.δ 0 1 ∧
              ∀ N ≤ quarticFeedbackBase m₀ depthₛ 0 + 2, ∀ v : Pos,
                let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
                let e_ch := site.chart D₀.source
                ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).1) fee ∧
                ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).2) fee) ∧
        Band0HighOrderMultiReceipts (q := q) (t := (0 : Fin 2)) j β basis site φ_L tune_L r m₀ rawRates
          K₁p A₀ J₂₁ mixedRate₀_J₂₁ := by
    rcases hblanks₀ with hpure | ⟨geom₀, hmixed₀⟩
    · obtain ⟨A₀, hspec, hmean, hord, hcar, _, _, hret, hallPure⟩ :=
        history_pure_split (q := q) j β basis site φ_L tune_L G₀ r m₀ rawRates K₁p
          mean₀ hmove0 herr0 pkg₀.harm pkg₀.p pkg₀.hsingle pkg₀.hbill hpure
      refine ⟨A₀, hspec, hmean, hord, hcar win₀ hpartWin₀ pkg₀.hwin, fun a _ => hret a, Or.inl hallPure, ?_⟩
      intro a ha
      exact False.elim (Nat.not_succ_le_self 1 (ha.trans (hallPure a)))
    · have hlow₀ : ∀ a, 2 ≤ (mixedGridLabel G₀.labels a).support.card →
          (ratesₛ 0).words j β basis ({(mixedGridWord live_L G₀.labels G₀.origin geom₀ a).blank with seed := 1})
            (site.chart (mixedGridWord live_L G₀.labels G₀.origin geom₀ a).source) site.G site.slope site.amplitude order₀ :=
        fun a ha => MixedIntegerWord.Raw.forcingOrder (hmixed₀ a ha).1 (le_max_left order₀ J₂₀)
      have hpts₀ := twoBand_tables_of_words (q := q) j β basis G₀ origin coarse idx
        hbody₀ hmask₀ e hmeshSize hfitsCoarse geom₀ (ratesₛ 0) order₀
        hlow₀ (fun a ha => (hmixed₀ a ha).2.2.2.2.1) (fun a ha => (hmixed₀ a ha).2.2.2.2.2.2)
        order₀ ((bookOf K₁p).2 0) ((bookOf K₁p).2 1) ((bookOf K₁p).2 2) τ
        (fun a z hz => by
          have hposEq : (⟨Real.sqrt (live_L.amplitude ^ e),
              Real.sqrt_pos.mpr (Real.rpow_pos_of_pos live_L.positive _)⟩ : Pos) = coarse :=
            Subtype.ext hcoarseEq.symm
          rw [hposEq]; exact hvelU₀_K1p a z hz)
        (fun h => by omega) (fun h => by omega)
      have hparK1p : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas win r m₀ rawRates K₁p = samp := hparEq.1
      obtain ⟨A₀, hspec, hmean, hord, hcar, hret, hslots⟩ :=
        exists_twoBand_split_stage_with_germ (q := q) j β basis site φ_L tune_L G₀ geom₀ r m₀ rawRates K₁p
          mean₀ hmove0 herr0 pkg₀.harm pkg₀.p pkg₀.hsingle pkg₀.hbill coverXP_L hrooms₀ hmany
          (by rw [hparK1p]; exact hloss)
          (cap := cap) (u := 1) le_rfl hGate hQuote (by rw [hparK1p]; exact hwidth) fraction hsmall hov₀
          hlow₀ (fun a ha => (hmixed₀ a ha).2.1) (by rw [hparK1p]; exact hpts₀)
          (fun a ha => (hmixed₀ a ha).2.2.1) (fun a ha => (hmixed₀ a ha).2.2.2.1)
          (fun a ha => Or.inl (hmixed₀ a ha).2.2.2.2.1)
          (fun a ha => by rw [hparK1p]; exact (hmixed₀ a ha).2.2.2.2.2.1)
      have hmultiJ₂₁ : Band0HighOrderMultiReceipts (q := q) (t := (0 : Fin 2)) j β basis site φ_L tune_L
          r m₀ rawRates K₁p A₀ J₂₁ mixedRate₀_J₂₁ := by
        refine tb_band0_multiReceipts_of_split_germ (q := q) (t := (0 : Fin 2)) j β basis A₀ G₀ hspec
          geom₀ origin coarse idx hbody₀ hmask₀ hmeshSize J₂₁ P₁_J₂₀ ((bookOf K₁p).2 1) ((bookOf K₁p).2 2)
          (by rw [hparK1p]; exact hwidth) hgain0Cap hcoarseEq
          (fun a ha => ⟨MixedIntegerWord.Raw.forcingOrder (hmixed₀ a ha).1 (le_max_right order₀ J₂₀), (hmixed₀ a ha).2.1,
            (hmixed₀ a ha).2.2.2.1, (hmixed₀ a ha).2.2.2.2.1,
            by rw [hparK1p]; exact (hmixed₀ a ha).2.2.2.2.2.1, (hmixed₀ a ha).2.2.2.2.2.2⟩)
          (by rw [hparK1p]; exact hvelU_J₂₀) (fun h => by omega)
          (fun a ha => ⟨(hslots a ha).1, (hslots a ha).2.1⟩)
      have htransStd : ∀ (G' : RegisteredGridSpectrum live_L U U U 0 Cut), G' = G₀ →
          ∀ a : Fin G'.count, 2 ≤ (mixedGridLabel G'.labels a).support.card →
            let base := mixedGridWord live_L G'.labels G'.origin geom₀ a
            let mask := fun y : X => G'.partition (mixedGridCell G'.labels a)
              ((site.chart base.source).symm y)
            (ratesₛ 0).words j β basis ({base.blank with seed := 1})
              (site.chart base.source) site.G site.slope site.amplitude order₀ ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = e := by
        rintro _ rfl a ha
        exact ⟨hlow₀ a ha, (hmixed₀ a ha).2.1, (hmixed₀ a ha).2.2.2.1, (hmixed₀ a ha).2.2.2.2.1⟩
      refine ⟨A₀, hspec, hmean, hord, hcar win₀ hpartWin₀ pkg₀.hwin, hret,
        Or.inr ⟨geom₀, fun a ha => ?_⟩, hmultiJ₂₁⟩
      have hs := hslots a ha
      exact ⟨htransStd A₀.spectrum hspec a ha,
        prepaid_slot_bound_congr_tau j β basis (congrArg (fun p => p.β + p.η) hparK1p) ⟨hs.1, hs.2.2⟩⟩
  obtain ⟨A₀, hA₀spec, hA₀mean, hA₀ord, hA₀car, hret₀, hactual₀, hmultiJ₂₁⟩ := hA₀pack
  have hparK1p : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas win r m₀ rawRates K₁p = samp := hparEq.1
  have hleftY : Neon2TwoScale.HasOnlyLeftLabels A₀.output := by
    refine hasOnlyLeftLabels_of_stage_palette A₀.spectrum ?_ A₀.output rfl (fun _ => rfl)
    rw [hA₀spec]
    intro c l hl
    rw [hpal₀ c] at hl
    exact occupiedLetters_left_of_hasOnlyLeftLabels hleftLabelsU _ l hl
  have hroomsA₀ : roomPaletteBound site φ_L tune_L A₀.spectrum coverXP_L := by rw [hA₀spec]; exact hrooms₀
  have hovA₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n := by rw [hA₀spec]; exact hov₀
  have hinjA₀ : Injective (fun c => (A₀.spectrum.origin c, idx c)) := by rw [hA₀spec]; exact hinj₀
  have hsrcBodyA₀ : ∀ c, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c) := by
    rw [hA₀spec]; exact hsrcBody₀
  have hrecStd₀ := pkg₀.hreceiptStd A₀ hA₀spec hret₀
  have hrecJ₂₁ := pkg₀.hreceiptJ₂ A₀ hA₀spec hret₀
  -- Standard Band-0 coarse velocity return for `A₀` at `k = 1` and `k = 2`
  let cellCount₀_K1p := enlargedHistoryCellRate «ι» n R_harm (pricesOf K₁p).primaryCount
  let rate₀_K1p := historyFineSingleRate (((bookOf K₁p).1 0).positiveRate) (quarticFeedbackBase m₀ depthₛ 0)
    fixed₀ twoBandDrivenGrowth
  have hbookUp₀ := history_fine_return_book (q := q) j β basis site.atlas win r m₀ rawRates K₁p 0
    cellCount₀_K1p rate₀_K1p
  have hloss₀ := enlarged_history_fine_return_loss (q := q) (t := (0 : Fin 2)) j β basis site r m₀ rawRates K₁p
    hCnt R_harm hgrowth
  have hfeeEq₀ :
      (K₁p.mean 0).plus ((ForcingSeedRate.fixed ((pricesOf K₁p).chart 0)).times
        ((cellCount₀_K1p.times rate₀_K1p).plus
          (mixedActiveSeedRate 2 (pricesOf K₁p).primaryCount (ForcingSeedRate.fixed cutsₛ)
            (((bookOf K₁p).1 0).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
                (ratesₛ 0) (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesOf K₁p).det 0)).2)))) =
      (bookOf middle₁).2 1 := by
    have h1 := (hbookUp₀.2.2.2 hloss₀).symm
    have hchartEq : (pricesOf K₁p).chart 0 = (pricesOf cost₁).chart 0 := rfl
    have hcellEq : cellCount₀_K1p = cellCount₀ := rfl
    have hrateEq : rate₀_K1p = rate₀ := by
      dsimp only [rate₀_K1p, rate₀, src₀]; rw [hearly.2.1]
    have hextraEq : (pricesOf K₁p).chart 0 * (cellCount₀_K1p.times rate₀_K1p).coefficient = extra₀ := by
      dsimp only [extra₀]; rw [hchartEq, hcellEq, hrateEq]
    rw [hextraEq] at h1
    exact h1.trans hearly.2.2.2.2.2.1
  have hcoarsePos : (⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = coarse :=
    Subtype.ext hcoarseEq.symm
  have hvelY_k (k : Fin 3) (hk : (0 : Fin 3) < k) :
      ∀ a z, z ∈ site.obs a →
        live_L.observedVelocityWindow A₀.output a (quarticFeedbackSourceOrder m₀ depthₛ k) coarse
          ((bookOf middle₁).2 1) τ 1 z := by
    intro a z hz
    have hraw := enlarged_band0_coarse_return_read (q := q) (t := (0 : Fin 2)) j β basis site φ_L tune_L
      r m₀ rawRates K₁p A₀ (by dsimp only; rw [hparK1p]; exact hactual₀) coverXP_L hroomsA₀ hovA₀ hmany
      (by rw [hparK1p]; exact hloss) origin coarse idx hinjA₀ hsrcBodyA₀
      (by rw [hparK1p]; exact hwidth) R_harm fixed₀ twoBandDrivenGrowth hrecStd₀ k hk a z hz
    exact observedVelocityWindow_congr_params hcoarsePos hfeeEq₀ (congrArg (fun p => p.β + p.η) hparK1p) hraw
  have hvelY₁_d0 := hvelY_k 1 (by decide)
  have hvelY₂_fine : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₀.output a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z :=
    fun a z hz => observedVelocityWindow_mono_width live_L A₀.output a order₂ hfitsFine _ τ 1 z
      (hvelY_k 2 (by decide) a z hz)
  -- Arbitrary-order `J₂₁` Band-0 `d₀` velocity window for `A₀`
  have hmodeY_J₂₁ : ∀ a z, z ∈ site.obs a →
      ModeVelocityWindow live_L A₀.output a J₂₁ coarse modeRate₀_J₂₁ τ 1 z := by
    intro a z hz
    have hraw := enlarged_band0_highOrder_return_modeVelocityWindow (q := q) (t := (0 : Fin 2)) j β basis
      site φ_L tune_L r m₀ rawRates K₁p A₀ coverXP_L hroomsA₀ hovA₀ hmany
      (by rw [hparK1p]; exact hloss) origin coarse idx hinjA₀ hsrcBodyA₀
      (by rw [hparK1p]; exact hwidth) R_harm J₂₁ fixed₀_J₂₁ twoBandDrivenGrowth mixedRate₀_J₂₁
      hrecJ₂₁ hmultiJ₂₁ a z hz
    exact modeVelocityWindow_congr_params hcoarsePos
      (enlargedBand0HighOrderModeRate_eq_pre (q := q) (t := (0 : Fin 2)) j β basis site r m₀ rawRates K₁p
        R_harm J₂₁ fixed₀_J₂₁ twoBandDrivenGrowth mixedRate₀_J₂₁)
      (congrArg (fun p => p.β + p.η) hparK1p) hraw
  have hvelY_J₂₁_d0 : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₀.output a J₂₁ coarse P₂_J₂₁ τ 1 z := by
    intro a z hz
    obtain ⟨mf, hmfPays, hmfJets⟩ := hMean0_J₂₁ a z hz
    have hMeanEq : A₀.output.weight.mean = (finiteNormalMean Finset.univ mean₀.summands).field := by
      change (finiteNormalMean Finset.univ A₀.mean.summands).field = _
      rw [hA₀mean]
    exact observedVelocityWindow_of_mean_and_modes live_L A₀.output a J₂₁ coarse
      meanRate₀_J₂₁ modeRate₀_J₂₁ hτnn 1 z mf (by rw [hMeanEq]; exact hmfJets) hmfPays
      (hmodeY_J₂₁ a z hz)
  have hP₂Loss : P₂_J₂₁.loss ≤ ((bookOf cost₁).2 1).loss := by
    have hmixedLoss : mixedRate₀_J₂₁.loss ≤
        (((bookOf K₁p).1 0).positiveRate.times
          (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
            (ratesₛ 0) (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesOf K₁p).det 0)).2).loss := by
      have hm0 : mixedRate₀_J₂₁.loss = P₁_J₂₀.loss + P₁_J₂₀.loss := by
        change (foldedPhysicalSeedRate j J₂₀ 1 mask₀ P₁_J₂₀ ((bookOf K₁p).2 1) ((bookOf K₁p).2 2) 0).loss + 0 = _
        rw [add_zero, foldedPhysicalSeedRate_loss_zero]
        change 0 + (P₁_J₂₀.loss + P₁_J₂₀.loss) = _
        exact zero_add _
      have hsrc0Loss : ((bookOf K₁p).1 0).loss = cost₁.primary.loss + cost₁.primary.loss := by
        change (0 + 0) + max (0 + cost₁.primary.loss + cost₁.primary.loss)
          (0 + cost₁.primary.loss + cost₁.primary.loss) = _
        simp
      rw [hm0]
      change P₁_J₂₀.loss + P₁_J₂₀.loss ≤ ((bookOf K₁p).1 0).loss + _
      rw [hsrc0Loss]
      exact (add_le_add hP1Loss hP1Loss).trans (le_add_of_nonneg_right bot_le)
    have hmodeLoss := enlargedBand0HighOrderModeRate_loss_le (q := q) (t := (0 : Fin 2)) j β basis
      site r m₀ rawRates K₁p hCnt R_harm J₂₁ fixed₀_J₂₁ twoBandDrivenGrowth mixedRate₀_J₂₁
      hgrowth hmixedLoss
    rw [enlargedBand0HighOrderModeRate_eq_pre] at hmodeLoss
    have hslot1Eq : ((bookOf K₁p).2 1).loss = ((bookOf cost₁).2 1).loss := congrArg ForcingSeedRate.loss hearly.2.2.1
    change max meanRate₀_J₂₁.loss modeRate₀_J₂₁.loss ≤ _
    rw [hMean0Loss, max_eq_right (zero_le _), ← hslot1Eq]
    exact hmodeLoss
  exact ⟨A₀, hA₀spec, hA₀ord, hA₀car, hleftY, hvelY₁_d0, hvelY₂_fine, hvelY_J₂₁_d0, hP₂Loss⟩

/-- Stage-1 zero-mean split + BOTH Stage-1 velocity returns (`order₂` fine via UNPADDED `last₁`,
and arbitrary-order `J₂` coarse `ModeVelocityWindow` with `P₃_J₂.loss ≤ ((bookOf cost₁).2 2).loss`). -/
private theorem tb_stage1_split_and_velocities
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable1 : MaterialGridKernelCosts.rates basis (rawRates 1) = rawRates 1)
    (cost₁ : NativeGridSeedCosts)
    (hCnt : (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0) ≤ cost₁.primaryCount.loss)
    (hmove1 : (cost₁.meanMovement 1 : ℝ) ≤ 3) (herr1 : (cost₁.meanError 1 : ℝ) ≤ 3)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet1 : 2 * fee ≤ (cost₁.det 1 : ℝ))
    (R_harm fixed₀ fixed₁ fixed₁_J₂ C_P : ℝ≥0) (fraction : Pos) (J₂ : ℕ)
    (P₁_J₂₀ P₂_J₂₁ : ForcingSeedRate)
    (hP1Loss : P₁_J₂₀.loss ≤ cost₁.primary.loss)
    (origin : «ι» → X) (coarse : Pos) (idx : Cut → Fin n → ℤ)
    {U : Weight} (coverU : MixedPrimaryCover (site.withMaterialPhases φ_L tune_L) U)
    (hzeroU : U.weight.mean = 0)
    (hleftLabelsU : Neon2TwoScale.HasOnlyLeftLabels U)
    {C L' : ℝ≥0} (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hmany : C ≤ cost₁.primaryCount.coefficient) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let J₂₁ := J₂ + 3 + depthₛ
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let cellCount₀ := enlargedHistoryCellRate «ι» n R_harm (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ twoBandDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (cellCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let cellCount₁ := enlargedHistoryCellRate «ι» n R_harm (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ twoBandDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (cellCount₁.times rate₁).coefficient
    let last₁ := historyFineReturnBook middle₁ 1 extra₁
    let K₁p := twoTierCost₁Padded (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let fine := e + 2 * samp.β
    let live_L := site.withMaterialPhases φ_L tune_L
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let mask₁ := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas J₂₁)
    let seedRate₁ := (foldedPhysicalSeedRate j J₂₁ 1 mask₁ P₁_J₂₀ P₂_J₂₁ ((bookOf mid₁p).2 2) 1).positiveRate
    let slotCoeff₁ := (exists_rawWord_native_velocity_price_of_germ (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ 1) J₂ depthₛ ((pricesOf middle₁).det 1)).choose_spec.choose.coefficient
    let mixedRate₁_J₂ := seedRate₁.times (ForcingSeedRate.fixed slotCoeff₁)
    let P₃_J₂ := enlargedBand0HighOrderModeRatePre (q := q) j β basis site.atlas win r m₀ rawRates
      mid₁p 1 R_harm J₂ fixed₁_J₂ twoBandDrivenGrowth mixedRate₁_J₂
    let gain₁ := (exists_rawWord_native_velocity_price_of_germ (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ 1) J₂ depthₛ ((pricesOf middle₁).det 1)).choose
    P₂_J₂₁.loss ≤ ((bookOf cost₁).2 1).loss →
    ∀ (A₀ : RegisteredSplitStage (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0 Cut)
      (hleftY : Neon2TwoScale.HasOnlyLeftLabels A₀.output)
      (G₁ : RegisteredGridSpectrum live_L U A₀.output U 1 Cut) (win₀ : Cut → Set M)
      (pkg₁ : EnlargedBand0ReceiptStage (q := q) (t := 1) j β basis site φ_L tune_L r m₀
        rawRates mid₁p origin coarse idx R_harm J₂ fixed₁ fixed₁_J₂ twoBandDrivenGrowth G₁ win₀),
      (L' : ℝ) ≤ (cost₁.primaryCount.loss : ℝ) * τ →
      site.exponent = fine →
      (coarse : ℝ) = Real.sqrt (site.amplitude ^ e) →
      (coarse : ℝ) ≤ 1 →
      Real.sqrt (site.amplitude ^ fine) ≤ (coarse : ℝ) →
      (∀ a, tsupport (site.atlas.part a) ⊆ site.window a) →
      2 * materialGridRadius n coarse ≤ site.atlas.radius →
      (∀ Δ : ℝ, site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice mid₁p.determinant : ℝ) * Δ →
        materialGridRadius n coarse ≤
          (commonMaterialSpectralFraction (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ) →
      ∀ {cap : ℝ},
        (∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1) →
        historyFineWeightQuote (q := q) j β basis site.atlas win r m₀ rawRates mid₁p ≤ cap →
        site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas win r m₀ rawRates mid₁p fraction →
        gain₁ * (((pricesOf middle₁).det 1 : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
        Injective (fun c => (G₁.origin c, idx c)) →
        (∀ x, (G₁.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) →
        (∀ c, G₁.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G₁.origin c) (idx c)) →
        (∀ c, (G₁.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G₁.origin c) (idx c)) →
        (∀ c, G₁.body c = site.chart (G₁.origin c) '' tsupport (G₁.partition c)) →
        (∀ c, G₁.palette c = U.occupiedLetters (tsupport (G₁.partition c)) ∪ A₀.output.occupiedLetters (tsupport (G₁.partition c))) →
        (∀ c, tsupport (G₁.partition c) ⊆ win₀ c) →
        roomPaletteBound site φ_L tune_L G₁ (enlargePrimaryCover live_L coverU C L' hCU hLU) →
        (∀ c : Cut,
          let z := nativeGridCenter (origin (G₁.origin c)) coarse (idx c)
          closedBall z (materialGridRadius n coarse) ⊆ site.obs (G₁.origin c) →
          ∀ l ∈ G₁.labels c, 2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 1) (kernels 1)
            (max order₁ J₂₁) (G₁.origin c) l z (materialGridRadius n coarse) e
            (materialCenterReserve site.amplitude samp.detLoss fee))) →
        (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₁ coarse ((bookOf cost₁).2 0) τ 0 z) →
        (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow A₀.output a order₁ coarse ((bookOf middle₁).2 1) τ 1 z) →
        (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a J₂₁ coarse P₁_J₂₀ τ 0 z) →
        (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow A₀.output a J₂₁ coarse P₂_J₂₁ τ 1 z) →
        ∃ A₁ : RegisteredSplitStage (q := q) j β basis site φ_L tune_L r m₀ rawRates mid₁p U A₀.output U 1 Cut,
          A₁.spectrum = G₁ ∧
          A₁.output.hasLetterOrder 3 ∧
          A₁.output.carriedByRooms win₀ G₁.palette ∧
          Neon2TwoScale.HasOnlyLeftLabels A₁.output ∧
          (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow A₁.output a order₂ meshFine ((bookOf last₁).2 2) τ 2 z) ∧
          (∀ a z, z ∈ site.obs a → ModeVelocityWindow live_L A₁.output a J₂ coarse P₃_J₂ τ 2 z) ∧
          P₃_J₂.loss ≤ ((bookOf cost₁).2 2).loss := by
  intro depthₛ order₁ order₂ J₂₁ ratesₛ cutsₛ win pricesOf bookOf
    cellCount₀ src₀ rate₀ extra₀ middle₁ cellCount₁ src₁ rate₁ extra₁ last₁ K₁p mid₁p samp τ e fine live_L meshFine
    mask₁ seedRate₁ slotCoeff₁ mixedRate₁_J₂ P₃_J₂ gain₁ hP2Loss
    A₀ hleftY G₁ win₀ pkg₁ hloss hwidth hcoarseEq hmeshSize hfitsFine hcarry hcollar hdetAll cap hGate hQuote hsmall
    hgain1Cap hinj₁ hov₁ hbody₁ hmask₁ hsrcBody₁ hpal₁ hpartWin₁ hrooms₁ hcarrier1 hvelU₁ hvelY₁ hvelU_J₂₁ hvelY_J₂₁
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hearly := twoTier_padded_preserves_early_stages (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hgrowth : twoBandDrivenGrowth ≤ ((2 * depthₛ + 3 : ℕ) : ℝ≥0) := twoBandDrivenGrowth_le_budget n r
  let coverXP_L := enlargePrimaryCover live_L coverU C L' hCU hLU
  have hselA₀ : ∀ a, ∃ (b : «ι») (alphabet : Finset Reg) (O : Set X),
      A₀.output.label a ∈ selectedReturnWordSet alphabet 2 O (live_L.forcing U U U 0 b) := by
    intro a
    have hsel : mixedGridLabel A₀.spectrum.labels a ∈
        A₀.spectrum.labels (mixedGridCell A₀.spectrum.labels a) :=
      (mixedGridIndex A₀.spectrum.labels a).2.property
    exact ⟨A₀.spectrum.origin (mixedGridCell A₀.spectrum.labels a),
      A₀.spectrum.palette (mixedGridCell A₀.spectrum.labels a),
      A₀.spectrum.body (mixedGridCell A₀.spectrum.labels a), hsel⟩
  let mean₁ : MaterialGridMeanData (q := q) j β basis site φ_L tune_L r m₀ rawRates mid₁p U A₀.output U 1 :=
    selectedQuadratic_cubicMeanData (q := q) j β basis site φ_L tune_L r m₀ rawRates mid₁p
      U A₀.output U coverU hzeroU hselA₀
  have hblanks₁ := tb_blanks_of_carrier (q := q) j β basis site φ_L tune_L r rawRates
    kernels hstable1 mid₁p samp e (max order₁ J₂₁) origin coarse idx G₁
    hbody₁ hmask₁ hcarry hcollar hdetAll hfee hdet1 le_rfl hcarrier1
  have hvelU₁_mid1p : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow U a order₁ coarse ((bookOf mid₁p).2 0) τ 0 z := by
    rw [hearly.2.2.2.2.1]
    have hprior0 := history_fine_return_prior (q := q) j β basis site.atlas win r m₀ rawRates cost₁ 0 extra₀
    rw [hprior0.1 0 (by decide)]
    exact hvelU₁
  have hvelY₁_mid1p : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₀.output a order₁ coarse ((bookOf mid₁p).2 1) τ 1 z := by
    rw [hearly.2.2.2.2.2.1]; exact hvelY₁
  have hfitsCoarse : Real.sqrt (site.amplitude ^ e) ≤ (coarse : ℝ) := hcoarseEq.ge
  have hparMid : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas win r m₀ rawRates mid₁p = samp := hparEq.2.1
  have hA₁pack :
      ∃ A₁ : RegisteredSplitStage (q := q) j β basis site φ_L tune_L r m₀ rawRates mid₁p U A₀.output U 1 Cut,
        A₁.spectrum = G₁ ∧
        A₁.mean.count = 0 ∧
        A₁.output.hasLetterOrder 3 ∧
        A₁.output.carriedByRooms win₀ G₁.palette ∧
        (∀ a : Fin A₁.spectrum.count, (mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1 →
          ∃ t : Fin G₁.count, mixedGridCell A₁.spectrum.labels a = mixedGridCell G₁.labels t ∧
            mixedGridLabel A₁.spectrum.labels a = mixedGridLabel G₁.labels t ∧
            A₁.modes a = pkg₁.p t ∧ A₁.data.wavelength a = pkg₁.harm.wavelength t) ∧
        ((∀ a : Fin A₁.spectrum.count, (mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1) ∨
        ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q,
          ∀ a : Fin A₁.spectrum.count, 2 ≤ (mixedGridLabel A₁.spectrum.labels a).support.card →
            let base := mixedGridWord live_L A₁.spectrum.labels A₁.spectrum.origin geometry a
            let mask := fun y : X => A₁.spectrum.partition (mixedGridCell A₁.spectrum.labels a)
              ((site.chart base.source).symm y)
            let D₀ := base.prepaidMaterialCell j live_L U A₀.output U 1 mask order₁
              ((pricesOf mid₁p).mask 1) ((bookOf mid₁p).2 0) ((bookOf mid₁p).2 1) ((bookOf mid₁p).2 2) τ
            let T := WeightCarrierTable.integer A₁.output.weight A₁.output.label (live_L.phase D₀.source) (live_L.wavelength D₀.source)
            ((ratesₛ 1).words j β basis ({base.blank with seed := 1})
                (site.chart base.source) site.G site.slope site.amplitude order₁ ∧
              base.domain ∩ tsupport mask ⊆ base.outerBody ∧
              (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
              base.exponent = e) ∧
            tsupport (A₁.modes a).realField ∪ tsupport (A₁.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
            ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
                (ratesₛ 1) (quarticFeedbackBase m₀ depthₛ 1) depthₛ ((pricesOf mid₁p).det 1)).2.value site.amplitude site.δ 0 1 ∧
              ∀ N ≤ quarticFeedbackBase m₀ depthₛ 1 + 2, ∀ v : Pos,
                let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
                let e_ch := site.chart D₀.source
                ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).1) fee ∧
                ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).2) fee) ∧
        Band0HighOrderMultiReceipts (q := q) (t := (1 : Fin 2)) j β basis site φ_L tune_L r m₀ rawRates
          mid₁p A₁ J₂ mixedRate₁_J₂ := by
    rcases hblanks₁ with hpure | ⟨geom₁, hmixed₁⟩
    · obtain ⟨A₁, hspec, hmeanEq, hord, hcar, _, _, hret, hallPure⟩ :=
        history_pure_split (q := q) j β basis site φ_L tune_L G₁ r m₀ rawRates mid₁p
          mean₁ hmove1 herr1 pkg₁.harm pkg₁.p pkg₁.hsingle pkg₁.hbill hpure
      have hcnt : A₁.mean.count = 0 := by rw [hmeanEq]; rfl
      refine ⟨A₁, hspec, hcnt, hord, hcar win₀ hpartWin₁ pkg₁.hwin, fun a _ => hret a, Or.inl hallPure, ?_⟩
      intro a ha
      exact False.elim (Nat.not_succ_le_self 1 (ha.trans (hallPure a)))
    · have hlow₁ : ∀ a, 2 ≤ (mixedGridLabel G₁.labels a).support.card →
          (ratesₛ 1).words j β basis ({(mixedGridWord live_L G₁.labels G₁.origin geom₁ a).blank with seed := 1})
            (site.chart (mixedGridWord live_L G₁.labels G₁.origin geom₁ a).source) site.G site.slope site.amplitude order₁ :=
        fun a ha => MixedIntegerWord.Raw.forcingOrder (hmixed₁ a ha).1 (le_max_left order₁ J₂₁)
      have hpts₁ := twoBand_tables_of_words (q := q) j β basis G₁ origin coarse idx
        hbody₁ hmask₁ e hmeshSize hfitsCoarse geom₁ (ratesₛ 1) order₁
        hlow₁ (fun a ha => (hmixed₁ a ha).2.2.2.2.1) (fun a ha => (hmixed₁ a ha).2.2.2.2.2.2)
        order₁ ((bookOf mid₁p).2 0) ((bookOf mid₁p).2 1) ((bookOf mid₁p).2 2) τ
        (fun a z hz => by
          have hposEq : (⟨Real.sqrt (live_L.amplitude ^ e),
              Real.sqrt_pos.mpr (Real.rpow_pos_of_pos live_L.positive _)⟩ : Pos) = coarse :=
            Subtype.ext hcoarseEq.symm
          rw [hposEq]; exact hvelU₁_mid1p a z hz)
        (fun _ a z hz => by
          have hposEq : (⟨Real.sqrt (live_L.amplitude ^ e),
              Real.sqrt_pos.mpr (Real.rpow_pos_of_pos live_L.positive _)⟩ : Pos) = coarse :=
            Subtype.ext hcoarseEq.symm
          rw [hposEq]; exact hvelY₁_mid1p a z hz)
        (fun h => by omega)
      obtain ⟨A₁, hspec, hmeanEq, hord, hcar, hret, hslots⟩ :=
        exists_twoBand_split_stage_with_germ (q := q) j β basis site φ_L tune_L G₁ geom₁ r m₀ rawRates mid₁p
          mean₁ hmove1 herr1 pkg₁.harm pkg₁.p pkg₁.hsingle pkg₁.hbill coverXP_L hrooms₁ hmany
          (by rw [hparMid]; exact hloss)
          (cap := cap) (u := 1) le_rfl hGate hQuote (by rw [hparMid]; exact hwidth) fraction hsmall hov₁
          hlow₁ (fun a ha => (hmixed₁ a ha).2.1) (by rw [hparMid]; exact hpts₁)
          (fun a ha => (hmixed₁ a ha).2.2.1) (fun a ha => (hmixed₁ a ha).2.2.2.1)
          (fun a ha => Or.inl (hmixed₁ a ha).2.2.2.2.1)
          (fun a ha => by rw [hparMid]; exact (hmixed₁ a ha).2.2.2.2.2.1)
      have hcnt : A₁.mean.count = 0 := by rw [hmeanEq]; rfl
      have hmultiJ₂ : Band0HighOrderMultiReceipts (q := q) (t := (1 : Fin 2)) j β basis site φ_L tune_L
          r m₀ rawRates mid₁p A₁ J₂ mixedRate₁_J₂ := by
        refine tb_band0_multiReceipts_of_split_germ (q := q) (t := (1 : Fin 2)) j β basis A₁ G₁ hspec
          geom₁ origin coarse idx hbody₁ hmask₁ hmeshSize J₂ P₁_J₂₀ P₂_J₂₁ ((bookOf mid₁p).2 2)
          (by rw [hparMid]; exact hwidth) hgain1Cap hcoarseEq
          (fun a ha => ⟨MixedIntegerWord.Raw.forcingOrder (hmixed₁ a ha).1 (le_max_right order₁ J₂₁), (hmixed₁ a ha).2.1,
            (hmixed₁ a ha).2.2.2.1, (hmixed₁ a ha).2.2.2.2.1,
            by rw [hparMid]; exact (hmixed₁ a ha).2.2.2.2.2.1, (hmixed₁ a ha).2.2.2.2.2.2⟩)
          (by rw [hparMid]; exact hvelU_J₂₁) (fun _ => by rw [hparMid]; exact hvelY_J₂₁)
          (fun a ha => ⟨(hslots a ha).1, (hslots a ha).2.1⟩)
      have htransStd : ∀ (G' : RegisteredGridSpectrum live_L U A₀.output U 1 Cut), G' = G₁ →
          ∀ a : Fin G'.count, 2 ≤ (mixedGridLabel G'.labels a).support.card →
            let base := mixedGridWord live_L G'.labels G'.origin geom₁ a
            let mask := fun y : X => G'.partition (mixedGridCell G'.labels a)
              ((site.chart base.source).symm y)
            (ratesₛ 1).words j β basis ({base.blank with seed := 1})
              (site.chart base.source) site.G site.slope site.amplitude order₁ ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = e := by
        rintro _ rfl a ha
        exact ⟨hlow₁ a ha, (hmixed₁ a ha).2.1, (hmixed₁ a ha).2.2.2.1, (hmixed₁ a ha).2.2.2.2.1⟩
      refine ⟨A₁, hspec, hcnt, hord, hcar win₀ hpartWin₁ pkg₁.hwin, hret,
        Or.inr ⟨geom₁, fun a ha => ?_⟩, hmultiJ₂⟩
      have hs := hslots a ha
      exact ⟨htransStd A₁.spectrum hspec a ha,
        prepaid_slot_bound_congr_tau j β basis (congrArg (fun p => p.β + p.η) hparMid) ⟨hs.1, hs.2.2⟩⟩
  obtain ⟨A₁, hA₁spec, hA₁cnt, hA₁ord, hA₁car, hret₁, hactual₁, hmultiJ₂⟩ := hA₁pack
  have hleftZ : Neon2TwoScale.HasOnlyLeftLabels A₁.output := by
    refine hasOnlyLeftLabels_of_stage_palette A₁.spectrum ?_ A₁.output rfl (fun _ => rfl)
    rw [hA₁spec]
    intro c l hl
    rw [hpal₁ c, Finset.mem_union] at hl
    rcases hl with hU | hY
    · exact occupiedLetters_left_of_hasOnlyLeftLabels hleftLabelsU _ l hU
    · exact occupiedLetters_left_of_hasOnlyLeftLabels hleftY _ l hY
  have hroomsA₁ : roomPaletteBound site φ_L tune_L A₁.spectrum coverXP_L := by rw [hA₁spec]; exact hrooms₁
  have hovA₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n := by rw [hA₁spec]; exact hov₁
  have hinjA₁ : Injective (fun c => (A₁.spectrum.origin c, idx c)) := by rw [hA₁spec]; exact hinj₁
  have hsrcBodyA₁ : ∀ c, A₁.spectrum.body c = site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c) := by
    rw [hA₁spec]; exact hsrcBody₁
  have hrecStd₁ := pkg₁.hreceiptStd A₁ hA₁spec hret₁
  have hrecJ₂ := pkg₁.hreceiptJ₂ A₁ hA₁spec hret₁
  have hcoarsePos : (⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = coarse :=
    Subtype.ext hcoarseEq.symm
  -- Unpadded Stage-1 fine-width velocity window (`A₁.mean.count = 0`)!
  have hvelZ₂_d0 : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₁.output a order₂ coarse ((bookOf last₁).2 2) τ 2 z := by
    intro a z hz
    have hraw := enlarged_zeroMean_stage1_return_window (q := q) j β basis site φ_L tune_L r m₀ rawRates
      mid₁p middle₁ samp hparMid
      hearly.2.2.2.2.2.2.1 rfl rfl rfl hCnt R_harm fixed₁ twoBandDrivenGrowth hgrowth A₁ hA₁cnt hactual₁
      coverXP_L hroomsA₁ hovA₁ hmany hloss origin coarse idx hinjA₁ hsrcBodyA₁ hwidth hrecStd₁ a z hz
    exact observedVelocityWindow_congr_params hcoarsePos rfl rfl hraw
  have hvelZ₂_fine : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₁.output a order₂ meshFine ((bookOf last₁).2 2) τ 2 z :=
    fun a z hz => observedVelocityWindow_mono_width live_L A₁.output a order₂ hfitsFine _ τ 2 z
      (hvelZ₂_d0 a z hz)
  -- Arbitrary-order `J₂` Band-0 `d₀` mode velocity window for `A₁`
  have hmodeZ_J₂ : ∀ a z, z ∈ site.obs a →
      ModeVelocityWindow live_L A₁.output a J₂ coarse P₃_J₂ τ 2 z := by
    intro a z hz
    have hraw := enlarged_band0_highOrder_return_modeVelocityWindow (q := q) (t := (1 : Fin 2)) j β basis
      site φ_L tune_L r m₀ rawRates mid₁p A₁ coverXP_L hroomsA₁ hovA₁ hmany
      (by rw [hparMid]; exact hloss) origin coarse idx hinjA₁ hsrcBodyA₁
      (by rw [hparMid]; exact hwidth) R_harm J₂ fixed₁_J₂ twoBandDrivenGrowth mixedRate₁_J₂
      hrecJ₂ hmultiJ₂ a z hz
    exact modeVelocityWindow_congr_params hcoarsePos
      (enlargedBand0HighOrderModeRate_eq_pre (q := q) (t := (1 : Fin 2)) j β basis site r m₀ rawRates mid₁p
        R_harm J₂ fixed₁_J₂ twoBandDrivenGrowth mixedRate₁_J₂)
      (congrArg (fun p => p.β + p.η) hparMid) hraw
  -- Exact loss bound via UNPADDED `middle₁` (ZERO padding contamination!)
  have hP₃Loss : P₃_J₂.loss ≤ ((bookOf cost₁).2 2).loss := by
    have hP3Eq : P₃_J₂ = enlargedBand0HighOrderModeRatePre (q := q) j β basis site.atlas win r m₀ rawRates
        middle₁ 1 R_harm J₂ fixed₁_J₂ twoBandDrivenGrowth mixedRate₁_J₂ := by
      unfold P₃_J₂ enlargedBand0HighOrderModeRatePre
      dsimp only [Fin.castSucc_one]
      rw [hearly.2.2.2.2.2.2.1]
      rfl
    have hmixed1Loss : mixedRate₁_J₂.loss ≤
        (((bookOf middle₁).1 1).positiveRate.times
          (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
            (ratesₛ 1) (quarticFeedbackBase m₀ depthₛ 1) depthₛ ((pricesOf middle₁).det 1)).2).loss := by
      have hm1 : mixedRate₁_J₂.loss = P₁_J₂₀.loss + P₂_J₂₁.loss := by
        change (foldedPhysicalSeedRate j J₂₁ 1 mask₁ P₁_J₂₀ P₂_J₂₁ ((bookOf mid₁p).2 2) 1).loss + 0 = _
        rw [add_zero, foldedPhysicalSeedRate_loss_one]
        change 0 + (P₁_J₂₀.loss + P₂_J₂₁.loss) = _
        exact zero_add _
      have hsrc1Eq : ((bookOf middle₁).1 1).loss = ((bookOf cost₁).1 1).loss :=
        (tb_historyFineReturnBook_loss_eq (q := q) j β basis site.atlas win r m₀ rawRates cost₁ 0 extra₀ 1).1
      have hsrc1Form : ((bookOf cost₁).1 1).loss = cost₁.primary.loss + ((bookOf cost₁).2 1).loss := by
        change (0 + 0) + max (max (0 + cost₁.primary.loss + ((bookOf cost₁).2 1).loss)
                                   (0 + ((bookOf cost₁).2 1).loss + cost₁.primary.loss))
                             (max (0 + cost₁.primary.loss + ((bookOf cost₁).2 1).loss)
                                   (0 + ((bookOf cost₁).2 1).loss + cost₁.primary.loss)) = _
        simp [add_comm ((bookOf cost₁).2 1).loss cost₁.primary.loss]
      rw [hm1]
      change P₁_J₂₀.loss + P₂_J₂₁.loss ≤ ((bookOf middle₁).1 1).loss + _
      rw [hsrc1Eq, hsrc1Form]
      exact (add_le_add hP1Loss hP2Loss).trans (le_add_of_nonneg_right bot_le)
    have hmodeLoss := enlargedBand0HighOrderModeRate_loss_le (q := q) (t := (1 : Fin 2)) j β basis
      site r m₀ rawRates middle₁ hCnt R_harm J₂ fixed₁_J₂ twoBandDrivenGrowth mixedRate₁_J₂
      hgrowth hmixed1Loss
    rw [enlargedBand0HighOrderModeRate_eq_pre] at hmodeLoss
    rw [hP3Eq]
    exact hmodeLoss.trans_eq
      (tb_historyFineReturnBook_loss_eq (q := q) j β basis site.atlas win r m₀ rawRates cost₁ 0 extra₀ 2).2
  exact ⟨A₁, hA₁spec, hA₁ord, hA₁car, hleftZ, hvelZ₂_fine, hmodeZ_J₂, hP₃Loss⟩

/-- Stage-2 enlarged-room split (`G₂ = fourthPriceGrid`, uniform `x = fine`, `v = meshFine`,
ZERO `live_both.uses`!). -/
private theorem tb_stage2_split_enlarged
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (φ_both : Reg → M → ℝ) (tune_both : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable2 : MaterialGridKernelCosts.rates basis (rawRates 2) = rawRates 2)
    (K₂f : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K₂f = samp)
    (hmove2 : (K₂f.meanMovement 2 : ℝ) ≤ 3) (herr2 : (K₂f.meanError 2 : ℝ) ≤ 3)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet2 : 2 * fee ≤ (K₂f.det 2 : ℝ))
    {U V₂ Z₂ : Weight}
    (G₂ : RegisteredGridSpectrum (site.withMaterialPhases φ_both tune_both) U V₂ Z₂ 2 Cut)
    (win₀ : Cut → Set M)
    (mean₂ : MaterialGridMeanData (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂f U V₂ Z₂ 2)
    (pkg₂ : EnlargedDrivenStage site φ_both tune_both r m₀ G₂ win₀)
    (coverXP : MixedPrimaryCover (site.withMaterialPhases φ_both tune_both) U)
    (hrooms : roomPaletteBound site φ_both tune_both G₂ coverXP)
    (hmany : coverXP.countRate ≤ K₂f.primaryCount.coefficient)
    (hloss : (coverXP.loss : ℝ) ≤ (K₂f.primaryCount.loss : ℝ) * (samp.β + samp.η))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hQuote : historyFineWeightQuote (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K₂f ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K₂f fraction)
    (hov₂ : ∀ x, (G₂.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin : «ι» → X) (coarse : Pos) (idx : Cut → Fin n → ℤ)
    (hbody₂ : ∀ c, G₂.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G₂.origin c) (idx c))
    (hmask₂ : ∀ c, (G₂.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G₂.origin c) (idx c))
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hmeshSize : (coarse : ℝ) ≤ 1)
    (hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (coarse : ℝ))
    (hdetAll : ∀ Δ : ℝ, site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice K₂f.determinant : ℝ) * Δ →
      materialGridRadius n coarse ≤
        (commonMaterialSpectralFraction (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    (hcarrier2 : ∀ c : Cut,
      let z := nativeGridCenter (origin (G₂.origin c)) coarse (idx c)
      closedBall z (materialGridRadius n coarse) ⊆ site.obs (G₂.origin c) →
      ∀ l ∈ G₂.labels c, 2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_both tune_both)
        j β basis (rawRates 2) (kernels 2) (quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n r) 2)
        (G₂.origin c) l z (materialGridRadius n coarse) (blockExponent r + 2 * samp.β)
        (materialCenterReserve site.amplitude samp.detLoss fee))) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
      (fun s => (rawRates s).buffered)
      (K₂f.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate «ι» n)
    let fine := blockExponent r + 2 * samp.β
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := samp.β + samp.η
    let live := site.withMaterialPhases φ_both tune_both
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₂ meshFine (book.2 0) τ 0 z) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow V₂ a order₂ meshFine (book.2 1) τ 1 z) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow Z₂ a order₂ meshFine (book.2 2) τ 2 z) →
    Nonempty (RegisteredSplitStage (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂f U V₂ Z₂ 2 Cut) := by
  subst hparEq
  intro depthₛ order₂ book fine meshFine τ live hvelU hvelV hvelZ
  have hblanks₂ := tb_blanks_of_carrier (q := q) j β basis site φ_both tune_both r rawRates
    kernels hstable2 K₂f _ fine order₂ origin coarse idx G₂
    hbody₂ hmask₂ hcarry hcollar hdetAll hfee hdet2 le_rfl hcarrier2
  rcases hblanks₂ with hpure | ⟨geom₂, hmixed₂⟩
  · obtain ⟨A_U4, _⟩ := history_pure_split (q := q) j β basis site φ_both tune_both G₂ r m₀ rawRates K₂f
      mean₂ hmove2 herr2 pkg₂.harm pkg₂.p pkg₂.hsingle pkg₂.hbill hpure
    exact ⟨A_U4⟩
  · have hpts₂ := twoBand_tables_of_words (q := q) j β basis G₂ origin coarse idx
      hbody₂ hmask₂ fine hmeshSize hfitsFine geom₂ (rawRates 2).buffered order₂
      (fun a ha => (hmixed₂ a ha).1) (fun a ha => (hmixed₂ a ha).2.2.2.2.1) (fun a ha => (hmixed₂ a ha).2.2.2.2.2.2)
      order₂ (book.2 0) (book.2 1) (book.2 2) τ hvelU (fun _ => hvelV) (fun _ => hvelZ)
    obtain ⟨A_U4, _⟩ := exists_twoBand_split_stage_with_germ (q := q) j β basis site φ_both tune_both
      G₂ geom₂ r m₀ rawRates K₂f mean₂ hmove2 herr2 pkg₂.harm pkg₂.p pkg₂.hsingle pkg₂.hbill
      coverXP hrooms hmany hloss (cap := cap) (u := 1) le_rfl hGate hQuote hwidth fraction hsmall hov₂
      (fun a ha => (hmixed₂ a ha).1) (fun a ha => (hmixed₂ a ha).2.1) hpts₂
      (fun a ha => (hmixed₂ a ha).2.2.1) (fun a ha => (hmixed₂ a ha).2.2.2.1)
      (fun a ha => Or.inr (hmixed₂ a ha).2.2.2.2.1) (fun a ha => (hmixed₂ a ha).2.2.2.2.2.1)
    exact ⟨A_U4⟩

/-- Concrete pre-state base book `NativeGridSeedCosts` satisfying ALL two-tier book invariants
unconditionally (`hzero`, `hinit`, `hreserve`, `hmove*`, `herr*`, `hdet*`). Defined locally here
to avoid importing `Neon2TwoTierAtomicClosure` (and its `Coefficients/` cone). -/
def twoTierBaseCost (n r m₀ : ℕ) (C_prim C_cnt L_cnt C_mean0 : ℝ≥0)
    (fee : ℝ) (hfee : 1 ≤ fee) : NativeGridSeedCosts where
  mask := fun _ => ForcingSeedRate.fixed 1
  primary := ⟨C_prim, L_cnt + ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0)⟩
  primaryCount := ⟨C_cnt, L_cnt⟩
  mean := fun t =>
    if t = 0 then ⟨C_mean0, 0⟩
    else ⟨1, ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0)⟩
  chart := fun _ => 1
  determinant := fun _ => ⟨2 * fee, by linarith⟩
  meanMovement := fun _ => 3
  meanError := fun _ => 3

theorem twoTierBaseCost_invariants (n r m₀ : ℕ) (C_prim C_cnt L_cnt C_mean0 : ℝ≥0)
    (fee : ℝ) (hfee : 1 ≤ fee) :
    let K := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
    let depthₛ := nativeGridFeedbackDepth n r
    (K.mean 0).loss = 0 ∧
    K.primary.loss = K.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0) ∧
    ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (K.mean 1).loss ∧
    (∀ i : Fin 3, (K.meanMovement i : ℝ) = 3) ∧
    (∀ i : Fin 3, (K.meanError i : ℝ) = 3) ∧
    (∀ i : Fin 3, 2 * fee ≤ (K.det i : ℝ)) := by
  intro K depthₛ
  refine ⟨rfl, rfl, ?_, fun _ => by norm_num [K, twoTierBaseCost],
    fun _ => by norm_num [K, twoTierBaseCost], fun _ => le_rfl⟩
  unfold K twoTierBaseCost
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  exact le_rfl

/-- Opaque dependent transport of `MaterialGridMeanData` along a demand tensor equality,
avoiding `isDefEq` unfolding of large local `let` contexts. -/
theorem transport_demand_meanData_value
    {Reg' «ι» M : Type*} {S : Type} {n q : ℕ} [DecidableEq Reg']
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (site : MixedPhysicalSite Reg' «ι» n M)
    (phase : Reg' → M → ℝ) (wave : Reg' → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (U V Z : MixedPhysicalWeight Reg' n M) (i : Fin 3)
    {T₁ T₂ : SymmetricTensorSection (I := 𝓘(ℝ, CriticalEmbedding.E n)) (M := M)} (hEq : T₁ = T₂)
    (m : MaterialGridMeanData (q := q) j β basis ({ site with demand := T₁ }) phase wave r m₀ rawRates cost U V Z i) :
    ∃ m' : MaterialGridMeanData (q := q) j β basis ({ site with demand := T₂ }) phase wave r m₀ rawRates cost U V Z i,
      ∀ a z, m'.value a z = m.value a z := by
  subst hEq
  exact ⟨m, fun _ _ => rfl⟩

/-- **Complete Enlarged-Room Two-Band Driven Closure**:
Takes Band-0 `U` (Stage 0) + Band-0 `x = e` carriers (high order `max order_i J₂_i`)
+ enlarged-room single-letter harmonic stages (`EnlargedBand0ReceiptStage` at Stages 0–1,
`EnlargedDrivenStage` at Stage 2, ZERO `live.uses` / `localSourceSet`!) + Stage-2 Band-1 producer
consuming global unit `ForcingJet J₂ d₀` on `A_tight⁻¹ • E_40` + uniform `x = fine` Cross-Stage &
Stage-2 carriers, and closes `PhysicalQuarticPacketSolve` inside the `16`-book!
Notably, `limit` depends **strictly on pre-state quantities** (ZERO dependence on `p`!). -/
theorem physicalQuarticPacketSolve_of_twoBand_enlarged_driven
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (centers : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Target) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r m₀ : ℕ)
    (hm : (B.block (r + 1)).grade ≤ m₀)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A Reg)
    (hcarry : ∀ a, tsupport (A.part a) ⊆ windows.geometry.window a)
    (hbook16 : 4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice)
    (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable : ∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
    (C_prim C_cnt L_cnt C_mean0 C_P C_M R_harm fixed₀ fixed₁ fixed₀_J₂₁ fixed₁_J₂ : ℝ≥0)
    (hLcnt : (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0) ≤ L_cnt)
    (rawCost₀ : NativeGridSeedCosts)
    (fraction : Pos) {fee : ℝ} (hfee : 1 ≤ fee)
    (J₂ : ℕ) (P₁_J₂₀ meanRate₀_J₂₁ : ForcingSeedRate)
    (hP1Loss : P₁_J₂₀.loss ≤ (twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee).primary.loss)
    (hMean0Loss : meanRate₀_J₂₁.loss = 0)
    (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ) :
    let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
    let depthₛ := nativeGridFeedbackDepth n r
    let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let J₂₁ := J₂ + 3 + depthₛ
    let J₂₀ := J₂₁ + 3 + depthₛ
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let win := windows.geometry
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices A win.window win.closed win.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let cellCount₀ := enlargedHistoryCellRate «ι» n R_harm (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ twoBandDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (cellCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let cellCount₁ := enlargedHistoryCellRate «ι» n R_harm (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ twoBandDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (cellCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let fine := e + 2 * samp.β
    let mask₀ := ForcingSeedRate.fixed (carrierObservationCutoffPrice A J₂₀)
    let seedRate₀ := (foldedPhysicalSeedRate j J₂₀ 1 mask₀ P₁_J₂₀ ((bookOf K₁p).2 1) ((bookOf K₁p).2 2) 0).positiveRate
    let slotCoeff₀ := (exists_rawWord_native_velocity_price_of_germ (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ 0) J₂₁ depthₛ ((pricesOf cost₁).det 0)).choose_spec.choose.coefficient
    let mixedRate₀_J₂₁ := seedRate₀.times (ForcingSeedRate.fixed slotCoeff₀)
    let modeRate₀_J₂₁ := enlargedBand0HighOrderModeRatePre (q := q) j β basis A win r m₀ rawRates
      K₁p 0 R_harm J₂₁ fixed₀_J₂₁ twoBandDrivenGrowth mixedRate₀_J₂₁
    let P₂_J₂₁ := meanRate₀_J₂₁.plus modeRate₀_J₂₁
    let mask₁ := ForcingSeedRate.fixed (carrierObservationCutoffPrice A J₂₁)
    let seedRate₁ := (foldedPhysicalSeedRate j J₂₁ 1 mask₁ P₁_J₂₀ P₂_J₂₁ ((bookOf mid₁p).2 2) 1).positiveRate
    let slotCoeff₁ := (exists_rawWord_native_velocity_price_of_germ (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ 1) J₂ depthₛ ((pricesOf middle₁).det 1)).choose_spec.choose.coefficient
    let mixedRate₁_J₂ := seedRate₁.times (ForcingSeedRate.fixed slotCoeff₁)
    let P₃_J₂ := enlargedBand0HighOrderModeRatePre (q := q) j β basis A win r m₀ rawRates
      mid₁p 1 R_harm J₂ fixed₁_J₂ twoBandDrivenGrowth mixedRate₁_J₂
    let limit : Pos := (exists_twoBand_enlarged_entry_limit (q := q) j β basis A win r m₀ rawRates
      kernels cost₁ R_harm fixed₀ fixed₁ C_P C_M (rawCost₀.meanError 0) fraction J₂ P₁_J₂₀ P₂_J₂₁ P₃_J₂).choose
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r samp p windows
    let live_L := site.withMaterialPhases φ_L tune_L
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let L_std := ((bookOf cost₁).1 2).loss
    let A_tight := coarseFourthTightScale site.amplitude site.δ τ L_std
    p.amplitude ≤ (limit : ℝ) →
    ∀ (origin : «ι» → X)
      (U : Weight) (coverU : MixedPrimaryCover live_L U),
      U.weight.mean = 0 →
      Neon2TwoScale.HasOnlyLeftLabels U →
      (∀ a, ∃ k, coverU.primary a = Sum.inl k) →
      (∀ a z, z ∈ site.obs a →
        Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z (B.block (r + 1)).grade
          (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) →
      (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₀ coarse ((bookOf cost₁).2 0) τ 0 z) →
      (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a J₂₀ coarse P₁_J₂₀ τ 0 z) →
      ∀ (CU CP LU LP C L' : ℝ≥0)
        (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L'),
        CU + CP ≤ C → LU ≤ L' → LP ≤ L' →
        C ≤ C_cnt → (L' : ℝ) ≤ (L_cnt : ℝ) * τ →
        -- Stage-0 mean data (`K₁p`) + arbitrary-order `J₂₁` mean derivative bound
        ∀ (mean₀_stage0 : MaterialGridMeanData (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0),
          (∀ a z, z ∈ site.obs a → ∃ mf : ℝ, meanRate₀_J₂₁.Pays site.amplitude site.δ τ 1 mf ∧
            ∀ k ≤ J₂₁, (coarse : ℝ) ^ k *
              ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ mean₀_stage0.summands).field ∘
                ((live_L.chart a).symm : X → M)) z‖ ≤ mf) →
        -- Enlarged-window Stage 0 (`G₀ = secondPriceGrid`) oracles
        (∀ (box : Finset (Fin n → ℤ))
            (enough : ∀ a x, x ∈ tsupport (A.part a) →
              gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
          let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
          let part := physicalGridPartition A site.center site.scale origin coarse box enough
          let G₀ := secondPriceGrid live_L U coverU (fun c : Cuts => c.val.1) part
            (physicalGridPartition_in_chart live_L origin coarse box enough)
          let coverXP_L := enlargePrimaryCover live_L coverU C L' hCU hLU
          let win₀ : Cuts → Set M := fun c =>
            { y : M | y ∈ (site.chart c.val.1).source ∧
              site.chart c.val.1 y ∈ closedBall (nativeGridCenter (origin c.val.1) coarse c.val.2)
                ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-samp.β)) }
          roomPaletteBound site φ_L tune_L G₀ coverXP_L ∧
          (∀ c : Cuts, tsupport (part c) ⊆ win₀ c) ∧
          (∀ c : Cuts,
            let z := nativeGridCenter (origin c.val.1) coarse c.val.2
            closedBall z (materialGridRadius n coarse) ⊆ site.obs c.val.1 →
            ∀ l ∈ G₀.labels c, 2 ≤ l.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 0) (kernels 0)
              (max order₀ J₂₀) c.val.1 l z (materialGridRadius n coarse) e
              (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
          Nonempty (EnlargedBand0ReceiptStage (q := q) (t := 0) j β basis site φ_L tune_L r m₀
            rawRates K₁p origin coarse (fun c : Cuts => c.val.2) R_harm J₂₁ fixed₀ fixed₀_J₂₁
            twoBandDrivenGrowth G₀ win₀)) →
        -- Stage 1 (`G₁ = thirdPriceGrid`) oracles (ZERO `live_L.uses`!)
        (∀ (box : Finset (Fin n → ℤ))
            (enough : ∀ a x, x ∈ tsupport (A.part a) →
              gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
          let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
          let part := physicalGridPartition A site.center site.scale origin coarse box enough
          let win₀ : Cuts → Set M := fun c =>
            { y : M | y ∈ (site.chart c.val.1).source ∧
              site.chart c.val.1 y ∈ closedBall (nativeGridCenter (origin c.val.1) coarse c.val.2)
                ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-samp.β)) }
          let G₀ := secondPriceGrid live_L U coverU (fun c : Cuts => c.val.1) part
            (physicalGridPartition_in_chart live_L origin coarse box enough)
          ∀ (Y_w : Weight) (hYord : Y_w.hasLetterOrder 2),
            Neon2TwoScale.HasOnlyLeftLabels Y_w →
            Y_w.carriedByRooms win₀ G₀.palette →
            (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow Y_w a order₁ coarse ((bookOf middle₁).2 1) τ 1 z) →
            (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow Y_w a J₂₁ coarse P₂_J₂₁ τ 1 z) →
            let G₁ := thirdPriceGrid live_L U Y_w coverU hYord (fun c : Cuts => c.val.1) part
              (physicalGridPartition_in_chart live_L origin coarse box enough)
            let coverXP_L := enlargePrimaryCover live_L coverU C L' hCU hLU
            roomPaletteBound site φ_L tune_L G₁ coverXP_L ∧
            (∀ c : Cuts,
              let z := nativeGridCenter (origin c.val.1) coarse c.val.2
              closedBall z (materialGridRadius n coarse) ⊆ site.obs c.val.1 →
              ∀ l ∈ G₁.labels c, 2 ≤ l.support.card →
              Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 1) (kernels 1)
                (max order₁ J₂₁) c.val.1 l z (materialGridRadius n coarse) e
                (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
            Nonempty (EnlargedBand0ReceiptStage (q := q) (t := 1) j β basis site φ_L tune_L r m₀
              rawRates mid₁p origin coarse (fun c : Cuts => c.val.2) R_harm J₂ fixed₁ fixed₁_J₂
              twoBandDrivenGrowth G₁ win₀)) →
        -- Stage-2 Band-1 producer consuming global unit `ForcingJet J₂ d₀` on `A_tight⁻¹ • E_40`!
        (∀ (box : Finset (Fin n → ℤ))
            (enough : ∀ a x, x ∈ tsupport (A.part a) →
              gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
          let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
          let part := physicalGridPartition A site.center site.scale origin coarse box enough
          let win₀ : Cuts → Set M := fun c =>
            { y : M | y ∈ (site.chart c.val.1).source ∧
              site.chart c.val.1 y ∈ closedBall (nativeGridCenter (origin c.val.1) coarse c.val.2)
                ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-samp.β)) }
          let G₀ := secondPriceGrid live_L U coverU (fun c : Cuts => c.val.1) part
            (physicalGridPartition_in_chart live_L origin coarse box enough)
          ∀ (Y_w Z_w : Weight) (hYord : Y_w.hasLetterOrder 2) (hZord : Z_w.hasLetterOrder 3),
            Neon2TwoScale.HasOnlyLeftLabels Y_w → Neon2TwoScale.HasOnlyLeftLabels Z_w →
            Y_w.carriedByRooms win₀ G₀.palette →
            let G₁ := thirdPriceGrid live_L U Y_w coverU hYord (fun c : Cuts => c.val.1) part
              (physicalGridPartition_in_chart live_L origin coarse box enough)
            Z_w.carriedByRooms win₀ G₁.palette →
            (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow Y_w a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z) →
            (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow Z_w a order₂ meshFine
              ((bookOf (historyFineReturnBook middle₁ 1 extra₁)).2 2) τ 2 z) →
            let T := mixedFourthZeroTensor live_L U Y_w Z_w
            let T_unit := smulSymTensor A_tight⁻¹ T
            (∀ o : «ι», ForcingJet J₂ coarse (site.chart o).target (site.obs o)
              (chartTensorField (site.chart o) T_unit.val) 1) →
            ∃ (φ_R : Reg → M → ℝ) (tune_R : Reg → ℝ),
              let φ_both := mergeLeftRightPhases φ_L φ_R
              let tune_both := mergeLeftRightWaves tune_L tune_R
              let live_both := site.withMaterialPhases φ_both tune_both
              let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
              ∃ (P₀ V₀ Z₀ : Weight) (coverP₀ : MixedPrimaryCover live_both P₀) (K_P0 L_P0 ε₀ : ℝ),
                0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
                P₀.weight.mean = 0 ∧
                (∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l)) ∧
                Neon2TwoScale.HasSomeRightLabel P₀ ∧
                (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
                (∀ x : M, ∃ PU : Finset Reg,
                  (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
                  ∀ t : Cuts, x ∈ tsupport (part t) →
                    fourierCellPrimaryPalette live_both U coverU_both t.val.1
                      (nativeGridPaletteWindow live_both origin coarse t.val.1 t.val.2) ⊆ PU) ∧
                (∀ x : M, ∃ PP : Finset Reg,
                  (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
                  ∀ t : Cuts, x ∈ tsupport (part t) →
                    fourierCellPrimaryPalette live_both P₀ coverP₀ t.val.1
                      (nativeGridPaletteWindow live_both origin coarse t.val.1 t.val.2) ⊆ PP) ∧
                (∀ a z, z ∈ site.obs a →
                  Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (B.block (r + 1)).grade
                    site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
                (∀ a z, z ∈ site.obs a →
                  live_both.observedVelocityWindow P₀ a order₁ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
                ∃ (mean₀ : MaterialGridMeanData (q := q) j β basis
                    ({ site with demand := T_unit })
                    φ_both tune_both r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
                  (∀ a z, z ∈ live_both.obs a →
                    site.amplitude * mean₀.value a z ≤
                      (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
                  let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
                  let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
                  -- Cross-stage (`x = fine`) carrier oracle
                  (∀ (o : «ι») (idx : Fin n → ℤ),
                    let z := nativeGridCenter (origin o) coarse idx
                    let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
                    let sec := nativeGridPaletteWindow live_both origin coarse o idx
                    let pal := fourierCellPrimaryPalette live_both U coverU_both o sec ∪
                      fourierCellPrimaryPalette live_both P coverP o sec
                    closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                    ∀ l ∈ selectedReturnWordSet pal 3 mask (live_both.forcing U P U 1 o),
                    2 ≤ l.support.card →
                    Nonempty (MaterialGridCarrierSource (q := q) live_both j β basis (rawRates 1) (kernels 1)
                      order₁ o l z (materialGridRadius n coarse) fine
                      (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                  -- Stage-2 (`G₂ = fourthPriceGrid`, uniform `x = fine`) carrier + single-letter oracle
                  ∀ (R : Weight) (hRord : R.hasLetterOrder 3),
                    R.weight.mean = 0 →
                    Neon2TwoScale.HasSomeRightLabel R →
                    R.carriedByRooms (fun c : Cuts => tsupport (part c))
                      (fun c : Cuts =>
                        fourierCellPrimaryPalette live_both U coverU_both c.val.1
                          (nativeGridPaletteWindow live_both origin coarse c.val.1 c.val.2) ∪
                        fourierCellPrimaryPalette live_both P coverP c.val.1
                          (nativeGridPaletteWindow live_both origin coarse c.val.1 c.val.2)) →
                    (∀ a z, z ∈ site.obs a → live_both.observedVelocityWindow R a order₂ meshFine
                      ((bookOf (twoTierCost₂ (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P)).2 2) τ 2 z) →
                    let V₂ := appendMixedWeight Y_w P
                    let Z₂ := appendMixedWeight Z_w R
                    let hV₂ord : V₂.hasLetterOrder 2 :=
                      hasLetterOrder_append_mono hYord coverP.hasLetterOrder le_rfl (by decide)
                    let hZ₂ord : Z₂.hasLetterOrder 3 :=
                      hasLetterOrder_append_mono hZord hRord le_rfl le_rfl
                    let G₂ := fourthPriceGrid live_both U V₂ Z₂ coverU_both hV₂ord hZ₂ord
                      (fun c : Cuts => c.val.1) part
                      (physicalGridPartition_in_chart live_both origin coarse box enough)
                    let coverXP_both := enlargePrimaryCover live_both coverU_both C L' hCU hLU
                    roomPaletteBound site φ_both tune_both G₂ coverXP_both ∧
                    (∀ c : Cuts,
                      let z := nativeGridCenter (origin c.val.1) coarse c.val.2
                      closedBall z (materialGridRadius n coarse) ⊆ site.obs c.val.1 →
                      ∀ l ∈ G₂.labels c, 2 ≤ l.support.card →
                      Nonempty (MaterialGridCarrierSource (q := q) live_both j β basis (rawRates 2) (kernels 2)
                        order₂ c.val.1 l z (materialGridRadius n coarse) fine
                        (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                    Nonempty (EnlargedDrivenStage site φ_both tune_both r m₀ G₂ win₀)) →
        PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r samp.β p := by
  intro cost₁ depthₛ order₀ order₁ order₂ J₂₁ J₂₀ ratesₛ cutsₛ win pricesOf bookOf
    cellCount₀ src₀ rate₀ extra₀ middle₁ cellCount₁ src₁ rate₁ extra₁ K₁p mid₁p samp τ e fine
    mask₀ seedRate₀ slotCoeff₀ mixedRate₀_J₂₁ modeRate₀_J₂₁ P₂_J₂₁
    mask₁ seedRate₁ slotCoeff₁ mixedRate₁_J₂ P₃_J₂
    limit site live_L coarse meshFine L_std A_tight hamp origin U coverU hzeroU hleftLabelsU hleftU
    hpriceU hvelU₀_d0 hvelU_J₂₀_d0 CU CP LU LP C L' hCU hLU hCsum hLU' hLP' hmany hloss
    mean₀_stage0 hMean0_J₂₁ hStage0Oracles hStage1Oracles hStage2Producer
  -- 0. Construct `(box, enough)` unconditionally via `exists_physicalGrid_box`
  obtain ⟨box, enough⟩ := exists_physicalGrid_box A site.center site.scale origin coarse
  let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
  let part := physicalGridPartition A site.center site.scale origin coarse box enough
  have hpartSpec := physicalGridPartition_spec A site.center site.scale origin coarse box enough
  let win₀ : Cuts → Set M := fun c =>
    { y : M | y ∈ (site.chart c.val.1).source ∧
      site.chart c.val.1 y ∈ closedBall (nativeGridCenter (origin c.val.1) coarse c.val.2)
        ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-samp.β)) }
  let last₁ := historyFineReturnBook middle₁ 1 extra₁
  let K₂ := twoTierCost₂ (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let K₂f := twoTierCost₂Final (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  -- 1. Unpack unified budget invariants and pre-state caps
  have hinv := twoTierBaseCost_invariants n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  have hlimSpec := (exists_twoBand_enlarged_entry_limit (q := q) j β basis A win r m₀ rawRates
    kernels cost₁ R_harm fixed₀ fixed₁ C_P C_M (rawCost₀.meanError 0) fraction J₂ P₁_J₂₀ P₂_J₂₁ P₃_J₂).choose_spec
  have hsiteFull : site.amplitude ≤
      ((exists_twoTier_full_entry_limit (q := q) j β basis A win r m₀ rawRates
        kernels cost₁ extra₀ extra₁ C_P fraction C_M (rawCost₀.meanError 0)).choose : ℝ) :=
    hamp.trans hlimSpec.1
  obtain ⟨hgain0Cap, hgain1Cap, hgramCap⟩ := hlimSpec.2.2 site.amplitude site.positive hamp
  have hfullSpec := (exists_twoTier_full_entry_limit (q := q) j β basis A win r m₀ rawRates
    kernels cost₁ extra₀ extra₁ C_P fraction C_M (rawCost₀.meanError 0)).choose_spec
  obtain ⟨hEK1p, hEmid1p, _, hEK2, hEK2f, hAK1p, hAmid1p, _, hAK2, hAK2f,
    hGate, _, hCMcap, hE0cap, hMeshAll⟩ := hfullSpec
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hdom := twoTier_slot1_and_slot2_dominance (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hmeshPack := hMeshAll site.amplitude site.positive hsiteFull coarse rfl
  have hmeshSize : (coarse : ℝ) ≤ 1 := hmeshPack.1
  have hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius := hmeshPack.2.1
  have hfitsFine : Real.sqrt (site.amplitude ^ fine) ≤ (coarse : ℝ) := hmeshPack.2.2.1 fine (Or.inr rfl)
  have hdetAll := hmeshPack.2.2.2.1
  have hdetCross := hmeshPack.2.2.2.2
  have hord10 : order₁ ≤ order₀ := by
    dsimp only [order₀, order₁, quarticFeedbackSourceOrder, quarticFeedbackBase]
    simp only [Fin.val_zero, Fin.val_one]; omega
  have hord21 : order₂ ≤ order₁ := by
    dsimp only [order₁, order₂, quarticFeedbackSourceOrder, quarticFeedbackBase]
    simp only [Fin.val_one, Fin.val_two]; omega
  have hτnn : 0 ≤ τ := add_nonneg samp.beta_pos.le samp.eta_pos.le
  have hvelU₁_d0 : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₁ coarse ((bookOf cost₁).2 0) τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order hord10 (hvelU₀_d0 a z hz)
  have hvelU₁_fine : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₁ meshFine ((bookOf cost₁).2 0) τ 0 z :=
    fun a z hz => observedVelocityWindow_mono_width live_L U a order₁ hfitsFine _ τ 0 z (hvelU₁_d0 a z hz)
  have hvelU₂_fine : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₂ meshFine ((bookOf cost₁).2 0) τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order hord21 (hvelU₁_fine a z hz)
  have hvelU_J₂₁_d0 : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a J₂₁ coarse P₁_J₂₀ τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order (by omega) (hvelU_J₂₀_d0 a z hz)
  have hvelU_J₂_d0 : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a J₂ coarse P₁_J₂₀ τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order (by omega) (hvelU_J₂₀_d0 a z hz)
  have hinjCuts : Injective (fun c : Cuts => (c.val.1, c.val.2)) := fun c₁ c₂ h => by
    apply Subtype.ext; exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  -- 2. Stage 0 (`G₀ = secondPriceGrid`, `x = e`) + ALL three velocity returns
  let G₀ := secondPriceGrid live_L U coverU (fun c : Cuts => c.val.1) part
    (physicalGridPartition_in_chart live_L origin coarse box enough)
  have hG₀spec := RegisteredGridSpectrum.on_rooms_spec live_L U U U 0 coverU.hasLetterOrder
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun c : Cuts => c.val.1) part (physicalGridPartition_in_chart live_L origin coarse box enough)
  obtain ⟨hrooms₀, hpartWin₀, hcarrier0, ⟨pkg₀⟩⟩ := hStage0Oracles box enough
  obtain ⟨A₀, _, hA₀ord, hA₀car, hleftY, hvelY₁_d0, hvelY₂_fine, hvelY_J₂₁_d0, hP₂Loss⟩ :=
    tb_stage0_split_and_velocities (q := q) j β basis site φ_L tune_L r m₀ rawRates kernels (hstable 0)
      cost₁ hLcnt (le_of_eq (hinv.2.2.2.1 0)) (le_of_eq (hinv.2.2.2.2.1 0)) hfee (hinv.2.2.2.2.2 0)
      R_harm fixed₀ fixed₁ fixed₀_J₂₁ C_P fraction J₂ P₁_J₂₀ meanRate₀_J₂₁ hP1Loss hMean0Loss
      origin coarse (fun c : Cuts => c.val.2) coverU hleftLabelsU hCU hLU hmany
      G₀ win₀ mean₀_stage0 pkg₀ hloss rfl rfl hmeshSize hfitsFine hcarry hcollar hdetAll
      (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hAK1p (hsiteFull.trans hEK1p) hgain0Cap hinjCuts hpartSpec.2.2.1
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun c => by
        change G₀.palette c = U.occupiedLetters (tsupport (part c))
        simpa [occupiedFeedbackPalette] using (hG₀spec.2.2 c).2)
      hpartWin₀ hrooms₀ hcarrier0 hvelU₀_d0 hvelU_J₂₀_d0 hMean0_J₂₁
  -- 3. Stage 1 (`G₁ = thirdPriceGrid`, `x = e`, zero-mean) + UNPADDED & `J₂` returns
  let G₁ := thirdPriceGrid live_L U A₀.output coverU hA₀ord (fun c : Cuts => c.val.1) part
    (physicalGridPartition_in_chart live_L origin coarse box enough)
  have hG₁spec := RegisteredGridSpectrum.on_rooms_spec live_L U A₀.output U 1 coverU.hasLetterOrder
    (fun _ => hA₀ord) (fun h => absurd h (by decide))
    (fun c : Cuts => c.val.1) part (physicalGridPartition_in_chart live_L origin coarse box enough)
  obtain ⟨hrooms₁, hcarrier1, ⟨pkg₁⟩⟩ :=
    hStage1Oracles box enough A₀.output hA₀ord hleftY hA₀car hvelY₁_d0 hvelY_J₂₁_d0
  obtain ⟨A₁, _, hA₁ord, hA₁car, hleftZ, hvelZ₂_fine, hmodeZ_J₂, hP₃Loss⟩ :=
    tb_stage1_split_and_velocities (q := q) j β basis site φ_L tune_L r m₀ rawRates kernels (hstable 1)
      cost₁ hLcnt (le_of_eq (hinv.2.2.2.1 1)) (le_of_eq (hinv.2.2.2.2.1 1)) hfee (hinv.2.2.2.2.2 1)
      R_harm fixed₀ fixed₁ fixed₁_J₂ C_P fraction J₂ P₁_J₂₀ P₂_J₂₁ hP1Loss
      origin coarse (fun c : Cuts => c.val.2) coverU hzeroU hleftLabelsU hCU hLU hmany hP₂Loss
      A₀ hleftY G₁ win₀ pkg₁ hloss rfl rfl hmeshSize hfitsFine hcarry hcollar hdetAll
      (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hAmid1p (hsiteFull.trans hEmid1p) hgain1Cap hinjCuts hpartSpec.2.2.1
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun c => by
        change G₁.palette c = U.occupiedLetters (tsupport (part c)) ∪ A₀.output.occupiedLetters (tsupport (part c))
        simpa [occupiedFeedbackPalette] using (hG₁spec.2.2 c).2)
      hpartWin₀ hrooms₁ hcarrier1 hvelU₁_d0 hvelY₁_d0 hvelU_J₂₁_d0 hvelY_J₂₁_d0
  -- 4. Global unit `ForcingJet J₂ coarse` on `A_tight⁻¹ • E_40`!
  have hgramLoss : (quarticGramSeedRate J₂ P₁_J₂₀ P₂_J₂₁ P₃_J₂ 2).loss ≤ L_std :=
    twoTier_highOrder_gram_loss_le (q := q) j β basis A win r m₀ rawRates cost₁ J₂ hP1Loss hP₂Loss hP₃Loss
  have hvelY_J₂_d0 : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow A₀.output a J₂ coarse P₂_J₂₁ τ 1 z :=
    fun a z hz => observedVelocityWindow_lower_order (by omega) (hvelY_J₂₁_d0 a z hz)
  have hTunitJet : ∀ o : «ι», ForcingJet J₂ coarse (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) (smulSymTensor A_tight⁻¹ (mixedFourthZeroTensor live_L U A₀.output A₁.output)).val) 1 :=
    smul_mixedFourthZeroTensor_forcingJet_at_coarse site φ_L tune_L U A₀.output A₁.output coverU hzeroU
      J₂ coarse P₁_J₂₀ P₂_J₂₁ P₃_J₂ hτnn L_std hvelU_J₂_d0 hvelY_J₂_d0 hmodeZ_J₂ hgramLoss hgramCap
  -- 5. Stage-2 Band-1 producer returning `(φ_R, tune_R, P₀, coverP₀, mean₀_R, ...)`
  obtain ⟨φ_R, tune_R, P₀, V₀, Z₀, coverP₀, K_P0, L_P0, ε₀,
    hKP0, hKP0_11, hLP0, hLP0_11, hε₀, hP₀mean, hP₀imag, hP₀right, hrightP₀, hroomU_both, hroomP₀,
    hMarginP₀, hvelP₀_1, mean₀_R, hval₀, hcarrierR, hstage2Oracles⟩ :=
    hStage2Producer box enough A₀.output A₁.output hA₀ord hA₁ord hleftY hleftZ hA₀car hA₁car
      hvelY₂_fine hvelZ₂_fine hTunitJet
  let φ_both := mergeLeftRightPhases φ_L φ_R
  let tune_both := mergeLeftRightWaves tune_L tune_R
  let live_both := site.withMaterialPhases φ_both tune_both
  let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
  let coverXP_both := enlargePrimaryCover live_both coverU_both C L' hCU hLU
  let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
  let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
  have hPmean : P.weight.mean = 0 := scaleMixedWeight_mean_zero P₀ (Real.sqrt A_tight) hP₀mean
  -- 6. Transport left-register velocity windows from `live_L` to `live_both` identically
  have hvelU₁_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow U a order₁ meshFine ((bookOf K₂).2 0) τ 0 z := by
    intro a z hz; rw [hdom.1]
    exact (observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      U hleftLabelsU a order₁ meshFine ((bookOf cost₁).2 0) τ 0 z).2 (hvelU₁_fine a z hz)
  have hvelU₂_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow U a order₂ meshFine ((bookOf K₂f).2 0) τ 0 z := by
    intro a z hz; rw [hdom.2.1]
    exact (observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      U hleftLabelsU a order₂ meshFine ((bookOf cost₁).2 0) τ 0 z).2 (hvelU₂_fine a z hz)
  have hvelY₂_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow A₀.output a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z := fun a z hz =>
    (observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      A₀.output hleftY a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z).2 (hvelY₂_fine a z hz)
  have hvelZ₂_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow A₁.output a order₂ meshFine ((bookOf last₁).2 2) τ 2 z := fun a z hz =>
    (observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      A₁.output hleftZ a order₂ meshFine ((bookOf last₁).2 2) τ 2 z).2 (hvelZ₂_fine a z hz)
  have hvelP₀_2 : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow P₀ a order₂ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order hord21 (hvelP₀_1 a z hz)
  have hvelP_1 : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow P a order₁ meshFine ((bookOf K₂).2 1) τ 1 z :=
    twoTier_rescaled_P_velocity (q := q) j β basis site φ_both tune_both r m₀ rawRates
      cost₁ extra₀ extra₁ C_P rfl P₀ hP₀imag order₁ hvelP₀_1
  have hvelYP_2 : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow (appendMixedWeight A₀.output P) a order₂
        meshFine ((bookOf K₂f).2 1) τ 1 z :=
    (twoTier_rescaled_P_and_YP_velocity (q := q) j β basis site φ_both tune_both r m₀ rawRates
      cost₁ extra₀ extra₁ C_P rfl A₀.output P₀ hP₀mean hP₀imag order₂ hvelY₂_both hvelP₀_2).2
  -- 7. Cross-response `A_R` on `live_both` (`K₂`) + `Z + R` velocity window on `K₂f`
  obtain ⟨A_R, hRspec, hRmean, hRright, hRge2, hRord, _, hRreceipts, hvelR_2⟩ :=
    exists_twoScale_cross_response_stage (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂
      (kernels 1) (hstable 1) (le_of_eq (hinv.2.2.2.1 1)) (le_of_eq (hinv.2.2.2.2.1 1))
      origin coarse box enough U P coverU_both coverP
      hzeroU hPmean hleftU hrightP₀ CU CP LU LP C L' hroomU_both hroomP₀ hCU hLU hCsum hLU' hLP'
      hmany fraction (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hcarry hmeshSize hcollar hfee (hinv.2.2.2.2.2 1) le_rfl
      hloss hAK2 (hsiteFull.trans hEK2) rfl hfitsFine hdetCross hcarrierR hvelU₁_both hvelP_1
  have hRcar : A_R.output.carriedByRooms (fun c : Cuts => tsupport (part c))
      (fun c : Cuts =>
        fourierCellPrimaryPalette live_both U coverU_both c.val.1
          (nativeGridPaletteWindow live_both origin coarse c.val.1 c.val.2) ∪
        fourierCellPrimaryPalette live_both P coverP c.val.1
          (nativeGridPaletteWindow live_both origin coarse c.val.1 c.val.2)) := by
    have hslots := history_fine_return_slots (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂
      A_R hRreceipts 2 (by decide)
    have hplaced : ∀ a : Fin A_R.spectrum.count,
        tsupport (A_R.modes a).realField ∪ tsupport (A_R.modes a).imagField ⊆
          tsupport (part (mixedGridCell A_R.spectrum.labels a)) := by
      intro a
      obtain ⟨_, _, _, _, _, _, hsub1, hsub2, _⟩ := hslots a (hRge2 a)
      have hpartEq : ∀ (G' : RegisteredGridSpectrum live_both U P U 1 Cuts),
          G' = twoScaleCrossSpectrum live_both origin coarse box enough U P coverU_both coverP →
          ∀ c : Cuts, (G'.partition c : M → ℝ) = (part c : M → ℝ) := by
        rintro _ rfl c; rfl
      exact hsub1.trans (hsub2.trans (by rw [hpartEq A_R.spectrum hRspec]))
    have hpalSub : ∀ c : Cuts, A_R.spectrum.palette c ⊆
        fourierCellPrimaryPalette live_both U coverU_both c.val.1
          (nativeGridPaletteWindow live_both origin coarse c.val.1 c.val.2) ∪
        fourierCellPrimaryPalette live_both P coverP c.val.1
          (nativeGridPaletteWindow live_both origin coarse c.val.1 c.val.2) := by
      intro c
      rw [hRspec]
      exact Finset.Subset.rfl
    exact A_R.spectrum.output_carried A_R.data.wavelength
      (finiteNormalMean Finset.univ A_R.mean.summands) A_R.modes
      (fun c : Cuts => tsupport (part c)) _ hpalSub hplaced
  have hvelZR_2 : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow (appendMixedWeight A₁.output A_R.output) a order₂
        meshFine ((bookOf K₂f).2 2) τ 2 z := by
    intro a z hz
    have happ := observedVelocityWindow_append live_both A₁.output A_R.output hRmean a order₂ meshFine
      ((bookOf last₁).2 2) ((bookOf K₂).2 2) hτnn 2 z
      (hvelZ₂_both a z hz) (hvelR_2 a z hz)
    exact observedVelocityWindow_mono_rate hdom.2.2.2.2.2.2.2.2.2.2.2.1 hdom.2.2.2.2.2.2.2.2.2.2.2.2 hτnn happ
  -- 8. Stage-2 `mean₂` and enlarged-room `A_{U_4}` on `live_both` (`K₂f`)
  have hT_eq : smulSymTensor A_tight⁻¹ (mixedFourthZeroTensor live_L U A₀.output A₁.output) =
      smulSymTensor A_tight⁻¹ (mixedFourthZeroTensor live_both U A₀.output A₁.output) :=
    congrArg (smulSymTensor A_tight⁻¹)
      (mixedFourthZeroTensor_mergeLeftRight site φ_L φ_R tune_L tune_R U A₀.output A₁.output
        hleftLabelsU hleftY hleftZ).symm
  obtain ⟨mean₀_both, hveq₀⟩ := transport_demand_meanData_value (q := q) j β basis site φ_both tune_both
    r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0 hT_eq mean₀_R
  have hval₀_both : ∀ a z, z ∈ live_both.obs a →
      site.amplitude * mean₀_both.value a z ≤
        (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ)) := by
    intro a z hz
    rw [hveq₀ a z]; exact hval₀ a z hz
  let mean₂ : MaterialGridMeanData (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂f
      U (appendMixedWeight A₀.output P) (appendMixedWeight A₁.output A_R.output) 2 :=
    twoTier_stage2_meanData_of_aux (q := q) j β basis site φ_both tune_both r m₀ rawRates
      cost₁ rawCost₀ extra₀ extra₁ C_P C_M
      (le_of_eq (hinv.2.2.2.1 2).symm) (le_of_eq (hinv.2.2.2.2.1 2).symm) rfl
      U A₀.output P₀ A₁.output A_R.output V₀ Z₀
      hleftLabelsU hleftY hP₀right hP₀mean hP₀imag hRright hRmean
      (hCMcap site.amplitude site.positive hsiteFull)
      (hE0cap site.amplitude site.positive hsiteFull)
      mean₀_both hval₀_both
  let V₂ := appendMixedWeight A₀.output P
  let Z₂ := appendMixedWeight A₁.output A_R.output
  let hV₂ord : V₂.hasLetterOrder 2 :=
    hasLetterOrder_append_mono hA₀ord coverP.hasLetterOrder le_rfl (by decide)
  let hZ₂ord : Z₂.hasLetterOrder 3 :=
    hasLetterOrder_append_mono hA₁ord hRord le_rfl le_rfl
  let G₂ := fourthPriceGrid live_both U V₂ Z₂ coverU_both hV₂ord hZ₂ord
    (fun c : Cuts => c.val.1) part
    (physicalGridPartition_in_chart live_both origin coarse box enough)
  obtain ⟨hrooms₂, hcarrier2, ⟨pkg₂⟩⟩ := hstage2Oracles A_R.output hRord hRmean hRright hRcar hvelR_2
  obtain ⟨A_U4⟩ := tb_stage2_split_enlarged (q := q) j β basis site φ_both tune_both r m₀ rawRates
    kernels (hstable 2) K₂f samp hparEq.2.2.2.2
    (le_of_eq (hinv.2.2.2.1 2)) (le_of_eq (hinv.2.2.2.2.1 2)) hfee (hinv.2.2.2.2.2 2)
    G₂ win₀ mean₂ pkg₂ coverXP_both hrooms₂ hmany hloss
    (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
    hAK2f rfl fraction (hsiteFull.trans hEK2f) hpartSpec.2.2.1 origin coarse (fun c : Cuts => c.val.2)
    (fun _ => rfl) (fun _ => rfl) hcarry hmeshSize hcollar hfitsFine hdetAll hcarrier2
    hvelU₂_both hvelYP_2 hvelZR_2
  -- 9. Assemble `![U, Y + P, Z + R, U_4]` into `PhysicalQuarticPacketSolve` inside the `16`-book!
  have hsc := twoTier_tightScale_bounds (q := q) j β basis site r m₀ rawRates cost₁ extra₀ extra₁ C_P rfl
  have hpriceY := tb_quarticWeightPrices_of_stage (q := q) j β basis hm A₀
  have hpriceZ := tb_quarticWeightPrices_of_stage (q := q) j β basis hm A₁
  have hpriceR := tb_quarticWeightPrices_of_stage (q := q) j β basis hm A_R
  have hpriceU4 := tb_quarticWeightPrices_of_stage (q := q) j β basis hm A_U4
  exact physicalQuarticPacketSolve_of_twoScaleWeights A B centers s hs g Fstar smooth μ hμ hμ₁ r
    samp p windows U.weight A₀.output.weight P₀.weight A₁.output.weight A_R.output.weight A_U4.output.weight
    hP₀imag
    (c_scale := Real.sqrt A_tight)
    (K_X := 1) (L_X := 1) (K_Y := 5) (L_Y := 5)
    (K_P0 := K_P0) (L_P0 := L_P0) (ε₀ := ε₀)
    (B_vel := 1) (loss_c := (twoTierTightLoss (q := q) j β basis A win r m₀ rawRates cost₁ : ℝ) * τ) (B_err := 1)
    (K_Z := 5) (L_Z := 5) (K_R := 5) (L_R := 5) (K_U := 5) (L_U := 5)
    (K_tot := 16) (E_tot := 16)
    hKP0 hLP0 zero_le_one
    hsc.2.2.2.1
    (hsc.2.2.2.2.1 ε₀ hε₀)
    hsc.2.2.2.2.2.1
    (by norm_num)
    ⟨by norm_num, by linarith, by norm_num, by norm_num⟩
    ⟨by norm_num, by linarith, by norm_num, by norm_num⟩
    hbook16
    hpriceU hpriceY hMarginP₀ hpriceZ hpriceR hpriceU4

end TwoBandDrivenClosure

#print axioms observedVelocityWindow_mono_width
#print axioms band0_coarse_return_slots
#print axioms enlarged_band0_coarse_return_read
#print axioms enlarged_zeroMean_stage1_return_window
#print axioms exists_twoBand_enlarged_entry_limit
#print axioms physicalQuarticPacketSolve_of_twoBand_enlarged_driven

end CriticalEmbedding.Feedback.Neon2TwoBandDrivenClosure
