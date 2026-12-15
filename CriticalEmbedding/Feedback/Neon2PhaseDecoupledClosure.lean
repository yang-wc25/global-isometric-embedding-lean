import CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure
import CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure
import CriticalEmbedding.Feedback.Neon2RoomToPrimaryLayerBridge

/-!
# Phase-Decoupled Zero-Circularity Two-Tier Closure & Direct Root Wiring

This module eliminates the last causality/circularity seam in `Neon2TwoTierAtomicClosure`:

1. **Exact `mergeLeftRightPhases` Transport Lemmas (Section 1)**:
   For any left-register weights (`HasOnlyLeftLabels`), replacing the right-register (`Sum.inr`)
   phases/wavelengths via `mergeLeftRightPhases φ_L φ_R` / `mergeLeftRightWaves tune_L tune_R`
   leaves ALL left-register objects **identically unchanged**:
   - `physicalGramCoefficients_mergeLeftRight_left`
   - `forcing_mergeLeftRight_left`
   - `uses_mergeLeftRight_left`
   - `mixedFourthZeroTensor_mergeLeftRight`
   - `cover_mergeLeftRight_left` (definitionally identical `source, body, primary, palette`)
   - `hasOnlyLeftLabels_of_stage1_history_spectrum` (`HasOnlyLeftLabels A₁.output`)
2. **True Zero-Circularity Causality Order (Section 2)**:
   `physicalQuarticPacketSolve_of_phase_decoupled_twoTier`:
   - Stage 0 (`φ_L, tune_L, U, coverU, mean₀_L`) → `A₀` (`Y`) → automatic zero-mean `A₁` (`Z`)
     run strictly on `live_L := site.withMaterialPhases φ_L tune_L`, yielding unit-priced
     `± A_tight⁻¹ • E_40` at BOTH `coarse` and `meshFine` and phase-independent
     `QuarticWeightPrices` for `Y` and `Z`.
   - **ONLY AFTER** `E_40 = mixedFourthZeroTensor live_L U Y Z` is computed and unit-priced,
     Stage 2 constructs the right-register primary AND its fresh right-register phases
     `(φ_R, tune_R, P₀, coverP₀, mean₀_R)` (matching `Neon2RoomToPrimary.stage2_right_primary_draw_cover_and_velocity`).
   - Forms `live_both := site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)`,
     transports `(coverU, hroomU, husesY, husesZ, hvelU, hvelY, hvelZ, E_40)` verbatim to `live_both`,
     constructs `A_R`, `mean₂`, `A_{U_4}` on `live_both`, and assembles `![U, Y + P, Z + R, U_4]`
     into `PhysicalQuarticPacketSolve` inside the `16`-book at ONE `twoTierSampling`!
3. **Direct Root Reduction (`prescribedMetricTarget_of_phase_decoupled_twoTier`, Section 3)**:
   Wires directly into `Neon2MeasuredRootEntrance.prescribedMetricTarget_of_measured_radial_packet_solve`
   to prove `CriticalEmbedding.PrescribedMetricTarget.{u}` with zero phase circularity.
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

namespace CriticalEmbedding.Feedback.Neon2PhaseDecoupledClosure

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2SplitFourthTensor
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure
open CriticalEmbedding.Feedback.Neon2MeasuredRootEntrance
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev pdMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pdMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pdMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] pdMapNorm pdMapSeminorm pdMapSpace

private abbrev pdMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pdMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := pdMapNorm A B
  infer_instance

attribute [local instance 2300] pdMapOpNorm pdMapTopology

private abbrev pdLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E q)

attribute [local instance 2450] pdLinearSeminorm

private abbrev pdSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] pdSecondSeminorm

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Exact `mergeLeftRightPhases` Transport Lemmas -/

section MergeLeftRightTransport

variable {«ι» M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [Fintype «ι»]

local notation "X" => CriticalEmbedding.E n
local notation "Weight" => MixedPhysicalWeight Reg n M
local notation "Site" => MixedPhysicalSite Reg «ι» n M

/-- Replacing right-register phases/wavelengths (`Sum.inr`) leaves `physicalGramCoefficients`
identically unchanged for any two left-register weights `P, Q`. -/
theorem physicalGramCoefficients_mergeLeftRight_left
    (site : Site) (φ_L φ_R : Reg → M → ℝ) (tune_L tune_R : Reg → ℝ)
    (P Q : Weight) (hP : Neon2TwoScale.HasOnlyLeftLabels P) (hQ : Neon2TwoScale.HasOnlyLeftLabels Q)
    (o : «ι») (z u v : X) :
    let L_both := site.withMaterialPhases
      (Neon2RoomToPrimary.mergeLeftRightPhases φ_L φ_R)
      (Neon2RoomToPrimary.mergeLeftRightWaves tune_L tune_R)
    let L_left := site.withMaterialPhases φ_L tune_L
    physicalGramCoefficients
      (P.carriers (L_both.phase o) (L_both.wavelength o))
      (Q.carriers (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u v =
    physicalGramCoefficients
      (P.carriers (L_left.phase o) (L_left.wavelength o))
      (Q.carriers (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u v := by
  intro L_both L_left
  have hPtab := Neon2RoomToPrimary.carrierTable_mergeLeftRight_left hP φ_L φ_R tune_L tune_R (site.chart o)
  have hQtab := Neon2RoomToPrimary.carrierTable_mergeLeftRight_left hQ φ_L φ_R tune_L tune_R (site.chart o)
  unfold physicalGramCoefficients
  have hL : jointLeftVelocity (B := Q.weight)
      (WeightCarrierTable.integer P.weight P.label (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u =
      jointLeftVelocity (B := Q.weight)
      (WeightCarrierTable.integer P.weight P.label (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u := by
    funext t
    cases t with
    | inl s => change realVelocityCoefficients _ _ _ _ s = realVelocityCoefficients _ _ _ _ s; rw [hPtab]
    | inr _ => rfl
  have hR : jointRightVelocity (A := P.weight)
      (WeightCarrierTable.integer Q.weight Q.label (L_both.phase o) (L_both.wavelength o)) (site.chart o) z v =
      jointRightVelocity (A := P.weight)
      (WeightCarrierTable.integer Q.weight Q.label (L_left.phase o) (L_left.wavelength o)) (site.chart o) z v := by
    funext t
    cases t with
    | inl _ => rfl
    | inr s => change realVelocityCoefficients _ _ _ _ s = realVelocityCoefficients _ _ _ _ s; rw [hQtab]
  have hlbl : jointVelocityLabels
      (P.carriers (L_both.phase o) (L_both.wavelength o))
      (Q.carriers (L_both.phase o) (L_both.wavelength o)) =
      jointVelocityLabels
      (P.carriers (L_left.phase o) (L_left.wavelength o))
      (Q.carriers (L_left.phase o) (L_left.wavelength o)) := by
    funext t
    cases t with
    | inl s => cases s <;> rfl
    | inr s => cases s <;> rfl
  change trigGramCoefficients Finset.univ
      (jointVelocityLabels (P.carriers (L_both.phase o) (L_both.wavelength o))
        (Q.carriers (L_both.phase o) (L_both.wavelength o)))
      (fun j => (jointLeftVelocity (B := Q.weight)
        (WeightCarrierTable.integer P.weight P.label (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u j).1)
      (fun j => (jointLeftVelocity (B := Q.weight)
        (WeightCarrierTable.integer P.weight P.label (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u j).2)
      (fun j => (jointRightVelocity (A := P.weight)
        (WeightCarrierTable.integer Q.weight Q.label (L_both.phase o) (L_both.wavelength o)) (site.chart o) z v j).1)
      (fun j => (jointRightVelocity (A := P.weight)
        (WeightCarrierTable.integer Q.weight Q.label (L_both.phase o) (L_both.wavelength o)) (site.chart o) z v j).2) =
    trigGramCoefficients Finset.univ
      (jointVelocityLabels (P.carriers (L_left.phase o) (L_left.wavelength o))
        (Q.carriers (L_left.phase o) (L_left.wavelength o)))
      (fun j => (jointLeftVelocity (B := Q.weight)
        (WeightCarrierTable.integer P.weight P.label (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u j).1)
      (fun j => (jointLeftVelocity (B := Q.weight)
        (WeightCarrierTable.integer P.weight P.label (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u j).2)
      (fun j => (jointRightVelocity (A := P.weight)
        (WeightCarrierTable.integer Q.weight Q.label (L_left.phase o) (L_left.wavelength o)) (site.chart o) z v j).1)
      (fun j => (jointRightVelocity (A := P.weight)
        (WeightCarrierTable.integer Q.weight Q.label (L_left.phase o) (L_left.wavelength o)) (site.chart o) z v j).2)
  rw [hlbl, hL, hR]

/-- Replacing right-register phases/wavelengths (`Sum.inr`) leaves `MixedPhysicalSite.forcing`
identically unchanged for any three left-register weights `A, B, C` at any stage `i : Fin 3`. -/
theorem forcing_mergeLeftRight_left
    (site : Site) (φ_L φ_R : Reg → M → ℝ) (tune_L tune_R : Reg → ℝ)
    (A B C : Weight)
    (hA : Neon2TwoScale.HasOnlyLeftLabels A)
    (hB : Neon2TwoScale.HasOnlyLeftLabels B)
    (hC : Neon2TwoScale.HasOnlyLeftLabels C)
    (i : Fin 3) :
    let L_both := site.withMaterialPhases
      (Neon2RoomToPrimary.mergeLeftRightPhases φ_L φ_R)
      (Neon2RoomToPrimary.mergeLeftRightWaves tune_L tune_R)
    let L_left := site.withMaterialPhases φ_L tune_L
    L_both.forcing A B C i = L_left.forcing A B C i := by
  intro L_both L_left
  funext o u v z
  unfold MixedPhysicalSite.forcing
  fin_cases i
  · change -physicalGramCoefficients _ _ (site.chart o) z u v = -physicalGramCoefficients _ _ (site.chart o) z u v
    rw [physicalGramCoefficients_mergeLeftRight_left site φ_L φ_R tune_L tune_R A A hA hA o z u v]
  · change -(physicalGramCoefficients _ _ (site.chart o) z u v + physicalGramCoefficients _ _ (site.chart o) z u v) =
      -(physicalGramCoefficients _ _ (site.chart o) z u v + physicalGramCoefficients _ _ (site.chart o) z u v)
    rw [physicalGramCoefficients_mergeLeftRight_left site φ_L φ_R tune_L tune_R A B hA hB o z u v,
      physicalGramCoefficients_mergeLeftRight_left site φ_L φ_R tune_L tune_R B A hB hA o z u v]
  · change -(physicalGramCoefficients _ _ (site.chart o) z u v + physicalGramCoefficients _ _ (site.chart o) z u v +
        physicalGramCoefficients _ _ (site.chart o) z u v) =
      -(physicalGramCoefficients _ _ (site.chart o) z u v + physicalGramCoefficients _ _ (site.chart o) z u v +
        physicalGramCoefficients _ _ (site.chart o) z u v)
    rw [physicalGramCoefficients_mergeLeftRight_left site φ_L φ_R tune_L tune_R A C hA hC o z u v,
      physicalGramCoefficients_mergeLeftRight_left site φ_L φ_R tune_L tune_R C A hC hA o z u v,
      physicalGramCoefficients_mergeLeftRight_left site φ_L φ_R tune_L tune_R B B hB hB o z u v]

/-- Replacing right-register phases/wavelengths preserves `MixedPhysicalSite.uses` for left-labelled
weights verbatim. -/
theorem uses_mergeLeftRight_left
    (site : Site) (φ_L φ_R : Reg → M → ℝ) (tune_L tune_R : Reg → ℝ)
    (W A B C : Weight)
    (hA : Neon2TwoScale.HasOnlyLeftLabels A)
    (hB : Neon2TwoScale.HasOnlyLeftLabels B)
    (hC : Neon2TwoScale.HasOnlyLeftLabels C)
    (i : Fin 3) :
    let L_both := site.withMaterialPhases
      (Neon2RoomToPrimary.mergeLeftRightPhases φ_L φ_R)
      (Neon2RoomToPrimary.mergeLeftRightWaves tune_L tune_R)
    let L_left := site.withMaterialPhases φ_L tune_L
    L_left.uses W (L_left.forcing A B C i) →
    L_both.uses W (L_both.forcing A B C i) := by
  intro L_both L_left huses b O hO hOsub z hz j hact
  rw [forcing_mergeLeftRight_left site φ_L φ_R tune_L tune_R A B C hA hB hC i]
  exact huses b O hO hOsub z hz j hact

/-- Replacing right-register phases/wavelengths leaves `mixedFourthZeroTensor` identically unchanged
for any three left-labelled weights `A, B, C`. -/
theorem mixedFourthZeroTensor_mergeLeftRight
    (site : Site) (φ_L φ_R : Reg → M → ℝ) (tune_L tune_R : Reg → ℝ)
    (A B C : Weight)
    (hA : Neon2TwoScale.HasOnlyLeftLabels A)
    (hB : Neon2TwoScale.HasOnlyLeftLabels B)
    (hC : Neon2TwoScale.HasOnlyLeftLabels C) :
    let L_both := site.withMaterialPhases
      (Neon2RoomToPrimary.mergeLeftRightPhases φ_L φ_R)
      (Neon2RoomToPrimary.mergeLeftRightWaves tune_L tune_R)
    let L_left := site.withMaterialPhases φ_L tune_L
    mixedFourthZeroTensor L_both A B C = mixedFourthZeroTensor L_left A B C := by
  intro L_both L_left
  apply Subtype.ext
  funext x
  dsimp only [mixedFourthZeroTensor]
  have hform : ∀ o, mixedFourthZeroForm L_both A B C o = mixedFourthZeroForm L_left A B C o := fun o =>
    funext fun z => Neon2RoomToPrimary.mixedFourthZeroForm_mergeLeftRight site φ_L φ_R tune_L tune_R
      A B C hA hB hC o z
  simp only [hform]
  rfl

/-- Transport a `MixedPrimaryCover` of `U` across `withMaterialPhases` without changing any field
(`source, body, primary, countRate, loss`, and `fourierCellPrimaryPalette` are all `rfl`). -/
def cover_withMaterialPhases_transport
    (site : Site) (φ₁ φ₂ : Reg → M → ℝ) (tune₁ tune₂ : Reg → ℝ)
    {U : Weight} (cover : MixedPrimaryCover (site.withMaterialPhases φ₁ tune₁) U) :
    MixedPrimaryCover (site.withMaterialPhases φ₂ tune₂) U where
  source := cover.source
  body := cover.body
  primary := cover.primary
  closed := cover.closed
  realBody := cover.realBody
  imagBody := cover.imagBody
  label := cover.label
  countRate := cover.countRate
  loss := cover.loss
  count := cover.count

/-- Stage-1 `historyMixedSpectrum` return `A₁.output` inherits `HasOnlyLeftLabels` from a strictly
left-register primary cover `coverU`. -/
theorem hasOnlyLeftLabels_of_stage1_history_spectrum
    [T2Space M] [CompactSpace M] [DecidableEq «ι»]
    {S : Type} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : Site) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
    (U Y : Weight) (coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hleftU : ∀ a, ∃ k, coverU.primary a = Sum.inl k)
    (husesY : (site.withMaterialPhases phase wave).uses Y ((site.withMaterialPhases phase wave).forcing U U U 0))
    (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost
      U Y U 1 (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))))
    (hspec : A₁.spectrum = historyMixedSpectrum (site.withMaterialPhases phase wave)
      origin mesh box enough U Y U 1 coverU (fun _ => husesY) (fun h => absurd h (by decide))) :
    Neon2TwoScale.HasOnlyLeftLabels A₁.output := by
  refine hasOnlyLeftLabels_of_left_palette (q := q) j β basis site phase wave r m₀ rawRates cost A₁ ?_
  intro c x hx
  rw [hspec] at hx
  dsimp only [historyMixedSpectrum, fourierCellPrimaryPalette] at hx
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
  obtain ⟨m, hm⟩ := hleftU u
  exact ⟨m, hu.symm.trans hm⟩

end MergeLeftRightTransport

/-! ## Section 2: Zero-Circularity Phase-Decoupled Two-Tier Packet Closure -/

section PhaseDecoupledClosure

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

private theorem pd_quarticWeightPrices_of_stage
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

set_option linter.constructorNameAsVariable false in
private theorem pd_single_letter_package
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hrooms : roomPaletteBound site phase wave G cover)
    (origin : «ι» → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (hinj : Injective (fun c => (G.origin c, cellIdx c)))
    (hbody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (hmany : cover.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate :
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ i
      let prices := K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let src := ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
        (fun t => (rawRates t).buffered) prices (nativeGridCountRate «ι» n)).1 i).positiveRate
      let cntRate := historyFineCellRate «ι» n prices.primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      ((cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ i
      let prices := K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let cntRate := historyFineCellRate «ι» n prices.primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1)
    (solves : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      SingleLetterOwnerSolve (q := q) j β basis site phase wave G r m₀ rawRates K_actual
        origin mesh cellIdx freq K_slow C_err γ_err a) :
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ i
    let single := fun a : Fin G.count => (mixedGridLabel G.labels a).support.card ≤ 1
    ∃ (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M),
      (∀ a (ha : single a), p a = (solves a ha).orientedMode) ∧
      (∀ a, single a →
        G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a)) ∧
      quarticModeBill (site.withMaterialPhases phase wave) i.succ grade₀ harm single ∧
      ((∀ a (ha : single a), (solves a ha).room ⊆ closure (localSourceSet site phase wave G a)) →
        ∀ a, single a →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
            closure (localSourceSet site phase wave G a)) := by
  subst hparEq
  obtain ⟨harm, p, hp, hsingle, hbill, _, _, hloc⟩ :=
    single_letter_harmonic_complete_split_package (q := q) j β basis site phase wave G r m₀
      rawRates K_actual cover hrooms origin mesh cellIdx hinj hbody hmany hloss
      freq K_slow C_err γ_err hmovGate herrGate solves
  exact ⟨harm, p, hp, hsingle, hbill, hloc⟩

set_option linter.constructorNameAsVariable false in
private lemma pd_blanks_of_carrier
    {Cut : Type*} [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r : ℕ) (rawRates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    {i : Fin 3} (hstable : MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
    (cost : NativeGridSeedCosts) (par : PhysicalFeedbackParameters n r) (N : ℕ)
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
        (blockExponent r + 2 * par.β) (materialCenterReserve site.amplitude par.detLoss fee))) :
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
      W.exponent = blockExponent r + 2 * par.β ∧
      site.amplitude ^ par.detLoss ≤ (cost.buffered.det i : ℝ) * W.determinant ∧
      W.samples = G.body (mixedGridCell G.labels a) := by
  intro live keep
  have hwords := history_fine_words (q := q) G j β basis rawRates kernels cost par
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

set_option linter.constructorNameAsVariable false in
private theorem pd_stage0_split
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    {U : Weight}
    (G₀ : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (mean₀ : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K_actual U U U 0)
    (hmove : (K_actual.meanMovement 0 : ℝ) ≤ 3) (herr : (K_actual.meanError 0 : ℝ) ≤ 3)
    (harm₀ : QuarticComponentData n «ι» G₀.count) (p₀ : Fin G₀.count → QuarticModeField n M)
    (hsingle : ∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
      G₀.reads harm₀ a ∧ harm₀.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) a (p₀ a))
    (hone : quarticModeBill (site.withMaterialPhases phase wave) 1
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) harm₀
      (fun a => (mixedGridLabel G₀.labels a).support.card ≤ 1))
    (hsupp₀ : ∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
      tsupport (p₀ a).realField ∪ tsupport (p₀ a).imagField ⊆ closure (localSourceSet site phase wave G₀ a))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hrooms : roomPaletteBound site phase wave G₀ cover)
    (hmany : cover.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hQuote : historyFineWeightQuote (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual fraction)
    (hoverlap : ∀ x, (G₀.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (hcells : ∀ c, G₀.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G₀.origin c) (idx c))
    (hmasks : ∀ c, (G₀.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G₀.origin c) (idx c))
    (hmeshSize : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (mesh : ℝ))
    (hblanks :
      let live := site.withMaterialPhases phase wave
      let keep := fun a : Fin G₀.count => 2 ≤ (mixedGridLabel G₀.labels a).support.card
      (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord live G₀.labels G₀.origin geometry a
        let maskAt := fun y : X => G₀.partition (mixedGridCell G₀.labels a)
          ((live.chart (G₀.origin (mixedGridCell G₀.labels a))).symm y)
        (rawRates 0).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n r) 0) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G₀.body (mixedGridCell G₀.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (K_actual.buffered.det 0 : ℝ) * W.determinant ∧
        W.samples = G₀.body (mixedGridCell G₀.labels a)) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
      (fun t => (rawRates t).buffered)
      (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate «ι» n)
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let live := site.withMaterialPhases phase wave
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₀ meshFine (book.2 0) (samp.β + samp.η) 0 z) →
    ∃ A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U U U 0 Cut,
      A₀.spectrum = G₀ ∧
      live.uses A₀.output (live.forcing U U U 0) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A₀ ∧
      (∀ a : Fin A₀.spectrum.count, (mixedGridLabel A₀.spectrum.labels a).support.card ≤ 1 →
        ∃ b : Fin G₀.count, mixedGridCell A₀.spectrum.labels a = mixedGridCell G₀.labels b ∧
          mixedGridLabel A₀.spectrum.labels a = mixedGridLabel G₀.labels b ∧
          A₀.modes a = p₀ b ∧ A₀.data.wavelength a = harm₀.wavelength b) := by
  subst hparEq
  intro depthₛ order₀ book meshFine live hvelU₀
  obtain ⟨A₀, hspec, _, _, _, huses, _, hret, hfine⟩ :=
    history_complete_split (q := q) j β basis site phase wave G₀ r m₀ rawRates K_actual
      mean₀ hmove herr harm₀ p₀ hsingle hone cover (Or.inr hrooms) hmany hloss
      (cap := cap) (u := 1) le_rfl hGate hQuote hwidth fraction hsmall hoverlap
      origin mesh idx hcells hmasks hmeshSize hfitsFine hblanks
      hvelU₀ (fun h => by omega) (fun h => by omega)
  exact ⟨A₀, hspec, huses hsupp₀, hfine, hret⟩

set_option linter.constructorNameAsVariable false in
private theorem pd_stage0_vel_at
    {Cut₀ : Type*} [DecidableEq Cut₀] [Fintype Cut₀]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K_actual K_unpad : NativeGridSeedCosts)
    (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    (hsrc0Eq :
      (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ (nativeGridFeedbackDepth n r)
        (fun t => (rawRates t).buffered)
        (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
        (nativeGridCountRate «ι» n)).1 0 =
      (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ (nativeGridFeedbackDepth n r)
        (fun t => (rawRates t).buffered)
        (K_unpad.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
        (nativeGridCountRate «ι» n)).1 0)
    (hpcEq : K_actual.primaryCount = K_unpad.primaryCount)
    (hchP : (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).chart 0 =
      (K_unpad.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).chart 0)
    (hzeroA : (K_actual.mean 0).loss = 0)
    (hinitA : K_actual.primary.loss = K_actual.primaryCount.loss +
      ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0))
    (hresA : ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤ (K_actual.mean 1).loss)
    (fixed₀ growth₀ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0))
    (hbook1Eq :
      let depthₛ := nativeGridFeedbackDepth n r
      let pricesOf := fun K : NativeGridSeedCosts =>
        K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let bookOf := fun K : NativeGridSeedCosts =>
        prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
          (fun t => (rawRates t).buffered) (pricesOf K) (nativeGridCountRate «ι» n)
      let singleCount₀ := historyFineCellRate «ι» n (pricesOf K_unpad).primaryCount
      let src₀ := ((bookOf K_unpad).1 0).positiveRate
      let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀
      let extra₀ := (pricesOf K_unpad).chart 0 * (singleCount₀.times rate₀).coefficient
      (bookOf (historyFineReturnBook K_actual 0 extra₀)).2 1 =
        (bookOf (historyFineReturnBook K_unpad 0 extra₀)).2 1)
    {U : Weight}
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U U U 0 Cut₀)
    (hfine₀ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A₀)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hrooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
    (hov₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (hmany : cover.countRate ≤ K_unpad.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_unpad.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (origin : «ι» → X) (mesh : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
    (hinj₀ : Injective (fun c => (A₀.spectrum.origin c, idx₀ c)))
    (hbody₀ : ∀ c, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (hharm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates
      K_actual A₀ origin mesh idx₀ fixed₀ growth₀)
    (k : Fin 3) (hk : 0 < k.val) :
    let depthₛ := nativeGridFeedbackDepth n r
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
        (fun t => (rawRates t).buffered) (pricesOf K) (nativeGridCountRate «ι» n)
    let singleCount₀ := historyFineCellRate «ι» n (pricesOf K_unpad).primaryCount
    let src₀ := ((bookOf K_unpad).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀
    let extra₀ := (pricesOf K_unpad).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook K_unpad 0 extra₀
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ a z, z ∈ site.obs a →
      (site.withMaterialPhases phase wave).observedVelocityWindow A₀.output a
        (quarticFeedbackSourceOrder m₀ depthₛ k) meshFine ((bookOf middle₁).2 1) (samp.β + samp.η) 1 z := by
  subst hparEq
  intro depthₛ pricesOf bookOf singleCount₀ src₀ rate₀ extra₀ middle₁ meshFine a z hz
  have hpcP : (pricesOf K_actual).primaryCount = (pricesOf K_unpad).primaryCount := by
    change K_actual.primaryCount = K_unpad.primaryCount; exact hpcEq
  have hread₀ := history_fine_return_read (q := q) (t := (0 : Fin 2)) j β basis site phase wave
    r m₀ rawRates K_actual A₀ hfine₀ cover hrooms₀ hov₀
    (by change cover.countRate ≤ K_actual.primaryCount.coefficient; rw [hpcEq]; exact hmany)
    (by change (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * _; rw [hpcEq]; exact hloss)
    origin mesh idx₀ hinj₀ hbody₀ hwidth fixed₀ growth₀ hharm₀
  have hscA : historyFineCellRate «ι» n (pricesOf K_actual).primaryCount = singleCount₀ := by
    dsimp only [singleCount₀]; rw [hpcP]
  have hsrcPos : ((bookOf K_actual).1 0).positiveRate = src₀ := by
    dsimp only [src₀]; rw [hsrc0Eq]
  have hrtA : historyFineSingleRate ((bookOf K_actual).1 0).positiveRate
      (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀ = rate₀ := by
    dsimp only [rate₀]; rw [hsrcPos]
  have hbookUp₀ := history_fine_return_book (q := q) j β basis site.atlas
    ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual 0 singleCount₀ rate₀
  have hloss₀ : (singleCount₀.times rate₀).loss ≤
      max (K_actual.mean 0).loss
        (mixedActiveSeedRate 2 (pricesOf K_actual).primaryCount (ForcingSeedRate.fixed (nativeGridCountRate «ι» n))
          (((bookOf K_actual).1 0).positiveRate.times
            (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (rawRates 0).buffered
              (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesOf K_actual).det 0)).2)).loss := by
    have hraw₀ := history_fine_return_loss (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual
      hzeroA hinitA hresA 0 (s := 2 * depthₛ + 2) le_rfl
    have hcnt : singleCount₀.loss = (pricesOf K_actual).primaryCount.loss := by
      rw [← hscA]; change 0 + (pricesOf K_actual).primaryCount.loss = _; exact zero_add _
    have hrt : rate₀.loss = ((bookOf K_actual).1 0).positiveRate.loss + growth₀ := by
      rw [← hrtA]; rfl
    have hprod : (singleCount₀.times rate₀).loss =
        (pricesOf K_actual).primaryCount.loss + (((bookOf K_actual).1 0).positiveRate.loss + growth₀) := by
      change singleCount₀.loss + rate₀.loss = _; rw [hcnt, hrt]
    rw [hprod]
    exact (add_le_add le_rfl (add_le_add le_rfl hgrowth₀)).trans hraw₀
  have hfeeActual :
      (bookOf (historyFineReturnBook K_actual 0 extra₀)).2 1 =
      (K_actual.mean 0).plus ((ForcingSeedRate.fixed ((pricesOf K_actual).chart 0)).times
        ((singleCount₀.times rate₀).plus
          (mixedActiveSeedRate 2 (pricesOf K_actual).primaryCount (ForcingSeedRate.fixed (nativeGridCountRate «ι» n))
            (((bookOf K_actual).1 0).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (rawRates 0).buffered
                (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesOf K_actual).det 0)).2)))) := by
    have h := hbookUp₀.2.2.2 hloss₀
    rwa [hchP] at h
  have hfeeSame : (bookOf middle₁).2 1 =
      (K_actual.mean 0).plus ((ForcingSeedRate.fixed ((pricesOf K_actual).chart 0)).times
        (((historyFineCellRate «ι» n (pricesOf K_actual).primaryCount).times
          (historyFineSingleRate ((bookOf K_actual).1 0).positiveRate
            (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀)).plus
          (mixedActiveSeedRate 2 (pricesOf K_actual).primaryCount (ForcingSeedRate.fixed (nativeGridCountRate «ι» n))
            (((bookOf K_actual).1 0).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (rawRates 0).buffered
                (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesOf K_actual).det 0)).2)))) := by
    rw [hscA, hrtA, ← hfeeActual]
    exact hbook1Eq.symm
  have hw := hread₀ k hk a z hz
  rw [hfeeSame]
  exact hw

set_option linter.constructorNameAsVariable false in
private theorem pd_stage1_split_zeroMean
    {Cut₀ Cut₁ : Type*} [DecidableEq Cut₀] [Fintype Cut₀] [DecidableEq Cut₁] [Fintype Cut₁]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K₀_actual K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    {U : Weight} (hzeroU : U.weight.mean = 0)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₀_actual U U U 0 Cut₀)
    (G₁ : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U A₀.output U 1 Cut₁)
    (hmove : (K_actual.meanMovement 1 : ℝ) ≤ 3) (herr : (K_actual.meanError 1 : ℝ) ≤ 3)
    (harm₁ : QuarticComponentData n «ι» G₁.count) (p₁ : Fin G₁.count → QuarticModeField n M)
    (hsingle : ∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
      G₁.reads harm₁ a ∧ harm₁.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 1) a (p₁ a))
    (hone : quarticModeBill (site.withMaterialPhases phase wave) 2
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 1) harm₁
      (fun a => (mixedGridLabel G₁.labels a).support.card ≤ 1))
    (hsupp₁ : ∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
      tsupport (p₁ a).realField ∪ tsupport (p₁ a).imagField ⊆ closure (localSourceSet site phase wave G₁ a))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hrooms : roomPaletteBound site phase wave G₁ cover)
    (hmany : cover.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hQuote : historyFineWeightQuote (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual fraction)
    (hoverlap : ∀ x, (G₁.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut₁ → Fin n → ℤ)
    (hcells : ∀ c, G₁.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G₁.origin c) (idx c))
    (hmasks : ∀ c, (G₁.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G₁.origin c) (idx c))
    (hmeshSize : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (mesh : ℝ))
    (hblanks :
      let live := site.withMaterialPhases phase wave
      let keep := fun a : Fin G₁.count => 2 ≤ (mixedGridLabel G₁.labels a).support.card
      (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut₁ → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord live G₁.labels G₁.origin geometry a
        let maskAt := fun y : X => G₁.partition (mixedGridCell G₁.labels a)
          ((live.chart (G₁.origin (mixedGridCell G₁.labels a))).symm y)
        (rawRates 1).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n r) 1) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G₁.body (mixedGridCell G₁.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (K_actual.buffered.det 1 : ℝ) * W.determinant ∧
        W.samples = G₁.body (mixedGridCell G₁.labels a)) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
      (fun t => (rawRates t).buffered)
      (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate «ι» n)
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let live := site.withMaterialPhases phase wave
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₁ meshFine (book.2 0) (samp.β + samp.η) 0 z) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow A₀.output a order₁ meshFine (book.2 1) (samp.β + samp.η) 1 z) →
    ∃ A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U A₀.output U 1 Cut₁,
      A₁.spectrum = G₁ ∧
      A₁.mean.count = 0 ∧
      live.uses A₁.output (live.forcing U A₀.output U 1) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A₁ ∧
      (∀ a : Fin A₁.spectrum.count, (mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1 →
        ∃ b : Fin G₁.count, mixedGridCell A₁.spectrum.labels a = mixedGridCell G₁.labels b ∧
          mixedGridLabel A₁.spectrum.labels a = mixedGridLabel G₁.labels b ∧
          A₁.modes a = p₁ b ∧ A₁.data.wavelength a = harm₁.wavelength b) := by
  subst hparEq
  intro depthₛ order₁ book meshFine live hvelU₁ hvelY₁
  have hselA₀ : ∀ a, ∃ (b : «ι») (alphabet : Finset Reg) (O : Set X),
      A₀.output.label a ∈ selectedReturnWordSet alphabet 2 O (live.forcing U U U 0 b) := by
    intro a
    have hsel : mixedGridLabel A₀.spectrum.labels a ∈
        A₀.spectrum.labels (mixedGridCell A₀.spectrum.labels a) :=
      (mixedGridIndex A₀.spectrum.labels a).2.property
    exact ⟨A₀.spectrum.origin (mixedGridCell A₀.spectrum.labels a),
      A₀.spectrum.palette (mixedGridCell A₀.spectrum.labels a),
      A₀.spectrum.body (mixedGridCell A₀.spectrum.labels a), hsel⟩
  let mean₁ : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K_actual U A₀.output U 1 :=
    selectedQuadratic_cubicMeanData (q := q) j β basis site phase wave r m₀ rawRates K_actual
      U A₀.output U cover hzeroU hselA₀
  obtain ⟨A₁, hspec, hmeanEq, _, _, huses, _, hret, hfine⟩ :=
    history_complete_split (q := q) j β basis site phase wave G₁ r m₀ rawRates K_actual
      mean₁ hmove herr harm₁ p₁ hsingle hone cover (Or.inr hrooms) hmany hloss
      (cap := cap) (u := 1) le_rfl hGate hQuote hwidth fraction hsmall hoverlap
      origin mesh idx hcells hmasks hmeshSize hfitsFine hblanks
      hvelU₁ (fun _ => hvelY₁) (fun h => by omega)
  have hcnt : A₁.mean.count = 0 := by rw [hmeanEq]; rfl
  exact ⟨A₁, hspec, hcnt, huses hsupp₁, hfine, hret⟩

set_option linter.constructorNameAsVariable false in
private theorem pd_stage2_split
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    {U V Z : Weight}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)
    (mean₂ : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K_actual U V Z 2)
    (hmove : (K_actual.meanMovement 2 : ℝ) ≤ 3) (herr : (K_actual.meanError 2 : ℝ) ≤ 3)
    (harm₂ : QuarticComponentData n «ι» G.count) (pm₂ : Fin G.count → QuarticModeField n M)
    (hsingle : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm₂ a ∧ harm₂.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 2) a (pm₂ a))
    (hone : quarticModeBill (site.withMaterialPhases phase wave) 3
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 2) harm₂
      (fun a => (mixedGridLabel G.labels a).support.card ≤ 1))
    (coverXP : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hrooms : roomPaletteBound site phase wave G coverXP)
    (hmany : coverXP.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (coverXP.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hQuote : historyFineWeightQuote (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual fraction)
    (hoverlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (hcells : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hmasks : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hmeshSize : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (mesh : ℝ))
    (hblanks :
      let live := site.withMaterialPhases phase wave
      let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
      (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord live G.labels G.origin geometry a
        let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
          ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
        (rawRates 2).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n r) 2) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (K_actual.buffered.det 2 : ℝ) * W.determinant ∧
        W.samples = G.body (mixedGridCell G.labels a)) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
      (fun t => (rawRates t).buffered)
      (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate «ι» n)
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := samp.β + samp.η
    let live := site.withMaterialPhases phase wave
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₂ meshFine (book.2 0) τ 0 z) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow V a order₂ meshFine (book.2 1) τ 1 z) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow Z a order₂ meshFine (book.2 2) τ 2 z) →
    Nonempty (RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U V Z 2 Cut) := by
  subst hparEq
  intro depthₛ order₂ book meshFine τ live hvelU hvelV hvelZ
  obtain ⟨A_U4, _⟩ :=
    history_complete_split (q := q) j β basis site phase wave G r m₀ rawRates K_actual
      mean₂ hmove herr harm₂ pm₂ hsingle hone coverXP (Or.inr hrooms)
      hmany hloss (cap := cap) (u := 1) le_rfl hGate hQuote hwidth fraction hsmall
      hoverlap origin mesh idx hcells hmasks hmeshSize hfitsFine hblanks
      hvelU (fun _ => hvelV) (fun _ => hvelZ)
  exact ⟨A_U4⟩

set_option linter.constructorNameAsVariable false in
/-- **PHASE-DECOUPLED ZERO-CIRCULARITY TWO-TIER CLOSURE → `PhysicalQuarticPacketSolve`**:
- Stage 0 (`φ_L, tune_L, U, coverU, mean₀_L`) → `A₀` (`Y`) → automatic zero-mean `A₁` (`Z`)
  run strictly on `live_L = site.withMaterialPhases φ_L tune_L`, yielding unit-priced `± A_tight⁻¹ • E_40`.
- ONLY THEN does Stage 2 construct the right-register phases & primary `(φ_R, tune_R, P₀, coverP₀, mean₀_R)`
  consuming `E_40`, form `live_both = mergeLeftRightPhases φ_L φ_R`, and complete `A_R`, `mean₂`, `A_{U_4}`,
  and `PhysicalQuarticPacketSolve` inside the `16`-book at ONE `twoTierSampling`! -/
theorem physicalQuarticPacketSolve_of_phase_decoupled_twoTier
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
    (C_prim C_cnt L_cnt C_mean0 C_P C_M freq K_slow C_err : ℝ≥0)
    (rawCost₀ : NativeGridSeedCosts)
    (γ_err : ℝ) (hγ : 2 ≤ γ_err)
    (fraction : Pos) {fee : ℝ} (hfee : 1 ≤ fee)
    (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ) :
    let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
    let depthₛ := nativeGridFeedbackDepth n r
    let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let win := windows.geometry
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices A win.window win.closed win.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
    let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
    let singleCount₀ := historyFineCellRate «ι» n (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let singleCount₁ := historyFineCellRate «ι» n (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let fine := e + 2 * samp.β
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r samp p windows
    let live_L := site.withMaterialPhases φ_L tune_L
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let L_A := twoTierTightLoss (q := q) j β basis A win r m₀ rawRates cost₁
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let limit : Pos := (exists_twoTier_atomic_entry_limit (q := q) j β basis A win r m₀ rawRates
      kernels cost₁ C_P C_M (rawCost₀.meanError 0) freq K_slow C_err γ_err hγ fraction).choose
    p.amplitude ≤ (limit : ℝ) →
    ∀ (origin : «ι» → X) (box : Finset (Fin n → ℤ))
      (enough : ∀ a x, x ∈ tsupport (A.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box)
      (U : Weight) (coverU : MixedPrimaryCover live_L U),
      U.weight.mean = 0 →
      Neon2TwoScale.HasOnlyLeftLabels U →
      (∀ a, ∃ k, coverU.primary a = Sum.inl k) →
      (∀ a z, z ∈ site.obs a →
        Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z (B.block (r + 1)).grade
          (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) →
      (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₀ meshFine ((bookOf cost₁).2 0) τ 0 z) →
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      ∀ (CU CP LU LP C L' : ℝ≥0),
        coverU.countRate ≤ C → coverU.loss ≤ L' →
        CU + CP ≤ C → LU ≤ L' → LP ≤ L' →
        C ≤ C_cnt →
        (L' : ℝ) ≤ (L_cnt : ℝ) * τ →
        (∀ x : M, ∃ PU : Finset Reg,
          (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
          ∀ t : Cuts,
            x ∈ tsupport (physicalGridPartition A site.center site.scale origin coarse box enough t) →
            fourierCellPrimaryPalette live_L U coverU t.val.1
              (nativeGridPaletteWindow live_L origin coarse t.val.1 t.val.2) ⊆ PU) →
      -- Stage-0 (`live_L`) mean data, carrier oracle, and single-letter owner solves
      MaterialGridMeanData (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0 →
      (∀ (o : «ι») (idx : Fin n → ℤ),
        let z := nativeGridCenter (origin o) coarse idx
        let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
        let sec := nativeGridPaletteWindow live_L origin coarse o idx
        let pal := fourierCellPrimaryPalette live_L U coverU o sec
        closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
        ∀ l ∈ selectedReturnWordSet pal 2 mask (live_L.forcing U U U 0 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 0) (kernels 0)
          order₀ o l z (materialGridRadius n coarse) fine
          (materialCenterReserve site.amplitude samp.detLoss fee))) →
      (let G₀ := historyMixedSpectrum live_L origin coarse box enough U U U 0 coverU
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
       ∃ solves₀ : ∀ a : Fin G₀.count, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
         SingleLetterOwnerSolve (q := q) j β basis site φ_L tune_L G₀ r m₀ rawRates K₁p
           origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a,
         ∀ a ha, (solves₀ a ha).room ⊆ closure (localSourceSet site φ_L tune_L G₀ a)) →
      -- Stage-1 (`live_L`) carrier oracle & single-letter solves (automatic zero cubic mean!)
      (∀ (Y_w : Weight), Neon2TwoScale.HasOnlyLeftLabels Y_w →
        ∀ (husesY : live_L.uses Y_w (live_L.forcing U U U 0)),
        (∀ (o : «ι») (idx : Fin n → ℤ),
          let z := nativeGridCenter (origin o) coarse idx
          let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
          let sec := nativeGridPaletteWindow live_L origin coarse o idx
          let pal := fourierCellPrimaryPalette live_L U coverU o sec
          closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
          ∀ l ∈ selectedReturnWordSet pal 3 mask (live_L.forcing U Y_w U 1 o),
          2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 1) (kernels 1)
            order₁ o l z (materialGridRadius n coarse) fine
            (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
        (let G₁ := historyMixedSpectrum live_L origin coarse box enough U Y_w U 1 coverU
            (fun _ => husesY) (fun h => absurd h (by decide))
         ∃ solves₁ : ∀ a : Fin G₁.count, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
           SingleLetterOwnerSolve (q := q) j β basis site φ_L tune_L G₁ r m₀ rawRates mid₁p
             origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a,
           ∀ a ha, (solves₁ a ha).room ⊆ closure (localSourceSet site φ_L tune_L G₁ a))) →
      -- Stage-2 RIGHT-REGISTER producer: chooses `(φ_R, tune_R)` AFTER `E_40 = mixedFourthZeroTensor live_L U Y Z`!
      (∀ (Y_w Z_w : Weight),
        Neon2TwoScale.HasOnlyLeftLabels Y_w → Neon2TwoScale.HasOnlyLeftLabels Z_w →
        ∀ (husesY : live_L.uses Y_w (live_L.forcing U U U 0))
          (husesZ : live_L.uses Z_w (live_L.forcing U Y_w U 1)),
        let T := mixedFourthZeroTensor live_L U Y_w Z_w
        PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 →
        PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 →
        PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 →
        PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 →
        ∃ (φ_R : Reg → M → ℝ) (tune_R : Reg → ℝ),
          let φ_both := Neon2RoomToPrimary.mergeLeftRightPhases φ_L φ_R
          let tune_both := Neon2RoomToPrimary.mergeLeftRightWaves tune_L tune_R
          let live_both := site.withMaterialPhases φ_both tune_both
          let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
          ∃ (P₀ V₀ Z₀ : Weight) (coverP₀ : MixedPrimaryCover live_both P₀) (K_P0 L_P0 ε₀ : ℝ),
            0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
            P₀.weight.mean = 0 ∧
            (∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l)) ∧
            Neon2TwoScale.HasSomeRightLabel P₀ ∧
            (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
            (∀ x : M, ∃ PP : Finset Reg,
              (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
              ∀ t : Cuts,
                x ∈ tsupport (physicalGridPartition A site.center site.scale origin coarse box enough t) →
                fourierCellPrimaryPalette live_both P₀ coverP₀ t.val.1
                  (nativeGridPaletteWindow live_both origin coarse t.val.1 t.val.2) ⊆ PP) ∧
            (∀ a z, z ∈ site.obs a →
              Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (B.block (r + 1)).grade
                site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
            (∀ a z, z ∈ site.obs a →
              live_both.observedVelocityWindow P₀ a order₁ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
            ∃ (mean₀ : MaterialGridMeanData (q := q) j β basis
                ({ site with demand := (smulSymTensor A_tight⁻¹ T) })
                φ_both tune_both r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
              (∀ a z, z ∈ live_both.obs a →
                site.amplitude * mean₀.value a z ≤
                  (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
              let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
              let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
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
              ∀ (R : Weight) (husesR : live_both.uses R (live_both.forcing U P U 1)),
                (∀ (o : «ι») (idx : Fin n → ℤ),
                  let z := nativeGridCenter (origin o) coarse idx
                  let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
                  let sec := nativeGridPaletteWindow live_both origin coarse o idx
                  let pal := fourierCellPrimaryPalette live_both U coverU_both o sec ∪
                    fourierCellPrimaryPalette live_both P coverP o sec
                  closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                  ∀ l ∈ selectedReturnWordSet pal 4 mask
                    (live_both.forcing U (appendMixedWeight Y_w P) (appendMixedWeight Z_w R) 2 o),
                  2 ≤ l.support.card →
                  Nonempty (MaterialGridCarrierSource (q := q) live_both j β basis (rawRates 2) (kernels 2)
                    order₂ o l z (materialGridRadius n coarse) fine
                    (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                (let husesY_both := uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R Y_w U U U
                   hleftLabelsU hleftLabelsU hleftLabelsU 0 husesY
                 let husesZ_both := uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R Z_w U Y_w U
                   hleftLabelsU ‹Neon2TwoScale.HasOnlyLeftLabels Y_w› hleftLabelsU 1 husesZ
                 let G₂ := twoScaleStage2Spectrum live_both origin coarse box enough U Y_w P Z_w R
                   coverU_both coverP husesY_both husesZ_both husesR
                 Nonempty (∀ a : Fin G₂.count, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
                   SingleLetterOwnerSolve (q := q) j β basis site φ_both tune_both G₂ r m₀ rawRates K₂f
                     origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a))) →
      PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r samp.β p := by
  intro cost₁ depthₛ order₀ order₁ order₂ ratesₛ cutsₛ win pricesOf bookOf
    fixed₀ fixed₁ singleCount₀ src₀ rate₀ extra₀ middle₁ singleCount₁ src₁ rate₁ extra₁
    K₁p mid₁p K₂f samp τ e fine site live_L coarse meshFine L_A A_tight limit hamp
    origin box enough U coverU hzeroU hleftLabelsU hleftU hpriceU hvelU₀
    Cuts CU CP LU LP C L' hCU hLU hCsum hLU' hLP' hmany hloss hroomU
    mean₀_stage0 hcarrier0 hsolves0 hstage1Oracles hstage2Producer
  -- 1. Unpack base invariants & unified entry limit
  let K₂ := twoTierCost₂ (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hinv := twoTierBaseCost_invariants n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  have hzero : (cost₁.mean 0).loss = 0 := hinv.1
  have hinit : cost₁.primary.loss = cost₁.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0) := hinv.2.1
  have hreserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost₁.mean 1).loss := hinv.2.2.1
  have hgrowth : prestateDrivenGrowth ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0) :=
    prestateDrivenGrowth_le_budget n r
  have hatomSpec := (exists_twoTier_atomic_entry_limit (q := q) j β basis A win r m₀ rawRates
    kernels cost₁ C_P C_M (rawCost₀.meanError 0) freq K_slow C_err γ_err hγ fraction).choose_spec
  obtain ⟨hleFull, _, hHarmGates⟩ := hatomSpec
  have hsiteFull : site.amplitude ≤
      ((exists_twoTier_full_entry_limit (q := q) j β basis A win r m₀ rawRates
        kernels cost₁ extra₀ extra₁ C_P fraction C_M (rawCost₀.meanError 0)).choose : ℝ) :=
    hamp.trans hleFull
  have hfullSpec := (exists_twoTier_full_entry_limit (q := q) j β basis A win r m₀ rawRates
    kernels cost₁ extra₀ extra₁ C_P fraction C_M (rawCost₀.meanError 0)).choose_spec
  obtain ⟨hEK1p, hEmid1p, _, hEK2, hEK2f, hAK1p, hAmid1p, _, hAK2, hAK2f,
    hGate, hFourthUnit, hCMcap, hE0cap, hMeshAll⟩ := hfullSpec
  obtain ⟨hmov0, herr0, hmov1, herr1, hmov2, herr2⟩ := hHarmGates site.amplitude site.positive hamp
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hearly := twoTier_padded_preserves_early_stages (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hdom := twoTier_slot1_and_slot2_dominance (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hmeshPack := hMeshAll site.amplitude site.positive hsiteFull coarse rfl
  have hmeshSize : (coarse : ℝ) ≤ 1 := hmeshPack.1
  have hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius := hmeshPack.2.1
  have hfitsFine : Real.sqrt (site.amplitude ^ fine) ≤ (coarse : ℝ) := hmeshPack.2.2.1 fine (Or.inr rfl)
  have hdetAll := hmeshPack.2.2.2.1
  have hdetCross := hmeshPack.2.2.2.2
  have hord10 : order₁ ≤ order₀ := by
    dsimp only [order₀, order₁, quarticFeedbackSourceOrder, quarticFeedbackBase]; omega
  have hord21 : order₂ ≤ order₁ := by
    dsimp only [order₁, order₂, quarticFeedbackSourceOrder, quarticFeedbackBase]; omega
  have hvelU₁ : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₁ meshFine ((bookOf cost₁).2 0) τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order hord10 (hvelU₀ a z hz)
  have hvelU₂ : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₂ meshFine ((bookOf cost₁).2 0) τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order hord21 (hvelU₁ a z hz)
  let coverXP_L := enlargePrimaryCover live_L coverU C L' hCU hLU
  have hCUleC : CU ≤ C := (le_add_of_nonneg_right CP.property).trans hCsum
  -- 2. Stage-0 `A₀` (`Y`) on `live_L`
  let G₀ := historyMixedSpectrum live_L origin coarse box enough U U U 0 coverU
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hG₀spec := history_mixed_spectrum live_L origin coarse box enough U U U 0 coverU
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hrooms₀ : roomPaletteBound site φ_L tune_L G₀ coverXP_L :=
    historyMixedSpectrum_roomPaletteBound site φ_L tune_L origin coarse box enough U U U 0 coverU
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) CU LU C L'
      hroomU hCU hLU hCUleC hLU'
  obtain ⟨solves₀, hroomLoc₀⟩ := hsolves0
  obtain ⟨harm₀, p₀, hp₀, hsingle₀, hbill₀, hloc₀⟩ :=
    pd_single_letter_package (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p samp hparEq.1
      G₀ coverXP_L hrooms₀ origin coarse (fun c : Cuts => c.val.2) hG₀spec.1
      (fun c => (hG₀spec.2.2 c).1) hmany hloss freq K_slow C_err γ_err hmov0 herr0 solves₀
  have hblanks₀ := pd_blanks_of_carrier (q := q) j β basis site φ_L tune_L r rawRates
    kernels (hstable 0) K₁p samp order₀ origin coarse (fun c : Cuts => c.val.2) G₀
    (fun c => (hG₀spec.2.2 c).2.1) (fun c => (hG₀spec.2.2 c).2.2.1)
    hcarry hcollar hdetAll hfee (hinv.2.2.2.2.2 0) le_rfl
    (fun c hseen l hl ha => hcarrier0 c.val.1 c.val.2 hseen l ((hG₀spec.2.2 c).2.2.2 ▸ hl) ha)
  have hvelU₀_K1p : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow U a order₀ meshFine ((bookOf K₁p).2 0) τ 0 z := by
    rw [hearly.1]; exact hvelU₀
  obtain ⟨A₀, hA₀spec, husesY_L, hfine₀, hret₀⟩ :=
    pd_stage0_split (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p samp hparEq.1
      G₀ mean₀_stage0 (le_of_eq (hinv.2.2.2.1 0)) (le_of_eq (hinv.2.2.2.2.1 0))
      harm₀ p₀ hsingle₀ hbill₀ (hloc₀ hroomLoc₀) coverXP_L hrooms₀ hmany hloss
      (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hAK1p rfl fraction (hsiteFull.trans hEK1p) hG₀spec.2.1 origin coarse (fun c : Cuts => c.val.2)
      (fun c => (hG₀spec.2.2 c).2.1) (fun c => (hG₀spec.2.2 c).2.2.1)
      hmeshSize hfitsFine hblanks₀ hvelU₀_K1p
  have hleftY : Neon2TwoScale.HasOnlyLeftLabels A₀.output :=
    hasOnlyLeftLabels_of_stage0_history_spectrum (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p
      origin coarse box enough U coverU hleftU A₀ hA₀spec
  have hharm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site φ_L tune_L r m₀ rawRates
      K₁p A₀ origin coarse (fun c : Cuts => c.val.2) fixed₀ prestateDrivenGrowth :=
    single_letter_harmonic_receipts_of_owner_solves (q := q) j β basis site φ_L tune_L r m₀ rawRates
      K₁p A₀ G₀ harm₀ p₀ hA₀spec hret₀ origin coarse (fun c : Cuts => c.val.2)
      freq K_slow C_err γ_err solves₀ hp₀
  have hroomsA₀ : roomPaletteBound site φ_L tune_L A₀.spectrum coverXP_L := by rw [hA₀spec]; exact hrooms₀
  have hovA₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n := by rw [hA₀spec]; exact hG₀spec.2.1
  have hinjA₀ : Injective (fun c : Cuts => (A₀.spectrum.origin c, c.val.2)) := by rw [hA₀spec]; exact hG₀spec.1
  have hbodyA₀ : ∀ c : Cuts, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c) := by
    rw [hA₀spec]; exact fun c => (hG₀spec.2.2 c).1
  have hvelY₁_mid : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₀.output a order₁ meshFine ((bookOf middle₁).2 1) τ 1 z :=
    pd_stage0_vel_at (q := q) j β basis site φ_L tune_L r m₀ rawRates
      K₁p cost₁ samp hparEq.1 hearly.2.1 rfl rfl
      (hearly.2.2.2.2.2.2.2.2.1 hzero) (hearly.2.2.2.2.2.2.2.2.2.1 hinit)
      (hearly.2.2.2.2.2.2.2.2.2.2 hreserve) fixed₀ prestateDrivenGrowth hgrowth hearly.2.2.2.2.2.1
      A₀ hfine₀ coverXP_L hroomsA₀ hovA₀ hmany hloss origin coarse (fun c : Cuts => c.val.2)
      hinjA₀ hbodyA₀ rfl hharm₀ 1 (by decide)
  have hvelY₁_mid1p : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₀.output a order₁ meshFine ((bookOf mid₁p).2 1) τ 1 z := by
    rw [hearly.2.2.2.2.2.1]; exact hvelY₁_mid
  have hvelU₁_mid1p : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow U a order₁ meshFine ((bookOf mid₁p).2 0) τ 0 z := by
    rw [hearly.2.2.2.2.1]
    have hprior0 := history_fine_return_prior (q := q) j β basis A win r m₀ rawRates cost₁ 0 extra₀
    rw [hprior0.1 0 (by decide)]
    exact hvelU₁
  -- 3. Stage-1 `A₁` (`Z`) on `live_L` (automatic `A₁.mean.count = 0`!)
  obtain ⟨hcarrier1, solves₁, hroomLoc₁⟩ := hstage1Oracles A₀.output hleftY husesY_L
  let G₁ := historyMixedSpectrum live_L origin coarse box enough U A₀.output U 1 coverU
    (fun _ => husesY_L) (fun h => absurd h (by decide))
  have hG₁spec := history_mixed_spectrum live_L origin coarse box enough U A₀.output U 1 coverU
    (fun _ => husesY_L) (fun h => absurd h (by decide))
  have hrooms₁ : roomPaletteBound site φ_L tune_L G₁ coverXP_L :=
    historyMixedSpectrum_roomPaletteBound site φ_L tune_L origin coarse box enough U A₀.output U 1 coverU
      (fun _ => husesY_L) (fun h => absurd h (by decide)) CU LU C L'
      hroomU hCU hLU hCUleC hLU'
  obtain ⟨harm₁, p₁, hp₁, hsingle₁, hbill₁, hloc₁⟩ :=
    pd_single_letter_package (q := q) j β basis site φ_L tune_L r m₀ rawRates mid₁p samp hparEq.2.1
      G₁ coverXP_L hrooms₁ origin coarse (fun c : Cuts => c.val.2) hG₁spec.1
      (fun c => (hG₁spec.2.2 c).1) hmany hloss freq K_slow C_err γ_err hmov1 herr1 solves₁
  have hblanks₁ := pd_blanks_of_carrier (q := q) j β basis site φ_L tune_L r rawRates
    kernels (hstable 1) mid₁p samp order₁ origin coarse (fun c : Cuts => c.val.2) G₁
    (fun c => (hG₁spec.2.2 c).2.1) (fun c => (hG₁spec.2.2 c).2.2.1)
    hcarry hcollar hdetAll hfee (hinv.2.2.2.2.2 1) le_rfl
    (fun c hseen l hl ha => hcarrier1 c.val.1 c.val.2 hseen l ((hG₁spec.2.2 c).2.2.2 ▸ hl) ha)
  obtain ⟨A₁, hA₁spec, hA₁cnt, husesZ_L, hfine₁, hret₁⟩ :=
    pd_stage1_split_zeroMean (q := q) j β basis site φ_L tune_L r m₀ rawRates
      K₁p mid₁p samp hparEq.2.1 hzeroU A₀ G₁
      (le_of_eq (hinv.2.2.2.1 1)) (le_of_eq (hinv.2.2.2.2.1 1))
      harm₁ p₁ hsingle₁ hbill₁ (hloc₁ hroomLoc₁) coverXP_L hrooms₁ hmany hloss
      (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hAmid1p rfl fraction (hsiteFull.trans hEmid1p) hG₁spec.2.1 origin coarse (fun c : Cuts => c.val.2)
      (fun c => (hG₁spec.2.2 c).2.1) (fun c => (hG₁spec.2.2 c).2.2.1)
      hmeshSize hfitsFine hblanks₁ hvelU₁_mid1p hvelY₁_mid1p
  have hleftZ : Neon2TwoScale.HasOnlyLeftLabels A₁.output :=
    hasOnlyLeftLabels_of_stage1_history_spectrum (q := q) j β basis site φ_L tune_L r m₀ rawRates mid₁p
      origin coarse box enough U A₀.output coverU hleftU husesY_L A₁ hA₁spec
  have hharm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site φ_L tune_L r m₀ rawRates
      mid₁p A₁ origin coarse (fun c : Cuts => c.val.2) fixed₁ prestateDrivenGrowth :=
    single_letter_harmonic_receipts_of_owner_solves (q := q) j β basis site φ_L tune_L r m₀ rawRates
      mid₁p A₁ G₁ harm₁ p₁ hA₁spec hret₁ origin coarse (fun c : Cuts => c.val.2)
      freq K_slow C_err γ_err solves₁ hp₁
  have hroomsA₁ : roomPaletteBound site φ_L tune_L A₁.spectrum coverXP_L := by rw [hA₁spec]; exact hrooms₁
  have hovA₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n := by rw [hA₁spec]; exact hG₁spec.2.1
  have hinjA₁ : Injective (fun c : Cuts => (A₁.spectrum.origin c, c.val.2)) := by rw [hA₁spec]; exact hG₁spec.1
  have hbodyA₁ : ∀ c : Cuts, A₁.spectrum.body c = site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c) := by
    rw [hA₁spec]; exact fun c => (hG₁spec.2.2 c).1
  -- 4. Unit-priced tight fourth-order tensor `± A_tight⁻¹ • E_40` on `live_L` + `hvelY₂_L`, `hvelZ₂_L`
  obtain ⟨hvelY₂_L, hvelZ₂_L, hPricedCP, hPricedCN, hPricedFP, hPricedFN⟩ :=
    twoTier_fourth_zero_tensor_tight_unit_priced_of_stages (q := q)
      j β basis site φ_L tune_L r m₀ rawRates cost₁ hzero hinit hreserve
      fixed₀ prestateDrivenGrowth fixed₁ prestateDrivenGrowth C_P hgrowth hgrowth U A₀ A₁ hA₁cnt
      hfine₀ hfine₁ coverXP_L hroomsA₀ hroomsA₁ hovA₀ hovA₁ hmany hloss
      origin coarse (fun c : Cuts => c.val.2) (fun c : Cuts => c.val.2)
      hinjA₀ hinjA₁ hbodyA₀ hbodyA₁ rfl hharm₀ hharm₁
      (hFourthUnit site.amplitude site.positive hsiteFull) hvelU₂
  -- 5. ONLY NOW invoke the Stage-2 right-register producer returning `(φ_R, tune_R, P₀, coverP₀, mean₀_R)`!
  obtain ⟨φ_R, tune_R, P₀, V₀, Z₀, coverP₀, K_P0, L_P0, ε₀,
    hKP0, hKP0_11, hLP0, hLP0_11, hε₀, hP₀mean, hP₀imag, hP₀right, hrightP₀, hroomP₀,
    hMarginP₀, hvelP₀_1, mean₀_R, hval₀, hcarrierR, hstage2Oracles⟩ :=
    hstage2Producer A₀.output A₁.output hleftY hleftZ husesY_L husesZ_L hPricedCP hPricedCN hPricedFP hPricedFN
  let φ_both := Neon2RoomToPrimary.mergeLeftRightPhases φ_L φ_R
  let tune_both := Neon2RoomToPrimary.mergeLeftRightWaves tune_L tune_R
  let live_both := site.withMaterialPhases φ_both tune_both
  let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
  let coverXP_both := enlargePrimaryCover live_both coverU_both C L' hCU hLU
  let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
  let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
  have hPmean : P.weight.mean = 0 := scaleMixedWeight_mean_zero P₀ (Real.sqrt A_tight) hP₀mean
  -- 6. Transport all left-register facts from `live_L` to `live_both` identically!
  have husesY_both : live_both.uses A₀.output (live_both.forcing U U U 0) :=
    uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R A₀.output U U U
      hleftLabelsU hleftLabelsU hleftLabelsU 0 husesY_L
  have husesZ_both : live_both.uses A₁.output (live_both.forcing U A₀.output U 1) :=
    uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R A₁.output U A₀.output U
      hleftLabelsU hleftY hleftLabelsU 1 husesZ_L
  have hvelU₁_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow U a order₁ meshFine ((bookOf K₂).2 0) τ 0 z := by
    intro a z hz
    rw [hdom.1]
    exact (Neon2RoomToPrimary.observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      U hleftLabelsU a order₁ meshFine ((bookOf cost₁).2 0) τ 0 z).2 (hvelU₁ a z hz)
  have hvelU₂_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow U a order₂ meshFine ((bookOf K₂f).2 0) τ 0 z := by
    intro a z hz
    rw [hdom.2.1]
    exact (Neon2RoomToPrimary.observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      U hleftLabelsU a order₂ meshFine ((bookOf cost₁).2 0) τ 0 z).2 (hvelU₂ a z hz)
  have hvelY₂_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow A₀.output a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z := by
    intro a z hz
    exact (Neon2RoomToPrimary.observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      A₀.output hleftY a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z).2 (hvelY₂_L a z hz)
  have hvelZ₂_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow A₁.output a order₂ meshFine
        ((bookOf (historyFineReturnBook middle₁ 1 extra₁)).2 2) τ 2 z := by
    intro a z hz
    exact (Neon2RoomToPrimary.observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      A₁.output hleftZ a order₂ meshFine
        ((bookOf (historyFineReturnBook middle₁ 1 extra₁)).2 2) τ 2 z).2 (hvelZ₂_L a z hz)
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
  obtain ⟨A_R, _, hRmean, hRrightCross, _, _, hRuses, _, hvelR_2⟩ :=
    exists_twoScale_cross_response_stage (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂
      (kernels 1) (hstable 1) (le_of_eq (hinv.2.2.2.1 1)) (le_of_eq (hinv.2.2.2.2.1 1))
      origin coarse box enough U P coverU_both coverP
      hzeroU hPmean hleftU hrightP₀ CU CP LU LP C L' hroomU hroomP₀ hCU hLU hCsum hLU' hLP'
      hmany fraction (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hcarry hmeshSize hcollar hfee (hinv.2.2.2.2.2 1) le_rfl
      hloss hAK2 (hsiteFull.trans hEK2) rfl hfitsFine hdetCross hcarrierR hvelU₁_both hvelP_1
  have hRright : Neon2TwoScale.HasSomeRightLabel A_R.output := hRrightCross
  have hτnn : 0 ≤ τ := add_nonneg samp.beta_pos.le samp.eta_pos.le
  have hvelZR_2 : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow (appendMixedWeight A₁.output A_R.output) a order₂
        meshFine ((bookOf K₂f).2 2) τ 2 z := by
    intro a z hz
    have happ := observedVelocityWindow_append live_both A₁.output A_R.output hRmean a order₂ meshFine
      ((bookOf (historyFineReturnBook middle₁ 1 extra₁)).2 2) ((bookOf K₂).2 2) hτnn 2 z
      (hvelZ₂_both a z hz) (hvelR_2 a z hz)
    exact observedVelocityWindow_mono_rate hdom.2.2.2.2.2.2.2.2.2.2.2.1 hdom.2.2.2.2.2.2.2.2.2.2.2.2 hτnn happ
  -- 8. Stage-2 `mean₂` (via exact `mixedFourthZeroTensor_mergeLeftRight`) and `A_{U_4}` on `live_both` (`K₂f`)
  have hT_eq : mixedFourthZeroTensor live_both U A₀.output A₁.output =
      mixedFourthZeroTensor live_L U A₀.output A₁.output :=
    mixedFourthZeroTensor_mergeLeftRight site φ_L φ_R tune_L tune_R U A₀.output A₁.output
      hleftLabelsU hleftY hleftZ
  have mean₀_both : MaterialGridMeanData (q := q) j β basis
      ({ site with demand := (smulSymTensor A_tight⁻¹ (mixedFourthZeroTensor live_both U A₀.output A₁.output)) })
      φ_both tune_both r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0 := by
    rw [hT_eq]; exact mean₀_R
  have hval₀_both : ∀ a z, z ∈ live_both.obs a →
      site.amplitude * mean₀_both.value a z ≤
        (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ)) := by
    intro a z hz
    have hveq : mean₀_both.value a z = mean₀_R.value a z := by
      dsimp only [mean₀_both]; cases hT_eq; rfl
    rw [hveq]
    exact hval₀ a z hz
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
  obtain ⟨hcarrierU4, ⟨solves₂⟩⟩ := hstage2Oracles A_R.output hRuses
  let G₂ := twoScaleStage2Spectrum live_both origin coarse box enough U A₀.output P A₁.output A_R.output
    coverU_both coverP husesY_both husesZ_both hRuses
  have hG₂spec := twoScaleStage2Spectrum_spec live_both origin coarse box enough U A₀.output P A₁.output A_R.output
    coverU_both coverP husesY_both husesZ_both hRuses
  have hrooms₂ : roomPaletteBound site φ_both tune_both G₂ coverXP_both :=
    twoScaleStage2_roomPaletteBound site φ_both tune_both origin coarse box enough U A₀.output P A₁.output A_R.output
      coverU_both coverP husesY_both husesZ_both hRuses CU CP LU LP hroomU hroomP₀ hCU hLU hCsum hLU' hLP'
  obtain ⟨harm₂, pm₂, _, hsingle₂, hone₂, _⟩ :=
    pd_single_letter_package (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂f samp hparEq.2.2.2.2
      G₂ coverXP_both hrooms₂ origin coarse (fun c : Cuts => c.val.2)
      hG₂spec.1 (fun c => (hG₂spec.2.2 c).1) hmany hloss freq K_slow C_err γ_err hmov2 herr2 solves₂
  have hblanks₂ := pd_blanks_of_carrier (q := q) j β basis site φ_both tune_both r rawRates
    kernels (hstable 2) K₂f samp order₂ origin coarse (fun c : Cuts => c.val.2) G₂
    (fun c => (hG₂spec.2.2 c).2.1) (fun c => (hG₂spec.2.2 c).2.2.1)
    hcarry hcollar hdetAll hfee (hinv.2.2.2.2.2 2) le_rfl
    (fun c hseen l hl ha => hcarrierU4 c.val.1 c.val.2 hseen l ((hG₂spec.2.2 c).2.2.2 ▸ hl) ha)
  obtain ⟨A_U4⟩ :=
    pd_stage2_split (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂f samp hparEq.2.2.2.2
      G₂ mean₂ (le_of_eq (hinv.2.2.2.1 2)) (le_of_eq (hinv.2.2.2.2.1 2))
      harm₂ pm₂ hsingle₂ hone₂ coverXP_both hrooms₂ hmany hloss
      (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hAK2f rfl fraction (hsiteFull.trans hEK2f) hG₂spec.2.1 origin coarse (fun c : Cuts => c.val.2)
      (fun c => (hG₂spec.2.2 c).2.1) (fun c => (hG₂spec.2.2 c).2.2.1)
      hmeshSize hfitsFine hblanks₂ hvelU₂_both hvelYP_2 hvelZR_2
  -- 9. Assemble `![U, Y + P, Z + R, U_4]` into `PhysicalQuarticPacketSolve` inside the `16`-book!
  have hsc := twoTier_tightScale_bounds (q := q) j β basis site r m₀ rawRates cost₁ extra₀ extra₁ C_P rfl
  have hpriceY := pd_quarticWeightPrices_of_stage (q := q) j β basis hm A₀
  have hpriceZ := pd_quarticWeightPrices_of_stage (q := q) j β basis hm A₁
  have hpriceR := pd_quarticWeightPrices_of_stage (q := q) j β basis hm A_R
  have hpriceU4 := pd_quarticWeightPrices_of_stage (q := q) j β basis hm A_U4
  exact physicalQuarticPacketSolve_of_twoScaleWeights A B centers s hs g Fstar smooth μ hμ hμ₁ r
    samp p windows U.weight A₀.output.weight P₀.weight A₁.output.weight A_R.output.weight A_U4.output.weight
    hP₀imag
    (c_scale := Real.sqrt A_tight)
    (K_X := 1) (L_X := 1) (K_Y := 5) (L_Y := 5)
    (K_P0 := K_P0) (L_P0 := L_P0) (ε₀ := ε₀)
    (B_vel := 1) (loss_c := (L_A : ℝ) * τ) (B_err := 1)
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

end PhaseDecoupledClosure

/-! ## Section 3: Direct Root Theorem for `CriticalEmbedding.PrescribedMetricTarget.{u}` -/

section PhaseDecoupledRootWiring

universe u

set_option linter.constructorNameAsVariable false in
/-- **PHASE-DECOUPLED ZERO-CIRCULARITY ROOT REDUCTION TO `CriticalEmbedding.PrescribedMetricTarget.{u}`**:
Exact causality order:
1. Pre-state `(rawRates, kernels, C_*, freq, K_slow, C_err, rawCost₀, γ_err, fraction, fee)` fixes
   ONE `samp = twoTierSampling` and ONE `limit = exists_twoTier_atomic_entry_limit`.
2. At a single failed state `(r, p)` with `p.amplitude ≤ limit` and `offer (1/2) 1`:
   - Stage 0/1 chooses left-register `(φ_L, tune_L, U, coverU, mean₀_L)` + carrier & single-letter solves.
   - Stage 2 receives `E_40 = mixedFourthZeroTensor live_L U Y Z` (unit-priced for both signs at coarse
     & fine) and ONLY THEN constructs right-register `(φ_R, tune_R, P₀, coverP₀, mean₀_R)` + cross/stage-2
     carrier & single-letter solves on `mergeLeftRightPhases φ_L φ_R`.
3. Concludes the exact universe-polymorphic `CriticalEmbedding.PrescribedMetricTarget.{u}`! -/
theorem prescribedMetricTarget_of_phase_decoupled_twoTier (n₀ : ℕ)
    (q_of_n : ℕ → ℕ)
    (hleaf :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [ConnectedSpace M],
      ∀ (g : Reference.Draft.Metric n M) (I : Finset M) (atlas : BufferedScalarAtlas I n M)
        (guard : ℝ) (hg : 0 < guard) (κ : ℝ) (_hκ : 0 < κ),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∃ (orders : ℕ → ℕ),
        ∀ (blocks : PhysicalTransferBlocks atlas),
          (∀ r, (blocks.block r).grade = Checks.outputGrade (blockExponent r) ∧
            (blocks.block r).ε = blockExponent r / 2048) →
          (∀ r, 4 * (16 : ℝ) ≤ ((blocks.block r).velocityPrice : ℝ) ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              ((blocks.block r).comparisonPrice : ℝ)) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (orders r) (blocks.block (r + 1)).grade)) →
          ∃ (c : I → CriticalEmbedding.E n) (windows : FeedbackMaterialWindows atlas Reg),
            (∀ a, tsupport (atlas.part a) ⊆ windows.geometry.window a) ∧
            ∀ (r : ℕ),
              let m₀ := max (blocks.block (r + 1)).grade (orders r)
              let j := canonicalStressEquiv n
              let dual := canonicalDualBasis n
              let basis := canonicalAxisBasis n
              ∃ (rawRates : Fin 3 → MixedInverseRates)
                (kernels : Fin 3 → MaterialGridKernelCosts)
                (_hstable : ∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
                (C_prim C_cnt L_cnt C_mean0 C_P C_M freq K_slow C_err : ℝ≥0)
                (rawCost₀ : NativeGridSeedCosts)
                (γ_err : ℝ) (hγ : 2 ≤ γ_err)
                (fraction : Pos) (fee : ℝ) (hfee : 1 ≤ fee),
                let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
                let depthₛ := nativeGridFeedbackDepth n r
                let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
                let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
                let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
                let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
                let cutsₛ := nativeGridCountRate I n
                let win := windows.geometry
                let pricesOf := fun K : NativeGridSeedCosts =>
                  K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
                let bookOf := fun K : NativeGridSeedCosts =>
                  prepaidGridBook (κ := Reg) («ι» := I) (q := q_of_n n) (M := M) j dual basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
                let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
                let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
                let singleCount₀ := historyFineCellRate I n (pricesOf cost₁).primaryCount
                let src₀ := ((bookOf cost₁).1 0).positiveRate
                let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
                let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
                let middle₁ := historyFineReturnBook cost₁ 0 extra₀
                let singleCount₁ := historyFineCellRate I n (pricesOf middle₁).primaryCount
                let src₁ := ((bookOf middle₁).1 1).positiveRate
                let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
                let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
                let K₁p := twoTierCost₁Padded (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
                let mid₁p := twoTierMiddle₁Padded (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
                let K₂f := twoTierCost₂Final (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
                let samp := twoTierSampling (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
                let τ := samp.β + samp.η
                let e := blockExponent r
                let fine := e + 2 * samp.β
                let L_A := twoTierTightLoss (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁
                let limit : Pos := (exists_twoTier_atomic_entry_limit (q := q_of_n n) j dual basis atlas win r m₀ rawRates
                  kernels cost₁ C_P C_M (rawCost₀.meanError 0) freq K_slow C_err γ_err hγ fraction).choose
                ∀ (Fstar : M → CriticalEmbedding.E (criticalDim n))
                  (smooth : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
                  (s : Pos) (hs : (s : ℝ) ≤ 1)
                  (p : PhysicalIterationState (n := n) (M := M)),
                  Topology.IsClosedEmbedding Fstar →
                  (∀ x, Function.Injective (mfderiv 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) Fstar x)) →
                  (∀ x v, κ * g.inner x v v ≤ Reference.inducedMetric (I := 𝓘(ℝ, CriticalEmbedding.E n)) Fstar x v v) →
                  (∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ j,
                    1 ≤ j → j ≤ max (blocks.block 1).grade (max 1 (orders 1) + 1) →
                    ‖iteratedFDeriv ℝ (j + 1)
                      (nativePosition (Fstar ∘ ((atlas.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤ 1 / 2) →
                  0 < r →
                  PhysicalIterationStandard atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) r p →
                  ‖p.low atlas c s‖ < guard →
                  p.amplitude ≤ (limit : ℝ) →
                  (∃ (analytic β_seq : ℕ → ℝ),
                    (∀ k, 0 < analytic k) ∧ analytic r ≤ (limit : ℝ) ∧
                    (∀ k, 0 ≤ β_seq k ∧ 2 * β_seq k ≤ blockExponent k / 4096) ∧
                    β_seq r = samp.β ∧
                    p.amplitude ≤ finiteExitCap atlas blocks analytic guard hg r ∧
                    ∃ (h0 : ℝ) (hh0 : 0 < h0) (hh01 : h0 < 1),
                      (finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β_seq
                        (finiteExitCap atlas blocks analytic guard hg) guard).Reached
                        (ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β_seq)
                        (PhysicalIterationState.first h0 hh0 hh01) r p) →
                  let site := reachedMixedPhysicalSite atlas blocks c s hs g Fstar smooth 1 zero_lt_one le_rfl r samp p windows
                  let d := 33 * p.amplitude ^ (e / 2 - e / 640)
                  let b := p.width * p.amplitude ^ (blocks.block r).ε
                  (Real.sqrt (p.amplitude ^ e) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
                    ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
                      let current := (site.scale : ℝ)⁻¹ •
                        (site.reference ∘ ((site.chart i).symm : CriticalEmbedding.E n → M))
                      let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
                      ForcingJet (orders r) ell (site.chart i).target (site.obs i) Hessian
                        (1 / 2 + 2 + 1 + max 0 1) ∧
                      ∀ k, k + 1 ≤ orders r →
                        ForcingJet k ell (site.chart i).target (site.obs i)
                          (fderiv ℝ Hessian) (1 / 2 + 2 + 1) ∧
                        ∀ (center : CriticalEmbedding.E n) (body : Set (CriticalEmbedding.E n)) (radius : ℝ),
                          (ell : ℝ) ≤ radius →
                          (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                          (∀ y ∈ body, ‖y - center‖ ≤ radius) →
                          ForcingJet (k + 1) ell (site.chart i).target body
                            (Hessian - fun _ => Hessian center) ((1 / 2 + 2 + 1) * radius)) →
                  let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
                    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                  let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
                    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                  let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
                  ∃ (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ)
                    (origin : I → CriticalEmbedding.E n) (box : Finset (Fin n → ℤ))
                    (enough : ∀ a x, x ∈ tsupport (atlas.part a) →
                      gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box)
                    (U : MixedPhysicalWeight Reg n M)
                    (coverU : MixedPrimaryCover (site.withMaterialPhases φ_L tune_L) U),
                    let live_L := site.withMaterialPhases φ_L tune_L
                    let Cuts := (Finset.univ ×ˢ box : Finset (I × (Fin n → ℤ)))
                    U.weight.mean = 0 ∧
                    Neon2TwoScale.HasOnlyLeftLabels U ∧
                    (∀ a, ∃ k, coverU.primary a = Sum.inl k) ∧
                    (∀ a z, z ∈ site.obs a →
                      Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z (blocks.block (r + 1)).grade
                        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) ∧
                    (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₀ meshFine ((bookOf cost₁).2 0) τ 0 z) ∧
                    ∃ (CU CP LU LP C L' : ℝ≥0),
                      coverU.countRate ≤ C ∧ coverU.loss ≤ L' ∧
                      CU + CP ≤ C ∧ LU ≤ L' ∧ LP ≤ L' ∧
                      C ≤ C_cnt ∧ (L' : ℝ) ≤ (L_cnt : ℝ) * τ ∧
                      (∀ x : M, ∃ PU : Finset Reg,
                        (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
                        ∀ t : Cuts,
                          x ∈ tsupport (physicalGridPartition atlas site.center site.scale origin coarse box enough t) →
                          fourierCellPrimaryPalette live_L U coverU t.val.1
                            (nativeGridPaletteWindow live_L origin coarse t.val.1 t.val.2) ⊆ PU) ∧
                      Nonempty (MaterialGridMeanData (q := q_of_n n) j dual basis site φ_L tune_L r m₀ rawRates K₁p U U U 0) ∧
                      (∀ (o : I) (idx : Fin n → ℤ),
                        let z := nativeGridCenter (origin o) coarse idx
                        let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
                        let sec := nativeGridPaletteWindow live_L origin coarse o idx
                        let pal := fourierCellPrimaryPalette live_L U coverU o sec
                        closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                        ∀ l ∈ selectedReturnWordSet pal 2 mask (live_L.forcing U U U 0 o),
                        2 ≤ l.support.card →
                        Nonempty (MaterialGridCarrierSource (q := q_of_n n) live_L j dual basis (rawRates 0) (kernels 0)
                          order₀ o l z (materialGridRadius n coarse) fine
                          (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                      (let G₀ := historyMixedSpectrum live_L origin coarse box enough U U U 0 coverU
                          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                       ∃ solves₀ : ∀ a : Fin G₀.count, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
                         SingleLetterOwnerSolve (q := q_of_n n) j dual basis site φ_L tune_L G₀ r m₀ rawRates K₁p
                           origin coarse (fun t : Cuts => t.val.2) freq K_slow C_err γ_err a,
                         ∀ a ha, (solves₀ a ha).room ⊆ closure (localSourceSet site φ_L tune_L G₀ a)) ∧
                      (∀ (Y_w : MixedPhysicalWeight Reg n M), Neon2TwoScale.HasOnlyLeftLabels Y_w →
                        ∀ (husesY : live_L.uses Y_w (live_L.forcing U U U 0)),
                        (∀ (o : I) (idx : Fin n → ℤ),
                          let z := nativeGridCenter (origin o) coarse idx
                          let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
                          let sec := nativeGridPaletteWindow live_L origin coarse o idx
                          let pal := fourierCellPrimaryPalette live_L U coverU o sec
                          closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                          ∀ l ∈ selectedReturnWordSet pal 3 mask (live_L.forcing U Y_w U 1 o),
                          2 ≤ l.support.card →
                          Nonempty (MaterialGridCarrierSource (q := q_of_n n) live_L j dual basis (rawRates 1) (kernels 1)
                            order₁ o l z (materialGridRadius n coarse) fine
                            (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                        (let G₁ := historyMixedSpectrum live_L origin coarse box enough U Y_w U 1 coverU
                            (fun _ => husesY) (fun h => absurd h (by decide))
                         ∃ solves₁ : ∀ a : Fin G₁.count, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
                           SingleLetterOwnerSolve (q := q_of_n n) j dual basis site φ_L tune_L G₁ r m₀ rawRates mid₁p
                             origin coarse (fun t : Cuts => t.val.2) freq K_slow C_err γ_err a,
                           ∀ a ha, (solves₁ a ha).room ⊆ closure (localSourceSet site φ_L tune_L G₁ a))) ∧
                      (∀ (Y_w Z_w : MixedPhysicalWeight Reg n M),
                        Neon2TwoScale.HasOnlyLeftLabels Y_w → Neon2TwoScale.HasOnlyLeftLabels Z_w →
                        ∀ (husesY : live_L.uses Y_w (live_L.forcing U U U 0))
                          (husesZ : live_L.uses Z_w (live_L.forcing U Y_w U 1)),
                        let T := mixedFourthZeroTensor live_L U Y_w Z_w
                        PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 →
                        PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 →
                        PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 →
                        PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 →
                        ∃ (φ_R : Reg → M → ℝ) (tune_R : Reg → ℝ),
                          let φ_both := Neon2RoomToPrimary.mergeLeftRightPhases φ_L φ_R
                          let tune_both := Neon2RoomToPrimary.mergeLeftRightWaves tune_L tune_R
                          let live_both := site.withMaterialPhases φ_both tune_both
                          let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
                          ∃ (P₀ V₀ Z₀ : MixedPhysicalWeight Reg n M)
                            (coverP₀ : MixedPrimaryCover live_both P₀) (K_P0 L_P0 ε₀ : ℝ),
                            0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
                            P₀.weight.mean = 0 ∧
                            (∀ l, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ (P₀.weight.imagField l)) ∧
                            Neon2TwoScale.HasSomeRightLabel P₀ ∧
                            (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
                            (∀ x : M, ∃ PP : Finset Reg,
                              (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
                              ∀ t : Cuts,
                                x ∈ tsupport (physicalGridPartition atlas site.center site.scale origin coarse box enough t) →
                                fourierCellPrimaryPalette live_both P₀ coverP₀ t.val.1
                                  (nativeGridPaletteWindow live_both origin coarse t.val.1 t.val.2) ⊆ PP) ∧
                            (∀ a z, z ∈ site.obs a →
                              Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (blocks.block (r + 1)).grade
                                site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
                            (∀ a z, z ∈ site.obs a →
                              live_both.observedVelocityWindow P₀ a order₁ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
                            ∃ (mean₀ : MaterialGridMeanData (q := q_of_n n) j dual basis
                                ({ site with demand := (smulSymTensor A_tight⁻¹ T) })
                                φ_both tune_both r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
                              (∀ a z, z ∈ live_both.obs a →
                                site.amplitude * mean₀.value a z ≤
                                  (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
                              let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
                              let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
                              (∀ (o : I) (idx : Fin n → ℤ),
                                let z := nativeGridCenter (origin o) coarse idx
                                let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
                                let sec := nativeGridPaletteWindow live_both origin coarse o idx
                                let pal := fourierCellPrimaryPalette live_both U coverU_both o sec ∪
                                  fourierCellPrimaryPalette live_both P coverP o sec
                                closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                                ∀ l ∈ selectedReturnWordSet pal 3 mask (live_both.forcing U P U 1 o),
                                2 ≤ l.support.card →
                                Nonempty (MaterialGridCarrierSource (q := q_of_n n) live_both j dual basis (rawRates 1) (kernels 1)
                                  order₁ o l z (materialGridRadius n coarse) fine
                                  (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                              ∀ (R : MixedPhysicalWeight Reg n M) (husesR : live_both.uses R (live_both.forcing U P U 1)),
                                (∀ (o : I) (idx : Fin n → ℤ),
                                  let z := nativeGridCenter (origin o) coarse idx
                                  let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
                                  let sec := nativeGridPaletteWindow live_both origin coarse o idx
                                  let pal := fourierCellPrimaryPalette live_both U coverU_both o sec ∪
                                    fourierCellPrimaryPalette live_both P coverP o sec
                                  closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                                  ∀ l ∈ selectedReturnWordSet pal 4 mask
                                    (live_both.forcing U (appendMixedWeight Y_w P) (appendMixedWeight Z_w R) 2 o),
                                  2 ≤ l.support.card →
                                  Nonempty (MaterialGridCarrierSource (q := q_of_n n) live_both j dual basis (rawRates 2) (kernels 2)
                                    order₂ o l z (materialGridRadius n coarse) fine
                                    (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                                (let husesY_both := uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R Y_w U U U
                                   ‹Neon2TwoScale.HasOnlyLeftLabels U› ‹Neon2TwoScale.HasOnlyLeftLabels U›
                                   ‹Neon2TwoScale.HasOnlyLeftLabels U› 0 husesY
                                 let husesZ_both := uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R Z_w U Y_w U
                                   ‹Neon2TwoScale.HasOnlyLeftLabels U› ‹Neon2TwoScale.HasOnlyLeftLabels Y_w›
                                   ‹Neon2TwoScale.HasOnlyLeftLabels U› 1 husesZ
                                 let G₂ := twoScaleStage2Spectrum live_both origin coarse box enough U Y_w P Z_w R
                                   coverU_both coverP husesY_both husesZ_both husesR
                                 Nonempty (∀ a : Fin G₂.count, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
                                   SingleLetterOwnerSolve (q := q_of_n n) j dual basis site φ_both tune_both G₂ r m₀ rawRates K₂f
                                     origin coarse (fun t : Cuts => t.val.2) freq K_slow C_err γ_err a))))) :
    CriticalEmbedding.PrescribedMetricTarget.{u} := by
  apply prescribedMetricTarget_of_measured_radial_packet_solve.{u} n₀
  intro n hn M _ _ _ _ _ _ _ g I atlas guard hg κ hκ hcut
  obtain ⟨orders, hblocks⟩ := hleaf n hn M g I atlas guard hg κ hκ hcut
  refine ⟨orders, ?_⟩
  intro blocks hblockShape hbook16 hobs
  obtain ⟨c, windows, hcarry, hstageChoice⟩ := hblocks blocks hblockShape hbook16 hobs
  choose rawRates kernels hstable C_prim C_cnt L_cnt C_mean0 C_P C_M freq K_slow C_err
    rawCost₀ γ_err hγ fraction fee hfee hstate using hstageChoice
  let j := canonicalStressEquiv n
  let dual := canonicalDualBasis n
  let basis := canonicalAxisBasis n
  let m₀ : ℕ → ℕ := fun r => max (blocks.block (r + 1)).grade (orders r)
  let cost₁ : ℕ → NativeGridSeedCosts :=
    fun r => twoTierBaseCost n r (m₀ r) (C_prim r) (C_cnt r) (L_cnt r) (C_mean0 r) (fee r) (hfee r)
  let depthₛ : ℕ → ℕ := fun r => nativeGridFeedbackDepth n r
  let ratesₛ : ℕ → Fin 3 → MixedInverseRates := fun r t => (rawRates r t).buffered
  let cutsₛ := nativeGridCountRate I n
  let win := windows.geometry
  let pricesOf : ℕ → NativeGridSeedCosts → NativeGridSeedCosts :=
    fun r K => K.physicalAtlasPrices atlas win.window win.closed win.inside r (m₀ r)
  let bookOf : ℕ → NativeGridSeedCosts → (Fin 3 → ForcingSeedRate) × (Fin 3 → ForcingSeedRate) :=
    fun r K => prepaidGridBook (κ := Reg) («ι» := I) (q := q_of_n n) (M := M) j dual basis
      (m₀ r) (depthₛ r) (ratesₛ r) (pricesOf r K) cutsₛ
  let extra₀ : ℕ → ℝ≥0 := fun r =>
    let fixed₀ := prestateHarmonicFixed n r (m₀ r) 0 (freq r) (K_slow r)
    let sc₀ := historyFineCellRate I n (pricesOf r (cost₁ r)).primaryCount
    let src₀ := ((bookOf r (cost₁ r)).1 0).positiveRate
    let rt₀ := historyFineSingleRate src₀ (quarticFeedbackBase (m₀ r) (depthₛ r) 0) fixed₀ prestateDrivenGrowth
    (pricesOf r (cost₁ r)).chart 0 * (sc₀.times rt₀).coefficient
  let extra₁ : ℕ → ℝ≥0 := fun r =>
    let middle₁ := historyFineReturnBook (cost₁ r) 0 (extra₀ r)
    let fixed₁ := prestateHarmonicFixed n r (m₀ r) 1 (freq r) (K_slow r)
    let sc₁ := historyFineCellRate I n (pricesOf r middle₁).primaryCount
    let src₁ := ((bookOf r middle₁).1 1).positiveRate
    let rt₁ := historyFineSingleRate src₁ (quarticFeedbackBase (m₀ r) (depthₛ r) 1) fixed₁ prestateDrivenGrowth
    (pricesOf r middle₁).chart 1 * (sc₁.times rt₁).coefficient
  let samp : (r : ℕ) → PhysicalFeedbackParameters n r := fun r =>
    twoTierSampling (q := q_of_n n) j dual basis atlas win r (m₀ r) (rawRates r)
      (cost₁ r) (extra₀ r) (extra₁ r) (C_P r)
  let limPos : ℕ → Pos := fun r =>
    (exists_twoTier_atomic_entry_limit (q := q_of_n n) j dual basis atlas win r (m₀ r) (rawRates r)
      (kernels r) (cost₁ r) (C_P r) (C_M r) ((rawCost₀ r).meanError 0)
      (freq r) (K_slow r) (C_err r) (γ_err r) (hγ r) (fraction r)).choose
  refine ⟨fun r => (limPos r : ℝ), fun r => (samp r).β,
    fun r => (limPos r).property,
    fun r => (samp r).beta_pos.le,
    fun r => (samp r).fine_width,
    c, windows, ?_⟩
  intro Fstar smooth s hs r p hEmb hImm hGram hposRows hrpos hstd hlow hamp hreachPack hoffer
  obtain ⟨analytic, hanal, hcap, h0, hh0, hh01, hreached⟩ := hreachPack
  have hreachR :
      ∃ (analytic' β_seq : ℕ → ℝ),
        (∀ k, 0 < analytic' k) ∧ analytic' r ≤ (limPos r : ℝ) ∧
        (∀ k, 0 ≤ β_seq k ∧ 2 * β_seq k ≤ blockExponent k / 4096) ∧
        β_seq r = (samp r).β ∧
        p.amplitude ≤ finiteExitCap atlas blocks analytic' guard hg r ∧
        ∃ (h0' : ℝ) (hh0' : 0 < h0') (hh01' : h0' < 1),
          (finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β_seq
            (finiteExitCap atlas blocks analytic' guard hg) guard).Reached
            (ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β_seq)
            (PhysicalIterationState.first h0' hh0' hh01') r p :=
    ⟨analytic, fun k => (samp k).β, fun k => (hanal k).1, (hanal r).2,
      fun k => ⟨(samp k).beta_pos.le, (samp k).fine_width⟩, rfl, hcap, h0, hh0, hh01, hreached⟩
  obtain ⟨φ_L, tune_L, origin, box, enough, U, coverU, hzeroU, hleftLabelsU, hleftU, hpriceU, hvelU₀,
    CU, CP, LU, LP, C, L', hCU, hLU, hCsum, hLU', hLP', hmany, hloss, hroomU, ⟨mean₀_stage0⟩,
    hcarrier0, hsolves0, hstage1Oracles, hstage2Producer⟩ :=
    hstate r Fstar smooth s hs p hEmb hImm hGram hposRows hrpos hstd hlow hamp hreachR hoffer
  exact physicalQuarticPacketSolve_of_phase_decoupled_twoTier (q := q_of_n n) j dual basis
    atlas blocks c s hs g Fstar smooth 1 zero_lt_one le_rfl r (m₀ r) (le_max_left _ _) p
    windows hcarry (hbook16 r) (rawRates r) (kernels r) (hstable r)
    (C_prim r) (C_cnt r) (L_cnt r) (C_mean0 r) (C_P r) (C_M r) (freq r) (K_slow r) (C_err r)
    (rawCost₀ r) (γ_err r) (hγ r) (fraction r) (hfee r) φ_L tune_L hamp
    origin box enough U coverU hzeroU hleftLabelsU hleftU hpriceU hvelU₀
    CU CP LU LP C L' hCU hLU hCsum hLU' hLP' hmany hloss hroomU
    mean₀_stage0 hcarrier0 hsolves0 hstage1Oracles hstage2Producer

end PhaseDecoupledRootWiring

#print axioms physicalGramCoefficients_mergeLeftRight_left
#print axioms forcing_mergeLeftRight_left
#print axioms uses_mergeLeftRight_left
#print axioms mixedFourthZeroTensor_mergeLeftRight
#print axioms cover_withMaterialPhases_transport
#print axioms hasOnlyLeftLabels_of_stage1_history_spectrum
#print axioms physicalQuarticPacketSolve_of_phase_decoupled_twoTier
#print axioms prescribedMetricTarget_of_phase_decoupled_twoTier

end CriticalEmbedding.Feedback.Neon2PhaseDecoupledClosure
