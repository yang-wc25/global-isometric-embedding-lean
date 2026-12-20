import CriticalEmbedding.Feedback.Neon2MainPrimaryAttenuation
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain

/-!
# Local-Support Phase Congruence Bridge (`Neon2MainWidePhaseBridge`)

Ultra-lightweight zero-`Coefficients/` connector transporting Band-1 Stage-2 primary packages
`(cover₂, observedVelocityWindow, LetterAttenuatedVelocityWindow, MaterialGridMeanData)` from
the local room-body phase `(src₂ a).extension.phase` to W2's wide-body `8 * w₀` phase
`twoPartitionWideBand1Phase` (which agrees `=ᶠ[𝓝 x]` on every mode's support via
`wideGaussianLocalPhase_congr_on_body`):

1. **`fullIntegerVelocityOperators_eventuallyEq_of_local_phase`**:
   Whenever two phase registers `φ₁, φ₂` agree locally (`=ᶠ[𝓝 z]`) on every active mode's support,
   `fullIntegerVelocityOperators` agrees `=ᶠ[𝓝 z]` for EVERY slot `i : Option (Fin P.weight.count)`.
2. **`mixedPrimaryCover_of_phase_congr`**:
   Exact 1-line `MixedPrimaryCover` transport (since `MixedPrimaryCover` is independent of `phase`).
3. **`observedVelocityWindow_of_local_phase_congr`** &
   **`letterAttenuatedVelocityWindow_of_local_phase_congr`**:
   Zero-loss transport of `observedVelocityWindow` and `LetterAttenuatedVelocityWindow` across
   locally agreeing phase registers.
4. **`materialGridMeanData_stage0_of_local_phase_congr`**:
   Zero-loss transport of `MaterialGridMeanData ... P P P 0` (preserving `value`, `error`,
   `count`, `summands` verbatim!) via `QuarticComponentJet` eventually-equal congruence.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainWidePhaseBridge

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2MainPrimaryAttenuation

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section LocalPhaseCongruence

universe uM uI

variable {n q : ℕ} {M : Type uM} {«ι» : Type uI}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype «ι»] [DecidableEq «ι»]
  {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Transport `QuarticComponentJet` along `f₁ =ᶠ[𝓝 z] f₂`. -/
def quarticComponentJet_of_eventuallyEq {f₁ f₂ : X → ℝ} {z : X} {k : ℕ} {δ fee : ℝ}
    (heq : f₁ =ᶠ[𝓝 z] f₂) (jet : QuarticComponentJet f₁ z k δ fee) :
    QuarticComponentJet f₂ z k δ fee := by
  classical
  have hmem : {x | f₁ x = f₂ x} ∈ 𝓝 z := heq
  have hex := _root_.mem_nhds_iff.mp hmem
  let U := hex.choose
  have hUopen : IsOpen U := hex.choose_spec.2.1
  have hzU : z ∈ U := hex.choose_spec.2.2
  let W := jet.window ∩ U
  have hWopen : IsOpen W := jet.isOpen.inter hUopen
  have hzW : z ∈ W := ⟨jet.mem, hzU⟩
  have hRegAt : ContDiffAt ℝ k f₁ z := jet.reg.contDiffAt (jet.isOpen.mem_nhds jet.mem)
  have hReg₂ : ContDiffAt ℝ k f₂ z := hRegAt.congr_of_eventuallyEq heq.symm
  have hDeriv : iteratedFDeriv ℝ k f₂ z = iteratedFDeriv ℝ k f₁ z :=
    (heq.symm.iteratedFDeriv ℝ k).eq_of_nhds
  refine
    { window := W
      isOpen := hWopen
      mem := hzW
      reg := hReg₂.contDiffWithinAt
      bound := ?_ }
  rw [iteratedFDerivWithin_of_isOpen k hWopen hzW, hDeriv,
    ← iteratedFDerivWithin_of_isOpen k jet.isOpen jet.mem]
  exact jet.bound

/-- Whenever two phase registers `φ₁, φ₂` agree locally (`=ᶠ[𝓝 z]`) on every active mode's
support, `fullIntegerVelocityOperators` agrees `=ᶠ[𝓝 z]` for every slot `i : Option (Fin P.weight.count)`. -/
theorem fullIntegerVelocityOperators_eventuallyEq_of_local_phase
    (site : MixedPhysicalSite Reg «ι» n M)
    (φ₁ φ₂ : Reg → M → ℝ) (wave : Reg → ℝ) (P : Weight)
    (o : «ι») (z : X) (hzTgt : z ∈ (site.chart o).target)
    (hLocal : ∀ a : Fin P.weight.count,
      (site.chart o).symm z ∈ tsupport (P.weight.realField a) ∪ tsupport (P.weight.imagField a) →
      ∀ l ∈ (P.label a).support,
        (φ₂ l ∘ ((site.chart o).symm : X → M)) =ᶠ[𝓝 z] (φ₁ l ∘ ((site.chart o).symm : X → M)))
    (i : Option (Fin P.weight.count)) :
    let L₁ := site.withMaterialPhases φ₁ wave
    let L₂ := site.withMaterialPhases φ₂ wave
    let tab₁ := WeightCarrierTable.integer P.weight P.label (L₁.phase o) (L₁.wavelength o)
    let tab₂ := WeightCarrierTable.integer P.weight P.label (L₂.phase o) (L₂.wavelength o)
    (fun y => fullIntegerVelocityOperators tab₂ (site.chart o) y i) =ᶠ[𝓝 z]
      (fun y => fullIntegerVelocityOperators tab₁ (site.chart o) y i) := by
  intro L₁ L₂ tab₁ tab₂
  cases i with
  | none =>
    exact Filter.EventuallyEq.rfl
  | some a =>
    by_cases hIn : (site.chart o).symm z ∈ tsupport (P.weight.realField a) ∪ tsupport (P.weight.imagField a)
    · have hAll : ∀ᶠ y in 𝓝 z, ∀ l ∈ (P.label a).support,
          (φ₂ l ((site.chart o).symm y)) = (φ₁ l ((site.chart o).symm y)) := by
        rw [Filter.eventually_all_finset]
        exact fun l hl => hLocal a hIn l hl
      filter_upwards [hAll] with y hy
      have hPhaseEq : materialIntegerPhase (P.label a) (L₂.phase o) (L₂.wavelength o) y =
          materialIntegerPhase (P.label a) (L₁.phase o) (L₁.wavelength o) y := by
        unfold materialIntegerPhase
        refine Finset.prod_congr rfl fun l hl => ?_
        change Complex.exp (Complex.I * ((φ₂ l ((site.chart o).symm y) / wave l : ℝ) : ℂ)) ^ (P.label a l) =
          Complex.exp (Complex.I * ((φ₁ l ((site.chart o).symm y) / wave l : ℝ) : ℂ)) ^ (P.label a l)
        rw [hy l hl]
      change fullIntegerVelocityOperators tab₂ (site.chart o) y (some a) =
        fullIntegerVelocityOperators tab₁ (site.chart o) y (some a)
      unfold fullIntegerVelocityOperators
      have hSlot : weightPhaseSlot tab₂.phase (some a) y = weightPhaseSlot tab₁.phase (some a) y :=
        hPhaseEq
      rw [hSlot]
    · let B := tsupport (P.weight.realField a) ∪ tsupport (P.weight.imagField a)
      have hBclosed : IsClosed B := (isClosed_tsupport _).union (isClosed_tsupport _)
      have hNear := (site.chart o).continuousAt_symm hzTgt (hBclosed.isOpen_compl.mem_nhds hIn)
      filter_upwards [hNear] with y hy
      have h2 := fullIntegerVelocityOperators_zero_off_positions tab₂ (site.chart o) y a
        (fun hr => hy (Or.inl hr)) (fun hi => hy (Or.inr hi))
      have h1 := fullIntegerVelocityOperators_zero_off_positions tab₁ (site.chart o) y a
        (fun hr => hy (Or.inl hr)) (fun hi => hy (Or.inr hi))
      exact h2.trans h1.symm

/-- `MixedPrimaryCover` is independent of the phase function and transports directly. -/
def mixedPrimaryCover_of_phase_congr
    (site : MixedPhysicalSite Reg «ι» n M)
    (φ₁ φ₂ : Reg → M → ℝ) (wave : Reg → ℝ) (P : Weight)
    (cover : MixedPrimaryCover (site.withMaterialPhases φ₁ wave) P) :
    MixedPrimaryCover (site.withMaterialPhases φ₂ wave) P :=
  { source := cover.source
    body := cover.body
    primary := cover.primary
    closed := cover.closed
    realBody := cover.realBody
    imagBody := cover.imagBody
    label := cover.label
    countRate := cover.countRate
    loss := cover.loss
    count := cover.count }

/-- Zero-loss transport of `observedVelocityWindow` across locally agreeing phases. -/
theorem observedVelocityWindow_of_local_phase_congr
    (site : MixedPhysicalSite Reg «ι» n M)
    (φ₁ φ₂ : Reg → M → ℝ) (wave : Reg → ℝ) (P : Weight)
    (o : «ι») (N : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ)
    (z : X) (hzTgt : z ∈ (site.chart o).target)
    (hLocal : ∀ a : Fin P.weight.count,
      (site.chart o).symm z ∈ tsupport (P.weight.realField a) ∪ tsupport (P.weight.imagField a) →
      ∀ l ∈ (P.label a).support,
        (φ₂ l ∘ ((site.chart o).symm : X → M)) =ᶠ[𝓝 z] (φ₁ l ∘ ((site.chart o).symm : X → M)))
    (hobs : (site.withMaterialPhases φ₁ wave).observedVelocityWindow P o N ell rate τ prior z) :
    (site.withMaterialPhases φ₂ wave).observedVelocityWindow P o N ell rate τ prior z := by
  classical
  obtain ⟨O, fees, hOopen, hzO, hOtgt, htab, hpays⟩ := hobs
  have hAll : ∀ᶠ y in 𝓝 z, ∀ i : Option (Fin P.weight.count),
      fullIntegerVelocityOperators (WeightCarrierTable.integer P.weight P.label
        ((site.withMaterialPhases φ₂ wave).phase o) ((site.withMaterialPhases φ₂ wave).wavelength o))
        (site.chart o) y i =
      fullIntegerVelocityOperators (WeightCarrierTable.integer P.weight P.label
        ((site.withMaterialPhases φ₁ wave).phase o) ((site.withMaterialPhases φ₁ wave).wavelength o))
        (site.chart o) y i := by
    rw [Filter.eventually_all]
    exact fun i => fullIntegerVelocityOperators_eventuallyEq_of_local_phase site φ₁ φ₂ wave P o z hzTgt hLocal i
  obtain ⟨U, hUsub, hUopen, hzU⟩ := _root_.mem_nhds_iff.mp hAll
  let O' := O ∩ U
  have hO'open : IsOpen O' := hOopen.inter hUopen
  have hzO' : z ∈ O' := ⟨hzO, hzU⟩
  refine ⟨O', fees, hO'open, hzO', Set.inter_subset_left.trans hOtgt, ?_, hpays⟩
  intro i
  have h1 := (htab i).1.restrict_domain (Set.inter_subset_left : O' ⊆ O)
  have h2 := (htab i).2.restrict_domain (Set.inter_subset_left : O' ⊆ O)
  refine ⟨ForcingJet.congr hO'open (Set.singleton_subset_iff.mpr hzO') h1
      (fun y hy => congrArg Prod.fst (hUsub hy.2 i)),
    ForcingJet.congr hO'open (Set.singleton_subset_iff.mpr hzO') h2
      (fun y hy => congrArg Prod.snd (hUsub hy.2 i))⟩

/-- Zero-loss transport of `LetterAttenuatedVelocityWindow` across locally agreeing phases. -/
theorem letterAttenuatedVelocityWindow_of_local_phase_congr
    (site : MixedPhysicalSite Reg «ι» n M)
    (φ₁ φ₂ : Reg → M → ℝ) (wave : Reg → ℝ) (P : Weight)
    (o : «ι») (N P_mom : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (key : Reg) (C_att : ℝ) (z : X) (hzTgt : z ∈ (site.chart o).target)
    (hLocal : ∀ a : Fin P.weight.count,
      (site.chart o).symm z ∈ tsupport (P.weight.realField a) ∪ tsupport (P.weight.imagField a) →
      ∀ l ∈ (P.label a).support,
        (φ₂ l ∘ ((site.chart o).symm : X → M)) =ᶠ[𝓝 z] (φ₁ l ∘ ((site.chart o).symm : X → M)))
    (hatt : LetterAttenuatedVelocityWindow (site.withMaterialPhases φ₁ wave) P o N P_mom ell rate τ prior
      keyOwner keyCenter keyScale key C_att z) :
    LetterAttenuatedVelocityWindow (site.withMaterialPhases φ₂ wave) P o N P_mom ell rate τ prior
      keyOwner keyCenter keyScale key C_att z := by
  classical
  obtain ⟨O, fees, hOopen, hzO, hOtgt, htab, hpays, hdec⟩ := hatt
  have hAll : ∀ᶠ y in 𝓝 z, ∀ i : Option (Fin P.weight.count),
      fullIntegerVelocityOperators (WeightCarrierTable.integer P.weight P.label
        ((site.withMaterialPhases φ₂ wave).phase o) ((site.withMaterialPhases φ₂ wave).wavelength o))
        (site.chart o) y i =
      fullIntegerVelocityOperators (WeightCarrierTable.integer P.weight P.label
        ((site.withMaterialPhases φ₁ wave).phase o) ((site.withMaterialPhases φ₁ wave).wavelength o))
        (site.chart o) y i := by
    rw [Filter.eventually_all]
    exact fun i => fullIntegerVelocityOperators_eventuallyEq_of_local_phase site φ₁ φ₂ wave P o z hzTgt hLocal i
  obtain ⟨U, hUsub, hUopen, hzU⟩ := _root_.mem_nhds_iff.mp hAll
  let O' := O ∩ U
  have hO'open : IsOpen O' := hOopen.inter hUopen
  have hzO' : z ∈ O' := ⟨hzO, hzU⟩
  refine ⟨O', fees, hO'open, hzO', Set.inter_subset_left.trans hOtgt, ?_, hpays, hdec⟩
  intro i
  have h1 := (htab i).1.restrict_domain (Set.inter_subset_left : O' ⊆ O)
  have h2 := (htab i).2.restrict_domain (Set.inter_subset_left : O' ⊆ O)
  refine ⟨ForcingJet.congr hO'open (Set.singleton_subset_iff.mpr hzO') h1
      (fun y hy => congrArg Prod.fst (hUsub hy.2 i)),
    ForcingJet.congr hO'open (Set.singleton_subset_iff.mpr hzO') h2
      (fun y hy => congrArg Prod.snd (hUsub hy.2 i))⟩

/-- Zero-loss transport of Stage-0 `MaterialGridMeanData ... P P P 0` across locally agreeing phases,
preserving `count`, `summands`, `value`, and `error` identically! -/
def materialGridMeanData_stage0_of_local_phase_congr
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M)
    (φ₁ φ₂ : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (P : Weight)
    (hLocal : ∀ o : «ι», ∀ z ∈ site.obs o, ∀ a : Fin P.weight.count,
      (site.chart o).symm z ∈ tsupport (P.weight.realField a) ∪ tsupport (P.weight.imagField a) →
      ∀ l ∈ (P.label a).support,
        (φ₂ l ∘ ((site.chart o).symm : X → M)) =ᶠ[𝓝 z] (φ₁ l ∘ ((site.chart o).symm : X → M)))
    (mean₁ : MaterialGridMeanData (q := q) j dual basis site φ₁ wave r m rawRates rawCost P P P 0) :
    MaterialGridMeanData (q := q) j dual basis site φ₂ wave r m rawRates rawCost P P P 0 := by
  classical
  refine
    { count := mean₁.count
      summands := mean₁.summands
      value := mean₁.value
      error := mean₁.error
      movement := mean₁.movement
      remaining := ?_
      paidPosition := mean₁.paidPosition
      paidError := mean₁.paidError
      jets := mean₁.jets }
  intro o z hz k hk u v
  obtain ⟨O, read, continuum, left, right, hO, hzO, hread, hle, ⟨jLeft⟩, ⟨jRight⟩⟩ :=
    mean₁.remaining o z hz k hk u v
  have hzTgt : z ∈ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have hAll : ∀ᶠ y in 𝓝 z, ∀ i : Option (Fin P.weight.count),
      fullIntegerVelocityOperators (WeightCarrierTable.integer P.weight P.label
        ((site.withMaterialPhases φ₂ wave).phase o) ((site.withMaterialPhases φ₂ wave).wavelength o))
        (site.chart o) y i =
      fullIntegerVelocityOperators (WeightCarrierTable.integer P.weight P.label
        ((site.withMaterialPhases φ₁ wave).phase o) ((site.withMaterialPhases φ₁ wave).wavelength o))
        (site.chart o) y i := by
    rw [Filter.eventually_all]
    exact fun i => fullIntegerVelocityOperators_eventuallyEq_of_local_phase site φ₁ φ₂ wave P o z hzTgt (hLocal o z hz) i
  have hMeanEq : (fun x => (mixedChartLift (site.withMaterialPhases φ₁ wave) P P P 0).formalMean o
        (site.chart o) u v x - continuum x) =ᶠ[𝓝 z]
      (fun x => (mixedChartLift (site.withMaterialPhases φ₂ wave) P P P 0).formalMean o
        (site.chart o) u v x - continuum x) := by
    filter_upwards [hAll] with x hx
    apply congrArg (· - continuum x)
    change quarticPacketComponent (site.chart o) u v site.demand x -
        formalTrigMean (physicalGramCoefficients
          (P.carriers ((site.withMaterialPhases φ₁ wave).phase o) ((site.withMaterialPhases φ₁ wave).wavelength o))
          (P.carriers ((site.withMaterialPhases φ₁ wave).phase o) ((site.withMaterialPhases φ₁ wave).wavelength o))
          (site.chart o) x u v) =
      quarticPacketComponent (site.chart o) u v site.demand x -
        formalTrigMean (physicalGramCoefficients
          (P.carriers ((site.withMaterialPhases φ₂ wave).phase o) ((site.withMaterialPhases φ₂ wave).wavelength o))
          (P.carriers ((site.withMaterialPhases φ₂ wave).phase o) ((site.withMaterialPhases φ₂ wave).wavelength o))
          (site.chart o) x u v)
    apply congrArg (quarticPacketComponent (site.chart o) u v site.demand x - ·)
    rw [physicalGramCoefficients_mean, physicalGramCoefficients_mean]
    have hvel (w : X) (i : Option (Fin P.weight.count)) :
        realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label
          ((site.withMaterialPhases φ₁ wave).phase o) ((site.withMaterialPhases φ₁ wave).wavelength o))
          (site.chart o) x w i =
        realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label
          ((site.withMaterialPhases φ₂ wave).phase o) ((site.withMaterialPhases φ₂ wave).wavelength o))
          (site.chart o) x w i := by
      rw [← fullIntegerVelocityOperators_apply, ← fullIntegerVelocityOperators_apply, (hx i).symm]
    have hL (i : Option (Fin P.weight.count) ⊕ Option (Fin P.weight.count)) :
        jointLeftVelocity (B := P.weight) (WeightCarrierTable.integer P.weight P.label
          ((site.withMaterialPhases φ₁ wave).phase o) ((site.withMaterialPhases φ₁ wave).wavelength o))
          (site.chart o) x u i =
        jointLeftVelocity (B := P.weight) (WeightCarrierTable.integer P.weight P.label
          ((site.withMaterialPhases φ₂ wave).phase o) ((site.withMaterialPhases φ₂ wave).wavelength o))
          (site.chart o) x u i := by
      cases i with
      | inl a => exact hvel u a
      | inr b => rfl
    have hR (j : Option (Fin P.weight.count) ⊕ Option (Fin P.weight.count)) :
        jointRightVelocity (A := P.weight) (WeightCarrierTable.integer P.weight P.label
          ((site.withMaterialPhases φ₁ wave).phase o) ((site.withMaterialPhases φ₁ wave).wavelength o))
          (site.chart o) x v j =
        jointRightVelocity (A := P.weight) (WeightCarrierTable.integer P.weight P.label
          ((site.withMaterialPhases φ₂ wave).phase o) ((site.withMaterialPhases φ₂ wave).wavelength o))
          (site.chart o) x v j := by
      cases j with
      | inl a => rfl
      | inr b => exact hvel v b
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [hL i, hR l]
    rfl
  exact ⟨O, read, continuum, left, right, hO, hzO, hread, hle,
    ⟨quarticComponentJet_of_eventuallyEq hMeanEq jLeft⟩, ⟨jRight⟩⟩

end LocalPhaseCongruence

#print axioms quarticComponentJet_of_eventuallyEq
#print axioms fullIntegerVelocityOperators_eventuallyEq_of_local_phase
#print axioms mixedPrimaryCover_of_phase_congr
#print axioms observedVelocityWindow_of_local_phase_congr
#print axioms letterAttenuatedVelocityWindow_of_local_phase_congr
#print axioms materialGridMeanData_stage0_of_local_phase_congr

end CriticalEmbedding.Feedback.Neon2MainWidePhaseBridge
