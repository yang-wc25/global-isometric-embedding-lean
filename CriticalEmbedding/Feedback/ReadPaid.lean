import CriticalEmbedding.Feedback.FineFlight
import CriticalEmbedding.Feedback.ActualGridShift

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredFineTransition
open Metric Filter IsManifold Convergence.Smoothing
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 48000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)
variable {L : Type*} [Fintype L] [DecidableEq L]

@[reducible] private local instance registeredFineTransitionFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFineTransitionFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- The price uses the same atlas and observation windows as the
integer packets. Its choice precedes all centers and amplitudes. -/
def registeredFineTransitionPrice (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) (J : ℕ) : ℝ :=
  materialTensorPullbackPrice J
    (atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside J)

theorem registered_fine_transition_nonneg (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) (J : ℕ) :
    0 ≤ registeredFineTransitionPrice atlas geometry J := by
  have tn := zero_le_one.trans
    (atlas.integerPacketTransitionCost_spec geometry.window geometry.closed geometry.inside J).1
  dsimp only [registeredFineTransitionPrice,materialTensorPullbackPrice]
  positivity

#print axioms registered_fine_transition_nonneg

/-- The source width squared is twice the observation width. Both this
factor and the chart transition price are fixed before the solve. -/
def registeredFineTransitionTolerance (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) (J : ℕ) (err : Pos) : Pos :=
  ⟨(err:ℝ)/(1+2*registeredFineTransitionPrice atlas geometry J),
    div_pos err.property (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (by norm_num) (registered_fine_transition_nonneg atlas geometry J)))⟩

theorem registered_fine_transition_tolerance_eq
    {atlas atlas' : BufferedScalarAtlas L n M}
    (geometry : MixedPriceGeometry atlas) (geometry' : MixedPriceGeometry atlas')
    (same : atlas' = atlas) (windows : geometry'.window = geometry.window)
    (J : ℕ) (err : Pos) :
    registeredFineTransitionTolerance atlas' geometry' J err =
      registeredFineTransitionTolerance atlas geometry J err := by
  subst atlas'
  obtain ⟨s,hs,hsi⟩ := geometry
  obtain ⟨t,ht,hti⟩ := geometry'
  change t = s at windows
  subst t
  rfl

#print axioms registered_fine_transition_tolerance_eq

theorem registered_fine_transition_width (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (fine : site.exponent = blockExponent stage+2*par.β) :
    let w : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (registeredPrimaryWidth w : ℝ)^2 = 2*site.δ := by
  intro w
  rw [registeredPrimaryWidth_sq]
  change 2*Real.sqrt (site.amplitude^(blockExponent stage+2*par.β))^2 =
    2*site.amplitude^site.exponent
  rw [Real.sq_sqrt (Real.rpow_nonneg site.positive.le _),fine]

#print axioms registered_fine_transition_width

/-- First narrow the jet, then apply the chart transition. The transfer
uses only the active part of the original physical support. -/
theorem registered_fine_observer_transfer
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (owner o : L)
    (H : M → Y) (sh : ContMDiff IM 𝓘(ℝ,Y) ∞ H)
    (held : tsupport H ⊆ (site.chart owner).symm '' CenteredGaussianMenu.sourceInterior site owner)
    {J : ℕ} {v : Pos} {bill : ℝ} (narrow : site.δ ≤ (v:ℝ)) :
    let e := site.chart owner
    let ob := site.chart o
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let strain := linearStrain (I:=IM) site.σ site.reference H
    let P := registeredFineTransitionPrice site.atlas ⟨site.window,site.closed,site.inside⟩ J
    ForcingJet J v e.target e.target (chartTensorField e strain) bill →
    ForcingJet J δ ob.target (site.obs o) (chartTensorField ob strain) (P*bill) ∧
      ∀ z ∈ ob.target, z ∈ tsupport (chartTensorField ob strain) → ob.symm z ∈ tsupport H := by
  intro e ob δ strain P jet
  let V := chartTensorField e strain
  let W := chartTensorField ob strain
  let g := (e : M → X) ∘ (ob.symm : X → M)
  let O := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
  let pull := fun z => (V (g z)).bilinearComp (fderiv ℝ g z) (fderiv ℝ g z)
  have atlas (a : L) : site.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have target : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  have live (x : M) (hx : x ∈ tsupport H) : x ∈ e.source ∧ x ∈ site.window owner := by
    obtain ⟨y,hy,rfl⟩ := held hx
    exact ⟨e.map_target (interior_subset hy).1,(interior_subset hy).2⟩
  have opened : IsOpen O := ob.isOpen_inter_preimage_symm e.open_source
  have sg : ContDiffOn ℝ ∞ g O := maximalTransition_contDiffOn (atlas owner) (atlas o)
  have maps : MapsTo g O e.target := fun _ hz => e.map_source hz.2
  have smoothPull : ContDiffOn ℝ ∞ pull O :=
    chartForm_pullback_contDiffOn (jet.smooth.comp sg maps)
      ((contDiffOn_infty_iff_fderiv_of_isOpen opened).mp sg).2
  have same (z : X) (hz : z ∈ O) : W =ᶠ[𝓝 z] pull := by
    filter_upwards [opened.mem_nhds hz] with y hy
    dsimp only [W,pull,V]
    rw [chartTensorField_eq_maximalCoordinates,chartTensorField_eq_maximalCoordinates]
    exact maximalTensorCoordinates_transition (atlas owner) (atlas o) _ hy.1 hy.2
  have dead (z : X) (hz : z ∈ ob.target) (off : ob.symm z ∉ tsupport H) :
      W =ᶠ[𝓝 z] fun _ => (0 : ChartForm X) := by
    have nearby : ∀ᶠ y in 𝓝 z, ob.symm y ∉ tsupport H :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
        ((isClosed_tsupport H).isOpen_compl.mem_nhds off)
    filter_upwards [nearby] with y hy
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    have curve := quarticMetricPath_off_support site.reference H (ob.symm y) hy
      (inverseChartTangent ob y u) (inverseChartTangent ob y w)
    rw [deriv_actual_metric_path site.reference H site.smooth sh] at curve
    change site.σ⁻¹ * metricCrossTerm (I:=IM) site.reference H (ob.symm y)
      (inverseChartTangent ob y u) (inverseChartTangent ob y w) = 0
    rw [curve,mul_zero]
  have smooth : ContDiffOn ℝ ∞ W ob.target := by
    intro z hz
    by_cases h : ob.symm z ∈ tsupport H
    · have here : z ∈ O := ⟨hz,(live _ h).1⟩
      have reg : ContDiffAt ℝ ∞ W z :=
        (smoothPull.contDiffAt (opened.mem_nhds here)).congr_of_eventuallyEq (same z here)
      exact reg.contDiffWithinAt
    · have reg : ContDiffAt ℝ ∞ W z := contDiffAt_const.congr_of_eventuallyEq (dead z hz h)
      exact reg.contDiffWithinAt
  have pn : 0 ≤ P*bill := mul_nonneg
    (registered_fine_transition_nonneg site.atlas ⟨site.window,site.closed,site.inside⟩ J)
    jet.budget.2.1
  refine ⟨⟨smooth,smooth.of_le (by simp),pn,?_⟩,?_⟩
  · intro k hk z hz
    by_cases h : ob.symm z ∈ tsupport H
    · have here : z ∈ O := ⟨target hz,(live _ h).1⟩
      let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside J
      have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside J
      have bounds (l : ℕ) (lo : 1 ≤ l) (hi : l ≤ J+1) :
          ‖iteratedFDeriv ℝ l g z‖ ≤ T^l :=
        tr.2 site.center site.scale site.smallScale owner o z hz (live _ h).2 l lo (by omega)
      have native : WeightedJetBound J δ {g z} V bill := by
        refine ⟨jet.budget.2.1,?_⟩
        intro l hl y hy
        rw [mem_singleton_iff.mp hy]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ δ.property.le narrow l)
          (norm_nonneg _)).trans (jet.budget.2.2 l hl (g z) (maps here))
      have tiny : (δ:ℝ) ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
      have pulled := material_tensor_pullback_point_price g V opened e.open_target sg jet.smooth
        z here (maps here) δ tiny J tr.1 native bounds
      change (δ:ℝ)^k * ‖iteratedFDeriv ℝ k W z‖ ≤ P*bill
      rw [((same z here).iteratedFDeriv ℝ k).eq_of_nhds]
      exact pulled.2 k hk z (mem_singleton _)
    · change (δ:ℝ)^k * ‖iteratedFDeriv ℝ k W z‖ ≤ P*bill
      rw [((dead z (target hz) h).iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,
        Pi.zero_apply,norm_zero,mul_zero]
      exact pn
  · intro z hz hit
    by_contra off
    exact (notMem_tsupport_iff_eventuallyEq.mpr (dead z hz off)) hit

#print axioms registered_fine_observer_transfer

/-- A single pair of lifts has the same price on every observer. The
support implication uses the original lifted fields, so the native
closed-ball count still applies to the pulled tensors. -/
theorem registered_fine_observer_pair
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (owner : L) (U V : M → Y)
    (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (sv : ContMDiff IM 𝓘(ℝ,Y) ∞ V)
    {guard : Set X} (inside : guard ⊆ CenteredGaussianMenu.sourceInterior site owner)
    (ku : tsupport U ⊆ (site.chart owner).symm '' guard)
    (kv : tsupport V ⊆ (site.chart owner).symm '' guard)
    (d₀ err : Pos) (twice : (d₀:ℝ)^2 = 2*site.δ)
    {J : ℕ} {C₀ β η bill : ℝ} (nn : 0 ≤ bill) :
    let h₀ := site.amplitude
    let e := site.chart owner
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    let small := registeredFineTransitionTolerance site.atlas ⟨site.window,site.closed,site.inside⟩ J err
    let realStrain := linearStrain (I:=IM) site.σ site.reference U
    let imagStrain := linearStrain (I:=IM) site.σ site.reference V
    bill*h₀^(-(4*C₀*(β+η))) ≤ h₀^(2:ℝ)*(small:ℝ)*(d₀:ℝ)^2 →
    ForcingJet J δₚ e.target e.target (chartTensorField e realStrain) bill →
    ForcingJet J δₚ e.target e.target (chartTensorField e imagStrain) bill →
    ∃ fee : ℝ, 0 ≤ fee ∧
      fee*h₀^(-(4*C₀*(β+η))) ≤ h₀^(2:ℝ)*(err:ℝ)*site.δ ∧
      ∀ o : L,
        let ob := site.chart o
        ForcingJet J δ ob.target (site.obs o) (chartTensorField ob realStrain) fee ∧
        ForcingJet J δ ob.target (site.obs o) (chartTensorField ob imagStrain) fee ∧
        ∀ z ∈ ob.target, z ∈ tsupport (chartTensorField ob realStrain) ∪
          tsupport (chartTensorField ob imagStrain) → ob.symm z ∈ e.symm '' guard := by
  intro h₀ e δ δₚ small realStrain imagStrain paid re im
  let P := registeredFineTransitionPrice site.atlas ⟨site.window,site.closed,site.inside⟩ J
  have np : 0 ≤ P :=
    registered_fine_transition_nonneg site.atlas ⟨site.window,site.closed,site.inside⟩ J
  have pos : 0 < 1+2*P := by positivity
  have normalized : 2*P*(small:ℝ) ≤ (err:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (show 2*P ≤ 1+2*P from le_add_of_nonneg_left zero_le_one)
      small.property.le).trans_eq ?_
    change (1+2*P)*((err:ℝ)/(1+2*P)) = (err:ℝ)
    rw [mul_comm,div_mul_cancel₀ _ pos.ne']
  have dh : 0 < site.δ := δ.property
  have narrow : site.δ ≤ (δₚ:ℝ) := by
    change site.δ ≤ (d₀:ℝ)^2
    rw [twice]
    linarith only [dh]
  refine ⟨P*bill,mul_nonneg np nn,?_,?_⟩
  · calc
      _ = P*(bill*h₀^(-(4*C₀*(β+η)))) := by ring
      _ ≤ P*(h₀^(2:ℝ)*(small:ℝ)*(d₀:ℝ)^2) := mul_le_mul_of_nonneg_left paid np
      _ = h₀^(2:ℝ)*(2*P*(small:ℝ))*site.δ := by rw [twice]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left normalized (Real.rpow_nonneg site.positive.le _)) dh.le
  · intro o ob
    have left := registered_fine_observer_transfer site owner o U su
      (ku.trans (image_mono inside)) (J:=J) (v:=δₚ) narrow re
    have right := registered_fine_observer_transfer site owner o V sv
      (kv.trans (image_mono inside)) (J:=J) (v:=δₚ) narrow im
    refine ⟨left.1,right.1,?_⟩
    intro z hz hit
    rcases hit with h | h
    · exact ku (left.2 z hz h)
    · exact kv (right.2 z hz h)

#print axioms registered_fine_observer_pair

/-- Apply the local count on the observation set. Smoothness holds on
the whole chart, and only the active summands enter the derivative bill. -/
theorem registered_fine_observer_sum {Idx : Type*} [Fintype Idx]
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (o : L)
    (R T : Idx → X → ChartForm X) (err : Pos) {J : ℕ} {C₀ β η : ℝ} :
    let h₀ := site.amplitude
    let ob := site.chart o
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let cap := h₀^(2:ℝ)*(err:ℝ)*site.δ
    let count₀ := h₀^(-(4*C₀*(β+η)))
    (∀ i, ∃ fee : ℝ, 0 ≤ fee ∧ fee*count₀ ≤ cap ∧
      ForcingJet J δ ob.target (site.obs o) (R i) fee ∧
      ForcingJet J δ ob.target (site.obs o) (T i) fee) →
    (∀ z ∈ site.obs o, ∃ A : Finset Idx, (A.card:ℝ) ≤ count₀ ∧
      ∀ i, z ∈ tsupport (R i) ∪ tsupport (T i) → i ∈ A) →
    ForcingJet J δ ob.target (site.obs o) (fun z => ∑ i, R i z) cap ∧
    ForcingJet J δ ob.target (site.obs o) (fun z => ∑ i, T i z) cap := by
  classical
  intro h₀ ob δ cap count₀ each active
  have cp : 0 < count₀ := Real.rpow_pos_of_pos site.positive _
  have nc : 0 ≤ cap :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg site.positive.le _) err.property.le) δ.property.le
  have domain : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  have uniform (i : Idx) :
      ForcingJet J δ ob.target (site.obs o) (R i) (cap/count₀) ∧
      ForcingJet J δ ob.target (site.obs o) (T i) (cap/count₀) := by
    obtain ⟨fee,_,bill,re,im⟩ := each i
    have affordable : fee ≤ cap/count₀ := (le_div_iff₀ cp).2 bill
    exact ⟨re.increase affordable,im.increase affordable⟩
  have total (f : Idx → X → ChartForm X)
      (jets : ∀ i, ForcingJet J δ ob.target (site.obs o) (f i) (cap/count₀))
      (sub : ∀ i, tsupport (f i) ⊆ tsupport (R i) ∪ tsupport (T i)) :
      ForcingJet J δ ob.target (site.obs o) (fun z => ∑ i, f i z) cap := by
    have smooth : ContDiffOn ℝ ∞ (fun z => ∑ i, f i z) ob.target :=
      ContDiffOn.sum (s:=Finset.univ) fun i _ => (jets i).smooth
    have price : (⌊count₀⌋₊:ℝ)*(cap/count₀) ≤ cap := by
      refine (mul_le_mul_of_nonneg_right (Nat.floor_le cp.le) (div_nonneg nc cp.le)).trans_eq ?_
      rw [mul_comm,div_mul_cancel₀ _ cp.ne']
    have old : ForcingJet J δ ob.target (site.obs o) (fun z => ∑ i, f i z)
        ((⌊count₀⌋₊:ℝ)*(cap/count₀)) := by
      refine ⟨smooth,smooth.of_le (by simp),?_⟩
      refine weighted_jet_sum_overlap f ob.open_target (fun i => (jets i).smooth)
        domain δ J ⌊count₀⌋₊ (fun i => (jets i).budget.2) (div_nonneg nc cp.le) ?_
      intro z hz
      obtain ⟨A,card,covered⟩ := active z hz
      refine (Finset.card_le_card ?_).trans (Nat.le_floor card)
      intro i hi
      exact covered i (sub i (Finset.mem_filter.mp hi).2)
    exact old.increase price
  exact ⟨total R (fun i => (uniform i).1) (fun _ => subset_union_left),
    total T (fun i => (uniform i).2) (fun _ => subset_union_right)⟩

#print axioms registered_fine_observer_sum

/-- The counted terms are actual single-letter entries of the selected
spectrum. Distinct indices are needed only for those entries. -/
theorem registered_fine_harmonic_observer_sum
    {Cut Idx : Type*} [Fintype Cut] [DecidableEq Cut] [Fintype Idx]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M} {i : Fin 2}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i.castSucc Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (entry : Idx → Fin G.count) (inj : Function.Injective entry)
    (single : ∀ a, (mixedGridLabel G.labels (entry a)).support.card ≤ 1)
    (o : L) (R T : Idx → X → ChartForm X) (err : Pos) {J : ℕ} :
    let h₀ := site.amplitude
    let ob := site.chart o
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let cap := h₀^(2:ℝ)*(err:ℝ)*site.δ
    (∀ a, ∃ fee : ℝ, 0 ≤ fee ∧ fee*h₀^(-(4*C₀*(β+η))) ≤ cap ∧
      ForcingJet J δ ob.target (site.obs o) (R a) fee ∧
      ForcingJet J δ ob.target (site.obs o) (T a) fee ∧
      ∀ z ∈ ob.target, z ∈ tsupport (R a) ∪ tsupport (T a) →
        let c := mixedGridCell G.labels (entry a)
        (tsupport (G.partition c)).Nonempty ∧
        site.chart (G.origin c) (ob.symm z) ∈ closedBall
          (nativeGridCenter (origins (G.origin c)) mesh (idx c)) (materialGridRadius n mesh)) →
    ForcingJet J δ ob.target (site.obs o) (fun z => ∑ a, R a z) cap ∧
    ForcingJet J δ ob.target (site.obs o) (fun z => ∑ a, T a z) cap := by
  classical
  intro h₀ ob δ cap each
  refine registered_fine_observer_sum site o R T err (J:=J)
    (C₀:=C₀) (β:=β) (η:=η) ?_ ?_
  · intro a
    obtain ⟨fee,nn,bill,re,im,_⟩ := each a
    exact ⟨fee,nn,bill,re,im⟩
  intro z hz
  let A := Finset.univ.filter fun a => z ∈ tsupport (R a) ∪ tsupport (T a)
  have target : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  refine ⟨A,?_,fun a h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rw [← Finset.card_image_of_injective A inj]
  refine registered_fine_harmonic_count_paid (site:=site) (phase:=phase) (wave:=wave)
    (i:=i) G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct
    (ob.symm z) (A.image entry) ?_ ?_
  · intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact single b
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,_,_,_,_,live⟩ := each b
    exact live z (target hz) (Finset.mem_filter.mp hb).2

#print axioms registered_fine_harmonic_observer_sum

end RegisteredFineTransition

section RegisteredFineObservations
open Metric Filter IsManifold Convergence.Smoothing
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 48000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)
variable {L : Type*} [Fintype L] [DecidableEq L]

@[reducible] private local instance registeredFineObservedFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFineObservedFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- On the installed site the fine width used by the Hermite fields is
the square root of the observation width. -/
theorem RegisteredFailedStage.registered_fine_observation_width
    {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (par : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
    (phase : L → (ℕ⊕ℕ) → X → ℝ) (wave : L → (ℕ⊕ℕ) → ℝ) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage par.β par.beta_pos.le par.fine_width failed.state phase wave
    let fineWidth : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent failed.stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    site.exponent = blockExponent failed.stage+2*par.β ∧
    (fineWidth:ℝ) = Real.sqrt site.δ ∧ (registeredPrimaryWidth fineWidth:ℝ)^2 = 2*site.δ := by
  intro site fineWidth
  exact ⟨rfl,rfl,registered_fine_transition_width site par rfl⟩

#print axioms RegisteredFailedStage.registered_fine_observation_width

/-- At order zero the owner chart retains the factor of the squared
carrier width. At each positive order one power of the chart width
converts the paid velocity back into a position estimate. -/
theorem registered_fine_observer_position
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (owner o : L)
    (U : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    {guard : Set X} (inside : guard ⊆ CenteredGaussianMenu.sourceInterior site owner)
    (ku : tsupport U ⊆ (site.chart owner).symm '' guard)
    (d₀ : Pos) (twice : (d₀:ℝ)^2 = 2*site.δ)
    {J m : ℕ} {speed moved cap : ℝ}
    (nonneg : 0 ≤ cap) (home : speed ≤ cap) (away : moved ≤ cap) :
    let e := site.chart owner
    let ob := site.chart o
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    ForcingJet J δₚ e.target e.target (U ∘ (e.symm : X → M)) ((d₀:ℝ)^2*speed) →
    (∀ z ∈ site.obs o, NativePacketBound ob z (m+2) site.δ U
      (if ob.symm z ∈ tsupport U then moved else 0)) →
    ForcingJet (m+3) δ ob.target (site.obs o) (U ∘ (ob.symm : X → M)) (2*site.δ*cap) ∧
    (∀ z ∈ site.obs o, NativePacketBound ob z (m+2) site.δ U
      (if ob.symm z ∈ tsupport U then cap else 0)) ∧
    ∀ z ∈ ob.target, z ∈ tsupport (U ∘ (ob.symm : X → M)) → ob.symm z ∈ e.symm '' guard := by
  intro e ob δ δₚ jet native
  have maximal : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have smooth : ContDiffOn ℝ ∞ (U ∘ (ob.symm : X → M)) ob.target :=
    (su.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas maximal)).contDiffOn
  have dp : 0 < site.δ := δ.property
  have nc : 0 ≤ 2*site.δ*cap := mul_nonneg (mul_nonneg (by norm_num) dp.le) nonneg
  refine ⟨⟨smooth,smooth.of_le (by simp),nc,?_⟩,?_,?_⟩
  · intro k hk z hz
    cases k with
    | zero =>
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Function.comp_apply]
      by_cases live : ob.symm z ∈ tsupport U
      · obtain ⟨y,hy,eq⟩ := ku live
        have val := jet.budget.2.2 0 (Nat.zero_le _) y (interior_subset (inside hy)).1
        rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Function.comp_apply,eq,twice] at val
        exact val.trans (mul_le_mul_of_nonneg_left home (mul_nonneg (by norm_num) dp.le))
      · rw [image_eq_zero_of_notMem_tsupport live,norm_zero]
        exact nc
    | succ i =>
      have target : z ∈ ob.target :=
        nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
      have paid := (native z hz).2 i (Nat.le_of_succ_le_succ hk)
      rw [iteratedFDerivWithin_of_isOpen _ ob.open_target target] at paid
      have rate : (if ob.symm z ∈ tsupport U then moved else 0) ≤ cap := by
        split
        · exact away
        · exact nonneg
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (paid.trans rate) dp.le).trans
        (mul_le_mul_of_nonneg_right (by linarith only [dp]) nonneg)
  · intro z hz
    have bound := native z hz
    have inc : (if ob.symm z ∈ tsupport U then moved else 0) ≤
        (if ob.symm z ∈ tsupport U then cap else 0) := by
      split
      · exact away
      · exact le_rfl
    exact ⟨bound.1.trans inc,fun i hi => (bound.2 i hi).trans inc⟩
  · intro z hz hit
    apply ku
    by_contra off
    have nearby : ∀ᶠ q in 𝓝 z, ob.symm q ∉ tsupport U :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
        ((isClosed_tsupport U).isOpen_compl.mem_nhds off)
    have zero : U ∘ (ob.symm : X → M) =ᶠ[𝓝 z] (0 : X → Y) :=
      nearby.mono fun _ q => image_eq_zero_of_notMem_tsupport q
    exact (notMem_tsupport_iff_eventuallyEq.mpr zero) hit

#print axioms registered_fine_observer_position

/-- The position and velocity prices are common to every observer
and all admissible orders. Both strains retain the caller's tolerance.
The supports on the observation charts still lie over the same guard. -/
abbrev RegisteredFineObservation
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (owner : L) (guard : Set X)
    (U V : M → Y) (J : ℕ) (err : Pos) (count : ℝ) : Prop :=
  let h₀ := site.amplitude
  let e := site.chart owner
  let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  let realStrain := linearStrain (I:=IM) site.σ site.reference U
  let imagStrain := linearStrain (I:=IM) site.σ site.reference V
  let cap := h₀^(-(1:ℝ)/40)/count
  (∃ fee : ℝ, 0 ≤ fee ∧ fee*count ≤ h₀^(2:ℝ)*(err:ℝ)*site.δ ∧
    ∀ o : L,
      let ob := site.chart o
      ForcingJet J δ ob.target (site.obs o) (chartTensorField ob realStrain) fee ∧
      ForcingJet J δ ob.target (site.obs o) (chartTensorField ob imagStrain) fee ∧
      ∀ z ∈ ob.target, z ∈ tsupport (chartTensorField ob realStrain) ∪
        tsupport (chartTensorField ob imagStrain) → ob.symm z ∈ e.symm '' guard) ∧
  0 ≤ cap ∧ cap*count ≤ h₀^(-(1:ℝ)/40) ∧
  ∀ m : ℕ, m+3 ≤ J → ∀ o : L,
    let ob := site.chart o
    ForcingJet (m+3) δ ob.target (site.obs o) (U ∘ (ob.symm : X → M)) (2*site.δ*cap) ∧
    ForcingJet (m+3) δ ob.target (site.obs o) (V ∘ (ob.symm : X → M)) (2*site.δ*cap) ∧
    (∀ z ∈ site.obs o, NativePacketBound ob z (m+2) site.δ U
        (if ob.symm z ∈ tsupport U then cap else 0) ∧
      NativePacketBound ob z (m+2) site.δ V (if ob.symm z ∈ tsupport V then cap else 0)) ∧
    ∀ z ∈ ob.target, z ∈ tsupport (U ∘ (ob.symm : X → M)) ∪
      tsupport (V ∘ (ob.symm : X → M)) → ob.symm z ∈ e.symm '' guard

#print axioms RegisteredFineObservation

/-- Read the two receipts for the very same pair of sums. The fine
width here is determined by the site itself. No extra relation between
an arbitrary site's exponent and a prescribed stage is required. -/
theorem registered_fine_observation
    {atlas : BufferedScalarAtlas L n M} (geometry : MixedPriceGeometry atlas)
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (owner : L)
    (same : site.atlas = atlas) (windows : site.window = geometry.window)
    (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (sv : ContMDiff IM 𝓘(ℝ,Y) ∞ V)
    {guard : Set X} (inside : guard ⊆ CenteredGaussianMenu.sourceInterior site owner)
    (ku : tsupport U ⊆ (site.chart owner).symm '' guard)
    (kv : tsupport V ⊆ (site.chart owner).symm '' guard)
    (err : Pos) {J : ℕ} {C₀ β η : ℝ} :
    let h₀ := site.amplitude
    let count := h₀^(-(4*C₀*(β+η)))
    let fineWidth : Pos := ⟨Real.sqrt site.δ,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₀ := registeredPrimaryWidth fineWidth
    let e := site.chart owner
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    let small := registeredFineTransitionTolerance atlas geometry J err
    let realStrain := linearStrain (I:=IM) site.σ site.reference U
    let imagStrain := linearStrain (I:=IM) site.σ site.reference V
    (∃ bill : ℝ, 0 ≤ bill ∧ bill*count ≤ h₀^(2:ℝ)*(small:ℝ)*(d₀:ℝ)^2 ∧
      ForcingJet J δₚ e.target e.target (chartTensorField e realStrain) bill ∧
      ForcingJet J δₚ e.target e.target (chartTensorField e imagStrain) bill) →
    (∃ speed : ℝ, RegisteredFineGridMotion site owner J d₀ fineWidth U V count speed) →
    RegisteredFineObservation site owner guard U V J err count := by
  intro h₀ count fineWidth d₀ e δₚ small realStrain imagStrain stress motion
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have twice : (d₀:ℝ)^2 = 2*site.δ := by
    rw [show (d₀:ℝ)^2 = 2*(fineWidth:ℝ)^2 from registeredPrimaryWidth_sq fineWidth]
    exact congrArg (fun t : ℝ => 2*t) (Real.sq_sqrt dp.le)
  have fits : site.δ ≤ (d₀:ℝ)^2 := by
    rw [twice]
    linarith only [dp]
  obtain ⟨bill,nn,paid,re,im⟩ := stress
  have matchErr : registeredFineTransitionTolerance site.atlas
      ⟨site.window,site.closed,site.inside⟩ J err = small :=
    registered_fine_transition_tolerance_eq (atlas':=site.atlas) geometry
      ⟨site.window,site.closed,site.inside⟩ same windows J err
  have cp : 0 < count := Real.rpow_pos_of_pos site.positive _
  let cap := h₀^(-(1:ℝ)/40)/count
  have nc : 0 ≤ cap := div_nonneg (Real.rpow_nonneg site.positive.le _) cp.le
  have normalized : bill*count ≤ h₀^(2:ℝ)*
      (registeredFineTransitionTolerance site.atlas ⟨site.window,site.closed,site.inside⟩ J err:ℝ)*
      (d₀:ℝ)^2 := by
    rw [matchErr]
    exact paid
  have capPrice : cap*count ≤ h₀^(-(1:ℝ)/40) := (div_mul_cancel₀ _ cp.ne').le
  refine ⟨registered_fine_observer_pair site owner U V su sv inside ku kv d₀ err twice
    (J:=J) (C₀:=C₀) (β:=β) (η:=η) nn normalized re im,nc,capPrice,?_⟩
  obtain ⟨speed,bound⟩ := motion
  unfold RegisteredFineGridMotion at bound
  obtain ⟨_,speedPrice,uJet,vJet,read⟩ := bound
  have home : speed ≤ cap := (le_div_iff₀ cp).2 speedPrice
  intro m enough o ob
  obtain ⟨_,movedPrice,_,packets⟩ := read m enough
  let moved := packetTransitionPrice
    (site.atlas.integerPacketTransitionCost site.window site.closed site.inside m) (m+2)*speed
  have away : moved ≤ cap := (le_div_iff₀ cp).2 movedPrice
  have left := registered_fine_observer_position site owner o U su inside ku d₀ twice
    (J:=J) (m:=m) nc home away uJet (fun z hz => (packets fits o z hz).1)
  have right := registered_fine_observer_position site owner o V sv inside kv d₀ twice
    (J:=J) (m:=m) nc home away vJet (fun z hz => (packets fits o z hz).2)
  refine ⟨left.1,right.1,fun z hz => ⟨left.2.1 z hz,right.2.1 z hz⟩,?_⟩
  intro z hz hit
  rcases hit with h | h
  · exact left.2.2 z hz h
  · exact right.2.2 z hz h

#print axioms registered_fine_observation

end RegisteredFineObservations

/-- The solution prices are functions of the early row and integration
quotes only. They are fixed at the same time as the next threshold,
before the allowance, the installed table, or a failed stage exists. -/
abbrev RegisteredFinePlan (n : ℕ) (retain : Bool)
    (deliver : (ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Pos) →
      (∀ k : ℕ, ℝ → ℝ → ℝ → ℝ → ℝ → Fin (2*nativeGridFeedbackDepth n k+1+1) → ℝ) →
      (∀ k : ℕ, ℝ → ℝ → ℝ → ℝ → ℝ → Fin (2*nativeGridFeedbackDepth n k+1+1) → ℝ) → Prop) : Prop :=
  match retain with
  | false => deliver (fun _ _ _ _ _ _ => ⟨1,one_pos⟩) (fun _ _ _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ _ => 0)
  | true =>
    ∀ err : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Pos,
    ∃ fee solution : ∀ k : ℕ, ℝ → ℝ → ℝ → ℝ → ℝ → Fin (2*nativeGridFeedbackDepth n k+1+1) → ℝ,
      (∀ k B I s j z p, 0 ≤ fee k B I s j z p ∧ 0 ≤ solution k B I s j z p) ∧
      deliver err fee solution

/-- A motion request fixes a nonnegative position price at every early
quote, before either the installation allowance or a failed stage is chosen. -/
abbrev RegisteredFinePositionPlan (detailed : Bool)
    (deliver : (ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) → Prop) : Prop :=
  match detailed with
  | false => deliver (fun _ _ _ _ _ _ => 0)
  | true =>
    ∃ price : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ k B I s j z, 0 ≤ price k B I s j z) ∧ deliver price

#print axioms RegisteredFinePositionPlan

theorem registered_fine_position_plan (detailed : Bool)
    (price : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (paid : ∀ k B I s j z, 0 ≤ price k B I s j z)
    {deliver : (ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) → Prop}
    (ready : deliver (fun k B I s j z => if detailed then price k B I s j z else 0)) :
    RegisteredFinePositionPlan detailed deliver := by
  cases detailed
  · exact ready
  · exact ⟨price,paid,ready⟩

#print axioms registered_fine_position_plan

/-- In the motion branch the caller may restrict the amplitude after
seeing the position prices but before any state is selected. -/
abbrev RegisteredFineEntryPlan (detailed : Bool)
    (deliver : (ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Pos) → Prop) : Prop :=
  match detailed with
  | false => deliver (fun _ _ _ _ _ _ => ⟨1,one_pos⟩)
  | true => ∀ entry : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Pos, deliver entry

#print axioms RegisteredFineEntryPlan

theorem registered_fine_entry_plan (detailed : Bool)
    {deliver : (ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Pos) → Prop}
    (ready : ∀ entry, deliver entry) : RegisteredFineEntryPlan detailed deliver := by
  cases detailed
  · exact ready (fun _ _ _ _ _ _ => ⟨1,one_pos⟩)
  · exact ready

#print axioms registered_fine_entry_plan

set_option maxHeartbeats 210000000 in
/-- The selected one-band grid pays for all mixed supports. The inverse
rates, kernels and angular threshold are fixed before the failed stage. -/
abbrev RegisteredRadialData.KeptPaletteRoomObstructionGridWith
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook) (retainRows : Bool)
    (spatialLoss : ℕ → ℕ) (minimum : Option (ℕ → ℕ))
    (record : Option (∀ k, PhysicalFeedbackParameters n k → ℕ → Pos → ℕ → ℕ → ℕ → Prop))
    (retainGrid detailed : Bool) : Prop :=
    let atlas := data.preferredAtlas
    let chart := fun i : ↥data.indices => i.val
    let r := data.radius
    let tol := data.tolerance
    ∃ Kright : ℝ, 0 < Kright ∧
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true true ∧
    ∃ physical > 0, ∃ γ:ℝ, ∃ hγ:0<γ, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) metric atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∃ δ₀ : ℝ, ∃ hδ₀ : 0 < δ₀, ∃ A : ℝ, ∃ hA : 1 ≤ A, ChargedAtlasComparisonNear atlas geometry δ₀ A ∧
    ∀ (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
      (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
      (early : ℕ → Fin 3 → MixedInverseRates) (required : ℕ → ℝ),
    let det := fun (_ : ℕ) (_ : Fin 3) => (⟨1,one_pos⟩ : Pos)
    ∃ d : ℕ, ∃ power : {x:ℝ // 0<x},
    let p := fun k => nativeGridFeedbackDepth n k - 520
    let N := fun k => quarticFeedbackOrder (Checks.outputGrade (blockExponent (k+1))) (nativeGridFeedbackDepth n k)
    let parAt := fun k => registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (Checks.outputGrade (blockExponent (k+1))) (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power
    let costs := fun k => registeredReservedSeed (det k) (spatialLoss k)

    ∃ q trunc material : ℕ → ℕ,
    (∀ k, (9/8:ℝ) < (parAt k).β*((q k:ℝ)+1) ∧
      RegisteredSourceFields retainRows (0 < trunc k)
        (registeredFineNeed (M:=M) (parAt k) + 1 ≤ q k) ∧
      registeredIntegralDepth n (q k) (N k+q k+5) (trunc k) + p k ≤ material k ∧
      registeredIntegralDepth n (q k) (N k+q k+5) (trunc k) + 1 ≤ material k) ∧
    let wanted := fun k => max 1 (material k)+514
    ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius →
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ aux : ℕ → TransferBlock,
    ∃ collar : PrefixChartCollars atlas data.inventory.beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch data.P),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    RegisteredSourceFields retainRows (quote.AngularStageLaw (anchors:=bank) true)
      (∀ k, CorrectionSourceObservation atlas (registeredIntegralBlocks chosen.block aux k)
        (max (chosen.block (k+1)).grade (wanted k))) ∧ ∃ initialFee:ℝ,
    ∃ highSlow : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 1 ≤ highSlow k B I) ∧

    (∀ k, parAt k = registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (chosen.block (k+1)).grade (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power) ∧
    ∃ degrees : ℕ → ℕ, (∀ k, registeredKeptDegree record k (parAt k) d power (q k) (material k) (degrees k)
      (0 < degrees k ∧
      registeredStageDemand minimum k (required k) < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      registeredIterateDegree (parAt k) (material k) 0 ≤ degrees k ∧
      (blockExponent k/2+2*(parAt k).β)*(n:ℝ) + (parAt k).β*((q k:ℝ)+1) ≤
        (parAt k).β*((degrees k:ℝ)+1))) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : (↥data.indices), Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧

    ∃ bigCoord : ℝ, ∃ bigAngular : ℕ → ℝ, bank.RadialAngularInventory degrees material bigCoord bigAngular ∧
    let demandFee := fun k => (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent k)) (material k)).choose

    let count₀ := ∑ o : (↥data.indices), Fintype.card (bank.Label o true)
    let M₀ : ℝ≥0 := ⟨bank.productMassFee,zero_le_one.trans bank.productMassFee_one⟩
    let value := radialMaterialValueFee n r quote.gaussianValue
    let rp : 0<quote.«λ» := quote.numbers.2.2.2.2.2.2.2.2.1
    let rawBound := max quote.M₀ (max (‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*quote.K₀) 1)+1

    ∃ rightFee : ℕ→ℝ→ℝ, ∃ base gridLimit : ℕ→ℝ→ℕ→ℝ, ∃ nn : ∀ k z J, 0 ≤ gridLimit k z J,
    ∃ higher : ∀ k, 9/8 < (parAt k).β*((q k:ℝ)+1),
    let table := fun k B I z => registeredTableFee geometry (parAt k) (p k) (q k) (N k) (trunc k)
      (degrees k) count₀ r α z quote.«λ» value (bigAngular k) bigCoord rp M₀ scalar rawBound (γ/2)
      (highSlow k B I) (demandFee k) (half_pos hγ) (rightFee k z) (base k z) (gridLimit k z) (nn k z)
    let bills := fun (k:ℕ) (B I _s _j z:ℝ) => (table k B I z).charges
    let cutoff := fun k B I z => (registered_return_threshold (higher k) (table k B I z).remainder).choose
    let normalFee := fun k B I z => registeredNormalMotionPrice geometry count₀ (N k+q k+5) (q k)
      (observer k+2) quote.«λ» value M₀ z rawBound (γ/2) (highSlow k B I) (table k B I z).total B I rp (half_pos hγ)

    let tags := registeredCoarseCount n (3 * registeredAtlasMeshPrice atlas geometry) M (↥data.indices) count₀
    let massCap : ℝ≥0 := ⟨2*Real.sqrt M₀,by positivity⟩
    let intensity := fun k s j =>
      (⟨Real.sqrt ((M₀:ℝ)*physicalDensityPolynomialFee (p k) 0
        (quote.radialStageSourceFees geometry k (orders k) s j)),Real.sqrt_nonneg _⟩:ℝ≥0)
    let signal := fun k : ℕ => (2:ℝ)^k * materialNativeAmplitudePrice atlas geometry k *
      ((groundParameterMenu n quote.«λ» value rp).positionPrice k:ℝ)
    let tariffAt := fun k => registeredReturnTariff
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))
      (signal (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k)+1)) value (Kright/α)
    let firstFee := fun k B I s j => registeredFirstSourcePrice (criticalDim n-n)
      (registeredMaterialTensor n) atlas geometry (p k) (observer k) count₀ quote.«λ» value M₀
      (radialMaterialJointFee n (orders k) r quote.gaussianValue j) rp B I
      (quote.radialStageSourceFees geometry k (orders k) s j)
    let pre := fun k B I s j z =>
      ((firstFee k B I s j).toNNReal:ℝ) + ((normalFee k B I z).toNNReal:ℝ)
    ∃ inverse : ℕ → ℝ → ℝ → Fin 3 → MixedInverseRates,
    ∃ kernel : ℕ → ℝ → ℝ → Fin 3 → MaterialGridKernelCosts,
    ∃ gain : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 0 ≤ gain k B I) ∧
    ∀ K : ℝ, 0 ≤ K →
    ∀ (charges : RegisteredRadialCharges)
      (requests : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote),
    let count := fun _ : ℕ => tags
    let quoteAt := fun k B I s j z =>
      { requests k B I s j z with
        inverse := inverse k B I
        kernel := kernel k B I
        pre := pre k B I s j z
        mass := massCap
        intensity := intensity k s j
        shape := (tariffAt k).toNNReal
        frequency := value.toNNReal
        tags := tags*slots k
        halo := 2
        radius := massCap * intensity k s j }
    ∀ (budgetAt : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (fourthCap : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    RegisteredFinePlan n retainGrid fun fineErr fineFee fineProfile =>
    RegisteredFinePositionPlan detailed fun finePosition =>
    RegisteredFineEntryPlan detailed fun fineEntry =>
    ∃ (W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (limit : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    (∀ k B K slow joint higher, (limit k B K slow joint higher:ℝ) ≤ (fourthCap k B K slow joint higher:ℝ)) ∧
    (∀ k B I s j h, |budgetAt k B I s j h| ≤ |W k B I s j h|) ∧
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance metric atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : Installation.FiniteInstallationFamily.Scale) (widthSmall : (e:ℝ) ≤ 1)
      (slope : ℝ) (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout),
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∃ integralPrice : ℕ → ℝ,
    RegisteredSourceFields retainRows (integralPrice 0 = initialFee)
      (RegisteredTerminalHighJets atlas e Fout slope material integralPrice) ∧
    ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k ∧ ceiling k ≤ 1 ∧
      ceiling k ≤ (limit k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k) : ℝ) ∧
      |W k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)| * ceiling k ≤ 1) ∧
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : (↥data.indices) → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall metric Fout
        ((e:ℝ)*slope) fourthExitSlope h₀ room (finiteExitCap atlas chosen caps room positive),
    let stage := failed.stage
    let state := failed.state
    let k := stage
    let h := state.amplitude

    RegisteredSourceFields detailed
      (h ≤ (fourthCap k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ))
      (h ≤ (fineEntry k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ)) ∧

    h ≤ (cutoff k (rowCost k) (inverseCost k) (integralPrice k):ℝ) ∧
    RegisteredTailCharges.Paid (parAt k) (p k) (N k+q k+5) (trunc k) (material k) (degrees k)
      (hδ.le.trans small) (bills k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)) h ∧
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      h ≤ ceiling k ∧
      (∀ cost gain : ℝ, cost ≤ max 1 |W k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)| →
        1/40 ≤ gain → cost*h^gain ≤ ceiling k) ∧
      RegisteredPhysicalQuote.PaidFailure (q:=criticalDim n-n) (registeredMaterialTensor n)
        dual basis geometry k (chosen.block (k+1)).grade (count k) (slots k) (det k) d power
        (parAt k) (quoteAt k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k))
        (rowCost k) (inverseCost k) (ceiling k) chosen centers e widthSmall metric Fout smooth
        slope slopePos slopeOne state (spatialLoss k) ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block metric Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) metric Fout
        slope weightL α room stage (max (chosen.block (stage+1)).grade (wanted stage)) state ∧
      ∀ (phase:(↥data.indices)→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:(↥data.indices)→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) metric Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)

      let baseWidth : {s:ℝ // 0<s} := ⟨Real.sqrt (h^blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
      (∀ o, ForcingJet (material stage) baseWidth (site.chart o).target (site.obs o)
        (chartTensorField (site.chart o) site.demand.val) (demandFee stage)) ∧
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=data.P) data.b data.inventory data.raw' data.z data.m data.ρ data.sf data.θ data.d data.ds data.ε 1 data.C data.code data.weight (fun _ _=>1)
          data.B' data.p (fun i x=>(data.fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          metric (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      (∀ xm : M, ∀ z ∈ (R xm).normal.domain, Function.Injective
        (fderiv ℝ (site.reference ∘ ((site.chart (own xm)).symm : CriticalEmbedding.E n → M)) z)) ∧
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:(↥data.indices),Fintype.card (bank.Label o true)) ∧

        (∀ xm : M, let A := R xm
          (∀ l ≤ material stage, A.packet.FrozenAngularJets (degrees stage+1+l) (bigAngular stage)) ∧
          ∃ a : Fin A.packet.count → ℕ, A.packet.arity = (fun j ↦ a j+1) ∧
            (‖(nativeMomentEuclidean (fun j ↦ a j+1)).toContinuousLinearMap‖ ≤ bigCoord ∧
             ‖(nativeMomentEuclidean (fun j ↦ a j+1)).symm.toContinuousLinearMap‖ ≤ bigCoord) ∧
            RadialMomentStrata a (degrees stage) (slots stage) (reserve stage) ∧
            Real.sqrt ((radialMomentHaar a).real univ)*Real.sqrt (slots stage) ≤ speeds stage ∧
            Nonempty (RadialFixedMomentPacket a (degrees stage) (slots stage))) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage)) ∧
          RegisteredMaterialWindow retainRows (R xm).normal (R xm).packet.window (R xm).center
            t t (material stage) (rowCost stage) (inverseCost stage) ∧
          (∀ hw:0<t/128,∀ Z⊆(R xm).packet.window,
            (R xm).packet.JointCoefficientPrice (material stage) ⟨t/128,hw⟩ Z (integralPrice stage)) ∧
          ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ (R xm).packet.window,
            (R xm).packet.JointCoefficientPrice (material stage) v Z (integralPrice stage)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        1 ≤ slow stage ∧
        (∃ vMean:{s:ℝ // 0<s}, ∃ uMean:ℝ, ∀ xm : M, let A := R xm
          A.radius = t/4 ∧ Metric.closedBall A.center (2*A.radius) ⊆
            CenteredGaussianMenu.sourceInterior site (own xm) ∧ A.active ⊆ site.obs (own xm) ∧
          ∃ c : ℕ, ∃ f : Fin c ≃ Fin A.packet.count,
            c ≤ ∑ o : (↥data.indices), Fintype.card (bank.Label o true) ∧
            (∀ z ∈ A.active, ‖A.packet.templateRaw f z‖ ≤ max quote.M₀
              (max (‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*quote.K₀) 1)+1) ∧
            (∀ z ∈ A.active, ∀ a : Fin c, ∀ u : CriticalEmbedding.E n, ‖u‖ = 1 →
              let p := A.packet.templateRaw f z a
              ∃ j, γ/2 ≤ inner ℝ (p.2.1 (p.1 j)) u) ∧
            WeightedJetBound J w A.active (A.packet.templateRaw f) (slow stage) ∧
            A.packet.PhysicalMeanPrice f site (own xm) J vMean scalar uMean true ∧
            WeightedJetBound (material stage) w A.active (A.packet.templateRaw f)
              (highSlow stage (rowCost stage) (inverseCost stage))) ∧
        RegisteredSourceFields retainGrid
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage)))
          (let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
           let rate := ((samplingGridCountRate n (tags*slots stage) 2
             (fun _ : Unit => d) (fun _ => power)).coefficient:ℝ)
           let scale := registeredClosedMultiplicity n (Fintype.card (↥data.indices))*8
           (∀ q₀ : ℕ, (q₀:ℝ) ≤ scale*rate*h^(-(C₀*(par.β+par.η))) →
             (q₀:ℝ) ≤ h^(-(4*C₀*(par.β+par.η)))) ∧
           OriginalTerminalTemplates.registeredFineGridFieldsWith (parameter:=data.p) book
          (J:=quarticFeedbackBase (Checks.outputGrade (blockExponent (stage+1)))
            (nativeGridFeedbackDepth n stage) 0+3)
          (L₀:=2*nativeGridFeedbackDepth n stage+1) (dim:=d) (degree:=degrees stage) (pow₀:=power)
          par quote.«λ» value
          (if detailed then registeredFineTransitionTolerance atlas geometry
            (quarticFeedbackBase (Checks.outputGrade (blockExponent (stage+1)))
              (nativeGridFeedbackDepth n stage) 0+3)
            (fineErr stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
           else (fineErr stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage)))
          (fineFee stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
          (fineProfile stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
          (site:=site) (owner:=own) R E₀
          (finePosition stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage)) detailed) ∧

        (∀order:ℕ,
          let picked := table stage (rowCost stage) (inverseCost stage) (integralPrice stage)
          let x := blockExponent stage+2*par.β
          let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
          let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          let τ := site.amplitude^par.β
          let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
          ∃ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
          ∃ selected : ∀ i, (R i.val).packet.arity = fun j => arity i j+1,
          (∀ i, RadialMomentStrata (arity i) (degrees stage) (slots stage) (reserve stage) ∧
            Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt (slots stage) ≤ speeds stage ∧
            Nonempty (RadialFixedMomentPacket (arity i) (degrees stage) (slots stage))) ∧
          ∃ traces : ∀ a : M, OriginalRadialRoomTrace (δ₁:=δ₁) bank (R a) true,
          let xAt := fun _ : Fin 2 => x
          let stepAt := fun _ : Fin 2 => step
          let price := chargedReferenceJacobianPrice atlas geometry
          let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
          let C₁ := A*factor
          let e := blockExponent stage
          let h₀ := site.amplitude
          let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
          let halo := span*h₀^(e/2-par.β)
          let big := factor*Real.sqrt (h₀^e)
          let dAt:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(xAt t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
          let Sites:=fun t:Fin 2=>Σi:↥E₀.labels,E₀.chargedGridIndex R i (stepAt t)
          let Key:=Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (stepAt t)×Fin (slots stage)
          let center:=fun a:Key=>physicalLatticeSite (stepAt a.1:ℝ) a.2.2.1.2.val
          let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>own a.2.1.val) center
            (fun a:Key=>(R a.2.1.val).packet.window) halo
          let ownNode := fun a : Key => own a.2.1.val
          let ref := fun (a k : Key) => site.chart (ownNode k) ((site.chart (ownNode a)).symm (center a))
          let baseRadius := ((n:ℝ)+1)*Real.sqrt (h₀^e)
          let sheet := fun a : Key => (traces a.2.1.val).registered_sheet (anchors:=bank) a.2.2.1.1
          0 ≤ halo ∧ halo ≤ (w:ℝ) ∧ ∃ b : Pos, (b:ℝ) = big ∧
          (site.scale:ℝ)*(A*(2*baseRadius)+2*baseRadius) ≤ δ₀ ∧
          2*materialGridRadius n b ≤ site.atlas.radius ∧
          (site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ)) ≤ δ₀ ∧ A*((2*(n+1:ℝ))*(b:ℝ)) ≤ 4*(w:ℝ) ∧
          ∃ coords : Key → Key → StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
          let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ Model)
          let chartRead := fun a k => if a=k then idv else
            if ‖(coords a k).symm.toContinuousLinearMap‖ ≤ price then coords a k else idv
          let rf := fun a k => if ref a k ∈ (R k.2.1.val).packet.window then
            fun t : radialMomentBody (arity k.2.1) =>
              chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
            else fun _ => 0
          let ticket := fun a : Key => a.2.2.1.1
          let ratio := fun a : Key => (R a.2.1.val).packet.fieldRatio (ticket a) (center a) ∘
            (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
              (R a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
          let fine := fun _ : Key => true
          let waveAt := fun t : Bool => if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
          ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) (degrees stage) (slots stage),
            let draw := fun a : Key ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
            (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
            (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key),
              (some sg,letters) ∈ registeredClusterTests zone →
              let word := quarticOccurrenceWord sg letters
              let fast := decide (∃ l∈word.support,fine l=true)
              ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
                let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
                (gain stage (rowCost stage) (inverseCost stage))*h₀^par.detLoss < |(materialGridCenterMatrix (registeredMaterialTensor n) dual basis ((R a.2.1.val).normal.row (ref a a))
                  frame (∑ k∈word.support,((word k:ℝ)*(waveAt fast/waveAt (fine k))) • rf a k (draw k))).det| ) ∧
            let rules := fun (i:↥E₀.labels) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step))) =>
              packets 0 ⟨i,(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩
            let atoms := fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (selected i) (rules i l)
            let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
              GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
            let grid := fun (prim : Family) (F : ℕ → ℝ) =>
              E₀.RegisteredMaskedGrid R order (p stage) scalar step atoms par band prim F
            let output := fun j:ℕ => if j = trunc stage then N stage+q stage+5
              else registeredIntegralDepth n (q stage) (N stage+q stage+5) (trunc stage-(j+1)) + q stage
            let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
            let η := h^(blockExponent failed.stage/2)
            let F := fun k => registeredGaugeNodePrice k τ
              (registeredNodeSignalPrice site quote.«λ» value rp (k+1)) value (rightFee stage (integralPrice stage)/α)
            ∃ prim : Family, grid prim F ∧
            let seed := fun j : E₀.registeredSheetIndex R step =>
              E₀.registeredNormalizedColumn R d₀ (atoms j.1 j.2)
                (E₀.chargedGridPrimary R order (p stage) scalar par band j.1 d₀ step j.2) (prim j.1 j.2)
            let I₀ := E₀.registeredSheetIndex R step
            let loc := fun j : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
            let c := fun j : I₀ => physicalLatticeSite (step:ℝ) (loc j).2.val
            let strength := fun j : I₀ => E₀.actualStrength R order (p stage) scalar j.1 (loc j).1 d₀ (c j)
            let row := fun j m (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) =>
              ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a
            let den := fun j m (i : I₀) => row j m i.1 (loc i).1 (c i)
            let response := fun i j => (d₀:ℝ)^2 * registeredSignedResponse (q stage) d₀ den i j
            let term := fun k : ℕ => ((registeredNeumannRow strength response)^k) (fun _ => 1)

            let bill := fun k => (((d₀:ℝ)^2)^k * picked.ticket k) * picked.charge k
            (∀ j, 1/2 ≤ strength j ∧ |strength j| ≤ picked.entry) ∧
            0 < η ∧ η < 1/2 ∧ (∀ i, ∑ j, |response i j| ≤ η * strength i) ∧
            (∀ k ≤ (trunc stage), ∀ i, WeightedJetBound (output k) baseWidth (O i)
              (fun z => ∑ j, term k j • (seed j).chartRead i z) (bill k)) ∧
            ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
              (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧

              let T := E₀.registeredAggregateTarget R seed u
              let W := fun m => T.registeredWeightedStage R E₀ order d₀ m
              let δ : {s : ℝ // 0<s} := ⟨(d₀:ℝ)^2,pow_pos d₀.property _⟩
              (∀ i, WeightedJetBound (N stage+q stage+5) baseWidth (O i) (T.chartRead i) picked.total) ∧
              ∃ fields : Fin ((q stage)+1) → ↥E₀.labels → QuarticMeanField n M,
                (∀ j i, tsupport (fields j i).field ⊆ tsupport (E₀.amplitude R i)) ∧
                (∀ j, E₀.PlacedMaterialGerms R order 1 0
                  (T.registeredSignedStage R E₀ order j.val).tensorField (fields j)) ∧
                let normal := finiteNormalMean Finset.univ (fun j : Fin ((q stage)+1) =>
                  registeredSignedMeanScale ((d₀:ℝ)^j.val) (finiteNormalMean Finset.univ (fields j)))
                let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
                let frozen := fun i => E₀.chargedGridPrimary R order (p stage) scalar par band i d₀ step
                (∀ i, u i ≤ 2) ∧
                (∀ o : ↥data.indices, ∀ z ∈ site.obs o, ∀ j ≤ observer stage+2,
                  (baseWidth:ℝ)^j * ‖iteratedFDeriv ℝ (j+1) ((registeredSignedMeanScale ((d₀:ℝ)^2) normal).field ∘
                    ((site.chart o).symm : CriticalEmbedding.E n → M)) z‖ ≤ h^(blockExponent stage/4)) ∧
                (∀ (other : (ℕ⊕ℕ)→M→ℝ) (later : (ℕ⊕ℕ)→ℝ),
                  let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms fresh (fun _=>(d₀:ℝ)^2),sampledPrimaryLabel⟩
                  let wave := chargedWaveRegister U.weight.count d₀ later
                  ∃src:Fin U.weight.count→FixedGaussianMaterial site,
                    let phase:=chargedPhaseRegister src other
                    let observed:=site.withMaterialPhases phase wave

                    let grade := (chosen.block (stage+1)).grade
                    let depth := nativeGridFeedbackDepth n stage
                    let reply := quoteAt stage (rowCost stage) (inverseCost stage)
                      (slow stage) (joint stage) (integralPrice stage)
                    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade tags
                      (slots stage) (registeredReservedSeed (det stage) (spatialLoss stage)) d power reply.pre reply.mass reply.intensity reply.shape reply.frequency)
                    let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
                    let geo := E₀.chargedGridPhaseData R order step d₀ atoms
                    let groups := E₀.chargedGridRoom R order step atoms
                    RegisteredSourceFields retainRows
                      (Nonempty (MaterialGridMeanData (q:=criticalDim n-n) (registeredMaterialTensor n)
                      dual basis site phase wave stage grade rates cost U U U (0:Fin 2).castSucc))
                      (E₀.RegisteredReplacementWindow R order step atoms prim (p stage) (q stage)
                        scalar par band η u ∧
                       (∀ i, WeightedJetBound (N stage+q stage+5) baseWidth (O i)
                         (T.chartRead i) (picked.total - 3/4)) ∧
                       E₀.RegisteredPaidShiftWindow R order step atoms prim (p stage) (q stage)
                         scalar par band u (N stage+q stage+5) baseWidth
                         (registeredNodeSignalPrice site quote.«λ» value rp) value
                         (rightFee stage (integralPrice stage)/α) M₀ picked.entry picked.total ∧
                       3 ≤ (cost.meanError 0:ℝ) ∧
                       (∀ o z, z ∈ site.obs o →
                         (∑ a, registeredPrimaryPositionPrice site U grade o z a) ≤
                           (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ)) ∧
                       ∀ (installedPhase : (ℕ⊕ℕ) → M → ℝ) (installedWave : (ℕ⊕ℕ) → ℝ),
                         Nonempty (MaterialGridMeanData (q:=criticalDim n-n) (registeredMaterialTensor n)
                           dual basis site installedPhase installedWave stage grade rates
                           (registeredFirstMeanShare cost 2) U U U (0:Fin 2).castSucc)) ∧
                      RegisteredSourceFields retainRows
                      (∀ j : Fin 3,
                      ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:(↥data.indices),∀z∈site.obs o,
                        let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                        observed.observedVelocityWindow U o (quarticFeedbackSourceOrder grade depth j) v cost.primary (par.β+par.η) 0 z)
                      (∀ a transit : ℕ, ∀ y : ℝ,
                        (y = blockExponent stage ∨ y = blockExponent stage+2*par.β) →
                        (a ≤ transit + spatialLoss stage ∨ (transit = 0 ∧ y = x)) →
                        let chartFee := returnedVelocityChartPrice
                          (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside a) a
                        let tariff := registeredReturnTariff a (signal (a+1)) value (Kright/α)
                        let rawCost := registeredPrimaryWidthRate
                          (primaryGridCountRate n (physicalMaterialOverlap (n:=n) M (↥data.indices)*count₀*(slots stage)) 2 2)
                          (reply.mass*reply.intensity) tariff.toNNReal value.toNNReal chartFee a transit
                        ∀ o : ↥data.indices, ∀ z ∈ site.obs o,
                          let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                          observed.observedVelocityWindow U o a v rawCost (par.β+par.η) 0 z) ∧
                      ∃ cover : MixedPrimaryCover observed U,
                        E₀.ChargedBufferedLayout R cover src geo groups ∧
                      (∀ a,cover.body a ⊆ Metric.closedBall (E₀.chargedGridPhaseData R order step d₀ atoms a).2.1
                        (Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/site.amplitude^par.β)))) ∧
                      (let Node := Σ i:↥E₀.labels,E₀.chargedGridIndex R i (step) × Fin (slots stage)
                      let emb : Node → Key := fun a => ⟨0,a⟩
                      let number : Node ≃ Fin U.weight.count :=
                        registered_actual_ticket (fun i => E₀.chargedGridIndex R i (step)) (slots stage)
                      let room := E₀.chargedGridRoom R order (step) (atoms)
                      let geometry := E₀.chargedGridPhaseData R order (step) (d₀) (atoms)
                      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
                      let reach := Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/h₀^par.β))
                      ((∀ a : Node,
                        room (number a) = a.1 ∧ (src (number a)).center = center (emb a) ∧
                        cover.body (number a) ⊆ Metric.closedBall (center (emb a)) reach ∧
                        center (emb a) ∈ Metric.closedBall (R a.1.val).center (E₀.width a.1.val) ∧
                        (geometry (number a)).1 = ownNode (emb a) ∧ ‖(geometry (number a)).2.2‖ ≤ value) ∧
                      ∀ (origins:(↥data.indices)→Model) (o:(↥data.indices)) (idx:Fin n→ℤ),
                        (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
                        let z₀ := nativeGridCenter (origins o) b idx
                        let hit := fun a : Node => ∃ y ∈ nativeGridPaletteWindow site origins b o idx,
                          (site.chart o).symm y ∈ (site.chart (cover.source (number a))).symm '' cover.body (number a)
                        let J := fun a : Node => fderiv ℝ ((site.chart (ownNode (emb a)):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
                        ∀ a k, hit a → hit k →
                          emb k ∈ zone (emb a) ∧ ref (emb a) (emb a) = center (emb a) ∧
                          ‖(geometry (number k)).2.2.comp (J k) - (rf (emb a) (emb k) (draw (emb k))).comp (J a)‖ ≤ h₀^par.detLoss/4)) ∧
                        (∀ l,tsupport (U.weight.realField l) ∪ tsupport (U.weight.imagField l) ⊆
                          tsupport (E₀.amplitude R (groups l))) ∧
                        cover.countRate = cost.primaryCount.coefficient ∧
                        (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
                        (baseWidth:ℝ) ≤ 1 ∧
                        (∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
                          Real.sqrt (site.amplitude^y) ≤ baseWidth) ∧
                        ∀ o : (↥data.indices) → X, ∃ box : Finset (Fin n → ℤ),
                        ∃ enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
                          gridCardinalStencil (nativeChart (site.chart a) (o a) baseWidth x) ⊆ box,
                        let cuts := (Finset.univ ×ˢ box : Finset ((↥data.indices) × (Fin n → ℤ)))
                        let part := physicalGridPartition site.atlas site.center site.scale o baseWidth box enough
                        let origin := fun c : ↥cuts ↦ c.val.1
                        let idx := fun c : ↥cuts ↦ c.val.2
                        let room := fun c : ↥cuts ↦ tsupport (part c)
                        let window := fun c : ↥cuts ↦ (site.chart (origin c)).symm ''
                          (nativeGridPaletteWindow site o baseWidth (origin c) (idx c) ∪
                            Metric.closedBall (nativeGridCenter (o (origin c)) baseWidth (idx c)) (materialGridRadius n baseWidth))
                        ∃ inside : ∀ c, tsupport (part c) ⊆ (observed.chart (origin c)).source,
                          (∀ c, room c ⊆ window c) ∧
                          ∀ (V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin 3)
                            (two : 1 ≤ i.val → V.hasLetterOrder 2) (three : 2 ≤ i.val → Z.hasLetterOrder 3),
                            let G := RegisteredGridSpectrum.on_rooms observed U V Z i cover.hasLetterOrder two three origin part inside
                            (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card (↥data.indices) * 2^n) ∧
                            (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o baseWidth (G.origin c) (idx c)) ∧
                            (∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o baseWidth (G.origin c) (idx c)) ∧
                            (∀ c, G.palette c = occupiedFeedbackPalette U V Z i (room c)) ∧
                            (∀ (v : Fin G.count → ℝ) (mean : QuarticMeanField n M)
                                (modes : Fin G.count → QuarticModeField n M),
                              (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
                                let c := mixedGridCell G.labels a
                                RegisteredCutoffMode (observed.chart (origin c))
                                  (nativeGridCenter (o (origin c)) baseWidth (idx c)) (materialGridRadius n baseWidth) (modes a)) →
                              (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
                                tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
                                  room (mixedGridCell G.labels a)) →
                              let out : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨QuarticWeight.fromComponents v mean modes,mixedGridLabel G.labels⟩
                              out.hasLetterOrder (i.val+2) ∧
                              out.carriedByRooms window (fun c => occupiedFeedbackPalette U V Z i (room c))) ∧
                            ((1 ≤ i.val → V.carriedByRooms window (fun c ↦ U.occupiedLetters (room c))) →
                             (2 ≤ i.val → Z.carriedByRooms window (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
                             RegisteredGridSpectrum.roomPaletteBound site phase wave G cover ∧
                             ∀ reserve : Fin 2 → ForcingSeedRate,
                              let book : NativeGridSeedCosts := {cost with mean := reserve}
                              let label := mixedGridLabel G.labels
                              let cell := mixedGridCell G.labels
                              let many := fun a : Fin G.count => 2 ≤ (label a).support.card
                              let ownerAt := fun a => G.origin (cell a)
                              let N := quarticFeedbackSourceOrder grade depth i
                              let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520) else N
                              let prices := book.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside
                                stage grade
                              let amounts := prepaidGridBook (κ:=(ℕ⊕ℕ)) («ι»:=(↥data.indices)) (q:=(criticalDim n-n)) (M:=M) (registeredMaterialTensor n) dual basis
                                grade depth (fun t => (rates t).buffered) prices (nativeGridCountRate (↥data.indices) n)
                              let τ := par.β+par.η
                              let velocity := fun (Y : MixedPhysicalWeight (ℕ⊕ℕ) n M) (rate : ForcingSeedRate) (prior : ℕ) =>
                                ∀ y : ℝ, y = (blockExponent stage) ∨ y = (blockExponent stage)+2*par.β → ∀ o z, z ∈ observed.obs o →
                                  let v : Pos := ⟨Real.sqrt (observed.amplitude^y), Real.sqrt_pos.mpr
                                    (Real.rpow_pos_of_pos observed.positive _)⟩
                                  observed.observedVelocityWindow Y o N v rate τ prior z
                              (1 ≤ i.val → velocity V (amounts.2 1) 1) →
                              (2 ≤ i.val → velocity Z (amounts.2 2) 2) →
                              ∃ shape : (↥cuts) → ((ℕ⊕ℕ) →₀ ℤ) → MixedIntegerWord (ℕ⊕ℕ) (↥data.indices) (StressCoordinateModel n) Model n (criticalDim n-n),
                                let base := mixedGridWord observed G.labels G.origin shape
                                let maskAt := fun (a : Fin G.count) (y : Model) =>
                                  G.partition (cell a) ((observed.chart (ownerAt a)).symm y)
                                (∀ a, many a →
                                  (rates i).buffered.words (registeredMaterialTensor n) dual basis
                                    ({(base a).blank with seed := 1} : MixedIntegerWord (ℕ⊕ℕ) (↥data.indices) (StressCoordinateModel n) Model n (criticalDim n-n))
                                    (observed.chart (ownerAt a)) observed.G observed.slope observed.amplitude rows) ∧
                                (∀ a, many a → (base a).domain ∩ tsupport (maskAt a) ⊆ (base a).outerBody) ∧
                                (∀ a, many a → (base a).samples = G.body (cell a)) ∧
                                (∀ a, many a → G.body (cell a) ⊆ (base a).domain) ∧
                                (∀ a, many a → (observed.chart (ownerAt a)).symm '' (base a).outerBody ⊆ observed.window (ownerAt a)) ∧
                                (∀ a, many a → (base a).exponent = (blockExponent stage) ∨ (base a).exponent = (blockExponent stage)+2*par.β) ∧
                                (∀ a, many a → observed.amplitude^par.detLoss ≤ (prices.det i:ℝ)*(base a).determinant) ∧
                                 ∀ a, many a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
                                   Nonempty (MixedCellPointTables (base a) observed U V Z i N (maskAt a)
                                     (prices.mask i) (amounts.2 0) (amounts.2 1) (amounts.2 2) τ z))) ∧
                ∀ o : (↥data.indices),
                  let ob := site.chart o
                  let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
                  let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
                  let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
                    (registeredSignedMeanScale ((d₀:ℝ)^2) normal).field)
                  let residual := fun z => (d₀:ℝ)^2 • ∑ m : Fin ((q stage)+1), ∑ i : ↥E₀.labels,
                    (W m.val).registeredOwnerDifference R E₀ order (p stage) ((q stage)-m.val) scalar
                      par band step i (atoms i) ob z
                  let leading := chartTensorField ob site.demand.val - chartTensorField ob
                    (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order (p stage) scalar d₀).field)
                  (∀ z ∈ site.obs o, ∀ j ≤ observer stage, ∀ a b : CriticalEmbedding.E n,
                    Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) a b)
                      z j (h^x) ((3*h^(9/8:ℝ))*(‖a‖*‖b‖)))) ∧
                  ForcingJet (N stage) δ ob.target (site.obs o) (changed - original + strain)
                    (h^(9/8:ℝ)) ∧
                  EqOn (changed - original + strain) residual ob.target ∧
                  ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - original + strain) ob.target)
                    (iteratedFDerivWithin ℝ k residual ob.target) ob.target) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2

#print axioms RegisteredRadialData.KeptPaletteRoomObstructionGridWith

set_option maxHeartbeats 210000000 in
/-- The original fields retain the caller's tolerance and the original
pair of price tables. -/
abbrev RegisteredRadialData.KeptPaletteRoomObstructionGrid
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook) (retainRows : Bool)
    (spatialLoss : ℕ → ℕ) (minimum : Option (ℕ → ℕ))
    (record : Option (∀ k, PhysicalFeedbackParameters n k → ℕ → Pos → ℕ → ℕ → ℕ → Prop))
    (retainGrid : Bool) : Prop :=
    data.KeptPaletteRoomObstructionGridWith book retainRows spatialLoss minimum record retainGrid false

/-- Without the extra grid output the original projection and all
its stage quantifiers are definitionally unchanged. -/
abbrev RegisteredRadialData.KeptPaletteRoomObstructionRows
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook) (retainRows : Bool)
    (spatialLoss : ℕ → ℕ) (minimum : Option (ℕ → ℕ))
    (record : Option (∀ k, PhysicalFeedbackParameters n k → ℕ → Pos → ℕ → ℕ → ℕ → Prop)) : Prop :=
    data.KeptPaletteRoomObstructionGrid book retainRows spatialLoss minimum record false

end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
