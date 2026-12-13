import CriticalEmbedding.Feedback.FineAngularCells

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

section RegisteredFineFiberPosition
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Convergence.Smoothing
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Sum the observed positions with their physical overlap, and scale
the native packets separately. This preserves the native velocity price
without dividing the position price by the observer width. -/
theorem registered_fine_fiber_packet {Idx : Type*} [Fintype Idx]
    (ob : OpenPartialHomeomorph M X) {Z : Set X} (domain : Z ⊆ ob.target)
    (U : Idx → M → Y) (S : Idx → Set M)
    (k : ℕ) (δ : Pos) {B price : ℝ} (bp : 0 < B) (np : 0 ≤ price)
    (held : ∀ q, tsupport (U q) ⊆ S q)
    (active : ∀ x : M, ((Finset.univ.filter fun q => x ∈ S q).card:ℝ) ≤ B)
    (visible : ∀ q, ∀ z ∈ ob.target,
      z ∈ tsupport (U q ∘ (ob.symm : X → M)) → ob.symm z ∈ S q)
    (jets : ∀ q, ForcingJet (k+1) δ ob.target Z (U q ∘ (ob.symm : X → M)) (2*(δ:ℝ)*price))
    (native : ∀ q, ∀ z ∈ Z, NativePacketBound ob z k (δ:ℝ) (U q)
      (if ob.symm z ∈ tsupport (U q) then price else 0))
    (a : ℝ) (F : M → Y) (eq : F = a • ∑ q, U q) :
    let speed := |a|*B*price
    ForcingJet (k+1) δ ob.target Z (F ∘ (ob.symm : X → M)) (2*(δ:ℝ)*speed) ∧
    ForcingJet k δ ob.target Z (fderiv ℝ (F ∘ (ob.symm : X → M))) speed ∧
    ∀ z ∈ Z, NativePacketBound ob z k (δ:ℝ) F speed := by
  intro speed
  let f := fun q => U q ∘ (ob.symm : X → M)
  let total := ∑ q, U q
  let per := 2*(δ:ℝ)*price
  have nn : 0 ≤ per := mul_nonneg (mul_nonneg (by norm_num) δ.property.le) np
  have ns : 0 ≤ speed := mul_nonneg (mul_nonneg (abs_nonneg _) bp.le) np
  have base : ForcingJet (k+1) δ ob.target Z (total ∘ (ob.symm : X → M)) (B*per) := by
    have eval : total ∘ (ob.symm : X → M) = fun z => ∑ q, f q z := by
      funext z
      simp only [total,f,Function.comp_apply,Finset.sum_apply]
    rw [eval]
    have smooth : ContDiffOn ℝ ∞ (fun z => ∑ q, f q z) ob.target :=
      ContDiffOn.sum (s:=Finset.univ) fun q _ => (jets q).smooth
    have paid : ForcingJet (k+1) δ ob.target Z (fun z => ∑ q, f q z) ((⌊B⌋₊:ℝ)*per) := by
      refine ⟨smooth,smooth.of_le (by simp),?_⟩
      refine weighted_jet_sum_overlap f ob.open_target (fun q => (jets q).smooth)
        domain δ (k+1) ⌊B⌋₊ (fun q => (jets q).budget.2) nn ?_
      intro z hz
      refine (Finset.card_le_card ?_).trans (Nat.le_floor (active (ob.symm z)))
      intro q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,visible q z (domain hz) (Finset.mem_filter.mp hq).2⟩
    exact paid.increase (mul_le_mul_of_nonneg_right (Nat.floor_le bp.le) nn)
  have pos : ForcingJet (k+1) δ ob.target Z (F ∘ (ob.symm : X → M)) (2*(δ:ℝ)*speed) := by
    have fee : 2*(δ:ℝ)*speed = |a|*(B*per) := by unfold speed per; ring
    rw [eq,fee]
    exact ForcingJet.scale ob.open_target domain a base
  have bound (z : X) (hz : z ∈ Z) : NativePacketBound ob z k (δ:ℝ) F speed := by
    have raw : NativePacketBound ob z k (δ:ℝ) total (B*price) := by
      refine registered_fine_native_sum ob U S z (domain hz) k δ bp (mul_nonneg bp.le np)
        (fun q => (jets q).smooth) held (active (ob.symm z)) ?_
      intro q
      rw [mul_div_cancel_left₀ _ bp.ne']
      exact native q z hz
    rw [eq]
    constructor
    · change ‖a • total (ob.symm z)‖ ≤ |a|*B*price
      rw [norm_smul,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul_of_nonneg_left raw.1 (abs_nonneg _)
    intro j hj
    have read := raw.2 j hj
    rw [iteratedFDerivWithin_of_isOpen _ ob.open_target (domain hz)] at read ⊢
    have reg : ContDiffAt ℝ (j+1 : ℕ) (total ∘ (ob.symm : X → M)) z :=
      (base.smooth.contDiffAt (ob.open_target.mem_nhds (domain hz))).of_le (by simp)
    change (δ:ℝ)^j * ‖iteratedFDeriv ℝ (j+1) (a • (total ∘ (ob.symm : X → M))) z‖ ≤ |a|*B*price
    rw [iteratedFDeriv_const_smul_apply reg,norm_smul,Real.norm_eq_abs,mul_left_comm,mul_assoc |a| B]
    exact mul_le_mul_of_nonneg_left read (abs_nonneg _)
  exact ⟨pos,registered_fine_velocity_jet ob F domain (k:=k) (δ:=δ) ns pos bound,bound⟩

#print axioms registered_fine_fiber_packet

/-- Both displacements use the same guard count on each observation
chart. The per-cell speed is the one in the original observation receipt.
The position price retains its factor twice the observation width. -/
theorem registered_fine_fiber_position
    {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (live : Cut → Prop) (o : L) (c : X) (ξ : StrongDual ℝ X) (J : ℕ) (err v : Pos) :
    let D := {q : Cut // live q}
    let count := site.amplitude^(-(4*C₀*(β+η)))
    ∀ (guard : D → Set X) (U V : D → M → Y),
    (∀ q : D, (tsupport (G.partition q.val)).Nonempty ∧
      RegisteredFineContribution site o (G.origin q.val)
        (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh)
        J err count v c ξ (guard q) (U q) (V q) ∧
      ∃ p : registeredFineSlotsUsed G, p.val.1 = q.val) →
    ∀ (a : ℝ) (F₁ H₁ : M → Y), F₁ = a • (∑ q, U q) → H₁ = a • (∑ q, V q) →
    let B := registeredClosedMultiplicity n (Fintype.card L)
    let price := site.amplitude^(-(1:ℝ)/40)/count
    let speed := |a|*B*price
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    ∀ m : ℕ, m+3 ≤ J → ∀ b : L,
    let ob := site.chart b
    ForcingJet (m+3) δ ob.target (site.obs b) (F₁ ∘ (ob.symm : X → M)) (2*site.δ*speed) ∧
    ForcingJet (m+3) δ ob.target (site.obs b) (H₁ ∘ (ob.symm : X → M)) (2*site.δ*speed) ∧
    ForcingJet (m+2) δ ob.target (site.obs b) (fderiv ℝ (F₁ ∘ (ob.symm : X → M))) speed ∧
    ForcingJet (m+2) δ ob.target (site.obs b) (fderiv ℝ (H₁ ∘ (ob.symm : X → M))) speed ∧
    ∀ z ∈ site.obs b, NativePacketBound ob z (m+2) site.δ F₁ speed ∧
      NativePacketBound ob z (m+2) site.δ H₁ speed := by
  intro D count guard U V each a F₁ H₁ re im B price speed δ m enough b ob
  let S := fun q : D => (site.chart o).symm '' guard q
  have bp : 0 < B := by
    have charts : 0 < (Fintype.card L : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty L from ⟨o⟩))
    unfold B registeredClosedMultiplicity
    exact mul_pos charts (pow_pos (by positivity) _)
  have np : 0 ≤ price := div_nonneg (Real.rpow_nonneg site.positive.le _)
    (Real.rpow_nonneg site.positive.le _)
  have data (q : D) :
      tsupport (U q) ⊆ S q ∧ tsupport (V q) ⊆ S q ∧
      RegisteredFineObservation site o (guard q) (U q) (V q) J err count ∧
      ∀ x ∈ S q, site.chart (G.origin q.val) x ∈ closedBall
        (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh) := by
    obtain ⟨_,_,ku,kv,_,placed,_,_,obs⟩ := (each q).2.1
    exact ⟨ku,kv,obs,fun x hx => (placed.2 x hx).2⟩
  have active (x : M) : ((Finset.univ.filter fun q : D => x ∈ S q).card:ℝ) ≤ B := by
    refine le_trans (registered_fine_fiber_overlap (site:=site) (phase:=phase) (wave:=wave)
      G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct live
      (fun q => (each q).2.2) (fun q => (each q).1) x _ ?_) (min_le_left _ _)
    intro q hq
    exact (data q).2.2.2 x (Finset.mem_filter.mp hq).2
  have domain : site.obs b ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _
  have read (q : D) := (data q).2.2.1.2.2.2 m enough b
  have first := registered_fine_fiber_packet ob domain U S (m+2) δ bp np
    (fun q => (data q).1) active
    (fun q z hz hit => (read q).2.2.2 z hz (Or.inl hit))
    (fun q => (read q).1) (fun q z hz => ((read q).2.2.1 z hz).1) a F₁ re
  have second := registered_fine_fiber_packet ob domain V S (m+2) δ bp np
    (fun q => (data q).2.1) active
    (fun q z hz hit => (read q).2.2.2 z hz (Or.inr hit))
    (fun q => (read q).2.1) (fun q z hz => ((read q).2.2.1 z hz).2) a H₁ im
  exact ⟨first.1,second.1,first.2.1,second.2.1,fun z hz => ⟨first.2.2 z hz,second.2.2 z hz⟩⟩

#print axioms registered_fine_fiber_position

/-- A later sum over angular slots can charge zero outside each actual
scaled position, including where cancellation erased the entire germ. -/
theorem registered_fine_fiber_packet_support
    (ob : OpenPartialHomeomorph M X) (F : M → Y)
    {z : X} (hz : z ∈ ob.target) {k : ℕ} {δ speed : ℝ}
    (paid : NativePacketBound ob z k δ F speed) :
    NativePacketBound ob z k δ F (if ob.symm z ∈ tsupport F then speed else 0) := by
  by_cases hit : ob.symm z ∈ tsupport F
  · rw [if_pos hit]
    exact paid
  rw [if_neg hit]
  exact nativePacketBound_off_support F ob z hz hit k δ

#print axioms registered_fine_fiber_packet_support

end RegisteredFineFiberPosition

section RegisteredFineFiberStrain
open Metric Filter IsManifold Convergence.Smoothing
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

@[reducible] private local instance registeredFiberStrainFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFiberStrainFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- Scale the physical field before taking the strain in an arbitrary chart. -/
theorem registered_fine_fiber_strain_scale {L : Type*}
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (ob : OpenPartialHomeomorph M X)
    (Z : M → Y) (sz : ContMDiff IM 𝓘(ℝ,Y) ∞ Z) (a : ℝ) :
    chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (a • Z)) =
      a • chartTensorField ob (linearStrain (I:=IM) site.σ site.reference Z) := by
  funext z
  let x := ob.symm z
  have vel : actualVelocity (I:=IM) (a • Z) x = a • actualVelocity (I:=IM) Z x :=
    const_smul_mfderiv (sz.mdifferentiable (by simp) x) a
  ext u v
  change site.σ⁻¹*(inner ℝ _ (actualVelocity (I:=IM) (a • Z) x (inverseChartTangent ob z v)) +
    inner ℝ (actualVelocity (I:=IM) (a • Z) x (inverseChartTangent ob z u)) _) = a*(_*(_+_))
  rw [vel]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

#print axioms registered_fine_fiber_strain_scale

/-- Outside the support of the scaled total displacement the strain
vanishes on a neighborhood, including in the case of cancellation. -/
theorem registered_fine_fiber_strain_off {L : Type*}
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (ob : OpenPartialHomeomorph M X)
    (Z : M → Y) (sz : ContMDiff IM 𝓘(ℝ,Y) ∞ Z)
    (z : X) (hz : z ∈ ob.target) (away : ob.symm z ∉ tsupport Z) :
    chartTensorField ob (linearStrain (I:=IM) site.σ site.reference Z) =ᶠ[𝓝 z]
      fun _ => (0 : ChartForm X) := by
  have nearby : ∀ᶠ y in 𝓝 z, ob.symm y ∉ tsupport Z :=
    (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
      ((isClosed_tsupport Z).isOpen_compl.mem_nhds away)
  filter_upwards [nearby] with y hy
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have dead := quarticMetricPath_off_support site.reference Z (ob.symm y) hy
    (inverseChartTangent ob y u) (inverseChartTangent ob y v)
  rw [deriv_actual_metric_path site.reference Z site.smooth sz] at dead
  change site.σ⁻¹ * metricCrossTerm (I:=IM) site.reference Z (ob.symm y)
    (inverseChartTangent ob y u) (inverseChartTangent ob y v) = 0
  rw [dead,mul_zero]

#print axioms registered_fine_fiber_strain_off

/-- For one angular value retain the geometric multiplicity in the
numerator and the full paid count in the denominator. Each live cell
needs a representative, but those representatives may use different slots. -/
theorem registered_fine_fiber_strain
    {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (live : Cut → Prop) (o : L) (c : X) (ξ : StrongDual ℝ X) (J : ℕ) (err v : Pos) :
    let D := {q : Cut // live q}
    let count := site.amplitude^(-(4*C₀*(β+η)))
    ∀ (guard : D → Set X) (U V : D → M → Y),
    (∀ q : D, (tsupport (G.partition q.val)).Nonempty ∧
      RegisteredFineContribution site o (G.origin q.val)
        (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh)
        J err count v c ξ (guard q) (U q) (V q) ∧
      ∃ p : registeredFineSlotsUsed G, p.val.1 = q.val) →
    let F := ∑ q : D, U q
    let H := ∑ q : D, V q
    ∀ (a : ℝ) (F₁ H₁ : M → Y), F₁ = a • F → H₁ = a • H →
    let B := registeredClosedMultiplicity n (Fintype.card L)
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let cap := site.amplitude^(2:ℝ)*(err:ℝ)*site.δ
    let bill := |a|*B*(cap/count)
    ∀ observer : L,
      let ob := site.chart observer
      let R₁ := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference F₁)
      let T₁ := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference H₁)
      ForcingJet J δ ob.target (site.obs observer) R₁ bill ∧
      ForcingJet J δ ob.target (site.obs observer) T₁ bill ∧
      (∀ z ∈ ob.target, ob.symm z ∉ tsupport F₁ → R₁ =ᶠ[𝓝 z] fun _ => (0 : ChartForm X)) ∧
      (∀ z ∈ ob.target, ob.symm z ∉ tsupport H₁ → T₁ =ᶠ[𝓝 z] fun _ => (0 : ChartForm X)) := by
  intro D count guard U V each F H a F₁ H₁ re im B δ cap bill observer ob R₁ T₁
  have cp : 0 < count := Real.rpow_pos_of_pos site.positive _
  have nc : 0 ≤ cap :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg site.positive.le _) err.property.le) δ.property.le
  have nb : 0 ≤ B := by unfold B registeredClosedMultiplicity; positivity
  have domain : site.obs observer ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff observer) _ _
  obtain ⟨sf,readF⟩ := registered_fine_whole_strain_eq site.σ site.reference U
    (fun q => (each q).2.1.1)
  obtain ⟨sh,readH⟩ := registered_fine_whole_strain_eq site.σ site.reference V
    (fun q => (each q).2.1.2.1)
  let R := fun q => chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (U q))
  let T := fun q => chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (V q))
  have per (q : D) :
      ForcingJet J δ ob.target (site.obs observer) (R q) (cap/count) ∧
      ForcingJet J δ ob.target (site.obs observer) (T q) (cap/count) ∧
      ∀ z ∈ ob.target, z ∈ tsupport (R q) ∪ tsupport (T q) →
        site.chart (G.origin q.val) (ob.symm z) ∈ closedBall
          (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh) := by
    obtain ⟨_,_,_,_,_,placed,_,_,obs⟩ := (each q).2.1
    obtain ⟨fee,_,charge,charts⟩ := obs.1
    obtain ⟨first,second,held⟩ := charts observer
    have paid : fee ≤ cap/count := (le_div_iff₀ cp).2 charge
    exact ⟨first.increase paid,second.increase paid,
      fun z hz hit => (placed.2 (ob.symm z) (held z hz hit)).2⟩
  have total (f : D → X → ChartForm X) (Z Z₁ : M → Y)
      (sz : ContMDiff IM 𝓘(ℝ,Y) ∞ Z) (eq : Z₁ = a • Z)
      (read : chartTensorField ob (linearStrain (I:=IM) site.σ site.reference Z) =
        fun z => ∑ q, f q z)
      (jets : ∀ q, ForcingJet J δ ob.target (site.obs observer) (f q) (cap/count))
      (sub : ∀ q, tsupport (f q) ⊆ tsupport (R q) ∪ tsupport (T q)) :
      ForcingJet J δ ob.target (site.obs observer)
        (chartTensorField ob (linearStrain (I:=IM) site.σ site.reference Z₁)) bill := by
    have smooth : ContDiffOn ℝ ∞ (fun z => ∑ q, f q z) ob.target :=
      ContDiffOn.sum (s:=Finset.univ) fun q _ => (jets q).smooth
    have sum : ForcingJet J δ ob.target (site.obs observer) (fun z => ∑ q, f q z)
        ((⌊B⌋₊:ℝ)*(cap/count)) := by
      refine ⟨smooth,smooth.of_le (by simp),?_⟩
      refine weighted_jet_sum_overlap f ob.open_target (fun q => (jets q).smooth)
        domain δ J ⌊B⌋₊ (fun q => (jets q).budget.2) (div_nonneg nc cp.le) ?_
      intro z hz
      apply Nat.le_floor
      refine le_trans ?_ (min_le_left B count)
      refine registered_fine_fiber_overlap (site:=site) (phase:=phase) (wave:=wave)
        G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct live
        (fun q => (each q).2.2) (fun q => (each q).1) (ob.symm z) _ ?_
      intro q hq
      exact (per q).2.2 z (domain hz) (sub q (Finset.mem_filter.mp hq).2)
    have up := mul_le_mul_of_nonneg_right (Nat.floor_le nb) (div_nonneg nc cp.le)
    rw [eq,registered_fine_fiber_strain_scale site ob Z sz a,read]
    have cost : |a|*(B*(cap/count)) = bill := (mul_assoc |a| B (cap/count)).symm
    exact (ForcingJet.scale ob.open_target domain a (sum.increase up)).increase cost.le
  have sf₁ : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁ := by rw [re]; exact sf.const_smul a
  have sh₁ : ContMDiff IM 𝓘(ℝ,Y) ∞ H₁ := by rw [im]; exact sh.const_smul a
  exact ⟨total R F F₁ sf re (readF ob) (fun q => (per q).1) (fun _ => subset_union_left),
    total T H H₁ sh im (readH ob) (fun q => (per q).2.1) (fun _ => subset_union_right),
    registered_fine_fiber_strain_off site ob F₁ sf₁,registered_fine_fiber_strain_off site ob H₁ sh₁⟩

#print axioms registered_fine_fiber_strain

/-- At a single observation the subsequent sum pays only for slots
whose actual scaled position is present at that point. -/
theorem registered_fine_fiber_strain_support
    (ob : OpenPartialHomeomorph M X) (F : M → Y)
    {J : ℕ} {δ : Pos} {bill : ℝ} {Z : Set X} {f : X → ChartForm X}
    (paid : ForcingJet J δ ob.target Z f bill)
    (off : ∀ z ∈ ob.target, ob.symm z ∉ tsupport F → f =ᶠ[𝓝 z] fun _ => (0 : ChartForm X))
    {z : X} (hz : z ∈ Z) (target : z ∈ ob.target) :
    ForcingJet J δ ob.target {z} f (if ob.symm z ∈ tsupport F then bill else 0) := by
  by_cases hit : ob.symm z ∈ tsupport F
  · rw [if_pos hit]
    refine ⟨paid.smooth,paid.budget.1,paid.budget.2.1,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    exact paid.budget.2.2 k hk z hz
  rw [if_neg hit]
  refine ⟨paid.smooth,paid.budget.1,le_rfl,?_⟩
  intro k _ y hy
  change (δ:ℝ)^k * ‖iteratedFDeriv ℝ k f y‖ ≤ 0
  rw [mem_singleton_iff.mp hy,((off z target hit).iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero] <;> exact le_rfl

#print axioms registered_fine_fiber_strain_support

end RegisteredFineFiberStrain

section RegisteredFineAllWeighted
open Metric Filter IsManifold Convergence.Smoothing
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 128000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

@[reducible] private local instance registeredAllWeightedFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredAllWeightedFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- Exactly the position and strain receipts for a single scaled angular
slot. The scalar can vary with the slot. -/
abbrev RegisteredFineWeightedSlot {L : Type*} [Fintype L]
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (F H : M → Y)
    (J : ℕ) (err : Pos) (count a : ℝ) : Prop :=
  let B := registeredClosedMultiplicity n (Fintype.card L)
  let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  let speed := |a|*B*(site.amplitude^(-(1:ℝ)/40)/count)
  let bill := |a|*B*(site.amplitude^(2:ℝ)*(err:ℝ)*site.δ/count)
  (∀ m : ℕ, m+3 ≤ J → ∀ o : L,
    let ob := site.chart o
    ForcingJet (m+3) δ ob.target (site.obs o) (F ∘ (ob.symm : X → M)) (2*site.δ*speed) ∧
    ForcingJet (m+3) δ ob.target (site.obs o) (H ∘ (ob.symm : X → M)) (2*site.δ*speed) ∧
    ForcingJet (m+2) δ ob.target (site.obs o) (fderiv ℝ (F ∘ (ob.symm : X → M))) speed ∧
    ForcingJet (m+2) δ ob.target (site.obs o) (fderiv ℝ (H ∘ (ob.symm : X → M))) speed ∧
    ∀ z ∈ site.obs o, NativePacketBound ob z (m+2) site.δ F speed ∧
      NativePacketBound ob z (m+2) site.δ H speed) ∧
  ∀ o : L,
    let ob := site.chart o
    let R := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference F)
    let T := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference H)
    ForcingJet J δ ob.target (site.obs o) R bill ∧
    ForcingJet J δ ob.target (site.obs o) T bill ∧
    (∀ z ∈ ob.target, ob.symm z ∉ tsupport F → R =ᶠ[𝓝 z] fun _ => (0 : ChartForm X)) ∧
    (∀ z ∈ ob.target, ob.symm z ∉ tsupport H → T =ᶠ[𝓝 z] fun _ => (0 : ChartForm X))

#print axioms RegisteredFineWeightedSlot

/-- Reprice at a supported point only. The positive denominator is
equal to the active bound wherever even one slot is present. -/
theorem registered_fine_supported_quote {d : ℕ}
    (S : Fin d → Set M) (w : Fin d → ℝ) {count bound : ℝ} (cp : 0 < count)
    (active : ∀ x : M, ((Finset.univ.filter fun i => x ∈ S i).card:ℝ) ≤ bound)
    (budget : ∀ i, w i*bound ≤ count)
    (i : Fin d) (x : M) (hit : x ∈ S i) (cap : ℝ) (nc : 0 ≤ cap) :
    w i*(cap/count) ≤ cap/max bound 1 := by
  have hp : 0 < (Finset.univ.filter fun j => x ∈ S j).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩
  have hn : 1 ≤ (Finset.univ.filter fun j => x ∈ S j).card := hp
  have hr : (1:ℝ) ≤ ((Finset.univ.filter fun j => x ∈ S j).card:ℝ) := by exact_mod_cast hn
  have one : 1 ≤ bound := hr.trans (active x)
  rw [max_eq_left one]
  apply (le_div_iff₀ (zero_lt_one.trans_le one)).mpr
  calc
    _ = (w i*bound)*(cap/count) := mul_right_comm _ _ _
    _ ≤ count*(cap/count) := mul_le_mul_of_nonneg_right (budget i) (div_nonneg nc cp.le)
    _ = cap := by rw [mul_comm count,div_mul_cancel₀ _ cp.ne']

#print axioms registered_fine_supported_quote

/-- Aggregate the chart strains using only the active physical supports.
At each observation, every other column is first assigned price zero. -/
theorem registered_fine_weighted_strain_sum
    {L : Type*} [Fintype L] {d : ℕ}
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (o : L)
    (U : Fin d → M → Y) (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i))
    (S : Fin d → Set M) (held : ∀ i, tsupport (U i) ⊆ S i)
    {bound cap : ℝ} (bp : 0 < bound) (nc : 0 ≤ cap)
    (active : ∀ x : M, ((Finset.univ.filter fun i => x ∈ S i).card:ℝ) ≤ bound)
    (price : Fin d → ℝ)
    (fits : ∀ i x, x ∈ S i → price i ≤ cap/bound) {J : ℕ} {δ : Pos} :
    let ob := site.chart o
    let f := fun i => chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (U i))
    (∀ i, ForcingJet J δ ob.target (site.obs o) (f i) (price i) ∧
      ∀ z ∈ ob.target, ob.symm z ∉ tsupport (U i) → f i =ᶠ[𝓝 z] fun _ => (0 : ChartForm X)) →
    ForcingJet J δ ob.target (site.obs o)
      (chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (∑ i, U i))) cap := by
  intro ob f rows
  have domain : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  rw [(registered_fine_whole_strain_eq site.σ site.reference U su).2 ob]
  have smooth : ContDiffOn ℝ ∞ (fun z => ∑ i, f i z) ob.target :=
    ContDiffOn.sum (s:=Finset.univ) fun i _ => (rows i).1.smooth
  refine ⟨smooth,smooth.of_le (by simp),nc,?_⟩
  intro j hj z hz
  let fee := fun i => if ob.symm z ∈ S i then cap/bound else 0
  have total : ∑ i, fee i ≤ cap := by
    dsimp only [fee]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (active (ob.symm z)) (div_nonneg nc bp.le)).trans_eq ?_
    rw [mul_comm bound,div_mul_cancel₀ _ bp.ne']
  have pay (i : Fin d) : ForcingJet J δ ob.target {z} (f i) (fee i) := by
    have row := registered_fine_fiber_strain_support ob (U i) (rows i).1 (rows i).2 hz (domain hz)
    apply row.increase
    by_cases hit : ob.symm z ∈ tsupport (U i)
    · rw [if_pos hit]
      have live := held i hit
      simpa only [fee,if_pos live] using fits i (ob.symm z) live
    rw [if_neg hit]
    dsimp only [fee]
    split
    · exact div_nonneg nc bp.le
    · exact le_rfl
  have full := ForcingJet.sum ob.open_target (singleton_subset_iff.mpr (domain hz))
    Finset.univ f fee (fun i _ => pay i)
  exact ((full.increase total).budget.2.2 j hj z (mem_singleton _))

#print axioms registered_fine_weighted_strain_sum

/-- The same physical support is used to reprice the position and
its native velocity. Summation then uses the active overlap. -/
theorem registered_fine_weighted_position_sum {d : ℕ}
    (ob : OpenPartialHomeomorph M X) {Z : Set X} (domain : Z ⊆ ob.target)
    (U : Fin d → M → Y) (S : Fin d → Set M) (held : ∀ i, tsupport (U i) ⊆ S i)
    {bound speed : ℝ} (bp : 0 < bound) (ns : 0 ≤ speed)
    (active : ∀ x : M, ((Finset.univ.filter fun i => x ∈ S i).card:ℝ) ≤ bound)
    (price : Fin d → ℝ) (fits : ∀ i x, x ∈ S i → price i ≤ speed/bound)
    (k : ℕ) (δ : Pos)
    (positions : ∀ i, ForcingJet (k+1) δ ob.target Z (U i ∘ (ob.symm : X → M))
      (2*(δ:ℝ)*price i))
    (packets : ∀ i, ∀ z ∈ Z, NativePacketBound ob z k (δ:ℝ) (U i) (price i)) :
    let F := ∑ i, U i
    ForcingJet (k+1) δ ob.target Z (F ∘ (ob.symm : X → M)) (2*(δ:ℝ)*speed) ∧
    ForcingJet k δ ob.target Z (fderiv ℝ (F ∘ (ob.symm : X → M))) speed ∧
    ∀ z ∈ Z, NativePacketBound ob z k (δ:ℝ) F speed := by
  intro F
  have np := div_nonneg ns bp.le
  have off (i : Fin d) (z : X) (hz : z ∈ ob.target) (hx : ob.symm z ∉ tsupport (U i)) :
      U i ∘ (ob.symm : X → M) =ᶠ[𝓝 z] fun _ => (0 : Y) := by
    have nearby : ∀ᶠ y in 𝓝 z, ob.symm y ∉ tsupport (U i) :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
        ((isClosed_tsupport (U i)).isOpen_compl.mem_nhds hx)
    exact nearby.mono fun _ hy => image_eq_zero_of_notMem_tsupport hy
  have seen (i : Fin d) (z : X) (hz : z ∈ ob.target)
      (hit : z ∈ tsupport (U i ∘ (ob.symm : X → M))) : ob.symm z ∈ S i := by
    apply held i
    by_contra away
    exact (notMem_tsupport_iff_eventuallyEq.mpr (off i z hz away)) hit
  have jets (i : Fin d) : ForcingJet (k+1) δ ob.target Z (U i ∘ (ob.symm : X → M))
      (2*(δ:ℝ)*(speed/bound)) := by
    have nn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) δ.2.le) np
    refine ⟨(positions i).smooth,(positions i).budget.1,nn,?_⟩
    intro j hj z hz
    by_cases hit : ob.symm z ∈ tsupport (U i)
    · exact ((positions i).budget.2.2 j hj z hz).trans
        (mul_le_mul_of_nonneg_left (fits i _ (held i hit)) (mul_nonneg (by norm_num) δ.2.le))
    change (δ:ℝ)^j * ‖iteratedFDeriv ℝ j (U i ∘ (ob.symm : X → M)) z‖ ≤ _
    rw [((off i z (domain hz) hit).iteratedFDeriv ℝ j).eq_of_nhds,
      iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact nn
  have native (i : Fin d) (z : X) (hz : z ∈ Z) :
      NativePacketBound ob z k (δ:ℝ) (U i)
        (if ob.symm z ∈ tsupport (U i) then speed/bound else 0) := by
    have row := registered_fine_fiber_packet_support ob (U i) (domain hz) (packets i z hz)
    by_cases hit : ob.symm z ∈ tsupport (U i)
    · rw [if_pos hit] at row ⊢
      have le := fits i _ (held i hit)
      exact ⟨row.1.trans le,fun j hj => (row.2 j hj).trans le⟩
    rw [if_neg hit] at row ⊢
    exact row
  have sumPaid := registered_fine_fiber_packet ob domain U S k δ bp np held active seen jets native
    1 F (one_smul ℝ F).symm
  have eq : |(1:ℝ)|*bound*(speed/bound) = speed := by
    rw [abs_one,one_mul,mul_comm bound,div_mul_cancel₀ _ bp.ne']
  simpa only [eq] using sumPaid

#print axioms registered_fine_weighted_position_sum

/-- Combine the actual scaled fields at all angular slots. The budget
only pays for the slots meeting a physical point. Even a zero active
bound is allowed, since the repricing inequality is local to support. -/
theorem registered_fine_all_weighted
    {L : Type*} [Fintype L] {d : ℕ}
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (F H : Fin d → M → Y)
    (sf : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (F i)) (sh : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (H i))
    (J : ℕ) (err : Pos) (a : Fin d → ℝ) (count count' : ℝ) (cp : 0 < count)
    (active : ∀ x : M, ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤ count')
    (budget : ∀ i, |a i|*registeredClosedMultiplicity n (Fintype.card L)*count' ≤ count)
    (rows : ∀ i, RegisteredFineWeightedSlot site (F i) (H i) J err count (a i)) :
    ∀ m : ℕ, m+3 ≤ J → RegisteredFineJointAt site (∑ i, F i) (∑ i, H i) (m+2) err := by
  intro m order
  unfold RegisteredFineJointAt
  intro h₀ δ speed position cap o ob
  let S := fun i => tsupport (F i) ∪ tsupport (H i)
  let B := registeredClosedMultiplicity n (Fintype.card L)
  let w := fun i => |a i|*B
  let bound := max count' 1
  have bp : 0 < bound := zero_lt_one.trans_le (le_max_right _ _)
  have occupied (x : M) : ((Finset.univ.filter fun i => x ∈ S i).card:ℝ) ≤ bound :=
    (active x).trans (le_max_left _ _)
  have fits (r : ℝ) (nr : 0 ≤ r) (i : Fin d) (x : M) (hit : x ∈ S i) :
      w i*(r/count) ≤ r/bound :=
    registered_fine_supported_quote S w (bound:=count') cp active budget i x hit r nr
  have left (i : Fin d) : tsupport (F i) ⊆ S i := subset_union_left
  have right (i : Fin d) : tsupport (H i) ⊆ S i := subset_union_right
  have domain : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  have ns : 0 ≤ speed := Real.rpow_nonneg site.positive.le _
  have nc : 0 ≤ cap :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg site.positive.le _) err.property.le) δ.property.le
  let posFee := fun i => w i*(speed/count)
  let strainFee := fun i => w i*(cap/count)
  have readPos (i : Fin d) := (rows i).1 m order o
  have strain (i : Fin d) := (rows i).2 o
  have first := registered_fine_weighted_position_sum ob domain F S left bp ns occupied
    posFee (fits speed ns) (m+2) δ (fun i => (readPos i).1)
    (fun i z hz => ((readPos i).2.2.2.2 z hz).1)
  have second := registered_fine_weighted_position_sum ob domain H S right bp ns occupied
    posFee (fits speed ns) (m+2) δ (fun i => (readPos i).2.1)
    (fun i z hz => ((readPos i).2.2.2.2 z hz).2)
  have real := registered_fine_weighted_strain_sum site o F sf S left bp nc occupied
    strainFee (fits cap nc) (J:=J) (δ:=δ) (fun i => ⟨(strain i).1,(strain i).2.2.1⟩)
  have imag := registered_fine_weighted_strain_sum site o H sh S right bp nc occupied
    strainFee (fits cap nc) (J:=J) (δ:=δ) (fun i => ⟨(strain i).2.1,(strain i).2.2.2⟩)
  have lower {f : X → ChartForm X} (paid : ForcingJet J δ ob.target (site.obs o) f cap) :
      ForcingJet (m+3) δ ob.target (site.obs o) f cap :=
    ⟨paid.smooth,paid.smooth.of_le (by simp),paid.budget.2.1,
      fun j hj => paid.budget.2.2 j (hj.trans order)⟩
  exact ⟨first.1,second.1,lower real,lower imag,first.2.1,second.2.1,
    fun z hz => ⟨first.2.2 z hz,second.2.2 z hz⟩⟩

#print axioms registered_fine_all_weighted

end RegisteredFineAllWeighted

end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
