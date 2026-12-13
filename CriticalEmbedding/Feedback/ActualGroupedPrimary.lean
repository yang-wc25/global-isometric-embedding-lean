import CriticalEmbedding.Feedback.FineWholeTable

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

section RegisteredGroupedPrimary
open Metric Filter Convergence.Smoothing
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 82000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
local notation "Y" => CriticalEmbedding.E (criticalDim n)
variable {L : Type*} [Fintype L] [DecidableEq L]

@[reducible] private local instance registeredGroupedFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredGroupedFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- Keep the individual prices while forming each actual registered
position. No uniform bound is multiplied by the number of slots. -/
theorem registered_group_native_bill {Idx : Type*} [Fintype Idx]
    (ob : OpenPartialHomeomorph M X) (F : Idx → M → Y) (price : Idx → ℝ)
    (z : X) (hz : z ∈ ob.target) (k : ℕ) (δ : Pos)
    (smooth : ∀ p, ContDiffOn ℝ ∞ (F p ∘ (ob.symm : X → M)) ob.target)
    (paid : ∀ p, NativePacketBound ob z k (δ:ℝ) (F p) (price p)) :
    NativePacketBound ob z k (δ:ℝ) (∑ p, F p) (∑ p, price p) := by
  constructor
  · change ‖(∑ p, F p) (ob.symm z)‖ ≤ ∑ p, price p
    rw [Finset.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (paid p).1)
  intro j hj
  let f := fun p => F p ∘ (ob.symm : X → M)
  have eq : (∑ p, F p) ∘ (ob.symm : X → M) = fun x => ∑ p, f p x := by
    funext x
    simp only [f,Function.comp_apply,Finset.sum_apply]
  have reg (p : Idx) (_ : p ∈ (Finset.univ : Finset Idx)) : ContDiffAt ℝ (j+1 : ℕ) (f p) z :=
    ((smooth p).contDiffAt (ob.open_target.mem_nhds hz)).of_le (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ ob.open_target hz]
  change (δ:ℝ)^j * ‖iteratedFDeriv ℝ (j+1) ((∑ p, F p) ∘ (ob.symm : X → M)) z‖ ≤ ∑ p, price p
  rw [eq,iteratedFDeriv_fun_sum_apply reg]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg δ.property.le j)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have row := (paid p).2 j hj
  rw [iteratedFDerivWithin_of_isOpen _ ob.open_target hz] at row
  exact row

#print axioms registered_group_native_bill

variable {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)

theorem registered_group_price_total (bill : registeredFineSlotsUsed G → ℝ) :
    (∑ i : Fin W.weight.count, ∑ p : registeredFineSlotCells G i, bill p.val) = ∑ p, bill p := by
  let decode : (Σ i : Fin W.weight.count, registeredFineSlotCells G i) ≃ registeredFineSlotsUsed G :=
    ⟨fun p => p.2.val,fun p => ⟨p.val.2,⟨p,rfl⟩⟩,by
      rintro ⟨i,p,hp⟩
      subst i
      rfl,fun _ => rfl⟩
  have eq := decode.sum_comp bill
  rw [Fintype.sum_sigma] at eq
  exact eq

#print axioms registered_group_price_total

/-- Sharing a slot combines the active prices before the final sum. -/
theorem registered_group_position
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (U V : registeredFineSlotsUsed G → M → Y) (J : ℕ) (err : Pos) :
    let count := site.amplitude^(-(4*C₀*(β+η)))
    let F := fun i => ∑ p : registeredFineSlotCells G i, U p.val
    let H := fun i => ∑ p : registeredFineSlotCells G i, V p.val
    (∀ p, ∃ (o : L) (T : Set X),
      RegisteredFineObservation site o T (U p) (V p) J err count ∧
      tsupport (U p) ⊆ (site.chart o).symm '' T ∧
      (tsupport (G.partition p.val.1)).Nonempty ∧
      ∀ x ∈ (site.chart o).symm '' T,
        site.chart (G.origin p.val.1) x ∈ closedBall
          (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
          (materialGridRadius n mesh)) →
    ∀ sf : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (F i),
    let selected := registeredFineReplace W Finset.univ F H sf
    ∀ m : ℕ, m+3 ≤ J → ∀ o z, z ∈ site.obs o →
      (∑ i, registeredPrimaryPositionPrice site selected m o z i) ≤ site.amplitude^(-1/40:ℝ) := by
  classical
  intro count F H each sf selected m order o z hz
  let ob := site.chart o
  let speed := site.amplitude^(-1/40:ℝ)
  let x := ob.symm z
  let bill := fun p => if x ∈ tsupport (U p) then speed/count else 0
  let A := Finset.univ.filter fun p => x ∈ tsupport (U p)
  have cp : 0 < count := Real.rpow_pos_of_pos site.positive _
  have ns : 0 ≤ speed := Real.rpow_nonneg site.positive.le _
  have hit : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have card : (A.card:ℝ) ≤ count := by
    rw [← Finset.card_image_of_injective A (registered_fine_slot_entry_injective G)]
    refine registered_fine_harmonic_count_paid (site:=site) (phase:=phase) (wave:=wave)
      (i:=(0:Fin 2)) G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket
      origins mesh idx distinct x (A.image (registeredFineSlotEntry G)) ?_ ?_
    · intro a ha
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
      exact registered_fine_slot_entry_single G p
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      rw [(registered_fine_slot_entry_spec G p).1]
      obtain ⟨b,T,_,held,nonempty,placed⟩ := each p
      exact ⟨nonempty,placed x (held (Finset.mem_filter.mp hp).2)⟩
  have total : (∑ p, bill p) ≤ speed := by
    dsimp only [bill]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right card (div_nonneg ns cp.le)).trans_eq ?_
    rw [mul_comm,div_mul_cancel₀ _ cp.ne']
  rw [← registered_group_price_total (site:=site) (phase:=phase) (wave:=wave) G bill] at total
  refine le_trans ?_ total
  apply Finset.sum_le_sum
  intro i _
  apply (registered_primary_position_price_le site selected m o z i _).mpr
  have picked : selected.weight.realField i = F i := by
    change (if i ∈ (Finset.univ : Finset (Fin W.weight.count)) then F i else W.weight.realField i) = _
    exact if_pos (Finset.mem_univ i)
  rw [picked]
  refine registered_group_native_bill ob (fun p : registeredFineSlotCells G i => U p.val)
    (fun p => bill p.val) z hit (m+2) ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ ?_ ?_
  · intro p
    obtain ⟨b,T,read,_⟩ := each p.val
    exact (read.2.2.2 m order o).1.smooth
  intro p
  obtain ⟨b,T,read,_⟩ := each p.val
  exact ((read.2.2.2 m order o).2.2.1 z hz).1

#print axioms registered_group_position

/-- The real physical sum and the position price refer to exactly the
same selected table. Both bounds survive any common carrier choices. -/
theorem registered_joint_primary (A : MixedPhysicalWeight (ℕ⊕ℕ) n M)
    (zero : A.weight.mean = 0) (m : ℕ) (U V : M → Y)
    (sum : A.weight.field = U)
    (joint : RegisteredFineJointAt site U V (m+2) ⟨1,one_pos⟩)
    (position : ∀ o z, z ∈ site.obs o →
      (∑ i, registeredPrimaryPositionPrice site A m o z i) ≤ site.amplitude^(-1/40:ℝ))
    (φ : (ℕ⊕ℕ) → M → ℝ) (wave₀ : (ℕ⊕ℕ) → ℝ) :
    let installed := site.withMaterialPhases φ wave₀
    ∃ p : PrimaryFeedbackComponents installed m 1 1, p.selected = A ∧
      ∀ o, p.data.carrier o = (registeredPrimaryCarrierTable installed p.selected o).phase := by
  intro installed
  let charge := site.amplitude^(2:ℝ)*1*site.δ
  refine registered_primary_with_carrier_of_aggregate_strain installed A zero m 1 1 (fun _ => charge)
    ?_ ?_ ?_
  · intro k hk o z hz u v
    let ob := site.chart o
    let d : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    have hit : z ∈ ob.target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
    have raw := (joint o).2.2.1
    have point : ForcingJet k d ob.target {z}
        (chartTensorField ob (linearStrain (I:=IM) site.σ site.reference U)) charge := by
      refine ⟨raw.smooth,raw.smooth.of_le (by simp),raw.budget.2.1,?_⟩
      intro j hj y hy
      rw [mem_singleton_iff.mp hy]
      exact raw.budget.2.2 j (by omega) z hz
    rw [sum]
    exact ForcingJet.bilinear_component ob.open_target (singleton_subset_iff.mpr hit) point u v
  · intro o z hz
    rw [one_mul]
    exact position o z hz
  intro k hk
  change site.amplitude^(2:ℝ)*1*site.δ ≤ 1*site.amplitude^(13/8:ℝ)
  have small : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  rw [one_mul,mul_one]
  exact (mul_le_of_le_one_right (Real.rpow_nonneg site.positive.le _) small).trans
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by norm_num))

#print axioms registered_joint_primary

end RegisteredGroupedPrimary

section RegisteredFineFirstComparison

open Filter IsManifold GaussianPrimary GlobalEmbedding.Upgrade
open scoped Classical ContDiff BigOperators NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 36000
variable {L : Type*} [Fintype L]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Letter" => (ℕ⊕ℕ)
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Weight" => MixedPhysicalWeight Letter n M
local notation "Site" => MixedPhysicalSite Letter L n M

variable [DecidableEq L] {q : ℕ} {J F₀ : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F₀} {site : Site} {phase : Letter → M → ℝ} {wave : Letter → ℝ}
    {r m : ℕ} {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}


/-- Use the actual all-slot replacement itself. The smoothness witness
may be precisely the witness producing the velocity windows. -/
theorem registered_fine_whole_first
    (A : Weight) (prior : A.label = sampledPrimaryLabel)
    (F H : Fin A.weight.count → M → PacketTarget)
    (sf : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (F i))
    (budget : 3 ≤ (raw.meanError 0:ℝ))
    (paid : Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates
      (registeredFirstMeanShare raw 2) A A A (0:Fin 2).castSucc))
    (changeGram : RegisteredFineRealChange site r m A F H) :
    let W := registeredFineReplace A Finset.univ F H sf
    ∀ V Z : Weight, Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m
      rates raw W V Z (0:Fin 2).castSucc) := by
  intro W
  refine registered_fine_real_first (q:=q) (raw:=raw) A W prior prior rfl budget paid ?_
  have re : W.weight.realField = F := by
    funext i
    change (if i ∈ (Finset.univ : Finset (Fin A.weight.count)) then F i else
      A.weight.realField i) = F i
    exact if_pos (Finset.mem_univ i)
  have im : W.weight.imagField = H := by
    funext i
    change (if i ∈ (Finset.univ : Finset (Fin A.weight.count)) then H i else
      A.weight.imagField i) = H i
    exact if_pos (Finset.mem_univ i)
  rw [re,im]
  exact changeGram

#print axioms registered_fine_whole_first

end RegisteredFineFirstComparison


section RegisteredFineAssemblyFields
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
open Function Filter IsManifold GaussianPrimary Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}


section RegisteredFineContributions
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter
set_option maxHeartbeats 96000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false

@[reducible] private local instance registeredGroupedOuterFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredGroupedOuterFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- Specialize the early tolerance to one. All grades use one and the
same family of positions, including both signs and the original clock. -/
theorem OriginalTerminalTemplates.registered_fine_primary_components [DecidableEq L]
    (geometry : MixedPriceGeometry atlas)
    {stage J L₀ dim degree : ℕ} {pow₀ : Pos} (par : PhysicalFeedbackParameters n stage)
    (floor freq : ℝ) (fee solution : Fin (L₀+1) → ℝ)
    {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (part : ReachedGaussianPartition rooms) (positionPrice : ℝ)
    (same : site.atlas = atlas) (windows : site.window = geometry.window)
    (width : site.exponent = blockExponent stage+2*par.β)
    (bought : OriginalTerminalTemplates.registeredFineGridFieldsWith
      (parameter:=parameter) cbk (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree)
      (pow₀:=pow₀) par floor freq (registeredFineTransitionTolerance atlas geometry J (⟨1,one_pos⟩ : Pos))
      fee solution (site:=site) (owner:=owner) rooms part positionPrice true)
    (order : ℕ) (step : Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {slots : ℕ}
    (packets : ∀ _b : Fin 2, ∀ z : Σ i : ↥part.labels, part.chargedGridIndex rooms i step,
      RadialFixedMomentPacket (arity z.1) degree slots)
    {halo : ℝ} (haloNN : 0 ≤ halo) :
    let Node := Σ i : ↥part.labels, part.chargedGridIndex rooms i step × Fin slots
    let Key := Σ _b : Fin 2, Node
    let center := fun a : Key => physicalLatticeSite (step:ℝ) a.2.2.1.2.val
    let zone := chargedVisibleClusterZone site.chart (fun a : Key => owner a.2.1.val)
      center (fun a => (rooms a.2.1.val).packet.window) halo
    let ratio := fun a : Key => (rooms a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
      (rooms a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (rooms a.2.1.val).packet.sheet
        (rooms a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
    let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
    (∀ a, a ∈ zone a → draw a ∉ Endpoint.spectralFailure (ratio a) (site.amplitude^par.η)) →
    ∀ (fresh : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
      (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ),
    let h₀ := site.amplitude
    let mesh : Pos := ⟨Real.sqrt (h₀^blockExponent stage),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    let v : Pos := ⟨Real.sqrt (h₀^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => pow₀)) : ℝ)
    let count := h₀^(-(4*C₀*(par.β+par.η)))
    let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm
    let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i)
      (packets 0 ⟨i,index i l⟩)
    let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let wave := chargedWaveRegister W.weight.count v later
    ∀ src : Fin W.weight.count → FixedGaussianMaterial site,
    let phase := chargedPhaseRegister src other
    let actual := site.withMaterialPhases phase wave
    let groups := part.chargedGridRoom rooms order step atoms
    let number : Node ≃ Fin W.weight.count :=
      registered_actual_ticket (fun i => part.chargedGridIndex rooms i step) slots
    ∀ cover : MixedPrimaryCover actual W,
    part.ChargedBufferedLayout rooms cover src (part.chargedGridPhaseData rooms order step v atoms) groups →
    (∀ a, groups (number a) = a.1) →
    ∀ {Cut : Type*} [Fintype Cut] [DecidableEq Cut] (G : RegisteredGridSpectrum actual W W W 0 Cut)
      (origins : L → X) (idx : Cut → Fin n → ℤ),
    (∀ q, G.body q = physicalGridSourceBody site.atlas site.center site.scale origins
      mesh (G.origin q) (idx q)) →
    (∀ q, (G.partition q : M → ℝ) = physicalGridMask site.atlas site.center site.scale
      origins mesh (G.origin q) (idx q)) →
    RegisteredGridSpectrum.roomPaletteBound site phase wave G cover →
    Function.Injective (fun q => (G.origin q,idx q)) →
    ∀ rate : ℝ≥0, cover.countRate = rate →
    (cover.loss:ℝ) = C₀*(par.β+par.η) →
    (∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*h₀^(-(C₀*(par.β+par.η))) → (q:ℝ) ≤ count) →
    let Used := registeredFineSlotsUsed (site:=site) (phase:=phase) (wave:=wave) G
    let answer := fun (p : Used) (guard : Set X) (U V : M → Y) =>
      let q := p.val.1
      let slot := p.val.2
      let node := number.symm slot
      let key : Key := ⟨0,node⟩
      let i := node.1
      let j := node.2.1.1
      let c := center key
      let P := (rooms i.val).packet
      let sample := radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw key)
      let field := P.original j
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key j sample).val)
      let o := owner i.val
      let ob := site.chart o
      let mask := physicalGridMask site.atlas site.center site.scale origins mesh (G.origin q) (idx q)
      let source := ob.target.indicator (mask ∘ (ob.symm : X → M))
      let d₀ := registeredPrimaryWidth v
      let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
        (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)
      (tsupport (G.partition q)).Nonempty ∧
      RegisteredFineContribution site o (G.origin q)
        (nativeGridCenter (origins (G.origin q)) mesh (idx q)) (materialGridRadius n mesh)
        J (⟨1,one_pos⟩ : Pos) count v c ξ guard U V ∧
      (rooms i.val).RegisteredFineVisits j sample c v L₀ source guard U V ∧
      guard ⊆ closedBall (rooms i.val).center (part.width i.val) ∧
      ∃ su : ContMDiff IM 𝓘(ℝ,Y) ∞ U,
        let R := registeredFineSwap W slot U V su
        let tab := WeightCarrierTable.integer R.weight R.label (actual.phase o) (actual.wavelength o)
        cover.source slot = o ∧ actual.wavelength o (Sum.inl slot.val) = (v:ℝ)^2 ∧
        (∀ k : Fin W.weight.count, R.weight.wavelength k = actual.wavelength o (Sum.inl k.val)) ∧
        ∃ (B₀ : Set X) (price : ℝ), IsOpen B₀ ∧ guard ⊆ B₀ ∧ B₀ ⊆ ob.target ∧
          EqOn (tab.phase slot) carrier B₀ ∧
          0 ≤ price ∧ price*count ≤ h₀^(-(1:ℝ)/40) ∧
          ∀ k : ℕ, k+1 ≤ J →
            ForcingJet k v ob.target ob.target
              (fun x => (fullIntegerVelocityOperators tab ob x (some slot)).1) price ∧
            ForcingJet k v ob.target ob.target
              (fun x => (fullIntegerVelocityOperators tab ob x (some slot)).2) price
    ∃ (guard : Used → Set X) (U V : Used → M → Y),
      (∀ p, answer p (guard p) (U p) (V p)) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ p, U p) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ p, V p) ∧
      (∀ m : ℕ, m+3 ≤ J → RegisteredFineJointAt site (∑ p, U p) (∑ p, V p) (m+2) (⟨1,one_pos⟩ : Pos)) ∧
      let F := fun i => ∑ p : registeredFineSlotCells G i, U p.val
      let H := fun i => ∑ p : registeredFineSlotCells G i, V p.val
      W.weight.mean = 0 ∧ (∑ i, F i) = ∑ p, U p ∧ (∑ i, H i) = ∑ p, V p ∧
      (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (H i)) ∧
      RegisteredFineWholeTables site phase wave W F H J v count ∧
      ∃ sf : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (F i),
        let A := registeredFineReplace W Finset.univ F H sf
        A.weight.field = ∑ p, U p ∧
        (∀ m : ℕ, m+3 ≤ J → ∃ P : PrimaryFeedbackComponents actual m 1 1,
          P.selected = A ∧ ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable actual P.selected o).phase) ∧
        ∀ k : ℕ, k+1 ≤ J → ∀ w : Pos, (w:ℝ) ≤ 1 →
        ∀ (ρ : ForcingSeedRate) (τ : ℝ) (prior : ℕ),
          ρ.Pays site.amplitude site.δ τ prior
            (registeredFineObserverFee site k v w
              (min (registeredClosedMultiplicity n (Fintype.card L)) count * site.amplitude^(-(1:ℝ)/40))) →
          ∀ o : L, ∀ z ∈ site.obs o, actual.observedVelocityWindow A o k w ρ τ prior z := by
  classical
  intro Node Key center zone ratio draw tested fresh other later h₀ mesh v C₀ count index atoms
    W wave src phase actual groups number cover layout read Cut finiteCut decCut G origins idx body masks
    palette distinct rate amount loss ticket Used answer
  obtain ⟨guard,U,V,spec,su,sv,joint,zero,groupU,groupV,smoothV,tables⟩ :=
    OriginalTerminalTemplates.registered_fine_actual_tables
      (parameter:=parameter) (cbk:=cbk) (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree)
      (pow₀:=pow₀) (site:=site) (owner:=owner) (radius:=radius)
      geometry par floor freq ⟨1,one_pos⟩ fee solution rooms part positionPrice same windows width bought
      order step arity selected packets haloNN tested fresh other later src cover layout read G
      origins idx body masks palette distinct rate amount loss ticket
  refine ⟨guard,U,V,spec,su,sv,joint,?_⟩
  intro F H
  obtain ⟨sf,velocity⟩ := registered_fine_whole_observed (site:=site) (phase:=phase) (wave:=wave)
    W zero F H tables
  refine ⟨zero,groupU,groupV,smoothV,tables,sf,?_⟩
  intro A
  have bySlot (i : Fin W.weight.count) : A.weight.realField i = F i := by
    change (if i ∈ (Finset.univ : Finset (Fin W.weight.count)) then F i else W.weight.realField i) = _
    exact if_pos (Finset.mem_univ i)
  have total : A.weight.field = ∑ p, U p := by
    change W.weight.mean + (∑ i : Fin W.weight.count, A.weight.realField i) = _
    rw [zero,zero_add]
    exact (Finset.sum_congr rfl (fun i _ => bySlot i)).trans groupU
  refine ⟨total,?_,velocity⟩
  intro m fit
  refine registered_joint_primary (site:=site) A zero m (∑ p, U p) (∑ p, V p) total
    (joint m fit) ?_ phase wave
  refine registered_group_position (site:=site) (phase:=phase) (wave:=wave) G cover palette
    (C₀:=C₀) (β:=par.β) (η:=par.η) amount loss ticket origins mesh idx distinct U V J
    ⟨1,one_pos⟩ ?_ sf m fit
  intro p
  obtain ⟨occupied,piece,_⟩ := spec p
  obtain ⟨_,_,ku,_,_,placed,_,_,obs⟩ := piece
  exact ⟨owner (number.symm p.val.2).1.val,guard p,obs,ku,occupied,fun x hx => (placed.2 x hx).2⟩

#print axioms OriginalTerminalTemplates.registered_fine_primary_components

end RegisteredFineContributions
end RegisteredFineAssemblyFields
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
