import CriticalEmbedding.Feedback.ActualUnionPalette
import CriticalEmbedding.Feedback.ActualPrimaryOccupancy
import CriticalEmbedding.Feedback.ActualPrimarySlotSupport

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

section RegisteredFineUnionFields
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


section RegisteredFineUnionContributions
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter
set_option maxHeartbeats 164000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false

@[reducible] private local instance registeredWeightedBilledFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredWeightedBilledFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- The same first representatives, their support, and both position jets. -/
def RegisteredVisitFirstPosition (ob : OpenPartialHomeomorph M X) (J : ℕ) (ell : Pos)
    (guard : Set X) (A B : M → Y) (cost : ℝ) : Prop :=
  (tsupport A ⊆ ob.symm '' guard ∧ tsupport B ⊆ ob.symm '' guard) ∧
  ForcingJet J ell ob.target ob.target (A ∘ (ob.symm : X → M)) cost ∧
  ForcingJet J ell ob.target ob.target (B ∘ (ob.symm : X → M)) cost

/-- The representatives and their profile bounds are paid by the same offer. -/
def OriginalSpatialSiteRoom.RegisteredBilledVisits
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Host → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law bodies rad x)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (c : X)
    (w : Pos) (L₀ : ℕ) (source : X → ℝ) (guard : Set X) (F H : M → Y)
    (grade : ℕ → ℕ) (bill : Fin (L₀+1) → ℝ) (J : ℕ) (positionPrice : ℝ) : Prop :=
  let ob := site.chart o
  let d₀ := registeredPrimaryWidth w
  let P := R.packet
  let N₁ := R.normal
  let field := P.original j
  let addr := (c,field.offset c+P.samplingRadius • (P.key j θ).val)
  let ξ := field.frequency addr
  let β := field.angular.right addr
  let φ := fun _ : Unit => fun z => ξ (z-c)
  let wave := fun _ : Unit => (d₀:ℝ)^2
  let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
  let menu := P.groundPacket j R.ground.gate R.ground.smoothGate R.ground.gateSupport
    R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut
  let mark := menu.mark θ ((w:ℝ),c)
  let G := site.reference ∘ (ob.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
  let I := Finset.range (L₀+1)
  ∃ (χ : ℕ → X → ℝ) (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    (U V : ℕ → M → Y),
    F = ∑ i ∈ I, U i ∧ H = ∑ i ∈ I, V i ∧
    B 0 = 0 ∧ RegisteredFineDraw mark ξ c w R.ground.cut β (A 0) (a 0) (b 0) ∧
    (∀ i, tsupport (χ i) ⊆ guard) ∧ (∀ i, (fun z => χ i z * source z) = source) ∧
    (∀ i < L₀, ∀ z ∈ tsupport (χ i), χ (i+1) z = 1) ∧
    (∀ p, ∀ y ∈ tsupport source, χ p =ᶠ[𝓝 y] fun _ => 1) ∧
    (∀ p, ContDiff ℝ ∞ (χ p)) ∧
    (∀ p : Fin (L₀+1), ∀ k ≤ grade p.val, RegisteredProfileCosts (grade p.val) k
      (A p.val) (B p.val) (a p.val) (b p.val) (bill p)) ∧
    (∀ p : Fin (L₀+1),
      let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
      let amount := positionPrice*(bill p/(d₀:ℝ))
      ForcingJet J δₚ ob.target ob.target (U p.val ∘ (ob.symm : X → M)) amount ∧
      ForcingJet J δₚ ob.target ob.target (V p.val ∘ (ob.symm : X → M)) amount) ∧
    (tsupport (U 0) ⊆ ob.symm '' guard ∧ tsupport (V 0) ⊆ ob.symm '' guard) ∧
    ∀ i, RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob
      (P.window ∩ ob.target) (χ i)
      (ordinaryReturnCovectors c d₀ β carrier (A i) (B i) (a i) (b i)) carrier 0 0 (U i) (V i)

theorem OriginalSpatialSiteRoom.RegisteredBilledVisits.forget
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Host → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ} {x : M}
    {R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law bodies rad x}
    {j : Fin R.packet.count} {θ : R.packet.commonBody} {c : X}
    {w : Pos} {L₀ : ℕ} {source : X → ℝ} {guard : Set X} {F H : M → Y}
    {grade : ℕ → ℕ} {bill : Fin (L₀+1) → ℝ}
    {J : ℕ} {positionPrice : ℝ}
    (paid : R.RegisteredBilledVisits j θ c w L₀ source guard F H grade bill J positionPrice) :
    R.RegisteredFineVisits j θ c w L₀ source guard F H := by
  obtain ⟨χ,A,B,a,b,U,V,ef,eh,zero,draw,below,identity,nested,_,_,_,_,_,reps⟩ := paid
  exact ⟨χ,A,B,a,b,U,V,ef,eh,zero,draw,below,identity,nested,reps⟩

#print axioms OriginalSpatialSiteRoom.RegisteredBilledVisits.forget

/-- Express the original chart fee in the units of the profile invoice. -/
theorem registered_visit_position_invoice
    (d : Pos) (price : ℝ) {A t : ℝ} {J : ℕ} {δₚ : Pos} {O : Set X} {f g : X → Y}
    (paid : ForcingJet J δₚ O O f (price*(d:ℝ)^2*(A*t)) ∧
      ForcingJet J δₚ O O g (price*(d:ℝ)^2*(A*t))) :
    ForcingJet J δₚ O O f (price*((A*((d:ℝ)^3*t))/(d:ℝ))) ∧
    ForcingJet J δₚ O O g (price*((A*((d:ℝ)^3*t))/(d:ℝ))) := by
  have eq : price*((A*((d:ℝ)^3*t))/(d:ℝ)) = price*(d:ℝ)^2*(A*t) := by
    field_simp [d.property.ne'] <;> ring
  rw [eq]
  exact paid

#print axioms registered_visit_position_invoice

/-- The positive indices in the price list are exactly the later visits
in the physical decomposition, including the empty tail when ℓ = 0. -/
theorem registered_visit_later_reindex (ℓ : ℕ) (F : ℕ → Y) :
    (∑ i ∈ (Finset.range (ℓ+1)).erase 0, F i) =
      ∑ p : Fin (ℓ+1) with 0 < p.val, F p.val := by
  have eq : (Finset.univ.filter (fun p : Fin (ℓ+1) => 0 < p.val)) =
      Finset.univ.erase (0 : Fin (ℓ+1)) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    exact Nat.pos_iff_ne_zero.trans (not_congr Fin.ext_iff.symm)
  have lhs := Finset.add_sum_erase (Finset.range (ℓ+1)) F (Finset.mem_range.mpr (Nat.succ_pos ℓ))
  rw [← Fin.sum_univ_eq_sum_range F (ℓ+1)] at lhs
  have rhs : F 0 + (∑ p : Fin (ℓ+1) with 0 < p.val, F p.val) =
      ∑ p : Fin (ℓ+1), F p.val := by
    rw [eq]
    exact Finset.add_sum_erase _ (fun p : Fin (ℓ+1) => F p.val) (Finset.mem_univ 0)
  exact add_left_cancel (lhs.trans rhs.symm)

#print axioms registered_visit_later_reindex

/-- The weighted physical tail has the original order and squared width.
Only positive visits are charged, and the common column multiplier may
have either sign. The two quadratures share one pointwise maximum. -/
theorem registered_visit_later_positions {ℓ : ℕ}
    (ob : OpenPartialHomeomorph M X) (d : Pos) (U V : ℕ → M → Y)
    (bill : Fin (ℓ+1) → ℝ) (J : ℕ) (positionPrice : ℝ)
    (positions : ∀ p : Fin (ℓ+1),
      let δₚ : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
      let amount := positionPrice*(bill p/(d:ℝ))
      ForcingJet J δₚ ob.target ob.target (U p.val ∘ (ob.symm : X → M)) amount ∧
      ForcingJet J δₚ ob.target ob.target (V p.val ∘ (ob.symm : X → M)) amount)
    (amp : ℝ) :
    let δₚ : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    let I := (Finset.range (ℓ+1)).erase 0
    let price := |amp|*(positionPrice*((∑ p : Fin (ℓ+1) with 0 < p.val, bill p)/(d:ℝ)))
    let re := fun x : X => amp • (∑ i ∈ I, U i (ob.symm x))
    let im := fun x : X => amp • (∑ i ∈ I, V i (ob.symm x))
    ForcingJet J δₚ ob.target ob.target re price ∧
    ForcingJet J δₚ ob.target ob.target im price ∧
    ∀ x ∈ ob.target, max ‖re x‖ ‖im x‖ ≤ price := by
  intro δₚ I price re im
  let S₁ := Finset.univ.filter (fun p : Fin (ℓ+1) => 0 < p.val)
  have single (W : ℕ → M → Y)
      (paid : ∀ p : Fin (ℓ+1), ForcingJet J δₚ ob.target ob.target
        (W p.val ∘ (ob.symm : X → M)) (positionPrice*(bill p/(d:ℝ)))) :
      ForcingJet J δₚ ob.target ob.target
        (fun x => amp • (∑ i ∈ I, W i (ob.symm x))) price := by
    have total := ForcingJet.sum ob.open_target Subset.rfl S₁
      (fun p => W p.val ∘ (ob.symm : X → M))
      (fun p => positionPrice*(bill p/(d:ℝ))) (fun p _ => paid p)
    have scaled := ForcingJet.scale ob.open_target Subset.rfl amp total
    rw [← Finset.mul_sum,← Finset.sum_div] at scaled
    refine ForcingJet.congr ob.open_target Subset.rfl scaled ?_
    intro x _
    exact congrArg (fun y : Y => amp • y)
      (registered_visit_later_reindex ℓ (fun i => W i (ob.symm x)))
  have u := single U (fun p => (positions p).1)
  have v := single V (fun p => (positions p).2)
  refine ⟨u,v,?_⟩
  intro x hx
  have left := u.budget.2.2 0 (Nat.zero_le _) x hx
  have right := v.budget.2.2 0 (Nat.zero_le _) x hx
  rw [pow_zero,one_mul,norm_iteratedFDeriv_zero] at left right
  exact max_le left right

#print axioms registered_visit_later_positions

set_option maxHeartbeats 640000000 in
/-- Choose one paid visit family per active cell. The calculation of the
reweighted lattice uses precisely this family for every later gain. -/
theorem OriginalTerminalTemplates.registered_fine_angular_live_billed [DecidableEq L]
    (geometry : MixedPriceGeometry atlas)
    {stage dim degree : ℕ} {pow₀ : Pos} (par : PhysicalFeedbackParameters n stage)
    (grade tags : ℕ) (seed : NativeGridSeedCosts) (request : RegisteredPhysicalQuote)
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {a₀ material : ℕ}
    (budget : RegisteredHermiteBudget ids 7
      (quarticFeedbackBase grade (nativeGridFeedbackDepth n stage) 0+3)
      (2*nativeGridFeedbackDepth n stage+1) par dim pow₀ a₀ material degree) :
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackBase grade depth 0+3
    let L₀ := 2*depth+1
    ∀ (floor freq : ℝ) (fee solution : Fin (L₀+1) → ℝ)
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
    {halo : ℝ} (haloNN : 0 ≤ halo),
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
    ∀ (old : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
      (u : part.registeredSheetIndex rooms step → ℝ)
      (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ),
    let fresh := fun i l => (old i l).reweight (fun _ => u ⟨i,l⟩)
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
    ∀ (degree₀ J₁ : ℕ) (scalar : ℝ) (fees : ℕ → ℝ × ℝ) (M₀ : ℝ≥0)
      (w : Pos), (v:ℝ) ≤ w → (step:ℝ) = (v:ℝ)*h₀^par.β →
    part.PhysicalBumps rooms w →
    (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
    ∀ lower : 0 < floor, 0 ≤ freq →
    (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius floor freq) →
    ∀ Kright α : ℝ, 0 < Kright → 0 < α →
    (∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ M₀) →
    (∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ M₀) →
    (∀ (i : ↥part.labels) a j, j ≤ degree₀ →
      WeightedJetBound (J₁-j) w (part.equation rooms i).domain
        (fun z => (w:ℝ)^j • (part.sharedTargets rooms order scalar j).densityRead
          rooms part order j scalar i a z) (fees j).2) →
    let mass : ℝ≥0 := ⟨2*Real.sqrt M₀,by positivity⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((M₀:ℝ)*physicalDensityPolynomialFee degree₀ 0 fees),
      Real.sqrt_nonneg _⟩
    let N := quarticFeedbackOrder grade depth
    let signal := (2:ℝ)^(N+1) * materialNativeAmplitudePrice atlas geometry (N+1) *
      ((groundParameterMenu n floor freq lower).positionPrice (N+1):ℝ)
    let shape := (registeredReturnTariff N signal freq (Kright/α)).toNNReal
    let reply := { request with mass := mass, intensity := intensity, shape := shape,
      frequency := freq.toNNReal }
    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade
      tags slots seed dim pow₀ request.pre mass intensity shape freq.toNNReal)
    let rate := cost.primaryCount.coefficient
    RegisteredFineQuotePaid geometry par grade tags slots dim pow₀ seed reply positionPrice h₀ →
    cover.countRate = rate →
    (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) →
    (∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*h₀^(-(C₀*(par.β+par.η))) → (q:ℝ) ≤ count) →
    let Used := registeredFineSlotsUsed (site:=site) (phase:=phase) (wave:=wave) G
    let live := fun (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step)))
        (θ : (rooms i.val).packet.commonBody) (q : Cut) =>
      ∃ j : Fin slots, (atoms i l).point j = θ ∧
        ∃ p : Used, p.val.1 = q ∧ p.val.2 = number ⟨i,index i l,j⟩
    let visitOrder : ℕ → ℕ :=
      let ids₀ := (exists_physical_double_rows_uniform_rectangle
        (n:=n) (M:=M) (Vg:=S) (qFrame:=qFrame)).choose
      let grid := registeredFineSlots ids₀
      let moments := registeredFineMoments par
      fun p => registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) moments J (L₀+1-p)
    let visitBill : Fin (L₀+1) → ℝ :=
      let ids₀ := (exists_physical_double_rows_uniform_rectangle
        (n:=n) (M:=M) (Vg:=S) (qFrame:=qFrame)).choose
      let rect := registeredPrimaryRectangles (registeredFineSlots ids₀) (registeredFineMoments par) J (L₀+1)
      let initial := ∑ q ∈ rect 0, registeredVacuumPrice n floor freq q.1 q.2
      let vals := registeredFineValues fee h₀ par.η (7*(blockExponent stage/5120)) initial
      let d₀ := registeredPrimaryWidth v
      fun p => solution p*h₀^(-par.η)*((d₀:ℝ)^3*vals p.val)
    let receipt := fun (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step)))
        (θ : (rooms i.val).packet.commonBody) (F H : M → Y) =>
      let D := {q : Cut // live i l θ q}
      let loc := index i l
      let a := loc.1
      let c := physicalLatticeSite (step:ℝ) loc.2.val
      let P := (rooms i.val).packet
      let field := P.original a
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key a θ).val)
      let o := owner i.val
      let ob := site.chart o
      let d₀ := registeredPrimaryWidth v
      let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
        (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)
      ∃ (guard : D → Set X) (U V : D → M → Y),
        F = ∑ q, U q ∧ H = ∑ q, V q ∧
        ∀ q : D,
          let b := G.origin q.val
          let mask := physicalGridMask site.atlas site.center site.scale origins mesh b (idx q.val)
          let source := ob.target.indicator (mask ∘ (ob.symm : X → M))
          (tsupport (G.partition q.val)).Nonempty ∧
          RegisteredFineContribution site o b
            (nativeGridCenter (origins b) mesh (idx q.val)) (materialGridRadius n mesh)
            J (⟨1,one_pos⟩ : Pos) count v c ξ (guard q) (U q) (V q) ∧
          (rooms i.val).RegisteredBilledVisits a θ c v L₀ source (guard q) (U q) (V q) visitOrder visitBill J positionPrice ∧
          guard q ⊆ closedBall (rooms i.val).center (part.width i.val) ∧
          RegisteredFineSharpClock ob (J+registeredFineMoments par) d₀ carrier (U q) (V q) (guard q) (positionPrice*h₀^(-par.η))
    let centre := fun i l => physicalLatticeSite (step:ℝ) (index i l).2.val
    let jac := ((step:ℝ)/(v:ℝ))^n
    let strength := fun (i : ↥part.labels) l => ((rooms i.val).packet.density (index i l).1:ℝ) *
      max 0 (part.actualStrength rooms order degree₀ scalar i (index i l).1 v (centre i l))
    ∀ (sheets : ℕ) (F₀ : ℕ → ℝ),
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let cap := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let unionTags := registeredCoarseCount n cap M L sheets * slots
    (∀ i : ↥part.labels, (rooms i.val).packet.count ≤ sheets) →
    (∀ i a, part.admitsBand rooms order par x h₀ i a) →
    part.RegisteredMaskedGrid rooms order degree₀ scalar step atoms par band old F₀ →
    ∀ weightL Ksupport : ℝ,
    (∀ i : ↥part.labels, (rooms i.val).packet.RightPrice Ksupport) →
    (∀ (i : ↥part.labels) z, z ∈ (part.equation rooms i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weightL α) →
    ∀ {spectral detPrice : Pos},
    OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice h₀ site.positive →
    (w:ℝ) = 33*h₀^(blockExponent stage/2-blockExponent stage/640)/128 →
    (∀ i : ↥part.labels, 16*(w:ℝ) ≤ part.width i.val) →
    (∀ o, (site.atlas.chart o).toPartialEquiv = extChartAt IM (chart o)) →
    (∀ o, originalCutoffBody site.atlas chart o ⊆ interior (site.window o)) →
    (∀ c, G.palette c = occupiedFeedbackPalette W W W 0 (tsupport (G.partition c))) →
    h₀ ≤ (registeredUnionThreshold par (Fintype.card L) unionTags:ℝ) →
    ∃ raw : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M,
      (∀ i l, ∀ θ ∈ range (atoms i l).point,
        receipt i l θ ((raw i l).realPosition θ) ((raw i l).imagPosition θ)) ∧
      let nextGrid := fun i l => (raw i l).reweight (fun _ => jac*strength i l)
      let frozen := fun i => part.chargedGridPrimary rooms order degree₀ scalar par band i v step
      let A := fun j : part.registeredSheetIndex rooms step =>
        (atoms j.1 j.2).positions (nextGrid j.1 j.2)
      let D := fun (j : part.registeredSheetIndex rooms step) (o : L) =>
        (atoms j.1 j.2).diagonal (frozen j.1 j.2) (site.chart o) -
          (atoms j.1 j.2).diagonal (nextGrid j.1 j.2) (site.chart o)
      let seen := fun j => ⋃ a, (tsupport ((A j).realPosition a) ∪ tsupport ((A j).imagPosition a))
      let Live := fun j => {b | part.registeredFeedbackLive rooms step v par.β b j} ∪ seen j
      ((∀ j, IsClosed (Live j)) ∧
       (∀ j o z, z ∈ (site.chart o).target → (site.chart o).symm z ∉ Live j → D j o z = 0) ∧
       (∀ size : ℕ, (∀ i : ↥part.labels, (rooms i.val).packet.count ≤ size) →
         ∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤
           (registeredReturnCount n M L size:ℝ)*(9^n*h₀^(-(blockExponent stage/1024)))) ∧
       ∀ (m : ℕ) (fee₀ : ℝ),
         part.RegisteredMeasuredColumnsOn rooms order step v par.β atoms frozen nextGrid Live m fee₀ ↔
         ∀ j (i : ↥part.labels), registeredWindowCost m v (part.equation rooms i).domain
           (fun z => integerFeedbackStressRead (part.equation rooms i).stress (D j (owner i.val) z)) ≤
             (v:ℝ)^2*(fee₀/(h₀^par.β)^2)) ∧
      ∀ gain : part.registeredSheetIndex rooms step → ℝ, (∀ i, gain i ≤ 2) →
      let base := nextGrid
      let revised := fun i l => (base i l).reweight (fun _ => gain ⟨i,l⟩)
      let R : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms revised (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
      let F : Fin W.weight.count → M → Y := R.weight.realField
      let H : Fin W.weight.count → M → Y := R.weight.imagField
      let layout₁ := Σ a : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step))),
        Fin 1 × Fin (atoms a.1 a.2).count
      let enum : Fin W.weight.count ≃ layout₁ := (Fintype.equivFin layout₁).symm
      let source := fun s => owner (enum s).1.1.val
      let mag := fun s =>
        let i := (enum s).1.1
        let l := (enum s).1.2
        let j := (enum s).2.2
        Real.sqrt (gain ⟨i,l⟩)*(Real.sqrt jac*Real.sqrt ((atoms i l).weight j * strength i l))
      let full := J+registeredFineMoments par
      let price := |positionPrice|*h₀^(-par.η)
      let B := registeredClosedMultiplicity n (Fintype.card L)
      ((∀ s,
        let i := (enum s).1.1
        let l := (enum s).1.2
        let θ := (atoms i l).point (enum s).2.2
        (0 ≤ mag s ∧ mag s ≤ h₀^((n:ℝ)*par.β/2)*((mass*intensity:ℝ≥0):ℝ) ∧
          mag s ≤ ((mass*intensity:ℝ≥0):ℝ)) ∧
        F s = mag s • (raw i l).realPosition θ ∧ H s = mag s • (raw i l).imagPosition θ) ∧
      (∀ s, ContMDiff IM 𝓘(ℝ,Y) ∞ (H s) ∧
        RegisteredFineWeightedSlot site (F s) (H s) J (⟨1,one_pos⟩ : Pos) count (mag s)) ∧
      (∀ s, |mag s|*B*((slots:ℝ)*B*8*(rate:ℝ)*h₀^(-(C₀*(par.β+par.η)))) ≤ count) ∧
      (∀ s, ∀ x ∈ tsupport (F s) ∪ tsupport (H s), Nonempty Used) ∧
      let bill := ((mass*intensity:ℝ≥0):ℝ)*(B*price)
      registeredFineReplace W Finset.univ F H R.weight.realSmooth = R ∧
      RegisteredFineReplacementRows site phase wave W source F H R.weight.realSmooth full v bill ∧
      (∀ x : M, ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤
        (slots:ℝ)*B*8*(rate:ℝ)*h₀^(-(C₀*(par.β+par.η)))) ∧
      (∀ m : ℕ, m+3 ≤ J → RegisteredFineJointAt site (∑ s, F s) (∑ s, H s) (m+2) (⟨1,one_pos⟩ : Pos)) ∧
      (∃ P : PrimaryFeedbackComponents actual grade 1 1, P.selected = R ∧
        ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable actual P.selected o).phase) ∧
      ∀ j : Fin 3,
      let k := quarticFeedbackSourceOrder grade depth j
      ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
      let width₁ : Pos := ⟨Real.sqrt (h₀^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ o : L, ∀ z ∈ site.obs o,
      let active := registeredFineReplaceActive Finset.univ F H ((site.chart o).symm z)
      let charge := (active.card:ℝ)*registeredFineObserverFee site k v width₁ bill
      cost.primary.Pays h₀ site.δ (par.β+par.η) 0 charge ∧
        actual.observedVelocityWindow R o k width₁ cost.primary (par.β+par.η) 0 z) ∧
      (∀ x : M, ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤
        (slots:ℝ)*(B*8*((unionTags:ℝ)*9^n)*h₀^(-((n:ℝ)*2*par.β)))) ∧
      (∀ A : Set M, (R.occupiedModes A).card ≤
        (W.occupiedModes (returnSourceRegion (fun c => tsupport (G.partition c))
          (fun c => (site.chart (G.origin c)).symm ''
            (nativeGridPaletteWindow site origins mesh (G.origin c) (idx c) ∪
              closedBall (nativeGridCenter (origins (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))) A)).card * slots) ∧
      (∀ s, tsupport (F s) ∪ tsupport (H s) ⊆
        (site.chart (source s)).symm '' (src s).body) ∧
      ∀ A : Set M, R.occupiedLetters A ⊆
        W.occupiedLetters (returnSourceRegion (fun c => tsupport (G.partition c))
          (fun c => (site.chart (G.origin c)).symm ''
            (nativeGridPaletteWindow site origins mesh (G.origin c) (idx c) ∪
              closedBall (nativeGridCenter (origins (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))) A) := by
  classical
  intro depth J L₀ floor freq fee solution radius site owner rooms part positionPrice same
    windows width bought order step arity selected slots packets halo haloNN
    Node Key center zone ratio draw tested old u other later fresh h₀ mesh v C₀ count index atoms
    W wave src phase actual groups number cover layout read Cut finiteCut decCut G origins idx body masks
    palette distinct degree₀ J₁ scalar fees M₀ w within spacing bumps cut lower high early
    Kright α kpos hα lawBound sheetMass density mass intensity N signal shape reply cost rate
    entryQuote amount loss ticket Used live visitOrder visitBill receipt centre jac strength
    sheets F₀ x band cap unionTags sheetBound admitted masked weightL Ksupport right floorBound
    spectral detPrice funded hw wide charted covering alphabet enteredUnion
  let err : Pos := ⟨1,one_pos⟩
  have buy :
    ∀ i l j, ∃ F H : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ F ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ H ∧
      receipt i l ((atoms i l).point j) F H := by
    have vEq : (v:ℝ) = Real.sqrt site.δ := by
      change Real.sqrt (h₀^(blockExponent stage+2*par.β)) = Real.sqrt (h₀^site.exponent)
      rw [width]
    intro i l j
    let Q := atoms i l
    let θ := Q.point j
    let D := {q : Cut // live i l θ q}
    let loc := index i l
    let a := loc.1
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let P := (rooms i.val).packet
    let field := P.original a
    let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key a θ).val)
    let o := owner i.val
    let ob := site.chart o
    let d₀ := registeredPrimaryWidth v
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)
    have buy (q : D) :
        ∃ (T : Set X) (F H : M → Y),
          let b := G.origin q.val
          let mask := physicalGridMask site.atlas site.center site.scale origins mesh b (idx q.val)
          let source := ob.target.indicator (mask ∘ (ob.symm : X → M))
          (tsupport (G.partition q.val)).Nonempty ∧
          RegisteredFineContribution site o b
            (nativeGridCenter (origins b) mesh (idx q.val)) (materialGridRadius n mesh)
            J err count v c ξ T F H ∧
          (rooms i.val).RegisteredBilledVisits a θ c v L₀ source T F H visitOrder visitBill J positionPrice ∧
          T ⊆ closedBall (rooms i.val).center (part.width i.val) ∧
          RegisteredFineSharpClock ob (J+registeredFineMoments par) d₀ carrier F H T (positionPrice*h₀^(-par.η)) := by
      obtain ⟨k,_,p,atQ,atSlot⟩ := q.property
      let node : Node := ⟨i,loc,k⟩
      have occurs : ∃ a, mixedGridCell G.labels a = q.val ∧
          (mixedGridLabel G.labels a = Finsupp.single (Sum.inl (number node).val) (2:ℤ) ∨
           mixedGridLabel G.labels a = -Finsupp.single (Sum.inl (number node).val) (2:ℤ)) := by
        obtain ⟨t,eq,letter⟩ := p.property
        exact ⟨t,eq.trans atQ,by rw [atSlot] at letter; exact letter⟩
      obtain ⟨anchor,hp,_,_,_,allNodes⟩ := registered_fine_group_anchor
        (site:=site) (phase:=phase) (wave:=wave) (owner:=owner) (tensor:=j₀) (met:=met)
        (Host:=fun u => momentCore u) (law:=fun u => nativeRadialLaws (ordinaryLaw u))
        (bodies:=fun u => nativeRadialBodies (ordinaryBody u)) (radius:=radius) (h:=qFrame)
        rooms part G cover layout (fun _ => rfl) origins mesh idx body masks step slots
        number read q.val (number node) occurs
      let key : Key := ⟨0,i,loc,j⟩
      have sameRoom : key.2.1 = (number.symm (number node)).1 :=
        congrArg (fun p : Node => p.1) (number.symm_apply_apply node).symm
      obtain ⟨ψ,_,_,offer⟩ := bought origins (G.origin q.val) (idx q.val)
      let guard := ob.target.indicator (ψ ∘ (ob.symm : X → M))
      obtain ⟨_,χ,below,flat,identity,chiSmooth,nested,_,guardInside,placed,
          _,A,B,u,w,_,zero,_,_,_,_,profiles,U,V,_,_,suppU,suppV,reps,lastU,lastV,smoothU,smoothV,
          stress,leading,cell,positions,home,slow,sharp,motion⟩ :=
        offer (fun _ => step) arity selected packets haloNN tested key anchor (allNodes key sameRoom)
      let F := ∑ k ∈ Finset.range (L₀+1), U k
      let H := ∑ k ∈ Finset.range (L₀+1), V k
      have ku : tsupport F ⊆ ob.symm '' tsupport guard :=
        lastU.trans (image_mono (below L₀))
      have kv : tsupport H ⊆ ob.symm '' tsupport guard :=
        lastV.trans (image_mono (below L₀))
      have observed := registered_fine_observation_at_width geometry site (owner i.val)
        same windows F H smoothU smoothV (guard:=tsupport guard) guardInside ku kv v vEq err
        (J:=J) (C₀:=C₀) (β:=par.β) (η:=par.η) stress motion
      refine ⟨tsupport guard,F,H,⟨anchor,hp⟩,?_,?_,home,sharp⟩
      · exact ⟨smoothU,smoothV,ku,kv,guardInside,placed,cell,slow,observed⟩
      · exact ⟨χ,A,B,u,w,U,V,rfl,rfl,zero,leading,below,identity,nested,flat,chiSmooth,profiles,
          fun p => registered_visit_position_invoice d₀ positionPrice
            (A:=solution p*h₀^(-par.η)) (positions p),
          ⟨(suppU 0).trans (image_mono (below 0)),(suppV 0).trans (image_mono (below 0))⟩,
          reps⟩
    choose T U V bundle using buy
    have su (q : D) : ContMDiff IM 𝓘(ℝ,Y) ∞ (U q) := (bundle q).2.1.1
    have sv (q : D) : ContMDiff IM 𝓘(ℝ,Y) ∞ (V q) := (bundle q).2.1.2.1
    exact ⟨∑ q, U q,∑ q, V q,
      contMDiff_finsetSum' (t:=Finset.univ) (f:=U) (fun q _ => su q),
      contMDiff_finsetSum' (t:=Finset.univ) (f:=V) (fun q _ => sv q),
      T,U,V,rfl,rfl,bundle⟩
  obtain ⟨raw,paid,_,calcFields⟩ := registered_fine_primary_grid
    (site:=site) (owner:=owner) (Host:=fun j => momentCore j) (h:=qFrame)
    (tensor:=j₀) (metric:=met) (radius:=radius)
    rooms part order degree₀ scalar step v arity selected (packets 0) receipt buy
  refine ⟨raw,paid,?_⟩
  intro nextGrid frozen A D seen Live
  have singleCell : ∀ c, (tsupport (G.partition c)).Nonempty →
      ((G.palette c).card:ℝ) ≤ (unionTags:ℝ)*9^n*h₀^(-((n:ℝ)*2*par.β)) :=
    part.registered_actual_cell_palette rooms order degree₀ sheets slots scalar par band
      site.small step spacing w within bumps site.smallScale sheetBound cut floor freq lower
      early admitted atoms old F₀ masked u (weight:=weightL) (K:=Ksupport) hα right floorBound
      (fun _ _ => le_rfl) pos width.symm funded hw wide width chart charted covering
      (Cut:=Cut) (phase:=phase) (wave:=wave) G origins idx masks alphabet
  refine ⟨?_,?_⟩
  · let book := fun k : Fin W.weight.count =>
      let y := number.symm k
      (⟨y.1,Fintype.equivFin (part.chargedGridIndex rooms y.1 step) y.2.1⟩ :
        part.registeredSheetIndex rooms step)
    have witness : ∀ j a, ∀ b ∈ tsupport ((A j).realPosition a) ∪ tsupport ((A j).imagPosition a),
        ∃ p : Used, book p.val.2 = j ∧ (tsupport (G.partition p.val.1)).Nonempty ∧
          site.chart (G.origin p.val.1) b ∈ closedBall
            (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
            (materialGridRadius n mesh) := by
      rintro ⟨i,l⟩ a
      let mark := (atoms i l).point a
      obtain ⟨guard,U,V,re,im,cells⟩ := paid i l mark ⟨a,rfl⟩
      let loc := index i l
      let c := centre i l
      let P := (rooms i.val).packet
      let field := P.original loc.1
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key loc.1 mark).val)
      exact registered_column_weighted_slot
        (site:=site) (phase:=phase) (wave:=wave) (W:=W)
        (I:=↥part.labels) (D:=fun t => part.chargedGridIndex rooms t step)
        (slots:=slots) (Θ:=(rooms i.val).packet.commonBody)
        number G origins mesh idx i l (atoms i l).point mark (owner i.val) c ξ
        J ⟨1,one_pos⟩ v count ((raw i l).realPosition mark) ((raw i l).imagPosition mark)
        ((atoms i l).weight a) (jac*strength i l) guard U V re im
        (fun q => ⟨(cells q).1,(cells q).2.1⟩)
    obtain ⟨closed,counted,tests⟩ := part.registered_column_union_paid rooms
      (site:=site) (phase:=phase) (wave:=wave) (W:=W) order degree₀ scalar step atoms
      par band admitted nextGrid w bumps book G unionTags enteredUnion singleCell origins mesh idx
      distinct spacing witness
    have outside : ∀ j o z, z ∈ (site.chart o).target →
        (site.chart o).symm z ∉ Live j → D j o z = 0 :=
      part.registered_measured_exterior rooms order degree₀ scalar step atoms par band admitted nextGrid
        Live closed (fun _ => subset_union_left) (fun j a => (subset_iUnion
          (fun l => tsupport ((A j).realPosition l) ∪ tsupport ((A j).imagPosition l)) a).trans
            subset_union_right)
    exact ⟨closed,outside,counted,tests⟩
  intro gain upper base revised R F H layout₁ enum source mag full price B
  let cellWindow := fun c : Cut => (site.chart (G.origin c)).symm ''
    (nativeGridPaletteWindow site origins mesh (G.origin c) (idx c) ∪
      closedBall (nativeGridCenter (origins (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))
  let expand := fun a : Fin W.weight.count × Fin slots =>
    number ⟨(number.symm a.1).1,(number.symm a.1).2.1,a.2⟩
  have nonneg : 0 ≤ price := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg site.positive.le _)
  have mult : 0 ≤ B := by unfold B registeredClosedMultiplicity; positivity
  have covered : positionPrice*h₀^(-par.η) ≤ price :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg site.positive.le _)
  have one (s : Fin W.weight.count) :
      let i := (enum s).1.1
      let l := (enum s).1.2
      let j := (enum s).2.2
      let θ := (atoms i l).point j
      let o := owner i.val
      let ob := site.chart o
      let g := registeredFineSlotVelocity W s (actual.phase o) (actual.wavelength o)
        ob (F s) (H s) (R.weight.realSmooth s)
      F s = mag s • (raw i l).realPosition θ ∧ H s = mag s • (raw i l).imagPosition θ ∧
      (ContMDiff IM 𝓘(ℝ,Y) ∞ (H s) ∧
        RegisteredFineWeightedSlot site (F s) (H s) J err count (mag s)) ∧
      tsupport (F s) ∪ tsupport (H s) ⊆ ob.symm '' CenteredGaussianMenu.sourceInterior site o ∧
      (∀ x ∈ tsupport (F s) ∪ tsupport (H s), ∃ p : Used,
        ((tsupport (G.partition p.val.1)).Nonempty ∧
          site.chart (G.origin p.val.1) x ∈ closedBall
            (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
            (materialGridRadius n mesh)) ∧
        x ∈ cellWindow p.val.1 ∧
        (∃ t : Fin slots,
          number ⟨(number.symm p.val.2).1,(number.symm p.val.2).2.1,t⟩ = s) ∧
        s ∈ W.occupiedModes (tsupport (G.partition p.val.1))) ∧
      (∀ k : ℕ, k+1 ≤ full →
        ForcingJet k v ob.target ob.target (fun z => (g z).1) (|mag s|*(B*price)) ∧
        ForcingJet k v ob.target ob.target (fun z => (g z).2) (|mag s|*(B*price))) ∧
      tsupport (F s) ∪ tsupport (H s) ⊆ ob.symm '' (src s).body := by
    intro i l j θ o ob g
    let loc := index i l
    let P := (rooms i.val).packet
    let c := centre i l
    let field := P.original loc.1
    let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key loc.1 θ).val)
    let D := {q : Cut // live i l θ q}
    obtain ⟨node,_,_,_,_,cell,_,_,_,_,re,im,_,_,clock⟩ := calcFields gain fresh s
    obtain ⟨_,_,_,⟨O,op,bodyO,phaseO⟩,_⟩ := clock src other later cover layout.1
    have material : (src s).body = closedBall (rooms i.val).center (part.width i.val) :=
      (layout.2 s).2.1
    obtain ⟨T,U,V,real,imag,bundle⟩ := cell
    have rep (q : D) : ∃ p : Used, p.val.1 = q.val := by
      obtain ⟨t,_,p,hq,_⟩ := q.property
      exact ⟨p,hq⟩
    have row := registered_fine_fiber_row_at (site:=site) (phase:=phase) (wave:=wave)
      G cover palette (C₀:=C₀) (β:=par.β) (η:=par.η) amount loss ticket
      origins mesh idx distinct (live i l θ) s o c ξ J full err v count price nonneg T U V
      (fun q => ⟨(bundle q).1,(bundle q).2.1,rep q⟩)
    have installed :
        F s = mag s • ∑ q, U q ∧ H s = mag s • ∑ q, V q :=
      ⟨re.trans (congrArg (fun f : M → Y => mag s • f) real),
        im.trans (congrArg (fun f : M → Y => mag s • f) imag)⟩
    have assembled := row (by
      intro q f k hk
      obtain ⟨_,piece,_,home,sharp⟩ := bundle q
      obtain ⟨su,_,ku,kv,_⟩ := piece
      have roomO : closedBall (rooms i.val).center (part.width i.val) ⊆ O := by
        rw [← material]
        exact bodyO
      have domain : T q ⊆ O := home.trans roomO
      have jets := RegisteredFineSharpClock.slot W s (actual.phase o) (actual.wavelength o)
        ob (U q) (V q) su c ξ v full (T q) O op domain phaseO (union_subset ku kv) sharp k hk
      exact ⟨jets.1.increase covered,jets.2.increase covered⟩)
      (mag s) (F s) (H s) (R.weight.realSmooth s) installed.1 installed.2
    have position := registered_fine_fiber_position (site:=site) (phase:=phase) (wave:=wave)
      G cover palette (C₀:=C₀) (β:=par.β) (η:=par.η) amount loss ticket
      origins mesh idx distinct (live i l θ) o c ξ J err v T U V
      (fun q => ⟨(bundle q).1,(bundle q).2.1,rep q⟩)
      (mag s) (F s) (H s) installed.1 installed.2
    have strain := registered_fine_fiber_strain (site:=site) (phase:=phase) (wave:=wave)
      G cover palette (C₀:=C₀) (β:=par.β) (η:=par.η) amount loss ticket
      origins mesh idx distinct (live i l θ) o c ξ J err v T U V
      (fun q => ⟨(bundle q).1,(bundle q).2.1,rep q⟩)
      (mag s) (F s) (H s) installed.1 installed.2
    have sh : ContMDiff IM 𝓘(ℝ,Y) ∞ (H s) := by
      rw [installed.2]
      exact (show ContDiff ℝ ∞ (fun y : Y => mag s • y) from contDiff_id.const_smul _).contMDiff.comp
        (contMDiff_finsetSum' (t:=Finset.univ) (f:=V) (fun q _ => (bundle q).2.1.2.1))
    refine ⟨re,im,⟨sh,position,strain⟩,assembled.1,?_,assembled.2.2,?_⟩
    · intro x hx
      obtain ⟨q,active,occupied,placed⟩ := assembled.2.1 x hx
      obtain ⟨t,equalθ,p,atCell,atSlot⟩ := q.property
      have old := registered_used_slot_occupied (site:=site) (phase:=phase) (wave:=wave)
        G rfl (fun c => tsupport (G.partition c)) alphabet p
      have oldSlot := registered_actual_slot_occupied
        (site:=site) (owner:=owner) (Host:=fun a => momentCore a) (h:=qFrame)
        (tensor:=j₀) (metric:=met) (radius:=radius) rooms part order step v arity selected
        (packets 0) fresh i l t j equalθ p.val.2 s atSlot node
        (tsupport (G.partition p.val.1)) old
      refine ⟨p,?_,?_,⟨j,?_⟩,oldSlot⟩
      · rw [atCell]
        exact ⟨occupied,placed⟩
      · rw [atCell]
        obtain ⟨_,_,ku,kv,_,grid,_⟩ := (bundle q).2.1
        have seen := (grid.2 x (union_subset ku kv active)).1
        exact ⟨site.chart (G.origin q.val) x,Or.inr placed,(site.chart (G.origin q.val)).left_inv seen⟩
      · rw [atSlot,number.symm_apply_apply]
        exact (congrArg number node.symm).trans (number.apply_symm_apply s)
    · intro x hx
      obtain ⟨q,active,_,_⟩ := assembled.2.1 x hx
      obtain ⟨_,_,ku,kv,_⟩ := (bundle q).2.1
      have home : T q ⊆ (src s).body := by
        rw [material]
        exact (bundle q).2.2.2.1
      exact image_mono home (union_subset ku kv active)
  have spatialCount (x : M) :
      ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤
        (slots:ℝ)*(B*8*((unionTags:ℝ)*9^n)*h₀^(-((n:ℝ)*2*par.β))) := by
    let liveAt : Fin W.weight.count → Prop := fun s =>
      ∃ p : Used, p.val.2 = s ∧ (tsupport (G.partition p.val.1)).Nonempty ∧
        site.chart (G.origin p.val.1) x ∈ closedBall
          (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
          (materialGridRadius n mesh)
    have cellBound := registered_column_cell_count
      (site:=site) (phase:=phase) (wave:=wave) (id : Fin W.weight.count → Fin W.weight.count)
      G unionTags ((n:ℝ)*2*par.β) singleCell origins mesh idx distinct x liveAt
      (fun _ hj => hj)
    let occupied : Finset (Fin W.weight.count) := Finset.univ.filter liveAt
    have incl : registeredFineReplaceActive Finset.univ F H x ⊆
        (occupied ×ˢ (Finset.univ : Finset (Fin slots))).image expand := by
      intro s hs
      have active : x ∈ tsupport (F s) ∪ tsupport (H s) := (Finset.mem_filter.mp hs).2
      obtain ⟨p,placed,_,⟨t,eq⟩,_⟩ := (one s).2.2.2.2.1 x active
      exact Finset.mem_image.mpr
        ⟨(p.val.2,t),Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,rfl,placed⟩,Finset.mem_univ _⟩,eq⟩
    have size := (Finset.card_le_card incl).trans Finset.card_image_le
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at size
    calc
      ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤
          (occupied.card:ℝ)*(slots:ℝ) := by exact_mod_cast size
      _ ≤ (B*8*((unionTags:ℝ)*9^n)*h₀^(-((n:ℝ)*2*par.β)))*(slots:ℝ) :=
        mul_le_mul_of_nonneg_right cellBound (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  have allSets (A : Set M) : (R.occupiedModes A).card ≤
      (W.occupiedModes (returnSourceRegion (fun c => tsupport (G.partition c)) cellWindow A)).card * slots := by
    refine registered_actual_primary_occupied_count (site:=site) (phase:=phase) (wave:=wave) (W:=W)
      G rfl (fun c => tsupport (G.partition c)) cellWindow alphabet R slots expand ?_ A
    intro s x hx
    obtain ⟨p,_,placed,⟨t,eq⟩,_⟩ := (one s).2.2.2.2.1 x hx
    exact ⟨p,placed,t,eq⟩
  have sameModes (A : Set M) : R.occupiedModes A ⊆
      W.occupiedModes (returnSourceRegion (fun c => tsupport (G.partition c)) cellWindow A) := by
    intro s hs
    obtain ⟨_,x,hx,live⟩ := Finset.mem_filter.mp hs
    obtain ⟨p,_,placed,_,old⟩ := (one s).2.2.2.2.1 x live
    obtain ⟨_,y,hy,active⟩ := Finset.mem_filter.mp old
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,Or.inr ⟨p.val.1,hy,x,hx,placed⟩,active⟩
  have sameLetters (A : Set M) : R.occupiedLetters A ⊆
      W.occupiedLetters (returnSourceRegion (fun c => tsupport (G.partition c)) cellWindow A) := by
    intro l hl
    obtain ⟨s,hs,key⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨s,sameModes A hs,key⟩
  have materialBody (s : Fin W.weight.count) : tsupport (F s) ∪ tsupport (H s) ⊆
      (site.chart (source s)).symm '' (src s).body := (one s).2.2.2.2.2.2
  have slotFields (s : Fin W.weight.count) := And.intro (one s).1 (one s).2.1
  have perSlot (s : Fin W.weight.count) := (one s).2.2.1
  have hit : ∀ s, ∀ x ∈ tsupport (F s) ∪ tsupport (H s), Nonempty Used := by
    intro s x liveAt
    obtain ⟨p,_⟩ := (one s).2.2.2.2.1 x liveAt
    exact ⟨p⟩
  have counted (x : M) : ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤
      (slots:ℝ)*B*8*(rate:ℝ)*h₀^(-(C₀*(par.β+par.η))) := by
    have bound := registered_fine_fiber_active_count (site:=site) (phase:=phase) (wave:=wave)
      G cover palette origins mesh idx distinct number F H x
      (fun s hs => by
        obtain ⟨p,placed,_,⟨t,eq⟩,_⟩ := (one s).2.2.2.2.1 x hs
        exact ⟨p,placed,t,eq⟩)
    rw [amount,loss] at bound
    exact bound
  have orders := (RegisteredHermiteBudget.fine_all_sources grade depth budget).2.2.1
  have gainPaid := registered_fine_primary_gain
    (n:=n) (M:=M) (L:=L) (h:=qFrame) (site:=site) (owner:=owner) (Host:=fun i => momentCore i)
    (radius:=radius) (tensor:=j₀) (metric:=met) (β:=par.β)
    rooms part order degree₀ J₁ scalar step v w within par.beta_pos.le spacing atoms gain upper
    fees M₀ M₀ lawBound sheetMass density
  have paidCount : cover.countRate = cost.primaryCount.coefficient := amount
  have clockEntry := entryQuote.1
  let pre := request.pre
  let magCap : ℝ≥0 := mass * intensity
  let fixed₁ := (magCap:ℝ) * (B * |positionPrice|)
  let bill₁ := (magCap:ℝ) * (B * price)
  let order₁ := quarticFeedbackOrder grade (nativeGridFeedbackDepth n stage)
  let signal₁ := (2:ℝ)^(order₁+1) * materialNativeAmplitudePrice atlas geometry (order₁+1) *
    ((groundParameterMenu n floor freq lower).positionPrice (order₁+1):ℝ)
  let shape₁ := (registeredReturnTariff order₁ signal₁ freq (Kright/α)).toNNReal
  have sample : Used → 0 < shape₁ :=
    registered_fine_shape_of_used
      (site:=site) (phase:=phase) (wave:=wave) (U:=W) (owner:=owner)
      (tensor:=j₀) (met:=met) (h:=qFrame) (Host:=fun i => momentCore i) (radius:=radius)
      (degree:=degree) (slots:=slots) geometry same windows rooms part w bumps cut
      floor freq lower early Kright α high kpos hα order₁
      G cover layout (fun _ => rfl) origins mesh idx body masks step number read
      arity selected (packets 0)
  have slotGain (s : Fin W.weight.count) :
      0 ≤ mag s ∧ mag s ≤ h₀^((n:ℝ)*par.β/2)*(magCap:ℝ) ∧ mag s ≤ (magCap:ℝ) :=
    gainPaid.2.2 fresh s
  have scaled (s : Fin W.weight.count) :
      ∃ (a : ℝ) (f g : M → Y), 0 ≤ a ∧ a ≤ ((mass*intensity:ℝ≥0):ℝ) ∧
        F s = a • f ∧ H s = a • g := by
    let i := (enum s).1.1
    let l := (enum s).1.2
    let θ := (atoms i l).point (enum s).2.2
    exact ⟨mag s,(raw i l).realPosition θ,(raw i l).imagPosition θ,
      (slotGain s).1,(slotGain s).2.2,slotFields s⟩
  have fit (s : Fin W.weight.count) : |mag s| ≤ (magCap:ℝ) := by
    rw [abs_of_nonneg (slotGain s).1]
    exact (slotGain s).2.2
  have rows : RegisteredFineReplacementRows site phase wave W source F H
      R.weight.realSmooth full v bill₁ := by
    unfold RegisteredFineReplacementRows
    intro observed s e f
    refine ⟨(one s).2.2.2.1,?_⟩
    intro k hk
    have jets := (one s).2.2.2.2.2.1 k hk
    have increase : |mag s|*(B*price) ≤ bill₁ :=
      mul_le_mul_of_nonneg_right (fit s) (mul_nonneg mult nonneg)
    exact ⟨jets.1.increase increase,jets.2.increase increase⟩
  have bound : bill₁ ≤ fixed₁*h₀^(-par.η) := by
    apply le_of_eq
    change (magCap:ℝ)*(B*(|positionPrice|*h₀^(-par.η))) =
      (magCap:ℝ)*(B*|positionPrice|)*h₀^(-par.η)
    simp only [mul_assoc]
  have measured (x : M) :
      ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤
        (slots:ℝ)*B*8*(cover.countRate:ℝ)*h₀^(-(C₀*(par.β+par.η))) := by
    rw [amount]
    exact counted x
  have readyWindow := registered_fine_ready_window
    (I:=↥part.labels) (angle:=fun i => (rooms i.val).packet.commonBody)
    (law:=fun i => (part.gaussian rooms order i).law₀)
    (points:=fun i => Fintype.card (part.chargedGridIndex rooms i step))
    (J:=J) (bill:=bill₁) (Cut:=Cut)
    geometry par grade tags slots dim pow₀ seed pre mass intensity shape₁ freq.toNNReal fixed₁
    site phase wave same windows clockEntry atoms fresh revised cover paidCount source
    rows bound orders measured G hit sample scaled
  have weighted := registered_fine_weighted_joint
    (C₀:=C₀) (β:=par.β) (η:=par.η) (spatial:=h₀^((n:ℝ)*par.β/2))
    site F H R.weight.realSmooth (fun s => (perSlot s).1) J err mag rate slots magCap slotGain
  have joint (ticket₁ : (magCap:ℝ)*B*((slots:ℝ)*B*8*(rate:ℝ)*h₀^(-(C₀*(par.β+par.η)))) ≤ count) :=
    (weighted ticket₁ counted (fun s => (perSlot s).2)).2
  have tableEq : registeredFineReplace W Finset.univ F H R.weight.realSmooth = R :=
    registered_fine_realized_eq
      (I:=↥part.labels) (angle:=fun i => (rooms i.val).packet.commonBody)
      (law:=fun i => (part.gaussian rooms order i).law₀)
      (points:=fun i => Fintype.card (part.chargedGridIndex rooms i step))
      atoms fresh revised v
  have bn : 0 ≤ B := by unfold B registeredClosedMultiplicity; positivity
  have cn : 0 ≤ (slots:ℝ)*B*8*(rate:ℝ)*h₀^(-(C₀*(par.β+par.η))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) bn)
      (by norm_num)) rate.property) (Real.rpow_nonneg site.positive.le _)
  have budgets := (registered_fine_weighted_gain (M₀:=magCap)
    (spatial:=h₀^((n:ℝ)*par.β/2)) mag bn cn entryQuote.2 slotGain).2
  refine ⟨?_,spatialCount,allSets,materialBody,sameLetters⟩
  refine ⟨fun s => ⟨slotGain s,slotFields s⟩,perSlot,budgets,hit,?_⟩
  intro bill
  refine ⟨tableEq,rows,counted,joint entryQuote.2,?_,readyWindow⟩
  have gradeFit : grade+3 ≤ J := Nat.add_le_add_right (quarticFeedbackBase_ge grade depth 0) 3
  exact registered_weighted_primary (site:=site) R rfl J mag count
    ((slots:ℝ)*B*8*(rate:ℝ)*h₀^(-(C₀*(par.β+par.η)))) (Real.rpow_pos_of_pos site.positive _)
    counted budgets (fun i => (perSlot i).2) (joint entryQuote.2) phase wave grade gradeFit

#print axioms OriginalTerminalTemplates.registered_fine_angular_live_billed

end RegisteredFineUnionContributions
end RegisteredFineUnionFields
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
