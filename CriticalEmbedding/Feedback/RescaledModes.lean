import CriticalEmbedding.Feedback.JoinedReference

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M

local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

private theorem registered_rescaled_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : M → V) (r : ℝ) : tsupport (fun x => r • f x) ⊆ tsupport f := by
  apply closure_mono
  intro x hx h
  change f x = 0 at h
  exact hx (by change r • f x = 0; rw [h,smul_zero])

private theorem registered_rescaled_support_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : M → V) {r : ℝ} (hr : r ≠ 0) : tsupport (fun x => r • f x) = tsupport f := by
  apply Subset.antisymm (registered_rescaled_support f r)
  apply closure_mono
  intro x hx
  change f x ≠ 0 at hx
  change r • f x ≠ 0
  intro h
  apply hx
  calc
    f x = r⁻¹ • (r • f x) := by rw [smul_smul,inv_mul_cancel₀ hr,one_smul]
    _ = 0 := by rw [h,smul_zero]

theorem MixedPhysicalWeight.rescaledModes_support (U : Weight) (b : Fin U.weight.count → ℝ)
    (l : Fin U.weight.count) :
    tsupport ((U.rescaledModes b).weight.realField l) ∪ tsupport ((U.rescaledModes b).weight.imagField l) ⊆
    tsupport (U.weight.realField l) ∪ tsupport (U.weight.imagField l) :=
  Set.union_subset_union (registered_rescaled_support (U.weight.realField l) (b l))
    (registered_rescaled_support (U.weight.imagField l) (b l))

theorem MixedPhysicalWeight.rescaledModes_support_eq (U : Weight) (b : Fin U.weight.count → ℝ)
    (l : Fin U.weight.count) (hb : b l ≠ 0) :
    tsupport ((U.rescaledModes b).weight.realField l) = tsupport (U.weight.realField l) ∧
    tsupport ((U.rescaledModes b).weight.imagField l) = tsupport (U.weight.imagField l) :=
  ⟨registered_rescaled_support_eq (U.weight.realField l) hb,registered_rescaled_support_eq (U.weight.imagField l) hb⟩

theorem MixedPhysicalWeight.rescaledModes_occupiedModes (U : Weight) (b : Fin U.weight.count → ℝ)
    (hb : ∀ l, b l ≠ 0) (B : Set M) :
    (U.rescaledModes b).occupiedModes B = U.occupiedModes B := by
  ext l
  obtain ⟨re,im⟩ := U.rescaledModes_support_eq b l (hb l)
  simp only [occupiedModes,Finset.mem_filter,re,im]

theorem MixedPhysicalWeight.rescaledModes_occupiedLetters (U : Weight) (b : Fin U.weight.count → ℝ)
    (hb : ∀ l, b l ≠ 0) (B : Set M) :
    (U.rescaledModes b).occupiedLetters B = U.occupiedLetters B := by
  unfold occupiedLetters
  rw [U.rescaledModes_occupiedModes b hb B] <;> rfl

variable {L : MixedPhysicalSite κ «ι» n M} {U : MixedPhysicalWeight κ n M}

/-- Keep the actual source, bodies, primary keys and the old cardinality
proof. Even a vanishing scalar does not require moving a slot. -/
def MixedPrimaryCover.rescaledModes (P : MixedPrimaryCover L U) (b : Fin U.weight.count → ℝ) :
    MixedPrimaryCover L (U.rescaledModes b) where
  source := P.source
  body := P.body
  primary := P.primary
  closed := P.closed
  realBody l := (registered_rescaled_support (U.weight.realField l) (b l)).trans (P.realBody l)
  imagBody l := (registered_rescaled_support (U.weight.imagField l) (b l)).trans (P.imagBody l)
  label := P.label
  countRate := P.countRate
  loss := P.loss
  count := P.count

theorem MixedPrimaryCover.rescaledModes_palette (P : MixedPrimaryCover L U) (b : Fin U.weight.count → ℝ)
    (o : «ι») (O : Set X) :
    fourierCellPrimaryPalette L (U.rescaledModes b) (P.rescaledModes b) o O =
      fourierCellPrimaryPalette L U P o O := rfl

theorem MixedPhysicalWeight.rescaledModes_operators (W : Weight) (b : Fin W.weight.count → ℝ)
    (smooth : ∀ l, ContMDiff IM IY ∞ (W.weight.imagField l))
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z : X)
    (l : Fin W.weight.count) :
    let R := W.rescaledModes b
    let T := WeightCarrierTable.integer W.weight W.label φ wave
    let S := WeightCarrierTable.integer R.weight R.label φ wave
    fullIntegerVelocityOperators S e z (some l) = b l • fullIntegerVelocityOperators T e z (some l) := by
  intro R T S
  have act (u : X) := (fullIntegerVelocityOperators_apply S e z u (some l)).trans
    ((W.rescaledModes_slot b smooth φ wave e z u l).trans
      (congrArg (fun v => b l • v) (fullIntegerVelocityOperators_apply T e z u (some l)).symm))
  exact Prod.ext (ContinuousLinearMap.ext fun u => congrArg Prod.fst (act u))
    (ContinuousLinearMap.ext fun u => congrArg Prod.snd (act u))

theorem FullVelocityJetTable.rescaledModes {W : Weight}
    (b : Fin W.weight.count → ℝ) (hb : ∀ l, |b l| ≤ 1)
    (smooth : ∀ l, ContMDiff IM IY ∞ (W.weight.imagField l))
    {φ : κ → X → ℝ} {wave : κ → ℝ} {e : OpenPartialHomeomorph M X}
    {N : ℕ} {v : {t:ℝ // 0<t}} {O Z : Set X} {cost : Option (Fin W.weight.count) → ℝ}
    (op : IsOpen O) (inside : Z ⊆ O)
    (paid : FullVelocityJetTable (WeightCarrierTable.integer W.weight W.label φ wave) e N v O Z cost) :
    let R := W.rescaledModes b
    FullVelocityJetTable (WeightCarrierTable.integer R.weight R.label φ wave) e N v O Z cost := by
  intro R l
  cases l with
  | none =>
    have off (z : X) : actualVelocity (I:=IM) (0:M→Y) (e.symm z) = 0 := by
      unfold actualVelocity
      simp [Pi.zero_def,mfderiv_const]
    have vanish (z : X) :
        fullIntegerVelocityOperators (WeightCarrierTable.integer R.weight R.label φ wave) e z none = 0 := by
      simp [fullIntegerVelocityOperators,weightRealSlot,weightImagSlot,R,
        MixedPhysicalWeight.rescaledModes,off]
    have zero := (ForcingJet.zero (V:=X →L[ℝ] Y) (N:=N) (ell:=v) (U:=O) (Z:=Z)).increase
      (paid none).1.budget.2.1
    exact ⟨ForcingJet.congr op inside zero (fun y _ => congrArg Prod.fst (vanish y)),
      ForcingJet.congr op inside zero (fun y _ => congrArg Prod.snd (vanish y))⟩
  | some k =>
    have scale := mul_le_of_le_one_left (paid (some k)).1.budget.2.1 (hb k)
    have eq (y : X) := W.rescaledModes_operators b smooth φ wave e y k
    exact ⟨ForcingJet.congr op inside ((ForcingJet.scale op inside (b k) (paid (some k)).1).increase scale)
        (fun y _ => congrArg Prod.fst (eq y)),
      ForcingJet.congr op inside ((ForcingJet.scale op inside (b k) (paid (some k)).2).increase scale)
        (fun y _ => congrArg Prod.snd (eq y))⟩

theorem MixedPhysicalSite.observedVelocityWindow_rescaledModes
    (b : Fin U.weight.count → ℝ) (hb : ∀ l, |b l| ≤ 1)
    (smooth : ∀ l, ContMDiff IM IY ∞ (U.weight.imagField l))
    {o : «ι»} {N : ℕ} {v : {t:ℝ // 0<t}} {price : ForcingSeedRate} {τ : ℝ} {prior : ℕ} {z : X}
    (paid : L.observedVelocityWindow U o N v price τ prior z) :
    L.observedVelocityWindow (U.rescaledModes b) o N v price τ prior z := by
  obtain ⟨O,fees,op,hit,target,table,bill⟩ := paid
  exact ⟨O,fees,op,hit,target,FullVelocityJetTable.rescaledModes (W:=U) b hb smooth op
    (Set.singleton_subset_iff.mpr hit) table,bill⟩

#print axioms MixedPrimaryCover.rescaledModes
#print axioms MixedPhysicalWeight.rescaledModes_occupiedModes
#print axioms MixedPhysicalWeight.rescaledModes_occupiedLetters
#print axioms FullVelocityJetTable.rescaledModes
#print axioms MixedPhysicalSite.observedVelocityWindow_rescaledModes
end CriticalEmbedding.Convergence
end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredScaledRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M


local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)

section JoinedReferenceReading
open SignedPencils SignedPencils.P03 SignedPencils.P04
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
variable (fullBank : cbk.Anchors δ₁ δpos δsmall)


set_option maxHeartbeats 38000000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 18000



/-- The elected nodes, owner comparison, original diagonal and the paid grid
are retained. Selection of forcing rows is performed on the scaled fields,
so no equality of the two nonlinear forcing spectra is needed. -/
theorem registered_joined_reference_rescaled [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (quad : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ powerOrder dᵥ : ℕ, 0 < powerOrder ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(powerOrder:ℝ))) (1/(4*(n:ℝ)))
    ∃ exponentPos : 0 < exponent, ∃ single pair : ℝ≥0,
    let power : Pos := ⟨exponent,exponentPos⟩
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩ = inverseBound →
      ∀ (owner : M → L)
    (Rᵣ : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) (r*site.amplitude^par.β) p)
    (Eᵣ : ReachedGaussianPartition Rᵣ)
    (trace : ∀ p, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (Rᵣ p) true)
    (order p N grade J degree slots:ℕ) (C₀:ℝ)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (widthEq:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (wide:∀i:↥Eᵣ.labels,16*(w:ℝ)≤Eᵣ.width i.val)
    (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds (r*site.amplitude^par.β) rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (widths : ∀p,Eᵣ.width p≤16*(w:ℝ))
    (reserve : ℝ≥0) (reservePos : 0<reserve)
    (arityBound : ∀i j, arity i j≤arityCap)
    (strata : ∀i, RadialMomentStrata (arity i) degree slots reserve)
    (A δ₀ fee : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ₀) (feeNN : 0 ≤ fee) (vNN : 0 ≤ value)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ₀ A)
    (hJ : 1 ≤ N)
    (joint : ∀ i : ↥Eᵣ.labels, ∀ T ⊆ (Rᵣ i.val).packet.window,
      (Rᵣ i.val).packet.JointCoefficientPrice N w T fee)
    (det : Fin 3 → Pos) (pre : ℝ)
    {spectral detPrice : Pos}
    (funded : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (siteFine : site.exponent = blockExponent stage + 2*par.β)
    (charted : ∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (chart a))
    (covering : ∀ a, originalCutoffBody site.atlas chart a ⊆ interior (site.window a))
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥Eᵣ.labels,(Eᵣ.gaussian Rᵣ order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥Eᵣ.labels) a,((Rᵣ i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥Eᵣ.labels) a j, j≤p→WeightedJetBound (J-j) w (Eᵣ.equation Rᵣ i).domain
      (fun z=>(w:ℝ)^j • (Eᵣ.sharedTargets Rᵣ order C₀ j).densityRead Rᵣ Eᵣ order j C₀ i a z) (fees j).2),
    let cap := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let depth := nativeGridFeedbackDepth n stage
    let Hmax := quarticFeedbackOrder grade depth
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(Hmax+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (Hmax+1)*
      ((groundParameterMenu n rate value positive).positionPrice (Hmax+1):ℝ)
    let windows : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let cost := registeredFirstMovement (registeredPhysicalAtoms windows stage grade
      (registeredCoarseCount n cap M L sheets) slots det dᵥ power pre mass material tariff.toNNReal value.toNNReal)
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let price := chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let bill := fee*price + value*price^3
    let priceOne : 1 ≤ price := (compact_material_native_transition_price site.atlas.chart
      site.atlas.smoothChart site.window (fun k => (site.closed k).isCompact) site.inside 2).choose_spec.1.trans
        (le_max_right _ _)
    let priceNN := zero_le_one.trans priceOne
    let billNN : 0 ≤ bill := add_nonneg (mul_nonneg feeNN priceNN) (mul_nonneg vNN (pow_nonneg priceNN 3))
    let entry := (registered_wide_word_entry par A δ₀ site.atlas.radius bill hA hδ
      site.atlas.radius_pos billNN).2.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let C₁ := A*factor
    let e := blockExponent stage
    let h₀ := site.amplitude
    let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let halo := span*h₀^(e/2-par.β)
    let big := factor*Real.sqrt (h₀^e)
    let d:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let center:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>owner a.2.1.val) center
      (fun a:Key=>(Rᵣ a.2.1.val).packet.window) halo
    let own := fun a : Key => owner a.2.1.val
    let ref := fun (a k : Key) => site.chart (own k) ((site.chart (own a)).symm (center a))
    let baseRadius := ((n:ℝ)+1)*Real.sqrt (h₀^e)
    let sheet := fun a : Key => (trace a.2.1.val).registered_sheet (anchors:=fullBank) a.2.2.1.1
    let ratio := fun a : Key => (Rᵣ a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
      (Rᵣ a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (Rᵣ a.2.1.val).packet.sheet
        (Rᵣ a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
    let clusterCap := ⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
      (2*(halo/(step t:ℝ))+5)^n⌉₊
    let cost₁ := (single:ℝ)*h₀^(par.η-par.β)
    let cost₂ := (pair:ℝ)*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)
    1 ≤ price ∧ 0 < entry ∧ entry ≤ 1 ∧ (h₀ ≤ entry →
    Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
      ((4*(Fintype.card (Option (Fin 4→Fin 3))*clusterCap^4):ℕ)+1:ℝ) < 1 →
    0 ≤ halo ∧ halo ≤ (w:ℝ) ∧ ∃ large : Pos, (large:ℝ) = big ∧
    (site.scale:ℝ)*(A*(2*baseRadius)+2*baseRadius) ≤ δ₀ ∧
    2*materialGridRadius n large ≤ site.atlas.radius ∧
    (site.scale:ℝ)*((2*(n+1:ℝ))*(large:ℝ)) ≤ δ₀ ∧ A*((2*(n+1:ℝ))*(large:ℝ)) ≤ 4*(w:ℝ) ∧
    ∃ coord : Key → Key → StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
    let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ Model)
    let chartRead := fun a k => if a=k then idv else
      if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ price then coord a k else idv
    let rf := fun a k => if ref a k ∈ (Rᵣ k.2.1.val).packet.window then
      fun t : radialMomentBody (arity k.2.1) =>
        chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
      else fun _ => 0
    ∃ packets:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
      let sampled := fun a:Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      (∀ a, a ∈ zone a → sampled a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
      ∀ (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
      let index:=fun (t:Fin 2) (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm
      let atoms:=fun t i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets t ⟨i,index t i l⟩)
      let prim:=fun t i=>Eᵣ.chargedGridPrimary Rᵣ order p C₀ par (band t) i (d t) (step t)
      let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
      let lay:=fun t:Fin 2=>Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))),
        Fin 1×Fin slots
      let room:=fun (t:Fin 2) (l:Fin (U t).weight.count)=>((Fintype.equivFin (lay t)).symm l).1.1
      let ticket:=fun a:Key=>Fintype.equivFin (lay a.1)
        ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩
      let geometry := fun t => Eᵣ.chargedGridPhaseData Rᵣ order (step t) (d t) (atoms t)
      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      let reach := fun t : Fin 2 => Real.sqrt (n:ℝ)*((d t:ℝ)*(2/h₀^par.β))

      let W₀ := registered_band_weight U
      let mult := fun _ : Fin W₀.weight.count => Real.sqrt (1/2:ℝ)
      let W := W₀.rescaledModes mult
      let I := Σ t : Fin 2, Fin (U t).weight.count
      let decode : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
      let picked := fun l : Fin W.weight.count => geometry (decode l).1 (decode l).2
      let rooms := fun l : Fin W.weight.count => room (decode l).1 (decode l).2
      let fine := fun l : Fin W.weight.count => decide (x (decode l).1 ≠ e)
      let waves := chargedWavelengthRegister (fun l => if fine l then h₀^(e+2*par.β) else h₀^e) later

      W₀.weight.field = (U 0).weight.field + (U 1).weight.field ∧
      W₀.weight.mean = 0 ∧
      (∀ l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (W₀.weight.imagField l)) ∧
      (∀ l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (W.weight.imagField l)) ∧
      W.weight.mean = 0 ∧
      (∀ l, W.label l = Finsupp.single (Sum.inl l.val) 1) ∧
      (∀ l, W.weight.wavelength l = waves (Sum.inl l.val) ∧
        waves (Sum.inl l.val) = site.amplitude^(x (decode l).1)) ∧
      ∃ number : Key ≃ Fin W.weight.count,
        (∀ a, decode (number a) = ⟨a.1,ticket a⟩) ∧
      ∃ src : Fin W.weight.count → FixedGaussianMaterial site,
        let phase := chargedPhaseRegister src other
        let installed := site.withMaterialPhases phase waves
        (∀ (φ : Letter → Model → ℝ) (waves:Letter→ℝ) (e:OpenPartialHomeomorph M Model) (z u v:Model),
          W₀.observedGram W₀ φ waves e z u v = ∑ t, ∑ i, ∑ l, (atoms t i l).diagonal (prim t i l) e z u v) ∧
        (∀ j : Fin 3,
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          installed.observedVelocityWindow W o (quarticFeedbackSourceOrder grade depth j) v cost.primary (par.β+par.η) 0 z) ∧
        ∃ cover : MixedPrimaryCover installed W,
          Eᵣ.ChargedBufferedLayout Rᵣ cover src picked rooms ∧
          (∀ l, tsupport (W.weight.realField l) ∪ tsupport (W.weight.imagField l) ⊆
            tsupport (Eᵣ.amplitude Rᵣ (rooms l))) ∧
        (∀ l, ‖(picked l).2.2‖ ≤ value) ∧
        (∀ a : Key, rooms (number a) = a.2.1 ∧ (src (number a)).center = center a ∧
          cover.body (number a) ⊆ Metric.closedBall (center a) (reach a.1) ∧
          center a ∈ Metric.closedBall (Rᵣ a.2.1.val).center (Eᵣ.width a.2.1.val) ∧
          (picked (number a)).1 = own a) ∧
          cover.countRate = cost.primaryCount.coefficient ∧
          (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
          (b:ℝ) ≤ 1 ∧
          (∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
            Real.sqrt (site.amplitude^y) ≤ b) ∧
          ∀ o : L → X, ∃ box : Finset (Fin n → ℤ),
          ∃ enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
            gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box,
          let cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
          let part := physicalGridPartition site.atlas site.center site.scale o b box enough
          let origin := fun c : ↥cuts ↦ c.val.1
          let idx := fun c : ↥cuts ↦ c.val.2
          let room := fun c : ↥cuts ↦ tsupport (part c)
          let window := fun c : ↥cuts ↦ (site.chart (origin c)).symm ''
            (nativeGridPaletteWindow site o b (origin c) (idx c) ∪
              Metric.closedBall (nativeGridCenter (o (origin c)) b (idx c)) (materialGridRadius n b))
          ∃ inside : ∀ c, tsupport (part c) ⊆ (installed.chart (origin c)).source,
            (∀ c, room c ⊆ window c) ∧
            (∀ c, ∀ p ∈ room c, ∀ y ∈ window c, RegisteredMeshLeg site ((2*((n:ℝ)+1))*(b:ℝ)) p y) ∧
            (∀ c,
              let B := returnSourceRegion room window (returnSourceRegion room window (room c))
              ∃ K : ℕ, (K:ℝ) ≤ (cost.primaryCount.coefficient:ℝ)*
                  site.amplitude^(-((cost.primaryCount.loss:ℝ)*(par.β+par.η))) ∧
                (W.occupiedModes B).card ≤ K ∧ (W.occupiedLetters B).card ≤ K) ∧
            ∀ (V Z : Weight) (i : Fin 3)
              (two : 1 ≤ i.val → V.hasLetterOrder 2) (three : 2 ≤ i.val → Z.hasLetterOrder 3),
              let G := RegisteredGridSpectrum.on_rooms installed W V Z i cover.hasLetterOrder two three origin part inside
              (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card L * 2^n) ∧
              (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o b (G.origin c) (idx c)) ∧
              (∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o b (G.origin c) (idx c)) ∧
              (∀ c, G.palette c = occupiedFeedbackPalette W V Z i (room c)) ∧
              (∀ (v : Fin G.count → ℝ) (mean : QuarticMeanField n M)
                  (modes : Fin G.count → QuarticModeField n M),
                (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
                  let c := mixedGridCell G.labels a
                  RegisteredCutoffMode (installed.chart (origin c))
                    (nativeGridCenter (o (origin c)) b (idx c)) (materialGridRadius n b) (modes a)) →
                (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
                  tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
                    room (mixedGridCell G.labels a)) →
                let out : Weight := ⟨QuarticWeight.fromComponents v mean modes,mixedGridLabel G.labels⟩
                out.hasLetterOrder (i.val+2) ∧
                out.carriedByRooms window (fun c => occupiedFeedbackPalette W V Z i (room c))) ∧
              ((1 ≤ i.val → V.carriedByRooms window (fun c ↦ W.occupiedLetters (room c))) →
               (2 ≤ i.val → Z.carriedByRooms window (fun c ↦ W.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
               RegisteredGridSpectrum.roomPaletteBound site phase waves G cover ∧
               ∀ a : Fin G.count,
                 let c := mixedGridCell G.labels a
                 let word := mixedGridLabel G.labels a
                 let z := nativeGridCenter (o (origin c)) b (idx c)
                 let shifted := fun _ : L => z
                 let zero := fun _ : Fin n => (0:ℤ)
                 let O := nativeGridPaletteWindow installed shifted large (origin c) zero
                 nativeGridCenter (shifted (origin c)) large zero = z ∧
                 (physicalGridSourceBody site.atlas site.center site.scale shifted large (origin c) zero).Nonempty ∧
                 word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed W cover (origin c) O) (i.val+2) ∧
                 (∀ l : Fin W.weight.count, Sum.inl l.val ∈ word.support →
                   ∃ y ∈ O, (site.chart (origin c)).symm y ∈
                     (site.chart (cover.source l)).symm '' cover.body l) ∧
                 (∀ k : Key, Sum.inl (number k).val ∈ word.support →
                    draw k ∉ spectralFailure (ratio k) (h₀^par.η)) ∧
                 (2 ≤ word.support.card →
                  let J₀ := fun a => fderiv ℝ (((site.chart (own a)):M→Model) ∘
                    ((site.chart (origin c)).symm:Model→M)) z
                  let ξ := chargedObservedFrequency site.chart picked other (site.chart (origin c)) z
                  let key := fun k : Key => (Sum.inl (number k).val : ℕ⊕ℕ)
                  let hit := fun k : Key => ∃ y ∈ O, (site.chart (origin c)).symm y ∈
                    (site.chart (cover.source (number k))).symm '' cover.body (number k)
                  let wave := fun t : Bool => if t then h₀^(e+2*par.β) else h₀^e
                  let y := if ∃ l ∈ word.support, chargedBandAt fine l = true then e+2*par.β else e
                  ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Key,
                    (some sg,letters) ∈ registeredClusterTests zone ∧
                    let u := quarticOccurrenceWord sg letters
                    let fast := decide (∃ k ∈ u.support, fine (number k) = true)
                    u.support.image key = word.support ∧ (∀ k ∈ u.support, hit k) ∧
                    wave fast = h₀^y ∧
                    ∃ a ∈ u.support,
                      let reference := ∑ k ∈ u.support,
                        ((u k:ℝ)*(wave fast/wave (fine (number k)))) • rf a k (draw k)
                      let actual := ∑ l ∈ word.support, ((word l:ℝ)*(h₀^y/waves l)) • ξ l
                      ‖reference.comp (J₀ a) - actual‖ ≤ h₀^par.detLoss ∧
                      ∃ visible : center a ∈ (Rᵣ a.2.1.val).packet.window,
                        let frame := (Rᵣ a.2.1.val).packet.actualKernelCoordinates (center a) visible
                        gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis
                          ((Rᵣ a.2.1.val).normal.row (center a)) frame reference).det|))) := by
  classical
  obtain ⟨ε₀,thinPos,powerOrder,dᵥ,orderPos,dimPos,positiveExponent,single,pair,elect⟩ :=
    fullBank.exists_charged_mixed_grid_packets_full dual basis quad pivots spatial sheets arityCap
      inverseBound gain boundOne gainNN
  refine ⟨ε₀,thinPos,powerOrder,dᵥ,orderPos,dimPos,?_⟩
  intro exponent
  refine ⟨positiveExponent,single,pair,?_⟩
  intro power stage par site thin priceEq owner Rᵣ Eᵣ trace order p N grade J degree slots C₀ x band step spacing w
    widthEq bumps wide sheetBound cut rate value positive early admitted arity selected widths reserve
    reservePos arityBound strata A δ₀ fee hA hδ feeNN vNN compare hJ joint det pre spectral detPrice
    funded siteFine charted covering fees μcap sheetCap lawBound sheetMass paid
  intro cap depth Hmax mass material tariff windows cost b
  intro price bill priceOne priceNN billNN entry factor C₁ e h₀ span halo big d Sites Key center zone own ref baseRadius sheet
  intro ratio clusterCap cost₁ cost₂
  have carried (o : L) : tsupport (site.atlas.part o) ⊆ site.window o :=
    (registered_part_carried site.atlas chart charted o).trans ((covering o).trans interior_subset)
  have eight (i : ↥Eᵣ.labels) : 8*(w:ℝ) ≤ Eᵣ.width i.val := by
    linarith only [wide i,w.property]
  have within (t:Fin 2) :=
    (registered_paid_palette_scale site par pos funded w widthEq).2.2 (x t) (band t)
  obtain ⟨one,posEntry,entryOne,all⟩ := registered_joined_radial_window (fullBank:=fullBank)
    Rᵣ Eᵣ trace order p N sheets degree slots C₀ par x band step spacing w widthEq within bumps eight
    site.smallScale sheetBound cut rate value positive early admitted arity selected A δ₀ fee hA hδ feeNN vNN
    compare carried hJ joint
  refine ⟨one,posEntry,entryOne,?_⟩
  intro low dependency
  obtain ⟨hp,hw,large,largeEq,path,fits,collar,mesh,coord,read⟩ := all low
  refine ⟨hp,hw,large,largeEq,path,fits,collar,mesh,coord,?_⟩
  intro idv chartRead rf
  let tag := fun a : Key => decide (x a.1 ≠ e)
  have selectedPackets := elect stage par (site:=site) thin owner Rᵣ Eᵣ trace w bumps widths step
    degree slots reserve reservePos sheetBound arity selected arityBound strata halo hp hw dependency coord tag
  change price = inverseBound at priceEq
  rw [← priceEq] at selectedPackets
  obtain ⟨packets,ordinary,passed⟩ := selectedPackets
  refine ⟨packets,?_⟩
  intro sampled
  refine ⟨ordinary,?_⟩
  intro other later index atoms prim U lay room ticket geometry draw reach W₀ mult W I decode picked rooms fine waves
  obtain ⟨sum,named,_,number,encoded,src,old,amount,loss,layout,frequency,nodes,comparisonRows⟩ :=
    read packets other later
  have angleBound (t:Fin 2) (i:↥Eᵣ.labels)
      (l:Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))) : (atoms t i l).count ≤ slots := le_rfl
  obtain ⟨_,waveEq,_,transfer⟩ := Eᵣ.registered_joined_native_palette Rᵣ order p grade J sheets slots C₀ par
    pos det dᵥ power pre x band step spacing w bumps sheetBound cut rate value positive early admitted
    atoms angleBound other later funded widthEq wide siteFine chart charted covering fees μcap sheetCap
    lawBound sheetMass paid

  have regular (t : Fin 2) (l : Fin (U t).weight.count) :
      ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l) := by
    let a := (Fintype.equivFin (lay t)).symm l
    exact ((atoms t a.1.1 a.1.2).positions (prim t a.1.1 a.1.2)).imagSmooth a.2.2
  have smooth (l : Fin W₀.weight.count) :
      ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (W₀.weight.imagField l) :=
    regular (decode l).1 (decode l).2
  have zeroMean : W₀.weight.mean = 0 := by
    have hzero (t : Fin 2) : (U t).weight.mean = 0 := rfl
    change (U 0).weight.mean + (U 1).weight.mean = 0
    rw [hzero,hzero,add_zero]
  have scaled (l : Fin W.weight.count) : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (W.weight.imagField l) :=
    contMDiff_const_rescale _ (smooth l) (mult l)
  have nonzero (l : Fin W₀.weight.count) : mult l ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<1/2)).ne'
  have smallScale (l : Fin W₀.weight.count) : |mult l| ≤ 1 := by
    change |Real.sqrt (1/2:ℝ)| ≤ 1
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).mpr ⟨zero_le_one,by norm_num⟩
  have occ (B : Set M) : W.occupiedLetters B = W₀.occupiedLetters B :=
    W₀.rescaledModes_occupiedLetters mult nonzero B
  refine ⟨sum,zeroMean,smooth,scaled,rfl,named,waveEq,number,encoded,src,?_⟩
  intro phase installed
  obtain ⟨diagonal,velocity,oldCover,buffer,live,srcEq,bodyOld,_,rateEq,paidLoss,small,covered,grid⟩ :=
    transfer src old amount loss layout
  let cover : MixedPrimaryCover installed W := oldCover.rescaledModes mult
  have sourceEq : cover.source = old.source := srcEq
  have bodyEq : cover.body = old.body := bodyOld
  refine ⟨diagonal,?_,cover,buffer,?_,frequency,?_,rateEq,paidLoss,small,covered,?_⟩
  · intro j y kind o z hz v
    exact MixedPhysicalSite.observedVelocityWindow_rescaledModes (L:=installed) (U:=W₀)
      mult smallScale smooth (velocity j y kind o z hz)
  · intro l
    exact (W₀.rescaledModes_support mult l).trans (live l)
  · intro a
    rw [bodyEq]
    exact nodes a
  intro o
  obtain ⟨box,enough,rest⟩ := grid o
  refine ⟨box,enough,?_⟩
  intro cuts part origin idx cells window
  obtain ⟨inside,sub,stages⟩ := rest
  have leg (c:↥cuts) (p:M) (hp:p∈cells c) :
      ∀ y ∈ window c, RegisteredMeshLeg site ((2*((n:ℝ)+1))*(b:ℝ)) p y :=
    registered_harmonic_grid_leg site carried o b (origin c) (idx c) funded.2.2.2.1 ⟨p,hp⟩ p (sub c hp)
  refine ⟨inside,sub,leg,?_,?_⟩

  · intro c B
    have modes : W.occupiedModes B = W₀.occupiedModes B := W₀.rescaledModes_occupiedModes mult nonzero B
    rw [modes,occ B]
    exact Eᵣ.registered_joined_two_returns Rᵣ order p sheets slots C₀ par x band step spacing w bumps
      sheetBound admitted atoms angleBound pos dᵥ power funded widthEq wide siteFine cells window window
      (fun c p hp y hy => leg c p hp y (sub c hy)) leg leg c
  intro V Z i two three G
  obtain ⟨overlap,_,_,oldAlphabet,_,charge⟩ := stages V Z i two three
  let G₀ := RegisteredGridSpectrum.on_rooms installed W₀ V Z i oldCover.hasLetterOrder two three origin part inside
  have pal := RegisteredGridSpectrum.on_rooms_spec installed W V Z i cover.hasLetterOrder two three origin part inside
  have alphabet (c : ↥cuts) : G.palette c = occupiedFeedbackPalette W V Z i (cells c) := (pal.2.2 c).2
  have domain (c : ↥cuts) :
      G.body c = physicalGridSourceBody site.atlas site.center site.scale o b (G.origin c) (idx c) := rfl
  refine ⟨overlap,domain,fun _ => rfl,alphabet,?_,?_⟩
  · intro v mean modes single mixed out
    have placed := registered_split_mode_windows installed G o b idx funded.2.2.2.1
      (fun c _ hx => (domain c) ▸ hx) modes single mixed
    exact ⟨G.hasLetterOrder v mean modes,G.output_carried v mean modes window
      (fun c => occupiedFeedbackPalette W V Z i (cells c)) (fun c => fun _ hx => (alphabet c) ▸ hx) placed.2.1⟩

  intro second third
  have second₀ : 1 ≤ i.val → V.carriedByRooms window (fun c => W₀.occupiedLetters (cells c)) := by
    simpa only [occ] using second
  have third₀ : 2 ≤ i.val → Z.carriedByRooms window
      (fun c => W₀.occupiedLetters (cells c) ∪ V.occupiedLetters (cells c)) := by
    simpa only [occ] using third
  have limit : RegisteredGridSpectrum.roomPaletteBound site phase waves G₀ oldCover :=
    (charge second₀ third₀).1
  refine ⟨?_,?_⟩
  · intro point
    obtain ⟨P,priceCap,allP⟩ := limit point
    refine ⟨P,priceCap,?_⟩
    intro j seen
    have before : G₀.palette j = occupiedFeedbackPalette W₀ V Z i (cells j) := oldAlphabet j
    have admittedSet := allP j seen
    rw [before] at admittedSet
    rw [alphabet]
    simpa only [occupiedFeedbackPalette,occ] using admittedSet
  intro a c word z shifted zero O
  have roomFit : 4*(baseRadius+A*(A*(2*baseRadius)+2*baseRadius)) ≤ (large:ℝ) := by
    rw [largeEq]
    dsimp only [baseRadius,big,factor]
    exact le_of_eq (by ring)
  have wordHere : word ∈ selectedReturnWordSet (G.palette c) (i.val+2)
      (G.body c) (installed.forcing W V Z i (G.origin c)) := (mixedGridIndex G.labels a).2.property
  rw [alphabet c,domain c] at wordHere
  obtain ⟨originEq,nonempty,member,hits⟩ :=
    registered_selected_word_window installed W V Z cover named carried o b origin idx funded.2.2.2.1
      δ₀ A hA compare large i c path roomFit second third word wordHere
  refine ⟨originEq,nonempty,member,hits,?_,?_⟩
  · intro k hk
    have seen : ∃ y ∈ O, (site.chart (origin c)).symm y ∈
        (site.chart (old.source (number k))).symm '' old.body (number k) := by
      rw [← sourceEq,← bodyEq]
      exact hits (number k) hk
    exact ordinary k (comparisonRows shifted (origin c) zero nonempty k k seen seen).1
  intro mixed
  have bound : i.val+2 ≤ 4 := by omega

  intro J₀ ξ key hit wave y
  have tagEq : tag = fun k => fine (number k) := by
    funext k
    change decide (x k.1 ≠ e) = decide (x (decode (number k)).1 ≠ e)
    rw [encoded k] <;> rfl
  rw [tagEq] at passed
  let valid := fun (k:Key) (frequency : StrongDual ℝ Model) =>
    ∃ visible : ref k k ∈ (Rᵣ k.2.1.val).packet.window,
      let frame := (Rᵣ k.2.1.val).packet.actualKernelCoordinates (ref k k) visible
      gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis
        ((Rᵣ k.2.1.val).normal.row (ref k k)) frame frequency).det|
  have comparison := comparisonRows shifted (origin c) zero nonempty
  rw [show nativeGridCenter (shifted (origin c)) large zero = z from originEq] at comparison
  have traceHit (j:Key) (hj:hit j) :
      ∃ y ∈ O, (site.chart (origin c)).symm y ∈
        (site.chart (old.source (number j))).symm '' old.body (number j) := by
    rw [← sourceEq,← bodyEq]
    exact hj
  have certified := registered_chosen_frequency_receipt cover named number zone (origin c) O (i.val+2)
    bound word mixed member fine later e par.β par.detLoss par.beta_pos.le picked other z own
    (fun j k => rf j k (draw k)) (fun k => (nodes k).2.2.2.2) valid passed
    (fun j k hj hk => by
      obtain ⟨withinZone,_,err⟩ := comparison j k (traceHit j hj) (traceHit k hk)
      exact ⟨withinZone,err⟩)
  obtain ⟨sg,letters,test,rows⟩ := certified
  refine ⟨sg,letters,test,?_⟩
  intro u fast
  obtain ⟨same,active,exactWave,k,hk,separation,error,_⟩ := rows
  refine ⟨same,active,exactWave,k,hk,?_⟩
  intro reference actual
  refine ⟨error,?_⟩
  have seen := traceHit k (active k hk)
  have self : ref k k = center k := (comparison k k seen seen).2.1
  change valid k reference at separation
  dsimp only [valid] at separation
  rw [self] at separation
  exact separation

#print axioms registered_joined_reference_rescaled
end JoinedReferenceReading

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
