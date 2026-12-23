import CriticalEmbedding.Coefficients.NativeMaterialNominalCore

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
  SpectralRoomShared.relClosed SpectralRoomShared.sqNorm SpectralRoomShared.compactAngle
  SpectralRoomShared.oldNorm SpectralRoomShared.oldSpace SpectralRoomShared.oldFinite
  NewBatch05.realAngleChartedSpace SpectralRoomShared.sprayTorusChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

local notation "Nrm" => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Icc (0:ℝ) 1
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × Torus (n/20)
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "ChartSpace" => (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (CriticalEmbedding.E n →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)


section ReachedTime

open _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing SliceCoordinates NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open Installation.FiniteInstallationFamily hiding Scale
open CriticalEmbedding.ThirdBatch06
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype SpectralRoomShared.formAddGroup

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "angles₀" s:arg x:arg => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x
variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "bound₄" => (fun i x => (fields.2.1 i x).2)
local notation "unit₄" => fields.2.2.2.2.1

local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin «D».beforePulse → Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let data₀ := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
  let graph₁ := Reference.referenceGraph u height h₀
  let cols₀ := actualGraphColumns data₀ f u height h₀ hi door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
  let st₀ := realize (n := n) data₀ cols₀ graph₁ radii slopes rp up
  ProjectionDoor (n := n) (st₀ j).F (st₀ (j+1)).F)
local notation "prior" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
local notation "ord₄" => (materialPulseInterval 4).2.1.le
variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "MovingMark" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) materialRad baseField
local notation "fullAt" j₀:arg b₀:arg c₀:arg pt₀:arg s₀:arg y₀:arg hy₀:arg P₀:arg A₀:arg L₀:arg => ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j₀ b₀ c₀ pt₀ s₀ y₀ hy₀ P₀ A₀ L₀
local notation "paidAt" j₀:arg b₀:arg c₀:arg pt₀:arg s₀:arg y₀:arg hy₀:arg e₀:arg k₀:arg => ElectedPricedJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j₀ b₀ c₀ pt₀ s₀ y₀ hy₀ e₀ k₀

local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ i.castSucc

local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*(data₁).pulsePhase x)
local notation "fullFrame" inv₀:arg point₀:arg => recipeTerminalFrame names data₁ fraction inv₀ point₀
  (fun y => carried (inv₀ (point₀ y))) pulseVector

local notation "time₁" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse₁ x))
local notation "electedField" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray (materialRawDecode parameter) time₁
local notation "chartFourier" π₀:arg => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray (materialRawDecode parameter) time₁ π₀
local notation "debit" => electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength
local notation "Par" => Parameter


section OriginalNominalPacket

open Installation.FiniteInstallationFamily hiding Scale

local notation "Vel" => (Fin (n/20)→ℝ)
local notation "Host₀" => HeldChartMark Model (n/20)
local notation "Paid₀" => EuclideanSpace ℝ (Fin («D».beforePulse+1))
local notation "Obs₀" => (Paid₀×Amb)
local notation "RowCoord" => StressCoordinateModel n
local notation "Val₀" => ((RowCoord →L[ℝ] Paid₀)×(RowCoord →L[ℝ] Amb))
local notation "Φ" => masterSlowMap (fundedTorusAxis n) raw

variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "chart₀" => extChartAt IM c
local notation "free₀" => freeMaterialPacket b «D» raw z m ρ sf θ d ds ε δ C code
  weight bounded materialRad baseField spray parameter c
local notation "join₀" => joinPacketOperators (P₀:=Paid₀) (W₀:=Amb)
  (chartMaterialStressFrame j b c).symm.toContinuousLinearMap
local notation "Ω₀" => (chart₀).target ×ˢ (univ : Set (Vel×ℝ))
local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation "D₀" => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)

section NominalUnitShell

local notation "TS₀" => TotalSpace (SymmetricSquare Model) (fun x : M => Old x)
local notation "Tr₀" => trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
local notation "Unit₀" g:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
  (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g materialRad baseField

/-- All marked unit tensors at the purchased rotation are compact. Both
signs use this identical shell. -/
theorem nominal_fixed_unit_shell_compact
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter) :
    IsCompact (Unit₀ g ∩ (fun y : MovingMark => y.val.1) ⁻¹' {parameter}) := by
  obtain ⟨r,hr,compact⟩ := movingUnitStressMarks_compact_near b «D» raw z m ρ sf θ d ds ε δ C code
    g ord₄ materialRad baseField imm parameter regular
  have cl : IsClosed ((fun y : MovingMark => y.val.1) ⁻¹' {parameter}) :=
    isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
  have eq : (Unit₀ g ∩ (fun y : MovingMark => y.val.1) ⁻¹' Metric.closedBall parameter r) ∩
      (fun y : MovingMark => y.val.1) ⁻¹' {parameter} =
      Unit₀ g ∩ (fun y : MovingMark => y.val.1) ⁻¹' {parameter} := by
    ext y
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨h,k⟩
      have kp : y.val.1=parameter := k
      exact ⟨⟨h,by change y.val.1 ∈ Metric.closedBall parameter r; rw [kp]; exact Metric.mem_closedBall_self hr.le⟩,k⟩
  rw [←eq]
  exact compact.inter_right cl

private theorem nominal_pulse_continuous (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) :
    Continuous (fun y : M×ℝ => pulseMark y.1 y.2) := by
  let lo := materialPulseLower 4
  let hi := materialPulseUpper 4
  let norm := freePacketTime weight bounded
  have cn : Continuous norm := (freePacketTime_smooth weight bounded smooth).continuous
  apply Continuous.subtype_mk
  have eq (z : M×ℝ) : ((pulseMark z.1 z.2):ℝ)=lo+(hi-lo)*(norm z:ℝ) := by
    change ((pulseMark z.1 z.2):ℝ)=lo+(hi-lo)*((((pulseMark z.1 z.2):ℝ)-lo)/(hi-lo))
    have hne : hi - lo ≠ 0 := (sub_pos.mpr (materialPulseInterval 4).2.1).ne'
    field_simp [hne]; ring
  have same : (fun z : M×ℝ => ((pulseMark z.1 z.2):ℝ)) = fun z => lo+(hi-lo)*(norm z:ℝ) := funext eq
  change Continuous (fun z : M×ℝ => ((pulseMark z.1 z.2):ℝ))
  rw [same]
  exact continuous_const.add (continuous_const.mul (continuous_subtype_val.comp cn))

/-- A point records the actual chart coordinate, bounded representatives
of its original torus and pulse phases, and the original unit tensor. -/
def nominalUnitChartCore
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (materialCore : Set M) :
    Set (Host₀×Fibre) :=
  {z₁ | ∃ y : MovingMark, y∈Unit₀ g ∧ y.val.1=parameter ∧ y.val.2.1.proj∈materialCore ∧
    ∃ (a : Vel) (t : ℝ), a∈Metric.closedBall (0:Vel) Real.pi ∧ t∈Icc (-Real.pi) Real.pi ∧
      (fun i => (a i:Real.Angle))=y.val.2.2.1 ∧ pulseMark y.val.2.1.proj t=y.val.2.2.2 ∧
      ((chart₀ y.val.2.1.proj,a,t),nominalStressCoordinate b c j y.val.2.1)=z₁}

local notation "chartShell" g:arg core:arg => nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
  weight Radii baseField parameter bounded c j (g) (core)

set_option backward.isDefEq.respectTransparency false in
private theorem nominalUnitChartCore_nsc_cont :
    ContinuousOn (nominalStressCoordinate b c j) (Tr₀).source :=
  (chartMaterialStressFrame j b c).toContinuousLinearEquiv.continuous.comp_continuousOn
    ((NativeStress.coordinateEquiv b).continuous.comp_continuousOn (Tr₀).continuousOn.snd)

/-- Compact incidence of a marked fibre with bounded representatives for
the angle and the pulse. Only the projection to the base enters the pulse. -/
private theorem compact_phase_incidence
    {Par₁ Fib Base Ang Time₁ Rep Tick : Type*}
    [TopologicalSpace Par₁] [TopologicalSpace Fib] [TopologicalSpace Base]
    [TopologicalSpace Ang] [TopologicalSpace Time₁]
    [TopologicalSpace Rep] [TopologicalSpace Tick] [T2Space Ang] [T2Space Time₁]
    {shell : Set (Par₁ × (Fib × Ang × Time₁))} {baseSet : Set Base}
    {reps : Set Rep} {ticks : Set Tick}
    (hs : IsCompact shell) (hk : IsClosed baseSet)
    (hr : IsCompact reps) (ht : IsCompact ticks)
    (foot : Fib → Base) (hf : Continuous foot)
    (angle : Rep → Ang) (ha : Continuous angle)
    (pulse : Base × Tick → Time₁) (hp : Continuous pulse) :
    IsCompact
      ((((shell ×ˢ (reps ×ˢ ticks)) ∩
        (fun w : (Par₁ × (Fib × Ang × Time₁)) × (Rep × Tick) => foot w.1.2.1) ⁻¹' baseSet) ∩
        {w | angle w.2.1 = w.1.2.2.1}) ∩
        {w | pulse (foot w.1.2.1, w.2.2) = w.1.2.2.2}) := by
  have hπ : Continuous (fun w : (Par₁ × (Fib × Ang × Time₁)) × (Rep × Tick) =>
      foot w.1.2.1) := hf.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have harg : Continuous (fun w : (Par₁ × (Fib × Ang × Time₁)) × (Rep × Tick) =>
      (foot w.1.2.1, w.2.2)) := hπ.prodMk (continuous_snd.comp continuous_snd)
  have hphase : Continuous (fun w : (Par₁ × (Fib × Ang × Time₁)) × (Rep × Tick) =>
      w.1.2.2) := continuous_snd.comp (continuous_snd.comp continuous_fst)
  exact (((hs.prod (hr.prod ht)).inter_right (hk.preimage hπ)).inter_right
    (isClosed_eq (ha.comp (continuous_fst.comp continuous_snd)) (continuous_fst.comp hphase))).inter_right
    (isClosed_eq (hp.comp harg) (continuous_snd.comp hphase))

/-- Read the chart and tensor over the same restricted base, leaving
both representative coordinates unchanged. -/
private theorem continuousOn_phase_output
    {Par₁ Fib Base Ang Time₁ Rep Tick Chart Fibre₁ : Type*}
    [TopologicalSpace Par₁] [TopologicalSpace Fib] [TopologicalSpace Base]
    [TopologicalSpace Ang] [TopologicalSpace Time₁] [TopologicalSpace Rep]
    [TopologicalSpace Tick] [TopologicalSpace Chart] [TopologicalSpace Fibre₁]
    (foot : Fib → Base) (hf : Continuous foot)
    (chart : Base → Chart) (stress : Fib → Fibre₁)
    {baseSet : Set Base} (hc : ContinuousOn chart baseSet)
    (hs : ContinuousOn stress (foot ⁻¹' baseSet)) :
    ContinuousOn (fun w : (Par₁ × (Fib × Ang × Time₁)) × (Rep × Tick) =>
      ((chart (foot w.1.2.1), w.2.1, w.2.2), stress w.1.2.1))
      ((fun w => foot w.1.2.1) ⁻¹' baseSet) := by
  have hφ : Continuous (fun w : (Par₁ × (Fib × Ang × Time₁)) × (Rep × Tick) =>
      w.1.2.1) := continuous_fst.comp (continuous_snd.comp continuous_fst)
  exact ((hc.comp (hf.comp hφ).continuousOn (fun _ hw => hw)).prodMk
    continuous_snd.continuousOn).prodMk (hs.comp hφ.continuousOn (fun _ hw => hw))

set_option maxHeartbeats 2400000 in
private theorem nominalUnitChartCore_H_compact
    {P₀ : Type*} [TopologicalSpace P₀]
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (S' : Set (P₀ × (TS₀ × Angles × Icc (materialPulseLower 4) (materialPulseUpper 4))))
    (hS' : IsCompact S') (materialCore : Set M) (compactCore : IsCompact materialCore) :
    IsCompact
      ((((S' ×ˢ (Metric.closedBall (0:Vel) Real.pi ×ˢ Icc (-Real.pi) Real.pi)) ∩
        (fun w : (P₀ × (TS₀ × Angles × Icc (materialPulseLower 4) (materialPulseUpper 4))) × (Vel × ℝ) => w.1.2.1.proj) ⁻¹' materialCore) ∩
        {w | (fun i => (w.2.1 i : Real.Angle)) = w.1.2.2.1}) ∩
        {w | pulseMark w.1.2.1.proj w.2.2 = w.1.2.2.2}) := by
  exact compact_phase_incidence hS' compactCore.isClosed
    (isCompact_closedBall (0:Vel) Real.pi) (show IsCompact (Icc (-Real.pi) Real.pi) from isCompact_Icc)
    (fun z : TS₀ => z.proj)
    (FiberBundle.continuous_proj (SymmetricSquare Model) (fun x : M => Old x))
    (fun v : Vel => fun i => (v i : Real.Angle))
    (continuous_pi fun i => Real.Angle.continuous_coe.comp (continuous_apply i))
    (fun e : M × ℝ => pulseMark e.1 e.2)
    (nominal_pulse_continuous weight bounded smooth)

set_option maxHeartbeats 2400000 in
private theorem nominalUnitChartCore_out_cont
    {P₀ : Type*} [TopologicalSpace P₀]
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source) :
    let A := P₀ × (TS₀ × Angles × Icc (materialPulseLower 4) (materialPulseUpper 4))
    ContinuousOn (fun w : A × (Vel × ℝ) => ((chart₀ w.1.2.1.proj,w.2.1,w.2.2),nominalStressCoordinate b c j w.1.2.1))
      ((fun w : A × (Vel × ℝ) => w.1.2.1.proj) ⁻¹' materialCore) := by
  intro Ambient
  exact continuousOn_phase_output (Par₁:=P₀) (Ang:=Angles)
    (Time₁:=Icc (materialPulseLower 4) (materialPulseUpper 4)) (Rep:=Vel) (Tick:=ℝ)
    (fun z : TS₀ => z.proj)
    (FiberBundle.continuous_proj (SymmetricSquare Model) (fun x : M => Old x))
    (chart₀ : M → Model) (nominalStressCoordinate b c j)
    ((continuousOn_extChartAt (I:=IM) c).mono inside)
    ((nominalUnitChartCore_nsc_cont b c j).mono
      (fun _ hw => (Tr₀).mem_source.mpr (spectral_stress_base (inside hw))))

/-- The charted shell is the continuous image of the closed incidence
conditions on the compact physical unit shell and the two closed phase
domains, also at the endpoints of the pulse. -/
theorem nominalUnitChartCore_compact
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (materialCore : Set M)
    (compactCore : IsCompact materialCore) (inside : materialCore⊆(chart₀).source) :
    IsCompact (chartShell g materialCore) := by
  let Ambient := Par × (TS₀ × Angles × Icc (materialPulseLower 4) (materialPulseUpper 4))
  let S : Set MovingMark := Unit₀ g ∩ (fun y : MovingMark => y.val.1) ⁻¹' {parameter}
  have cs : IsCompact S := nominal_fixed_unit_shell_compact b «D» raw z m ρ sf θ d ds ε δ C code
    Radii baseField parameter g imm regular
  let S' : Set Ambient := Subtype.val '' S
  have cs' : IsCompact S' := cs.image continuous_subtype_val
  let H : Set (Ambient × (Vel × ℝ)) :=
    (((S' ×ˢ (Metric.closedBall (0:Vel) Real.pi ×ˢ Icc (-Real.pi) Real.pi)) ∩
      (fun w : Ambient × (Vel × ℝ) => w.1.2.1.proj) ⁻¹' materialCore) ∩
      {w | (fun i => (w.2.1 i : Real.Angle)) = w.1.2.2.1}) ∩
      {w | pulseMark w.1.2.1.proj w.2.2 = w.1.2.2.2}
  let output (w : Ambient × (Vel × ℝ)) : Host₀ × Fibre :=
    ((chart₀ w.1.2.1.proj, w.2.1, w.2.2), nominalStressCoordinate b c j w.1.2.1)
  have image : output '' H = chartShell g materialCore := by
    ext point
    constructor
    · rintro ⟨⟨v,a,t⟩,⟨⟨⟨⟨⟨y,hy,rfl⟩,ha,ht⟩,footAt⟩,angleAt⟩,pulseAt⟩,rfl⟩
      exact ⟨y,hy.1,hy.2,footAt,a,t,ha,ht,angleAt,pulseAt,rfl⟩
    · rintro ⟨y,hy,hp,footAt,a,t,ha,ht,angleAt,pulseAt,rfl⟩
      exact ⟨(y.val,a,t),⟨⟨⟨⟨⟨y,⟨hy,hp⟩,rfl⟩,ha,ht⟩,footAt⟩,angleAt⟩,pulseAt⟩,rfl⟩
  have hH : IsCompact H :=
    nominalUnitChartCore_H_compact (P₀:=Par) weight bounded smooth S' cs' materialCore compactCore
  have hout : ContinuousOn output H :=
    (nominalUnitChartCore_out_cont (P₀:=Par) b c j materialCore inside).mono (fun _ hw => hw.1.1.2)
  rw [← image]
  exact hH.image_of_continuousOn hout

theorem nominalUnitChartCore_in_target
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) {materialCore : Set M}
    (inside : materialCore⊆(chart₀).source) :
    ∀ w∈chartShell g materialCore,w.1.1∈(chart₀).target := by
  rintro _ ⟨y,_,_,foot,a,t,_,_,_,_,rfl⟩
  exact (chart₀).map_source (inside foot)

attribute [local irreducible] MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.cotangentReindex
  MaterialKernelPatch.rawSchurGroupAt MaterialKernelPatch.rawSignedCubic

/-- At every point of the compact charted shell the elected signed
Gaussian room represents the *same* original stress. The chosen sign's
left/right groups supply the installed nominal jet on the entire output.
The physical stress satisfies the kernel equation for that very shape. -/
theorem FiniteGaussianChartRooms.nominal_weak_success_on_unit_core
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (sign : ℝ) (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) (gonto : ∀ k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4),Surjective (Hold k))
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : ∀ x,CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∀ w∈nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i),
      let x := (extChartAt IM c).symm w.1.1
      let fr := completeObservationMap labels (Nrm x) (frame x)
      let shape := fr.comp (A w.1)
      let der := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
      shape w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords shape der w.2 sign := by
  intro c A D₁ w hw
  obtain ⟨y,hy,rawEq,foot,a,t,ha,ht,angle,pulse,rfl⟩ := hw
  obtain ⟨count,O,funded,cover⟩ := menu
  have around : y.val.1∈Metric.closedBall parameter r := by
    rw [rawEq]
    exact Metric.mem_closedBall_self hr
  obtain ⟨k,inO⟩ := cover y hy around
  obtain ⟨_,low,high,cost,hlow,_,_,room⟩ := funded k
  obtain ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,group,v,K,compact,sub,core,
    jetBounds,read,prices,hit⟩ := room
  obtain ⟨⟨⟨⟨p,u⟩,hp⟩,ξ⟩,within,exactMark⟩ := hit y inO
  have pe : p=parameter := (congrArg (fun y : MovingMark => y.val.1) exactMark).trans rawEq
  subst p
  let x := (μ u).1.1
  have hproj : y.val.2.1.proj = x := congrArg (fun m : MovingMark => m.val.2.1.proj) exactMark.symm
  have hx : x∈(extChartAt IM c).source := inside i (by rw [← hproj]; exact foot)
  have hang : y.val.2.2.1 = (μ u).2 := congrArg (fun m : MovingMark => m.val.2.2.1) exactMark.symm
  have hpul : y.val.2.2.2 = sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ (μ u).1.2 :=
    congrArg (fun m : MovingMark => m.val.2.2.2) exactMark.symm
  have ae : (fun k => (a k:Real.Angle))=(μ u).2 := angle.trans hang
  have pt : sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ (μ u).1.2=pulseMark x t :=
    hpul.symm.trans (pulse.symm.trans (congrArg (fun z => pulseMark z t) hproj))
  let lift := P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv _).symm ξ)
  let σ₀ := (P.nativeStressAtMark b parameter u hp imm lift).val
  have hσ : (P.markTensorEquiv b old a₀ ha₀ parameter u hp imm ξ).val = σ₀ :=
    (P.nativeStressAtMark_eq_tensor b parameter u hp imm lift).trans
      (P.heldTensor_eq_native_at_mark b (parameter, u) hp imm lift)
  have hten : y.val.2.1 = TotalSpace.mk' (SymmetricSquare Model) x σ₀ :=
    (congrArg (fun m : MovingMark => m.val.2.1) exactMark.symm).trans
      (congrArg (TotalSpace.mk' (SymmetricSquare Model) x) hσ)
  have ans := MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε)
    (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    L g group v K low core (hk.trans hlow) sub u ξ within hp (gonto _) hx a t ae pt smooth hf hd hsf hds solved
    labels (frame x) metric positive coords
  have hcoord : nominalStressCoordinate b c j y.val.2.1 = originalChartTensorEquiv j hx σ₀ :=
    (congrArg (nominalStressCoordinate b c j) hten).trans (nominalStressCoordinate_at b c j hx σ₀)
  dsimp only
  rw [hproj, (extChartAt IM c).left_inv hx, hcoord]
  exact ⟨ans.2.2,ans.2.1⟩

theorem FiniteGaussianChartRooms.nominal_success_on_unit_core
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (sign : ℝ) (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) (gonto : ∀ k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4),Surjective (Hold k))
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : ∀ x,CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∀ w∈nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i),
      let x := (extChartAt IM c).symm w.1.1
      let fr := completeObservationMap labels (Nrm x) (frame x)
      let shape := fr.comp (A w.1)
      let der := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
      shape w.2=0 ∧ InstalledCubicSuccess j metric coords shape der w.2 sign := by
  have strong := FiniteGaussianChartRooms.nominal_weak_success_on_unit_core
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old sign order r κ jets total geometry hr hk
    chart cores inside menu i gonto smooth hf hd hsf hds solved labels frame metric positive coords
  intro c A D₁ w hw
  exact ⟨(strong w hw).1,(strong w hw).2.forget⟩

/-- Total kernel section for an early field. On the entire compact
source it is the second Euclidean coordinate, hence continuous even
if the shape changes rank away from that source. -/
def nominalKernelSection {A : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (shape : A×Fibre→Fibre→L[ℝ] V) (w : A×Fibre) : (shape w).ker :=
  if h : shape w w.2=0 then ⟨w.2,h⟩ else 0

theorem nominalKernelSection_on {A : Type*} [TopologicalSpace A] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (shape : A×Fibre→Fibre→L[ℝ] V)
    (B : Set (A×Fibre)) (inside : ∀ w∈B,shape w w.2=0) :
    EqOn (fun w => ((nominalKernelSection shape w : (shape w).ker) : Fibre)) Prod.snd B ∧
      ContinuousOn (fun w => ((nominalKernelSection shape w : (shape w).ker) : Fibre)) B := by
  have eq : EqOn (fun w => ((nominalKernelSection shape w : (shape w).ker) : Fibre)) Prod.snd B := by
    intro w hw
    simp only [nominalKernelSection,dite_eq_left (inside w hw)]
  exact ⟨eq,continuous_snd.continuousOn.congr eq⟩

/-- Full early fields for P04's orthogonal-output sampling. Both signs
use one compact set of real chart coordinates and one nominal pair of
operators. For either sign the corresponding earlier Gaussian numerical
room supplies its own group at each original physical unit stress. -/
theorem FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    IsCompact B ∧ (∀ w∈B,w.1.1∈(extChartAt IM c).target) ∧
      ContinuousOn (fun w : Host₀×Fibre => A w.1) B ∧
      ContinuousOn (fun w : Host₀×Fibre => D₁ w.1) B ∧
      ∀ sign : ℝ,sign=1 ∨ sign= -1 → ∀ w∈B,
        let x := (extChartAt IM c).symm w.1.1
        ∀ frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x,
        let fr := completeObservationMap labels (Nrm x) frame
        let C₁ := fr.comp (A w.1)
        let D₂ := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
        C₁ w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords C₁ D₂ w.2 sign := by
  intro c B A D₁
  have compact : IsCompact B := nominalUnitChartCore_compact (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField parameter bounded c j g imm regular smooth (cores i) (compactCores i) (inside i)
  have hit : ∀ w∈B,w.1.1∈(extChartAt IM c).target :=
    nominalUnitChartCore_in_target (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField parameter bounded c j g (inside i)
  have into : MapsTo (Prod.fst : Host₀×Fibre→Host₀) B
      ((extChartAt IM c).target ×ˢ (univ : Set (Vel×ℝ))) := fun w hw => ⟨hit w hw,mem_univ _⟩
  have dif := nominalPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter
    bounded c j smooth hf hd hsf hds solved
  refine ⟨compact,hit,dif.1.continuousOn.comp continuous_fst.continuousOn into,
    dif.2.continuousOn.comp continuous_fst.continuousOn into,?_⟩
  intro sign hs w hw x frame
  classical
  have dim : ∀ z : M,Nonempty (CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm z) := by
    intro z₀
    let p := originalGaussianBasis (f:=f) imm x
    let q := originalGaussianBasis (f:=f) imm z₀
    exact ⟨(frame.trans p.symm).trans q⟩
  let frames (z₀ : M) : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm z₀ :=
    if e : z₀=x then e.symm ▸ frame else (dim z₀).some
  have frames_at : frames x=frame := by simp [frames]
  have hG : ∀ k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4),Surjective (Hold k) :=
    fun k => ((geom.choose_spec.2.2.1 k).1).1.1
  have win := FiniteGaussianChartRooms.nominal_weak_success_on_unit_core
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old sign order
    r κ jets total geometry hr hk chart cores inside (menus sign hs) i hG smooth hf hd hsf hds solved
    labels frames metric positive coords w hw
  change let fr := completeObservationMap labels (Nrm x) (frames x)
         (fr.comp (A w.1)) w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords (fr.comp (A w.1))
           ((ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)) w.2 sign at win
  simpa only [frames_at] using win

theorem FiniteGaussianChartRooms.nominal_unit_sampling_fields
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    IsCompact B ∧ (∀ w∈B,w.1.1∈(extChartAt IM c).target) ∧
      ContinuousOn (fun w : Host₀×Fibre => A w.1) B ∧
      ContinuousOn (fun w : Host₀×Fibre => D₁ w.1) B ∧
      ∀ sign : ℝ,sign=1 ∨ sign= -1 → ∀ w∈B,
        let x := (extChartAt IM c).symm w.1.1
        ∀ frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x,
        let fr := completeObservationMap labels (Nrm x) frame
        let C₁ := fr.comp (A w.1)
        let D₂ := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
        C₁ w.2=0 ∧ InstalledCubicSuccess j metric coords C₁ D₂ w.2 sign := by
  have strong := FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old regular order r κ jets total geometry hr hk
    chart cores compactCores inside menus i geom smooth hf hd hsf hds solved labels metric positive coords
  intro c B A D₁
  refine ⟨strong.1,strong.2.1,strong.2.2.1,strong.2.2.2.1,?_⟩
  intro sign hs w hw x frame
  have paid := strong.2.2.2.2 sign hs w hw frame
  exact ⟨paid.1,paid.2.forget⟩

section ClosedRepresentative

/-- Period reduction of a real pulse phase, including both endpoints of
the chosen closed real interval. -/
def nominalPulseRepresentative (t : ℝ) : ℝ := (t : Real.Angle).toReal

private theorem nominalPulseRepresentative_period (t : ℝ) :
    ∃ k : ℤ,t=nominalPulseRepresentative t+(k:ℝ)*(2*Real.pi) := by
  let s := nominalPulseRepresentative t
  have equal : (t:Real.Angle)=(s:Real.Angle) := (Real.Angle.coe_toReal _).symm
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp equal
  refine ⟨k,?_⟩
  change t=s+(k:ℝ)*(2*Real.pi)
  rw [mul_comm (k:ℝ)]
  linarith only [hk]

theorem nominalPulseRepresentative_mem (t : ℝ) :
    nominalPulseRepresentative t∈Icc (-Real.pi) Real.pi :=
  ⟨(Real.Angle.neg_pi_lt_toReal _).le,Real.Angle.toReal_le_pi _⟩

theorem nominalPulseRepresentative_mark (x : M) (t : ℝ) :
    pulseMark x (nominalPulseRepresentative t)=pulseMark x t := by
  let s := nominalPulseRepresentative t
  obtain ⟨k,hk⟩ := nominalPulseRepresentative_period t
  have per : Periodic (fun z : ℝ => pulseMark x z) (2*Real.pi) := by
    intro u
    apply Subtype.ext
    change Real.sqrt (pulseWeightSquare (fun i => weight i x,u+2*Real.pi))=
      Real.sqrt (pulseWeightSquare (fun i => weight i x,u))
    exact congrArg Real.sqrt (pulseWeightSquare_periodic (fun i => weight i x) u)
  exact ((congrArg (fun z : ℝ => pulseMark x z) hk).trans (per.int_mul k s)).symm

/-- The entire free packet and its full Fréchet derivative agree at
the canonical scalar phase and the closed representative. Translation
acts identically on every spatial and angular tangent. -/
theorem freeMaterialPacket_on_closed_representative (t : ℝ) :
    ∀ (u : Model) (a : Vel),
      free₀ (u,a,nominalPulseRepresentative t)=free₀ (u,a,t) ∧
      fderiv ℝ free₀ (u,a,nominalPulseRepresentative t)=fderiv ℝ free₀ (u,a,t) := by
  let s := nominalPulseRepresentative t
  obtain ⟨k,hk⟩ := nominalPulseRepresentative_period t
  let T : ℝ := (k:ℝ)*(2*Real.pi)
  let shift : Host₀ := (0,0,T)
  have per (u : Model) (a : Vel) :=
    freeMaterialPacket_periodic b «D» raw z m ρ sf θ d ds ε δ C code weight bounded materialRad
      baseField spray parameter c u a
  have translate (y : Host₀) : free₀ (y+shift)=free₀ y := by
    rcases y with ⟨u,a,pulse⟩
    change free₀ (u+0,a+0,pulse+T)=free₀ (u,a,pulse)
    simpa only [add_zero] using (per u a).int_mul k pulse
  have fEq : (fun y : Host₀ => free₀ (y+shift))=free₀ := funext translate
  intro u a
  have move : (u,a,s)+shift=(u,a,t) := by
    change (u+0,a+0,s+T)=(u,a,t)
    simpa only [add_zero] using congrArg (fun p : ℝ => (u,a,p)) hk.symm
  constructor
  · calc
      _ = free₀ ((u,a,s)+shift) := (translate _).symm
      _ = free₀ (u,a,t) := congrArg free₀ move
  · have got := fderiv_comp_add_right (𝕜:=ℝ) (f:=free₀) (x:=(u,a,s)) shift
    rwa [fEq,move] at got

/-- Equality of the complete nominal pair used by the sampling guard.
It holds before a material output basis or a particular row is chosen. -/
theorem nominalPacket_on_closed_representative (u : Model) (a : Vel) (t : ℝ) :
    (C₀ (u,a,nominalPulseRepresentative t),D₀ (u,a,nominalPulseRepresentative t))=
      (C₀ (u,a,t),D₀ (u,a,t)) := by
  obtain ⟨A,D₁⟩ := freeMaterialPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c t u a
  apply Prod.ext
  · exact congrArg join₀ A
  · let insert := (ContinuousLinearMap.inr ℝ Model (Vel×ℝ)).comp (ContinuousLinearMap.inl ℝ Vel ℝ)
    let speed := fderiv ℝ (Φ ∘ (chart₀).symm) u
    exact congrArg (fun T : Host₀→L[ℝ] Val₀ => (join₀).comp (T.comp (insert.comp speed))) D₁

/-- Derivatives of every order agree after moving the pulse by its full
integer period. The argument translates the whole ambient domain, including
the spatial and angular variables. It differentiates the unwrapped packet. -/
theorem nominalPacket_pulse_jet_eq (k : ℕ) (u : Model) (a : Vel) (t : ℝ) :
    iteratedFDeriv ℝ k C₀ (u,a,nominalPulseRepresentative t)=iteratedFDeriv ℝ k C₀ (u,a,t) ∧
    iteratedFDeriv ℝ k D₀ (u,a,nominalPulseRepresentative t)=iteratedFDeriv ℝ k D₀ (u,a,t) := by
  let t₀ := nominalPulseRepresentative t
  obtain ⟨l,cover⟩ := nominalPulseRepresentative_period t
  let shift : Host₀ := (0,0,(l:ℝ)*(2*Real.pi))
  have free (y : Host₀) : free₀ (y+shift)=free₀ y := by
    rcases y with ⟨u₁,a₁,p₁⟩
    change free₀ (u₁+0,a₁+0,p₁+(l:ℝ)*(2*Real.pi))=free₀ (u₁,a₁,p₁)
    simpa only [add_zero] using (freeMaterialPacket_periodic b «D» raw z m ρ sf θ d ds ε δ C code
      weight bounded materialRad baseField spray parameter c u₁ a₁).int_mul l p₁
  have dFree (y : Host₀) : fderiv ℝ free₀ (y+shift)=fderiv ℝ free₀ y := by
    have hf := fderiv_comp_add_right (𝕜:=ℝ) (f:=free₀) (x:=y) shift
    rw [show (fun y : Host₀ => free₀ (y+shift))=free₀ from funext free] at hf
    exact hf.symm
  have vShift (y : Host₀) : C₀ (y+shift)=C₀ y := congrArg join₀ (free y)
  let insert := (ContinuousLinearMap.inr ℝ Model (Vel×ℝ)).comp (ContinuousLinearMap.inl ℝ Vel ℝ)
  have jShift (y : Host₀) : D₀ (y+shift)=D₀ y := by
    change (join₀).comp ((fderiv ℝ free₀ (y+shift)).comp (insert.comp
      (fderiv ℝ (Φ ∘ (chart₀).symm) (y.1+0))))=
      (join₀).comp ((fderiv ℝ free₀ y).comp (insert.comp (fderiv ℝ (Φ ∘ (chart₀).symm) y.1)))
    rw [add_zero,dFree]
  have move : (u,a,t₀)+shift=(u,a,t) := by
    change (u+0,a+0,t₀+(l:ℝ)*(2*Real.pi))=(u,a,t)
    simpa only [add_zero] using congrArg (fun p : ℝ => (u,a,p)) cover.symm
  have value := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=C₀) k shift (u,a,t₀)
  have derivative := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=D₀) k shift (u,a,t₀)
  rw [show (fun y : Host₀ => C₀ (y+shift))=C₀ from funext vShift,move] at value
  rw [show (fun y : Host₀ => D₀ (y+shift))=D₀ from funext jShift,move] at derivative
  exact ⟨value,derivative⟩

/-- The same earlier price controls every actual unwrapped pulse phase
of a later history, even at a cut of the principal pulse representative. -/
theorem nominalPacket_unrestricted_pulse_jets (order : ℕ)
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ price>0,∀ i (x : M),x∈K i → ∀ a∈Metric.closedBall (0:Vel) Real.pi,
      ∀ t : ℝ,∀ k≤order,
      let w : Host₀ := ((extChartAt IM (chart i)) x,a,t)
      ∀ {h : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
        (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x) (dirs : Fin k→Host₀)
        (u : Model) (Q : Fibre),
      let carrier := completeObservationMap names (Nrm x) frame
      let cost := price*(∏ l,‖dirs l‖)
      ‖carrier (((iteratedFDeriv ℝ k (A i) w) dirs) Q)‖≤cost*‖Q‖ ∧
        ‖carrier ((((iteratedFDeriv ℝ k (P i) w) dirs) u) Q)‖≤cost*‖u‖*‖Q‖ := by
  intro A P
  obtain ⟨price,pos₀,all⟩ := nominalPacket_frozen_output_jets b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded j order chart K compact inside smooth hf hd hsf hds solved
  refine ⟨price,pos₀,?_⟩
  intro i x hx a ha t k hk w h names frame dirs u Q carrier cost
  let p := (extChartAt IM (chart i)) x
  let t₀ := nominalPulseRepresentative t
  have eq := nominalPacket_pulse_jet_eq b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
    spray parameter bounded (chart i) j k p a t
  change iteratedFDeriv ℝ k (A i) (p,a,t₀)=iteratedFDeriv ℝ k (A i) w ∧
    iteratedFDeriv ℝ k (P i) (p,a,t₀)=iteratedFDeriv ℝ k (P i) w at eq
  have base := all i x hx a ha t₀ (nominalPulseRepresentative_mem t) k hk names frame dirs u Q
  change ‖carrier (((iteratedFDeriv ℝ k (A i) (p,a,t₀)) dirs) Q)‖≤cost*‖Q‖ ∧
    ‖carrier ((((iteratedFDeriv ℝ k (P i) (p,a,t₀)) dirs) u) Q)‖≤cost*‖u‖*‖Q‖ at base
  rwa [eq.1,eq.2] at base

/-- A single pair of full operator bounds applies at every actual pulse phase and
in any subsequently chosen orthonormal output frame. The angle is the centered
angle of the material history for any positive terminal width. -/
theorem nominalPacket_complete_first_price
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i,IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ K₁>0,∀ (s:Scale) (i:J) (x:M),x∈K i → ∀ t:ℝ,
      let w : Host₀ := ((extChartAt IM (chart i)) x,centeredMaterialAngle Φ (s:ℝ) x,t)
      ∀ {h:ℕ} (names:Fin h≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))
        (frame:CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x),
      let carrier := completeObservationMap names (Nrm x) frame
      ‖carrier.comp (A i w)‖≤K₁ ∧
      ‖((ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h)) carrier).comp (P i w)‖≤K₁ := by
  intro A P
  obtain ⟨price,pos₁,all⟩ := nominalPacket_compact_jets b «D» raw z m ρ sf θ d ds ε δ C code weight
    Radii baseField spray parameter bounded j 0 chart K compact inside smooth hf hd hsf hds solved
  let cap := completePacketOutputBound «D».beforePulse ((2*n-1)-n)
  have pos₂ : 0<cap := completePacketOutputBound_pos _ _
  refine ⟨cap*price,mul_pos pos₂ pos₁,?_⟩
  intro s i x hx t w h names frame carrier
  let a := centeredMaterialAngle Φ (s:ℝ) x
  have ha : a∈Metric.closedBall (0:Vel) Real.pi := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound Φ (s:ℝ) x
  let w₀ : Host₀ := ((extChartAt IM (chart i)) x,a,nominalPulseRepresentative t)
  have base : ‖A i w₀‖≤price ∧ ‖P i w₀‖≤price := by
    simpa only [norm_iteratedFDeriv_zero] using
      all i x hx a ha (nominalPulseRepresentative t) (nominalPulseRepresentative_mem t) 0 (Nat.zero_le _)
  have same : (A i w₀,P i w₀)=(A i w,P i w) :=
    nominalPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray
      parameter bounded (chart i) j ((extChartAt IM (chart i)) x) a t
  have val := congrArg Prod.fst same
  have jet := congrArg Prod.snd same
  change A i w₀=A i w at val
  change P i w₀=P i w at jet
  rw [val,jet] at base
  have fc : ‖carrier‖≤cap := (completeObservationMap_norm_le names (Nrm x) frame).trans_eq
    (completeObservationBound_eq_output names)
  let post := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h)) carrier
  have pc : ‖post‖≤‖carrier‖ := post.opNorm_le_bound (ContinuousLinearMap.opNorm_nonneg carrier) (fun T => carrier.opNorm_comp_le T)
  exact ⟨(carrier.opNorm_comp_le _).trans (mul_le_mul fc base.1 (ContinuousLinearMap.opNorm_nonneg (A i w)) pos₂.le),
    (post.opNorm_comp_le _).trans (mul_le_mul (pc.trans fc) base.2 (ContinuousLinearMap.opNorm_nonneg (P i w)) pos₂.le)⟩

/-- At the actual terminal angle and the unwrapped phase of the original
inner pulse, one coefficient price applies before either width and before
any output frame is chosen. The derivatives are those of the two ambient
packet fields in the material, angle and pulse variables. -/
theorem nominalPacket_historical_jets (order : ℕ)
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ price>0,∀ s rp : Scale,∀ i (x : M),x∈K i → ∀ k≤order,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let w : Host₀ := ((extChartAt IM (chart i)) x,angle,t)
      ∀ {h : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
        (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x) (dirs : Fin k→Host₀)
        (u : Model) (Q : Fibre),
      let carrier := completeObservationMap names (Nrm x) frame
      let cost := price*(∏ l,‖dirs l‖)
      ‖carrier (((iteratedFDeriv ℝ k (A i) w) dirs) Q)‖≤cost*‖Q‖ ∧
        ‖carrier ((((iteratedFDeriv ℝ k (P i) w) dirs) u) Q)‖≤cost*‖u‖*‖Q‖ := by
  intro A P
  obtain ⟨price,hprice,purchase⟩ := nominalPacket_unrestricted_pulse_jets b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded j order chart K compact inside smooth hf hd hsf hds solved
  refine ⟨price,hprice,?_⟩
  intro s rp i x hx k hk angle t w h names frame dirs u Q carrier cost
  have ha : angle∈Metric.closedBall (0:Vel) Real.pi := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound Φ (s:ℝ) x
  exact purchase i x hx angle ha t k hk names frame dirs u Q

/-- The canonical phase from the admitted terminal history yields an
actual point in the previously purchased charted unit shell. The point
uses the very same material tensor as the terminal row. -/
theorem nominalUnitChartCore_contains_terminal
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source) (x : M) (hx : x∈materialCore)
    (s : Scale) (Q : Old x)
    (unit : stressMetricForm g x Q Q=1)
    (kernel : Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
      (materialRawDecode parameter) (x,angles₀ s x,pulse₁ x)) :
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
    let h := (chart₀ x,a,nominalPulseRepresentative t)
    let k := (chart₀ x,a,t)
    (h,originalChartTensorEquiv j (inside hx) Q)∈chartShell g materialCore ∧
      pulseMark x (nominalPulseRepresentative t)=pulse₁ x ∧
      (C₀ h,D₀ h)=(C₀ k,D₀ k) := by
  intro a t h k
  let vm : TS₀ := TotalSpace.mk' (SymmetricSquare Model) x Q
  let y : MovingMark := ⟨(parameter,vm,angles₀ s x,pulse₁ x),kernel⟩
  have yunit : y∈Unit₀ g := unit
  have ua : a∈Metric.closedBall (0:Vel) Real.pi := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound Φ (s:ℝ) x
  have angle : (fun i => (a i:Real.Angle))=angles₀ s x := by
    simpa only [sub_self,smul_zero,add_zero] using centeredMaterialAngle_reduces Φ (s:ℝ) x x
  have actualPulse : pulse₁ x=pulseMark x t := by
    exact congrFun (incomingPulseMark_eq_weights data₁ graphCols graph₀ prior graphValid
      (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
        (graphValid).weight_abs) x
  have pt : pulseMark x (nominalPulseRepresentative t)=pulse₁ x :=
    (nominalPulseRepresentative_mark weight bounded x t).trans actualPulse.symm
  refine ⟨?_,pt,nominalPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j (chart₀ x) a t⟩
  refine ⟨y,yunit,rfl,hx,a,nominalPulseRepresentative t,ua,nominalPulseRepresentative_mem t,angle,pt,?_⟩
  exact Prod.ext rfl (nominalStressCoordinate_at b c j (inside hx) Q)

end ClosedRepresentative

end NominalUnitShell
end OriginalNominalPacket
end ReachedTime

#print axioms nominalUnitChartCore_compact
#print axioms FiniteGaussianChartRooms.nominal_unit_sampling_fields
#print axioms nominalPacket_on_closed_representative
#print axioms nominalPacket_pulse_jet_eq
#print axioms nominalPacket_unrestricted_pulse_jets
#print axioms nominalPacket_complete_first_price
#print axioms nominalPacket_historical_jets
#print axioms nominalUnitChartCore_contains_terminal

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
