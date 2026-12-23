import CriticalEmbedding.Coefficients.NativeMaterialNominalShell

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
local notation "time₀" t:arg => (fun x : M => freePacketTime weight bounded (x,t))
local notation "decode₀" => materialRawDecode (n:=n) parameter
local notation "cols₀" t:arg x:arg => (fun l => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray decode₀ (time₀ t) l x)


section NominalUnitShell

local notation "TS₀" => TotalSpace (SymmetricSquare Model) (fun x : M => Old x)
local notation "Tr₀" => trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
local notation "Unit₀" g₀:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
  (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g₀ materialRad baseField
local notation "chartShell" g:arg core:arg => nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
  weight Radii baseField parameter bounded c j (g) (core)

section PhysicalEnergyTransport

/-- The full output in arbitrary orthonormal normal coordinates vanishes
exactly on the original physical stress kernel. This also identifies
kernels for stresses other than the one used to choose a sampling cell. -/
theorem nominalPacketShape_named_kernel (x : M) (hx : x∈(chart₀).source) (a : Vel) (t : ℝ)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x) (v : Fibre) :
    let φ : Angles := fun i => (a i:Real.Angle)
    let mark := (x,φ,pulseMark x t)
    (completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t)) v=0 ↔
      (originalChartTensorEquiv j hx).symm v∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code
        (f:=f) materialRad baseField (materialRawDecode parameter) mark := by
  intro φ mark
  let Q := (originalChartTensorEquiv j hx).symm v
  let G := (Hold mark).toLinearMap
  let R := originalFourierResidual «D» raw z sf ds x (fun l => ((cols₀ t x) l).toLinearMap) φ
  let old := completePacketOperator labels frame G R
  have kg : old.ker=materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
      (materialRawDecode parameter) mark := by
    rw [completePacketOperator_ker]
    exact electedSlice_ambient_kernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
      (materialPulseInterval 4).2.1 spray (materialRawDecode parameter) (fun z₀ => pulseMark z₀ t) x φ
  have step1 : completeObservationMap labels (Nrm x) frame (C₀ (chart₀ x,a,t) v) =
      (EuclideanSpace.equiv (Fin h) ℝ).symm (packetStratumRows labels frame G R Q) := by
    rw [nominalPacketShape_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded c j x hx hf solved a t v]
    exact completeObservationMap_on_packet labels (Nrm x) frame G R Q
  change completeObservationMap labels (Nrm x) frame (C₀ (chart₀ x,a,t) v)=0 ↔ _
  rw [step1,←kg]
  change (EuclideanSpace.equiv (Fin h) ℝ).symm (old Q)=0 ↔ old Q=0
  constructor
  · intro h₀
    exact (EuclideanSpace.equiv (Fin h) ℝ).symm.injective
      (h₀.trans ((EuclideanSpace.equiv (Fin h) ℝ).symm.map_zero).symm)
  · intro h₀
    rw [h₀,map_zero]

/-- Replace the reference stress at a core point by *any* unit vector
of the same nominal kernel. The chart, rotation, angle and pulse
coordinates stay fixed under this operation. -/
theorem nominalUnitChartCore_replace_stress
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (w : Host₀×Fibre) (hw : w∈chartShell g materialCore) (v : Fibre)
    (unit : nominalChartEnergy b c j g (w.1.1,v)=1)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm ((chart₀).symm w.1.1))
    (null : (completeObservationMap labels _ frame).comp (C₀ w.1) v=0) :
    (w.1,v)∈chartShell g materialCore := by
  obtain ⟨y,_,_,inCore,a,t,ha,ht,haEq,htEq,rfl⟩ := hw
  let x := y.val.2.1.proj
  let hx := inside inCore
  let T := (originalChartTensorEquiv j hx).symm
  have frameAt (u : M) (eq : u=x) (fr : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm u)
      (hn : (completeObservationMap labels _ fr).comp (C₀ (chart₀ x,a,t)) v=0) :
      T v∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
        (materialRawDecode parameter) (x,fun i => (a i:Real.Angle),pulseMark x t) := by
    subst u
    exact (nominalPacketShape_named_kernel b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j x hx a t hf solved labels fr v).mp hn
  have kernel := frameAt _ ((chart₀).left_inv hx) frame null
  let vm : TS₀ := TotalSpace.mk' (SymmetricSquare Model) x (T v)
  let y' : MovingMark := ⟨(parameter,vm,(fun i => (a i:Real.Angle)),pulseMark x t),kernel⟩
  have one : y'∈Unit₀ g := (nominalChartEnergy_original b c j g x hx v).symm.trans unit
  refine ⟨y',one,rfl,inCore,a,t,ha,ht,rfl,rfl,?_⟩
  exact Prod.ext rfl ((nominalStressCoordinate_at b c j hx (T v)).trans ((originalChartTensorEquiv j hx).apply_symm_apply v))

/-- The full nominal shapes on this material core, including all output
isometries and all admissible row names, lie in one compact family of
surjections chosen from the finite original reference rooms. -/
theorem FiniteGaussianChartRooms.compact_nominal_complete_row_family
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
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
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ K : Set (Fibre→L[ℝ] CriticalEmbedding.E h),IsCompact K ∧ (∀ C∈K,Surjective C) ∧
      ∀ w∈B,let x := (extChartAt IM c).symm w.1.1
        ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
        ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
          (completeObservationMap late (Nrm x) frame).comp (A w.1)∈K := by
  intro c B A
  let X := Host₀×Fibre
  let Y := CriticalEmbedding.E h
  let A₀ (w : X) := A w.1
  let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray
    parameter bounded c j
  let D₂ (w : X) := D₁ w.1
  let point (w : X) := w.1.1
  let mat := (extChartAt IM c).symm ∘ point
  obtain ⟨compact,insideChart,cA,cD,all⟩ :=
    FiniteGaussianChartRooms.nominal_unit_sampling_fields
      (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
      (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
      (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old regular order
      r κ jets total geometry hr hk chart cores compactCores inside menus i geom smooth hf hd hsf hds solved
      labels metric positive coords
  have cp : ContDiff ℝ ∞ point := contDiff_fst.comp contDiff_fst
  let Room := ReferenceOutputRoom f B mat labels
  have win (w : X) (hw : w∈B) :
      ∃ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm (mat w),
        let T := completeObservationMap labels (Nrm (mat w)) frame
        T (A₀ w w.2)=0 ∧ InstalledCubicSuccess j metric coords (T.comp (A₀ w))
          (((ContinuousLinearMap.compL ℝ Fibre Obs₀ Y) T).comp (D₂ w)) w.2 (1:ℝ) := by
    let fr := originalGaussianBasis (f:=f) imm (mat w)
    have ar : n-1=(2*n-1)-n := by omega
    let b₁ : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm (mat w) := ar ▸ fr
    exact ⟨b₁,all 1 (Or.inl rfl) w hw b₁⟩
  let orbit (room : Room) : Set (Fibre→L[ℝ] Y) :=
    outputOrbitShape (room.shape A₀) '' (room.core ×ˢ orthogonalOutputActions Y)
  have each (room : Room) : IsCompact (orbit room) ∧ ∀ C∈orbit room,Surjective C := by
    let O := room.core ×ˢ orthogonalOutputActions Y
    let op := outputOrbitShape (room.shape A₀)
    have co : ContinuousOn (room.shape A₀) room.core :=
      room.continuousCarrier.clm_comp (cA.mono room.subset)
    have coc : ContinuousOn op O := continuous_snd.continuousOn.clm_comp
      (co.comp continuous_fst.continuousOn (fun p hp => hp.1))
    have kc : IsCompact (op '' O) := (room.compact.prod (isCompact_orthogonalOutputActions (N:=Y))).image_of_continuousOn coc
    have ko : ∀ T∈op '' O,Surjective T := by
      rintro _ ⟨⟨w,T⟩,⟨hw,hT⟩,rfl⟩
      have elected := (ReferenceOutputRoom.nominal_data j metric positive coords A₀ D₂ Prod.snd
        (fun _ => 1) win room w hw).2
      obtain ⟨_,_,_,onto,rest⟩ := elected
      let iso : Y→ₗᵢ[ℝ] Y := ⟨T.toLinearMap,hT⟩
      exact ((LinearMap.injective_iff_surjective (f:=T.toLinearMap)).mp iso.injective).comp onto
    exact ⟨kc,ko⟩
  obtain ⟨I,cover⟩ := finite_actual_reference_rooms (f:=f) href imm c point cp B compact insideChart labels
  let family := ⋃ s : I,orbit s.val
  have kc : IsCompact family := isCompact_iUnion (fun s : I => (each s.val).1)
  refine ⟨family,kc,?_,?_⟩
  · intro F hF
    obtain ⟨s,inside⟩ := mem_iUnion.mp hF
    exact (each s.val).2 F inside
  · intro w hw x late frame
    obtain ⟨room,member,hit⟩ := cover w hw
    obtain ⟨T,hT,same,_⟩ := room.late_pair A₀ D₂ w hit late frame
    apply mem_iUnion.mpr
    refine ⟨⟨room,member⟩,⟨(w,T),⟨hit,hT⟩,?_⟩⟩
    exact same

/-- A single earlier radius controls *every* prescribed-unit stress of a nearby
full shape in any later orthonormal output frame. The returned original unit
stress belongs to the initial compact sampling source at the exact same
material, angular and pulse coordinates. -/
theorem FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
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
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let B := nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ θ₀>0,∀ w∈B,
      let x := (extChartAt IM c).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (A w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤θ₀ →
        Surjective F ∧ ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
          ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
            (w.1,u)∈B ∧ ‖v-u‖<tolerance := by
  intro c B A
  let X := Host₀×Fibre
  let point (w : X) := w.1.1
  let energy (p : X×Fibre) := nominalChartEnergy b c j g (point p.1,p.2)
  obtain ⟨compact,insideChart,_,_,_⟩ :=
    FiniteGaussianChartRooms.nominal_unit_sampling_fields
      (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
      (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
      (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old regular order
      r κ jets total geometry hr hk chart cores compactCores inside menus i geom smooth hf hd hsf hds solved
      labels metric positive coords
  have cp : ContDiff ℝ ∞ point := contDiff_fst.comp contDiff_fst
  have energyC : ContinuousOn energy (B ×ˢ univ) :=
    (nominalChartEnergy_continuousOn b c j g).comp
      (((cp.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn)
      (fun p h => ⟨insideChart p.1 h.1,mem_univ _⟩)
  have en (w : X) (hw : w∈B) (v : Fibre) := nominalChartEnergy_quadratic b c j g (insideChart w hw) v
  obtain ⟨family,kFamily,full,contains⟩ := FiniteGaussianChartRooms.compact_nominal_complete_row_family
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus i geom smooth hf hd hsf hds solved
    labels metric positive coords
  obtain ⟨δ₁,hδ,«near»⟩ := compact_energy_kernel_approximation B compact family kFamily full energy energyC
    (fun w hw v => (en w hw v).1) (fun w hw v => (en w hw v).2) tolerance htol
  obtain ⟨δ₂,pos₂,fullNear⟩ := compact_full_row_rank_radius family kFamily full
  refine ⟨min δ₁ δ₂,lt_min hδ pos₂,?_⟩
  intro w hw x late frame C₁ F close
  have member : C₁∈family := contains w hw late frame
  refine ⟨fullNear C₁ member F (close.trans (min_le_right _ _)),?_⟩
  have recover := «near» w hw C₁ member F (close.trans (min_le_left _ _))
  intro v member unit
  obtain ⟨u,ku,eu,vu⟩ := recover v member unit
  refine ⟨u,ku,eu,?_,vu⟩
  exact nominalUnitChartCore_replace_stress b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j g (cores i) (inside i) hf solved w hw u eu late frame ku

theorem FiniteGaussianChartRooms.nominal_unit_kernel_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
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
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let B := nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ θ₀>0,∀ w∈B,
      let x := (extChartAt IM c).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (A w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤θ₀ →
        ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
          ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
            (w.1,u)∈B ∧ ‖v-u‖<tolerance := by
  obtain ⟨θ₀,pos₀,all⟩ := FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus i geom smooth hf hd hsf hds solved
    labels metric positive coords tolerance htol
  refine ⟨θ₀,pos₀,?_⟩
  intro w hw x late frame C₁ F close
  exact (all w hw late frame F close).2

include spray in
/-- Rank-nullity supplies the first marked unit stress at a free physical
base. It is needed only to enter the compact source. The stress used in
a subsequent recovery is selected from the actual perturbed kernel. -/
theorem nominalUnitChartCore_has_fiber
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (core : Set M) (inside : core⊆(chart₀).source) (x : M) (hx : x∈core) (a : Vel) (t : ℝ)
    (ha : a∈Metric.closedBall (0:Vel) Real.pi) (ht : t∈Icc (-Real.pi) Real.pi)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x)
    (dim : finrank ℝ (CriticalEmbedding.E h)<finrank ℝ Fibre) :
    ∃ v : Fibre,((chart₀ x,a,t),v)∈chartShell g core := by
  let p : Host₀ := (chart₀ x,a,t)
  let A := (completeObservationMap labels (Nrm x) frame).comp (C₀ p)
  have nonzero : A.ker≠⊥ := by
    intro zero
    have injective : Injective A := LinearMap.ker_eq_bot.mp zero
    exact dim.not_ge (LinearMap.finrank_le_finrank_of_injective (f:=A.toLinearMap) injective)
  obtain ⟨v,hv,nz⟩ := A.ker.ne_bot_iff.mp nonzero
  let energy (q : Model×Fibre) := nominalChartEnergy b c j g q
  let u := energyUnitRadial energy (chart₀ x) v
  have quadratic := nominalChartEnergy_quadratic b c j g ((chart₀).map_source (inside hx)) v
  have unit := energyUnitRadial_one energy (chart₀ x) v (quadratic.1 nz) quadratic.2
  have ku : u∈A.ker := A.ker.smul_mem _ hv
  let Q := (originalChartTensorEquiv j (inside hx)).symm u
  have phys := (nominalPacketShape_named_kernel b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j x (inside hx) a t hf solved labels frame u).mp ku
  let s : TS₀ := TotalSpace.mk' (SymmetricSquare Model) x Q
  let y : MovingMark := ⟨(parameter,s,(fun i => (a i : Real.Angle)),pulseMark x t),phys⟩
  have yu : y∈Unit₀ g := (nominalChartEnergy_original b c j g x (inside hx) u).symm.trans unit
  refine ⟨u,y,yu,rfl,hx,a,t,ha,ht,rfl,rfl,?_⟩
  exact Prod.ext rfl ((nominalStressCoordinate_at b c j (inside hx) Q).trans
    ((originalChartTensorEquiv j (inside hx)).apply_symm_apply u))


/-- The paid radius on one numerical material chart, before a terminal
history or an output frame is chosen. -/
def NominalUnitKernelRecoveryAt
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (h : ℕ) (δ₁ tolerance : ℝ) : Prop :=
  ∀ w∈chartShell g materialCore,
      let x := (chart₀).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤δ₁ →
        ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
        ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
          (w.1,u)∈chartShell g materialCore ∧ ‖v-u‖<tolerance

/-- The output-rank allowance uses the same compact material shell and permits
every late orthonormal normal frame and ordering of the same full output. -/
def NominalFullRowRankAt
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (h : ℕ) (δ₁ : ℝ) : Prop :=
  ∀ w∈chartShell g materialCore,
    let x := (chart₀).symm w.1.1
    ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
    ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤δ₁ → Surjective F

/-- A reserve for the full right-inverse operator and its derivatives at
every shape purchased in this material chart. -/
def NominalMetricRowJetsAt
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (h : ℕ) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (order : ℕ) (δ₁ price : ℝ) : Prop :=
  ∀ w∈chartShell g materialCore,let x := (chart₀).symm w.1.1
    ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
    ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let nominal := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-nominal‖≤δ₁ →
        FullMetricRowJetPrice metric order price F

/-- Full weighted inverse and both full linear readers on the same closed neighborhood. -/
def NominalMeanReaderJetsAt
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (h : ℕ) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (order : ℕ) (δ₁ price : ℝ) : Prop :=
  ∀ w∈chartShell g materialCore,let x := (chart₀).symm w.1.1
    ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
    ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let nominal := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-nominal‖≤δ₁ →
        FullMetricRowJetPrice metric order price F ∧ FullMeanReaderJetPrice metric order price F

/-- The finite chart family, both signs and every orthonormal output basis share
one radius. Each finite jet order has its own price on that same closed tube. -/
theorem FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (early : ℝ) (earlyPos : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∀ jetOrder : ℕ,∃ price>0,∀ i : J,
      NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h metric jetOrder δ₁ price := by
  classical
  have each (i : J) := FiniteGaussianChartRooms.compact_nominal_complete_row_family
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus i geom smooth hf hd hsf hds solved
    labels metric positive coords
  choose family compact full contains using each
  let K := ⋃ i : J,family i
  have kc : IsCompact K := isCompact_iUnion compact
  have ko : ∀ A∈K,Surjective A := by
    intro A hA
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    exact full i A hi
  obtain ⟨radius,hradius,surj⟩:=compact_full_row_rank_radius K kc ko
  let δ₁:=min radius early
  have posδ:0<δ₁:=lt_min hradius earlyPos
  have common:∀ C∈K,∀ F:Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C‖≤δ₁ → Surjective F:=by
    intro C hC F close
    exact surj C hC F (close.trans (min_le_left _ _))
  refine ⟨δ₁,posδ,min_le_right _ _,?_⟩
  intro jetOrder
  obtain ⟨price,hprice,paid⟩:=compact_full_metric_and_mean_jets_on_paid_tube K kc δ₁ posδ common
    metric positive jetOrder
  refine ⟨price,hprice,?_⟩
  intro i w hw x late frame nominal F close
  exact paid nominal (mem_iUnion.mpr ⟨i,contains i w hw late frame⟩) F close

theorem FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (jetOrder : ℕ) (early : ℝ) (earlyPos : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∃ price>0,∀ i : J,
      NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h metric jetOrder δ₁ price := by
  obtain ⟨δ₁,hδ,cap,all⟩:=FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus geom smooth hf hd hsf hds solved
    labels metric positive coords early earlyPos
  exact ⟨δ₁,hδ,cap,all jetOrder⟩

theorem FiniteGaussianChartRooms.finite_nominal_metric_row_jet_window
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (jetOrder : ℕ) (early : ℝ) (earlyPos : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∃ price>0,∀ i : J,
      NominalMetricRowJetsAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h metric jetOrder δ₁ price := by
  obtain ⟨δ₁,hδ,cap,price,hp,pays⟩ := FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus geom smooth hf hd hsf hds solved
    labels metric positive coords jetOrder early earlyPos
  refine ⟨δ₁,hδ,cap,price,hp,?_⟩
  intro i w hw x late frame nominal F close
  exact (pays i w hw late frame F close).1

theorem FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (tolerance : ℝ) (htol : 0<tolerance) :
    ∃ δ₁>0,∀ i : J,NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j g (cores i) h δ₁ ∧
      NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  classical
  have each (i : J) := FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus i geom smooth hf hd hsf hds solved
    labels metric positive coords tolerance htol
  choose price posPrice applies using each
  obtain ⟨δ₁,pos₁,bound⟩ := positive_floor_on_finset price posPrice Finset.univ
  refine ⟨δ₁,pos₁,?_⟩
  intro i
  constructor
  · intro w hw x late frame C₁ F close
    exact (applies i w hw late frame F (close.trans (bound i (Finset.mem_univ i)))).1
  · intro w hw x late frame C₁ F close
    exact (applies i w hw late frame F (close.trans (bound i (Finset.mem_univ i)))).2

theorem FiniteGaussianChartRooms.finite_nominal_unit_kernel_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (tolerance : ℝ) (htol : 0<tolerance) :
    ∃ δ₁>0,∀ i : J,NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  obtain ⟨δ₁,hδ,all⟩ := FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus geom smooth hf hd hsf hds solved
    labels metric positive coords tolerance htol
  exact ⟨δ₁,hδ,fun i => (all i).2⟩

end PhysicalEnergyTransport
end NominalUnitShell
end OriginalNominalPacket
end ReachedTime

#print axioms nominalUnitChartCore_replace_stress
#print axioms FiniteGaussianChartRooms.compact_nominal_complete_row_family
#print axioms FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window
#print axioms FiniteGaussianChartRooms.finite_nominal_metric_row_jet_window
#print axioms FiniteGaussianChartRooms.finite_nominal_unit_kernel_recovery

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
