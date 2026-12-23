import CriticalEmbedding.Coefficients.NativeMaterialEnergyTransportCore
import CriticalEmbedding.Coefficients.NativeMaterialReachedTargets
import CriticalEmbedding.Coefficients.NativeMaterialTerminalPrices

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
local notation "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)


section NominalUnitShell

local notation "TS₀" => TotalSpace (SymmetricSquare Model) (fun x : M => Old x)
local notation "Tr₀" => trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
local notation "Unit₀" g₀:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
  (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g₀ materialRad baseField
local notation "chartShell" g:arg core:arg => nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
  weight Radii baseField parameter bounded c j (g) (core)

section PhysicalEnergyTransport

private theorem original_terminal_property_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (δ₁ : ℝ)
    (property : (Fibre→L[ℝ] CriticalEmbedding.E h)→Prop)
    (pays : ∀ w∈chartShell g materialCore,let x := (chart₀).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let nominal := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-nominal‖≤δ₁ → property F) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        property F := by
  intro x hc hx s angle t pt canonical late frame F close
  have dim := nominalNativeOutputDimension b «D» j x late
  have dn : finrank ℝ Model=n := by simpa using b.equivFun.finrank_eq
  have fewer : finrank ℝ (CriticalEmbedding.E h)<finrank ℝ Fibre := by omega
  have ha : angle∈Metric.closedBall (0:Vel) Real.pi := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound Φ (s:ℝ) x
  obtain ⟨anchor,mem⟩ := nominalUnitChartCore_has_fiber b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j g materialCore inside x hc angle
    (nominalPulseRepresentative t) ha (nominalPulseRepresentative_mem t) hf solved late frame fewer
  have same : C₀ pt=C₀ canonical := congrArg Prod.fst
    (nominalPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded c j (chart₀ x) angle t)
  have step := pays (pt,anchor) mem
  change let x' := (chart₀).symm (chart₀ x)
         ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
         ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x',
         let C₁ := (completeObservationMap late (Nrm x') frame).comp (C₀ pt)
         ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤δ₁ → property F at step
  rw [(chart₀).left_inv hx] at step
  apply step late frame F
  rwa [same]

/-- The earlier full rank reserve holds at the actual terminal material point. -/
theorem original_terminal_full_rank_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (δ₁ : ℝ)
    (rank : NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h δ₁) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        Surjective F := by
  exact original_terminal_property_at (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
    (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
    (strength:=strength) (weight:=weight) (rp:=rp) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    g materialCore inside hf solved δ₁ (fun F => Surjective F) rank

/-- Apply the earlier right-inverse price at the actual terminal material
point, for the original unwrapped pulse and any later frame. -/
theorem original_terminal_metric_row_jets_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (order : ℕ) (δ₁ price : ℝ)
    (bought : NominalMetricRowJetsAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h metric order δ₁ price) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        FullMetricRowJetPrice metric order price F := by
  exact original_terminal_property_at (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
    (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
    (strength:=strength) (weight:=weight) (rp:=rp) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    g materialCore inside hf solved δ₁ (FullMetricRowJetPrice metric order price) bought

/-- The two actual complete readers at the original material point satisfy the
same early bound, for any subsequent full stress demand. -/
theorem original_terminal_mean_reader_jets_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (order : ℕ) (δ₁ price : ℝ)
    (bought : NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h metric order δ₁ price) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        FullMetricRowJetPrice metric order price F ∧ FullMeanReaderJetPrice metric order price F := by
  exact original_terminal_property_at (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
    (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
    (strength:=strength) (weight:=weight) (rp:=rp) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    g materialCore inside hf solved δ₁ (fun F => FullMetricRowJetPrice metric order price F ∧ FullMeanReaderJetPrice metric order price F) bought

/-- Consume the earlier compact full-row price in the actual spatial chart:
the point is the inverse chart image of the exact coordinate, and the
terminal row is compared at that same point in the later output frame. -/
theorem original_terminal_spatial_position_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (order : ℕ) (δ₁ price : ℝ)
    (bought : NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h metric order δ₁ price)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : OpenPartialHomeomorph M X) (y : X) (hy : y∈e.target) (material : e.symm y∈materialCore)
    (s : Scale) (late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (output : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm (e.symm y))
    (row : X→Fibre→L[ℝ] CriticalEmbedding.E h) (demand : X→StrongDual ℝ Fibre)
    (frame : X→CriticalEmbedding.E h→L[ℝ] Y) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (sf : ContDiffOn ℝ ∞ frame Ω)
    (atPoint : y∈Ω)
    (close : let x := e.symm y
      let p := (chart₀ x,centeredMaterialAngle Φ (s:ℝ) x,(rp:ℝ)⁻¹*(data₁).pulsePhase x)
      ‖row y-(completeObservationMap late (Nrm x) output).comp (C₀ p)‖≤δ₁) :
    let coeff := fun v => (-1/2:ℝ) • metricRowCoefficient metric (row v) (demand v)
    let pos := fun v => frame v ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm (coeff v))
    e (e.symm y)=y ∧
    (∀ k≤order,‖iteratedFDeriv ℝ k coeff y‖≤(1/2:ℝ)*spatialMeanReaderFee row demand y order k price ∧
      ‖iteratedFDeriv ℝ k pos y‖≤spatialNormalPositionFee row demand frame y order k price) ∧
    ∀ width:ℝ,0≤width→∀ k,k+1≤order→width^k*‖iteratedFDeriv ℝ k (fderiv ℝ pos) y‖≤
      width^k*spatialNormalPositionFee row demand frame y order (k+1) price := by
  intro coeff pos
  obtain ⟨hR,hP⟩ := original_terminal_mean_reader_jets_at
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=_) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (strength:=strength) (weight:=weight) (rp:=rp)
    (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter) (bounded:=bounded)
    (c:=c) (j:=j) g materialCore inside hf solved metric order δ₁ price bought
    (e.symm y) material (inside material) s late output (row y) close
  refine ⟨e.right_inv hy,?_,?_⟩
  · intro k hk
    exact ⟨FullMeanReaderJetPrice.spatial_normal_mean metric positive row demand opened sr sd y atPoint
        order price hR hP k hk,FullMeanReaderJetPrice.spatial_normal_position metric positive
        row demand frame opened sr sd sf y atPoint order price hR hP k hk⟩
  · intro width hw k hk
    exact FullMeanReaderJetPrice.weighted_normal_position metric positive row demand frame opened sr sd
      sf y atPoint order price hR hP width hw k hk

/-- Recover the same full forcing in the original terminal chart while
paying its weighted row and kernel parts from the early physical window. -/
theorem original_terminal_weighted_demand_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (order : ℕ) (δ₁ price : ℝ)
    (bought : NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h metric order δ₁ price)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : OpenPartialHomeomorph M X) (y : X) (hy : y∈e.target) (material : e.symm y∈materialCore)
    (s : Scale) (late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (output : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm (e.symm y))
    (row : X→Fibre→L[ℝ] CriticalEmbedding.E h) (demand : X→StrongDual ℝ Fibre)
    (patchWeight : X→ℝ) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (sw : ContDiffOn ℝ ∞ patchWeight Ω)
    (atPoint : y∈Ω)
    (close : let x := e.symm y
      let p := (chart₀ x,centeredMaterialAngle Φ (s:ℝ) x,(rp:ℝ)⁻¹*(data₁).pulsePhase x)
      ‖row y-(completeObservationMap late (Nrm x) output).comp (C₀ p)‖≤δ₁) :
    let T := demand y
    let F := row y
    let a := fun z => patchWeight z • fullRowDemand metric (row z) (demand z)
    let b := fun z => patchWeight z • fullKernelDemand metric (row z) (demand z)
    e (e.symm y)=y ∧ (a y+b y=patchWeight y • T) ∧
    (∀ Q∈F.ker,a y Q=0 ∧ b y Q=patchWeight y*T Q) ∧
    metricRowCoefficient metric F (a y)=patchWeight y • metricRowCoefficient metric F T ∧
    metricRowCoefficient metric F (b y)=0 ∧
    ∀ k≤order,let fee := spatialWeightedDemandFee row demand patchWeight y order k price
      ‖iteratedFDeriv ℝ k a y‖≤fee ∧ ‖iteratedFDeriv ℝ k b y‖≤fee := by
  intro T F rowPart kernelPart
  obtain ⟨hR,hP⟩ := original_terminal_mean_reader_jets_at
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=_) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (strength:=strength) (weight:=weight) (rp:=rp)
    (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter) (bounded:=bounded)
    (c:=c) (j:=j) g materialCore inside hf solved metric order δ₁ price bought
    (e.symm y) material (inside material) s late output (row y) close
  obtain ⟨sum,ker,same,zero⟩ := fullDemandParts_weighted metric positive F hR.1 T (patchWeight y)
  refine ⟨e.right_inv hy,sum,ker,same,zero,?_⟩
  intro k hk
  exact FullMeanReaderJetPrice.weighted_spatial_demand_parts metric positive row demand patchWeight
    opened sr sd sw y atPoint order price hR hP k hk

/-- The original material window pays the full row and kernel reader prices at this
terminal point. The three spatial jet bounds are for its actual row, unweighted
forcing, and single cutoff on the specified observation set. -/
theorem original_terminal_dilated_demand_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (order : ℕ) (δ₁ price : ℝ)
    (bought : NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h metric order δ₁ price)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : OpenPartialHomeomorph M X) (y : X) (hy : y∈e.target) (material : e.symm y∈materialCore)
    (s : Scale) (late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (output : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm (e.symm y))
    (row : X→Fibre→L[ℝ] CriticalEmbedding.E h) (demand : X→StrongDual ℝ Fibre)
    (patchWeight : X→ℝ) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (sw : ContDiffOn ℝ ∞ patchWeight Ω)
    (atPoint : y∈Ω) (v : Scale) {B : Set X} (obs : y∈B) {R D₀ W : ℝ}
    (rj : WeightedJetBound order v B row R) (dj : WeightedJetBound order v B demand D₀)
    (wj : WeightedJetBound order v B patchWeight W)
    (close : let x := e.symm y
      let p := (chart₀ x,centeredMaterialAngle Φ (s:ℝ) x,(rp:ℝ)⁻¹*(data₁).pulsePhase x)
      ‖row y-(completeObservationMap late (Nrm x) output).comp (C₀ p)‖≤δ₁) :
    let T := demand y
    let F := row y
    let a := fun z => patchWeight z • fullRowDemand metric (row z) (demand z)
    let b := fun z => patchWeight z • fullKernelDemand metric (row z) (demand z)
    e (e.symm y)=y ∧ (a y+b y=patchWeight y • T) ∧
    (∀ Q∈F.ker,a y Q=0 ∧ b y Q=patchWeight y*T Q) ∧
    metricRowCoefficient metric F (a y)=patchWeight y • metricRowCoefficient metric F T ∧
    metricRowCoefficient metric F (b y)=0 ∧
    ∀ k≤order,
      let H := 1+((order:ℝ)+1)*R
      let fee := W*D₀*(2^order+price*(order.factorial:ℝ)*(2+H)^order)
      (v:ℝ)^k*‖iteratedFDeriv ℝ k a y‖≤fee ∧ (v:ℝ)^k*‖iteratedFDeriv ℝ k b y‖≤fee := by
  intro T F rowPart kernelPart
  obtain ⟨hR,hP⟩ := original_terminal_mean_reader_jets_at
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=_) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (strength:=strength) (weight:=weight) (rp:=rp)
    (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter) (bounded:=bounded)
    (c:=c) (j:=j) g materialCore inside hf solved metric order δ₁ price bought
    (e.symm y) material (inside material) s late output (row y) close
  obtain ⟨sum,ker,same,zero⟩ := fullDemandParts_weighted metric positive F hR.1 T (patchWeight y)
  refine ⟨e.right_inv hy,sum,ker,same,zero,?_⟩
  intro k hk
  exact FullMeanReaderJetPrice.dilated_weighted_demand_parts metric positive row demand patchWeight
    opened sr sd sw v order rj dj wj y atPoint obs price hR hP k hk

/-- Use one *already purchased* operator radius on the actual terminal
history. Only the universal conclusion on the compact nominal shell is
passed from the earlier stage. Neither the radius nor the metric
normalization is chosen again at this width or at this output basis. -/
theorem original_terminal_kernel_recovery_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (δ₁ tolerance : ℝ)
    (recovery : NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h δ₁ tolerance) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        ∀ v∈F.ker,
        let V := (originalChartTensorEquiv j hx).symm v
        stressMetricForm g x V V=1 →
          ∃ Q : Old x,stressMetricForm g x Q Q=1 ∧
            Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
              (materialRawDecode parameter) (x,angles₀ s x,pulse₁ x) ∧
            (pt,originalChartTensorEquiv j hx Q)∈nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
              weight Radii baseField parameter bounded c j g materialCore ∧
            ‖v-originalChartTensorEquiv j hx Q‖<tolerance := by
  intro x hc hx s angle t pt canonical late frame F close v null V unit
  have dim := nominalNativeOutputDimension b «D» j x late
  have dn : finrank ℝ Model=n := by simpa using b.equivFun.finrank_eq
  have fewer : finrank ℝ (CriticalEmbedding.E h)<finrank ℝ Fibre := by omega
  have ha : angle∈Metric.closedBall (0:Vel) Real.pi := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound Φ (s:ℝ) x
  obtain ⟨anchor,mem⟩ := nominalUnitChartCore_has_fiber b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j g materialCore inside x hc angle
    (nominalPulseRepresentative t) ha (nominalPulseRepresentative_mem t) hf solved late frame fewer
  have same : C₀ pt=C₀ canonical := congrArg Prod.fst
    (nominalPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded c j (chart₀ x) angle t)
  have gain : nominalChartEnergy b c j g (chart₀ x,v)=1 :=
    (nominalChartEnergy_original b c j g x hx v).trans unit
  have step := recovery (pt,anchor) mem
  change let x' := (chart₀).symm (chart₀ x)
         ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
         ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x',
         let C₁ := (completeObservationMap late (Nrm x') frame).comp (C₀ pt)
         ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤δ₁ →
           ∀ v∈F.ker,nominalChartEnergy b c j g (chart₀ x,v)=1 →
           ∃ u∈C₁.ker,nominalChartEnergy b c j g (chart₀ x,u)=1 ∧
             (pt,u)∈nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
               parameter bounded c j g materialCore ∧ ‖v-u‖<tolerance at step
  rw [(chart₀).left_inv hx] at step
  have close' : ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ pt)‖≤δ₁ := by rwa [same]
  obtain ⟨u,ku,eu,um,uv⟩ := step late frame F close' v null gain
  let Q := (originalChartTensorEquiv j hx).symm u
  have unitQ : stressMetricForm g x Q Q=1 := (nominalChartEnergy_original b c j g x hx u).symm.trans eu
  have ket := (nominalPacketShape_named_kernel b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j x hx angle (nominalPulseRepresentative t) hf solved late frame u).mp ku
  have phase : (fun i => (angle i : Real.Angle))=angles₀ s x := by
    simpa only [sub_self,smul_zero,add_zero] using centeredMaterialAngle_reduces Φ (s:ℝ) x x
  have pulse : pulseMark x (nominalPulseRepresentative t)=pulse₁ x := by
    apply (nominalPulseRepresentative_mark weight bounded x t).trans
    exact (congrFun (incomingPulseMark_eq_weights data₁ graphCols graph₀ prior graphValid
      (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
        (graphValid).weight_abs) x).symm
  change Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
    (materialRawDecode parameter) (x,(fun i => (angle i : Real.Angle)),pulseMark x (nominalPulseRepresentative t)) at ket
  rw [phase,pulse] at ket
  have back : originalChartTensorEquiv j hx Q=u := (originalChartTensorEquiv j hx).apply_symm_apply u
  exact ⟨Q,unitQ,ket,back.symm ▸ um,back.symm ▸ uv⟩


/-- Every prescribed-unit stress of the complete perturbed terminal shape
is close in the chart norm to a prescribed-unit stress in the original
material kernel at the same material point, angle, and closed pulse. -/
theorem FiniteGaussianChartRooms.original_terminal_kernel_recovery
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
    (coords : Basis (Fin n) ℝ Model) (dim : finrank ℝ Fibre=finrank ℝ (CriticalEmbedding.E h)+finrank ℝ Model)
    (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ δ₁>0,∀ x∈cores i,∀ hx : x∈(extChartAt IM c).source,∀ s : Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := ((extChartAt IM c) x,angle,nominalPulseRepresentative t)
      let canonical := ((extChartAt IM c) x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (A canonical)‖≤δ₁ →
        ∀ v∈F.ker,
        let V := (originalChartTensorEquiv j hx).symm v
        stressMetricForm g x V V=1 →
          ∃ Q : Old x,stressMetricForm g x Q Q=1 ∧
            Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
              (materialRawDecode parameter) (x,angles₀ s x,pulse₁ x) ∧
            (pt,originalChartTensorEquiv j hx Q)∈nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
              weight Radii baseField parameter bounded c j g (cores i) ∧
            ‖v-originalChartTensorEquiv j hx Q‖<tolerance := by
  intro c A
  obtain ⟨δ₁,hδ,all⟩ := FiniteGaussianChartRooms.nominal_unit_kernel_recovery
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus i geom smooth hf hd hsf hds solved
    labels metric positive coords tolerance htol
  refine ⟨δ₁,hδ,?_⟩
  exact original_terminal_kernel_recovery_at
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    (σ:=σ) (strength:=strength) (u:=u) (height:=height) (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi)
    (door:=door) (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes) (rp:=rp)
    (up:=up) (gap:=gap) g (cores i) (inside i) hf solved δ₁ tolerance all

end PhysicalEnergyTransport

end NominalUnitShell

end OriginalNominalPacket

end ReachedTime

section ElectedNamedTranspose

attribute [local irreducible] MaterialKernelPatch.rawSchurGroupAt MaterialKernelPatch.rawSignedCubic
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.gaussianLeftTensor
  cubicKernelCoordinatesEquiv

open CriticalEmbedding.ThirdBatch06
local notation "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a)
  ((P).within_support (materialRawDecode p,a) ha) imm
local notation "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)
attribute [local instance] SpectralRoomShared.formAddGroup

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
  {q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm).ker}
  {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))} {sign : ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2)))
    (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2))))
    (originalMaterialPivot pivot) (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)
local notation "Groups" => Fin (n/(17*96))
local notation "Mark" w:arg => sprayMark ord (μ (w).1.2)
local notation "At" w:arg => S P (w).1.1 (w).1.2
local notation "CmpAt" w:arg hx:arg => Cmp P (w).1.1 (w).1.2 hx imm
local notation "Target" L:arg => P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) (L).u (L).right (L).left


variable {b}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}



set_option maxHeartbeats 2400000 in
/-- For an actual elected room, the coordinates obtained by solving the full
transpose agree, row by row, with the original Gaussian reader. The four
contractions of the terminal target use these two named readers on all 96
original left tensors and this same complete derivative. -/
theorem MaterialKernelPatch.RawSignedProgram.terminal_group_named_transpose
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (within : w∈L.region)
    (hp : w.1∈P.rawSource) (group : Groups)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (gonto : Surjective (Hold (Mark w))) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r)) (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (j : H≃ₗ[ℝ] SymmetricSquare Model) (metric : H≃L[ℝ] StrongDual ℝ H)
    (positive : ∀ Q : H,Q≠0 → 0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model→L[ℝ] H→L[ℝ] CriticalEmbedding.E h) :
    let p := w.1.1
    let x := w.1.2
    let mark := μ x
    let cot := P.cotangentReindex (At w) (P.within_support (materialRawDecode p,x) hp)
    let change := cot.trans (originalChartCotangentEquiv chart)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord) radius B mark names frame p
    let shape := chartNamedShape j chart packet.toLinearMap
    let Q := fun i => P.gaussianLeftTensor b q a ha imm p x hp (L.left group w i)
    let angle := L.u group w
    let rights := L.right group w
    let e := fun k => P.gaussianNormalRead p x hp names frame angle (rights k)
    let t := fun k => namedOriginalJetTable j chart coords jet (change (rights k)) Q (e k)
    (∀ k,namedMixedStressRow j metric shape (change angle) (change (rights k))=e k) ∧
    (∀ k (f₁ : Fin h→ℝ),
      (∀ A : Old mark.1.1,∑ l,f₁ l*(packet A) l=originalPolarRow mark.1.1 (cot angle) (cot (rights k)) A) ↔
        f₁=e k) ∧
    L.terminalGroupTarget w hp group names frame j metric coords chart jet=
      cubicStructuredReading (fun ν σ => (t ν).1.transpose*(t σ).2) := by
  intro p x mark cot change packet shape Q angle rights e t
  have hphys := L.physical w within
  have htail := hphys.choose_spec.2.2.2.2
  have onto' := htail.choose
  have members := htail.choose_spec.choose
  have reads (k : Fin 2) :=
    P.gaussian_full_shape_tables b width spray p x hp imm onto' gonto names frame j metric positive chart
      angle (rights k) (members group k) Q coords jet
  have hcot : cot = (originalChartCotangentEquiv (P.material_source x (P.within_support (materialRawDecode p,x) hp))).symm :=
    LinearEquiv.ext fun _ => rfl
  have hchange : change = (originalChartCotangentEquiv (P.material_source x (P.within_support (materialRawDecode p,x) hp))).symm.trans
      (originalChartCotangentEquiv chart) :=
    congrArg (fun e₀ => e₀.trans (originalChartCotangentEquiv chart)) hcot
  have hreadEq (k : Fin 2) :
      metricRowCoefficient metric shape (mixedStressCovector j (change angle) (change (rights k))) =
        chartOutputCovector (e k) := by
    rw [hchange]
    exact (reads k).2.1
  have hker (k : Fin 2) :
      mixedStressPencil j shape (change angle) (change (rights k)) = 0 := by
    rw [hchange]
    exact (reads k).1
  have names_eq (k : Fin 2) :
      namedMixedStressRow j metric shape (change angle) (change (rights k))=e k := by
    funext l
    change metricRowCoefficient metric shape (mixedStressCovector j (change angle) (change (rights k)))
      ((EuclideanSpace.basisFun (Fin h) ℝ) l)=e k l
    rw [hreadEq k,chartOutputCovector_coordinates]
  have ontoShape : Surjective shape :=
    (P.gaussian_full_shape_pencil b width spray p x hp imm onto' gonto names frame j chart).1
  have back (u : Cov) : (change u).comp (chart_tangent_equiv chart).choose.toContinuousLinearMap=cot u :=
    ContinuousLinearMap.ext fun v => congrArg (cot u) ((chart_tangent_equiv chart).choose.symm_apply_apply v)
  have on_original (A : Old mark.1.1) (i : Fin h) :
      shape (originalChartTensorEquiv j chart A) i=packet A i :=
    chartNamedShape_apply j chart packet.toLinearMap A i
  let left := fun i => originalChartTensorEquiv j chart (Q i)
  let tab := fun k => fullShapeJetTableFor j metric coords (shape,jet) (change angle) (change (rights k)) left
  have table (k : Fin 2) : tab k=t k :=
    (fullShapeJetTableFor_named j chart metric coords shape jet (change angle) (change (rights k)) Q).trans
      (congrArg (namedOriginalJetTable j chart coords jet (change (rights k)) Q) (names_eq k))
  refine ⟨names_eq,?_,?_⟩
  · intro k f₁
    have whole := named_full_transpose_iff j chart metric positive shape ontoShape (change angle)
      (change (rights k)) (hker k) f₁
    have hsum (A : Old mark.1.1) :
        ∑ l, f₁ l*(packet A) l = ∑ i, f₁ i*(shape (originalChartTensorEquiv j chart A)) i :=
      Finset.sum_congr rfl fun i _ => congrArg (f₁ i * ·) (on_original A i).symm
    have hrhs (A : Old mark.1.1) :
        originalPolarRow mark.1.1 (cot angle) (cot (rights k)) A =
        originalPolarRow mark.1.1
          ((change angle).comp (chart_tangent_equiv chart).choose.toContinuousLinearMap)
          ((change (rights k)).comp (chart_tangent_equiv chart).choose.toContinuousLinearMap) A :=
      congrArg₂ (fun u v => originalPolarRow mark.1.1 u v A) (back angle).symm (back (rights k)).symm
    constructor
    · intro h
      exact (whole.mp fun A => ((hsum A).symm.trans (h A)).trans (hrhs A)).trans (names_eq k)
    · intro h A
      exact ((hsum A).trans (whole.mpr (h.trans (names_eq k).symm) A)).trans (hrhs A).symm
  · have htarget : L.terminalGroupTarget w hp group names frame j metric coords chart jet =
        pairStructuredReading (fun k => (tab k).1,fun k => (tab k).2) := rfl
    have hprod : pairStructuredReading (fun k => (tab k).1,fun k => (tab k).2) =
        cubicStructuredReading (fun ν σ => (tab ν).1.transpose*(tab σ).2) :=
      pairStructuredReading_prod (fun k => (tab k).1) (fun k => (tab k).2)
    have htabEq : (fun ν σ => (tab ν).1.transpose*(tab σ).2) =
        (fun ν σ => (t ν).1.transpose*(t σ).2) := by
      funext ν σ
      exact congrArg₂ (fun a b => a.1.transpose*b.2) (table ν) (table σ)
    exact htarget.trans (hprod.trans (congrArg cubicStructuredReading htabEq))

end ElectedNamedTranspose

#print axioms original_terminal_full_rank_at
#print axioms original_terminal_metric_row_jets_at
#print axioms original_terminal_mean_reader_jets_at
#print axioms original_terminal_spatial_position_at
#print axioms original_terminal_weighted_demand_at
#print axioms original_terminal_dilated_demand_at
#print axioms original_terminal_kernel_recovery_at
#print axioms FiniteGaussianChartRooms.original_terminal_kernel_recovery
#print axioms MaterialKernelPatch.RawSignedProgram.terminal_group_named_transpose

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
