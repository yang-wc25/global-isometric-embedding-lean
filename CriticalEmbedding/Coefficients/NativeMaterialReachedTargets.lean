import CriticalEmbedding.Coefficients.NativeMaterialSpectralCharts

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
/-- The actual scaled terminal model whose derivative enters the two funded
reads. Its value includes the registered model and the packet acceleration. -/
def reachedMaterialModel (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M)
    (center : Model) (s : Scale) (y : Model) : Fibre →L[ℝ] CriticalEmbedding.E q :=
  let inv := (extChartAt IM c).symm
  let point := fun v : Model => center+(s:ℝ) • v
  let packet := carriedMainPacket (chartFourier inv) (materialChartDebit debit inv)
    (fun v : Model => splitAt (inv v)) id
  let F := fullFrame inv point
  terminalTensorStressRead j
    (F.model strength point y+readTensor (F.reader strength y) (packetAcceleration packet center s y))

local notation "ActualJet" j:arg c:arg center:arg s:arg y:arg => (fderiv ℝ (reachedMaterialModel («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
    (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap) (names:=names) (S:=S)
    (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
    (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j c center s) y)

/-- Evaluate the physical estimate on an original tensor and tangent, using the
actual unit pulse of the chart and the angle of the reached correction. -/
theorem ElectedPricedJetReadAt.original_tensor_direction
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (center : Model) (s : Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target) (e : Fin q → ℝ) (cap : ℝ)
    (read : paidAt j b c center s y hy e cap)
    (mark : UnitMark) (loc : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      sprayMark ord₄ mark=(x,angles₀ s x,pulse₁ x))
    (source : mark.1.1∈(extChartAt IM c).source) (Q : Old mark.1.1) (v : TangentSpace IM mark.1.1) :
    let X := (chart_tangent_equiv source).choose v
    let A := originalChartTensorEquiv j source Q
    let val := physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 Q mark.2
      (materialMarkColumn (f := f) ord₄ materialRad baseField mark parameter) names (basis mark.1.1) e v
    ‖chartOutputCovector e ((ActualJet j c center s y) X A)-val‖≤cap*‖X‖*‖A‖ := by
  rcases mark with ⟨⟨x,t⟩,a⟩
  have pointEq : x=(extChartAt IM c).symm (center+(s:ℝ) • y) := congrArg Prod.fst loc
  subst x
  let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
  let Φ := masterSlowMap (fundedTorusAxis n) raw
  have ae : a=angles₀ s x := congrArg (fun k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) => k.2.1) loc
  have te : sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ t=pulse₁ x :=
    congrArg (fun k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) => k.2.2) loc
  have torusEq : (fun i => ((centeredMaterialAngle Φ (s:ℝ) x) i : Real.Angle))=a := by
    rw [ae]
    simpa only [sub_self,smul_zero,add_zero] using centeredMaterialAngle_reduces Φ (s:ℝ) x x
  have cols : (fun i => electedField i x)=materialMarkColumn (f := f) ord₄ materialRad baseField ((x,t),a) parameter := by
    funext i
    rw [materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1 materialRad baseField spray]
    apply ContinuousLinearMap.ext
    intro h
    apply Subtype.ext
    simp only [SliceCoordinates.electedSliceColumn,ContinuousLinearMap.coe_codRestrict_apply,te]
  let X := (chart_tangent_equiv source).choose v
  let A := originalChartTensorEquiv j source Q
  have amount := (read A X).2
  change ‖chartOutputCovector e ((ActualJet j c center s y) X A)-
    physicalFastCovector «D» raw z sf d ds δ C code x ((originalChartTensorEquiv j source).symm A)
      (fun i => ((centeredMaterialAngle Φ (s:ℝ) x) i : Real.Angle))
      (fun i => electedField i x) names (basis x) e ((chart_tangent_equiv source).choose.symm X)‖≤_ at amount
  simpa only [X,A,LinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,torusEq,cols] using amount


section WinningTable

variable {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField μ}
  {old : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a₀ : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha₀ : (old,a₀)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
local notation "atMark" p:arg a:arg => (a,(P.rawRead (p,a)).2)
local notation "atCmp" p:arg a:arg h:arg => P.cubicCompression b p (atMark p a)
  (P.within_support (materialRawDecode p,a) h) imm
local notation "cmp₀" => atCmp old a₀ ha₀
local notation "forms₀" => materialCubicHeld (P.cubicOperator b (atMark old a₀))
local notation "reg₀" => Submodule.span ℝ (range (P.cubicBeta (atMark old a₀)))
variable {onto₀ : Surjective (P.cubicCompression b old (a₀,(P.rawRead (old,a₀)).2) (P.within_support (materialRawDecode old,a₀) ha₀) imm)}
  {stress₀ : (P.cubicCompression b old (a₀,(P.rawRead (old,a₀)).2) (P.within_support (materialRawDecode old,a₀) ha₀) imm).ker} {sign : ℝ}
  {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a₀,(P.rawRead (old,a₀)).2)))
    (P.cubicCompression b old (a₀,(P.rawRead (old,a₀)).2) (P.within_support (materialRawDecode old,a₀) ha₀) imm)
    onto₀ stress₀ sign plane (Submodule.span ℝ (range (P.cubicBeta (a₀,(P.rawRead (old,a₀)).2)))) (originalMaterialPivot pivot)
    (P.cubicBeta (a₀,(P.rawRead (old,a₀)).2)) (P.cubicMask (a₀,(P.rawRead (old,a₀)).2)) n}

/-- Entrywise transfer for the actual four contractions. Each estimate uses
the original core's contracted Gaussian matrix, the installed spatial jet,
and the price of the two specific original tensors in this chart. -/
theorem MaterialKernelPatch.RawSignedProgram.reached_contraction_error
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (a : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (group : Fin (n/(17*96)))
    (mem : ((parameter,a),ξ)∈L.region) (hp : (parameter,a)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ a)))) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (center : Model) (s : Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target) (cap : ℝ)
    (loc : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      sprayMark ord₄ (μ a)=(x,angles₀ s x,pulse₁ x))
    (reads : ∀ l : Fin 2,let w := ((parameter,a),ξ)
      let e := P.gaussianNormalRead parameter a hp names (basis (μ a).1.1) (L.u group w) (L.right group w l)
      paidAt j b c center s y hy e cap)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (posMetric : ∀ Q : Fibre,Q≠0 → 0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    ∃ source : (μ a).1.1∈(extChartAt IM c).source,
    let mark := μ a
    let w := ((parameter,a),ξ)
    let hs := P.within_support (materialRawDecode parameter,a) hp
    let cot := P.cotangentReindex (atMark parameter a) hs
    let change := cot.trans (originalChartCotangentEquiv source)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
      materialRad baseField mark names (basis mark.1.1) parameter
    let shape := chartNamedShape j source packet.toLinearMap
    let Y := fun l => P.gaussianLeftTensor b old a₀ ha₀ imm parameter a hp (L.left group w l)
    let T := originalChartTensorEquiv j source
    let original := L.gaussianMatrices b P (completeOutputOrder «D».beforePulse (n-1))
      (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1)
      (fun x => originalGaussianTangent b (μ x).1.1) w group
    let table := fun l => fullShapeJetTableFor j metric coords (shape,ActualJet j c center s y)
      (change (L.u group w)) (change (L.right group w l)) (fun k => T (Y k))
    ∀ (ν σ : Fin 2) (i k : Fin 96),
      let v := (chart_tangent_equiv source).choose (originalStressTangent mark.1.1 (Y i) (cot (L.right group w ν)))
      ‖((table ν).1.transpose*(table σ).2) i k-((original.1 ν).transpose*original.2 σ) i k‖
        ≤ cap*‖v‖*‖T (Y k)‖ := by
  have eq : (μ a).1.1=(extChartAt IM c).symm (center+(s:ℝ) • y) :=
    congrArg (fun k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) => k.1) loc
  have source : (μ a).1.1∈(extChartAt IM c).source := by rw [eq]; exact (extChartAt IM c).map_target hy
  refine ⟨source,?_⟩
  intro mark w hs cot change packet shape Y T original table ν row i k v
  let e := P.gaussianNormalRead parameter a hp names (basis mark.1.1) (L.u group w) (L.right group w row)
  let tangent := originalStressTangent mark.1.1 (Y i) (cot (L.right group w ν))
  have left := L.terminal_contraction_apply w mem hp group ν row i k (materialPulseInterval 4).2.1 spray
    gonto names (basis mark.1.1) j metric posMetric coords source (ActualJet j c center s y)
  have right := L.product_fast_read w mem hp group ν row i k (materialPulseInterval 4).2.1 spray hf
    gonto names (basis mark.1.1)
  have measured := ElectedPricedJetReadAt.original_tensor_direction («D»:=«D») (raw:=raw) (z:=z)
    (seed:=seed) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀) (hu:=hu)
    (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes)
    (rp:=rp) (up:=up) (gap:=gap) (names:=names) (S:=S) (basis:=basis) (Radii:=Radii)
    (baseField:=baseField) (spray:=spray) (parameter:=parameter) (ord:=ord)
    (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) (b:=b) j c center s y hy e cap
    (reads row) mark loc source (Y k) tangent
  exact (congrArg norm (congrArg₂ (· - ·) left right)).trans_le measured

set_option backward.isDefEq.respectTransparency false in
private abbrev cubicReadingOpNorm : ℝ := ‖cubicStructuredReading‖

set_option backward.isDefEq.respectTransparency false in
private theorem cubicReadingOpNorm_nonneg : 0 ≤ cubicReadingOpNorm :=
  norm_nonneg cubicStructuredReading

/-- The complete structured-target distance for the actual terminal model.
The scalar geometry factor retains all 96 tensors and both true tangents. -/
theorem MaterialKernelPatch.RawSignedProgram.reached_structured_distance
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (a : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (group : Fin (n/(17*96)))
    (mem : ((parameter,a),ξ)∈L.region) (hp : (parameter,a)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ a)))) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (center : Model) (s : Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target) (cap : ℝ) (capNonneg : 0≤cap)
    (loc : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      sprayMark ord₄ (μ a)=(x,angles₀ s x,pulse₁ x))
    (reads : ∀ l : Fin 2,let w := ((parameter,a),ξ)
      let e := P.gaussianNormalRead parameter a hp names (basis (μ a).1.1) (L.u group w) (L.right group w l)
      paidAt j b c center s y hy e cap)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (posMetric : ∀ Q : Fibre,Q≠0 → 0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    ∃ source : (μ a).1.1∈(extChartAt IM c).source,
    let mark := μ a
    let w := ((parameter,a),ξ)
    let hs := P.within_support (materialRawDecode parameter,a) hp
    let cot := P.cotangentReindex (atMark parameter a) hs
    let change := cot.trans (originalChartCotangentEquiv source)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
      materialRad baseField mark names (basis mark.1.1) parameter
    let shape := chartNamedShape j source packet.toLinearMap
    let Y := fun l => P.gaussianLeftTensor b old a₀ ha₀ imm parameter a hp (L.left group w l)
    let T := originalChartTensorEquiv j source
    let original := L.gaussianMatrices b P (completeOutputOrder «D».beforePulse (n-1))
      (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1)
      (fun x => originalGaussianTangent b (μ x).1.1) w group
    let table := fun l => fullShapeJetTableFor j metric coords (shape,ActualJet j c center s y)
      (change (L.u group w)) (change (L.right group w l)) (fun k => T (Y k))
    let cost := (∑ ν : Fin 2,∑ i : Fin 96,‖(chart_tangent_equiv source).choose
      (originalStressTangent mark.1.1 (Y i) (cot (L.right group w ν)))‖) *
      (∑ k : Fin 96,‖T (Y k)‖)
    dist (L.terminalGroupTarget w hp group names (basis mark.1.1) j metric coords source (ActualJet j c center s y))
      (P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1) (fun x => originalGaussianTangent b (μ x).1.1)
        L.u L.right L.left w group) ≤ cubicReadingOpNorm*(cap*cost) := by
  refine Exists.elim (MaterialKernelPatch.RawSignedProgram.reached_contraction_error
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε)
    (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=σ) (strength:=strength)
    (weight:=weight) (u:=u) (height:=height) (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi) (door:=door)
    (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
    (names:=names) (S:=S) (basis:=basis) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    L a ξ group mem hp gonto hf j c center s y hy cap loc reads metric posMetric coords)
    fun source entry => ?_
  refine ⟨source,?_⟩
  intro mark w hs cot change packet shape Y T original table cost
  let U (ν : Fin 2) (i : Fin 96) := ‖(chart_tangent_equiv source).choose
    (originalStressTangent mark.1.1 (Y i) (cot (L.right group w ν)))‖
  let A (k : Fin 96) := ‖T (Y k)‖
  have hu (ν i) : U ν i≤∑ r,∑ t,U r t :=
    (Finset.single_le_sum (f:=U ν) (fun k _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f:=fun r => ∑ t,U r t)
        (fun r _ => Finset.sum_nonneg fun t _ => norm_nonneg _) (Finset.mem_univ ν))
  have hA (k) : A k≤∑ t,A t := Finset.single_le_sum (f:=A)
    (fun t _ => norm_nonneg _) (Finset.mem_univ k)
  have hc : 0≤cost := mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have horg : original = P.movingGaussianMatrices b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1) (fun x => originalGaussianTangent b (μ x).1.1)
        parameter a hp (L.u group w) (L.right group w) (L.left group w) := dite_eq_left hp
  have originalAt : P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1) (fun x => originalGaussianTangent b (μ x).1.1)
        L.u L.right L.left w group=pairStructuredReading original :=
    (dite_eq_left hp).trans (congrArg pairStructuredReading horg.symm)
  refine (congrArg (dist (L.terminalGroupTarget w hp group names (basis mark.1.1) j metric coords source (ActualJet j c center s y))) originalAt).trans_le ?_
  refine pairStructuredReading_dist_of_contraction_bound
    (fun ν => (table ν).1) (fun σ => (table σ).2) original.1 original.2 (cap*cost) (mul_nonneg capNonneg hc) ?_
  intro ν row i k
  have per : U ν i*A k≤cost := mul_le_mul (hu ν i) (hA k) (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  exact (entry ν row i k).trans
    ((le_of_eq (mul_assoc cap (U ν i) (A k))).trans (mul_le_mul_of_nonneg_left per capNonneg))

end WinningTable

set_option backward.isDefEq.respectTransparency false in
/-- The tolerance uses the original chart geometry before choosing polar widths. -/
def originalStructuredTolerance (κ geometry : ℝ) : ℝ :=
  κ / (2*(1+‖cubicStructuredReading‖*geometry))

set_option backward.isDefEq.respectTransparency false in
theorem originalStructuredTolerance_pos {κ geometry : ℝ} (hk : 0<κ) (hg : 0≤geometry) :
    0<originalStructuredTolerance κ geometry := by
  unfold originalStructuredTolerance
  positivity

set_option backward.isDefEq.respectTransparency false in
private theorem structured_fee_lt_half {κ geometry fee : ℝ} (hg : 0≤geometry) (hf : 0≤fee)
    (small : fee<originalStructuredTolerance κ geometry) :
    ‖cubicStructuredReading‖*(fee*geometry)<κ/2 := by
  have den : 0<2*(1+‖cubicStructuredReading‖*geometry) := by positivity
  have strict := (lt_div_iff₀ den).mp small
  nlinarith only [strict,hf]

section FiniteReachedTarget

variable {J : Type*} [Fintype J]

/-- The nominated original signed room and the complete reached jet in a
preferred material chart, including their quantitative separation from failure. -/
def InstalledReachedGaussian
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par) (sign : ℝ) (order : ℕ)
    (κ jets : ℝ) (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (c : M) (center : Model) (s : Scale) (y : Model) (Y₀ : MovingMark) : Prop :=
    ∃ (μ : ChartSpace → UnitMark)
      (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord₄ materialRad baseField μ)
      (a₀ : ChartSpace) (ha₀ : (old,a₀)∈P.rawSource),
    let m₀ := (a₀,(P.rawRead (old,a₀)).2)
    let cmp := P.cubicCompression b old m₀ (P.within_support (materialRawDecode old,a₀) ha₀) imm
    ∃ (onto : Surjective cmp) (τ₀ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b m₀)) cmp onto τ₀ sign plane
          (Submodule.span ℝ (range (P.cubicBeta m₀))) (originalMaterialPivot pivot) (P.cubicBeta m₀) (P.cubicMask m₀) n)
        (L : P.RawSignedProgram b old a₀ ha₀ imm F) (i : Fin (n/(17*96))) (v : Fin 96 → ℝ)
        (K : Set ((Par×ChartSpace)×CubicKernelCoordinates cmp.ker))
        (low high : ℝ) (a : ChartSpace) (ξ : CubicKernelCoordinates cmp.ker) (hp : (parameter,a)∈P.rawSource)
        (src : (μ a).1.1∈(extChartAt IM c).source),
        let w := ((parameter,a),ξ)
        let original := P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
          (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1) (fun x => originalGaussianTangent b (μ x).1.1)
          L.u L.right L.left w i
        let terminal := L.terminalGroupTarget w hp i names (basis (μ a).1.1)
          tensor metric coords src (ActualJet tensor c center s y)
        let transport := P.varyingStressEquiv b old a₀ ha₀ parameter a hp imm
        let native := P.nativeStressAtMark b parameter a hp imm
        let originalStress := (native (transport ((cubicKernelCoordinatesEquiv cmp.ker).symm ξ))).val
        let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
          materialRad baseField (μ a) names (basis (μ a).1.1) parameter
        κ≤low ∧ high≤jets ∧ IsCompact K ∧ K⊆L.region ∧ w∈K ∧
          L.gaussianCoreReadings g i v K low ∧
          L.gaussianJetBounds (completeOutputOrder «D».beforePulse (n-1))
            (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1) (fun x => originalGaussianTangent b (μ x).1.1)
            order K high ∧
          P.movingStressMarkMap b old a₀ ha₀ imm (⟨(parameter,a),hp⟩,ξ)=Y₀ ∧
          dist terminal original<κ/2 ∧
          InstalledCubicSuccess tensor metric coords (chartNamedShape tensor src packet.toLinearMap)
            (ActualJet tensor c center s y) (originalChartTensorEquiv tensor src originalStress) sign

/-- The original room containing the reached stress pays for both readings,
its chart contraction, the structured distance, and the installed certificate. -/
theorem FiniteGaussianChartRooms.installed_reached_target
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par) (sign : ℝ) (order : ℕ)
    (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0<κ) (htotal : 0≤total) (hgeo : 0≤geometry)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g tensor chart cores inside
      ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (posMetric : ∀ Q : Fibre,Q≠0 → 0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (i : J) (center : Model) (s : Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM (chart i)).target) (price valPrice framePrice : ℝ)
    (hprice : 0≤price) (hval : 0≤valPrice) (hframe : 0≤framePrice)
    (full : fullAt tensor b (chart i) center s y hy price valPrice framePrice)
    (paid : total*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valPrice)<
      originalStructuredTolerance κ geometry)
    (Y₀ : MovingMark) (unit : Y₀∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g materialRad baseField)
    (rawEq : Y₀.val.1=parameter) (inCore : Y₀.val.2.1.proj∈cores i)
    (physical : let x := (extChartAt IM (chart i)).symm (center+(s:ℝ) • y)
      (Y₀.val.2.1.proj,Y₀.val.2.2)=(x,angles₀ s x,pulse₁ x)) :
    InstalledReachedGaussian (b:=b) («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) g imm old sign order κ jets tensor metric coords
      (chart i) center s y Y₀ := by
  classical
  obtain ⟨count,O,funded,cover⟩ := menu
  have «near» : Y₀.val.1∈Metric.closedBall parameter r := by
    rw [rawEq,Metric.mem_closedBall,dist_self]
    exact hr
  obtain ⟨k,hkRoom⟩ := cover Y₀ unit «near»
  obtain ⟨_,low,high,cost,lower,upper,cost_le,room⟩ := funded k
  obtain ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,group,v,K,compact,sub,core,
    jetBounds,read,charts,hit⟩ := room
  obtain ⟨⟨⟨⟨p',a⟩,hp⟩,ξ⟩,member,elected⟩ := hit Y₀ hkRoom
  have indexEq : p'=parameter := (congrArg (fun z : MovingMark => z.val.1) elected).trans rawEq
  subst p'
  let w := ((parameter,a),ξ)
  have place : sprayMark ord₄ (μ a)=(Y₀.val.2.1.proj,Y₀.val.2.2) :=
    congrArg (fun z : MovingMark => (z.val.2.1.proj,z.val.2.2)) elected
  have image : (μ a).1.1∈cores i := (congrArg Prod.fst place).symm ▸ inCore
  have priceAt : L.originalReaderBoundAt w group total := by
    refine Exists.elim (read w member) fun source all => ?_
    refine ⟨source,?_⟩
    intro l t z names frame e J equal
    have each := all l names frame
    refine ⟨each.1.trans cost_le,?_⟩
    intro R hR
    have fee := each.2 R hR
    exact ⟨fee.1,fee.2.trans cost_le⟩
  let fee := total*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valPrice)
  have hf₀ : 0≤fee := mul_nonneg htotal (add_nonneg (mul_nonneg hprice (add_nonneg s.property.le
    (div_nonneg s.property.le rp.property.le))) (mul_nonneg (mul_nonneg s.property.le hframe) hval))
  have ontoHeld : Surjective (Hold (sprayMark ord₄ (μ a))) := ((geom.choose_spec.2.2.1 _).1).1.1
  refine Exists.elim (MaterialKernelPatch.RawSignedProgram.priced_reached_rows (prog:=L) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    tensor (chart i) center s y hy price valPrice framePrice total hprice hval hframe full a ξ group
    priceAt (place.trans physical)) fun _ rows => ?_
  refine Exists.elim (MaterialKernelPatch.RawSignedProgram.reached_structured_distance
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε)
    (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=σ) (strength:=strength)
    (weight:=weight) (u:=u) (height:=height) (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi) (door:=door)
    (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
    (names:=names) (S:=S) (basis:=basis) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    L a ξ group (sub member) hp ontoHeld hf tensor (chart i) center s y hy fee hf₀
    (place.trans physical) rows metric posMetric coords) fun src distance => ?_
  have geometryAt := charts i w member image hp
  have estimate := distance.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left geometryAt hf₀) cubicReadingOpNorm_nonneg)
  have half := estimate.trans_lt (structured_fee_lt_half hgeo hf₀ paid)
  have reserve : κ/2≤low := (by linarith only [hk] : κ/2≤κ).trans lower
  have installed := L.installed_at_core_of_jet_distance (g:=g) (materialPulseInterval 4).2.1 spray
    group v K low core sub w member hp ontoHeld names (basis (μ a).1.1) tensor metric coords src
    (ActualJet tensor (chart i) center s y) (half.le.trans reserve)
  exact ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,group,v,K,low,high,a,ξ,hp,src,
    lower,upper,compact,sub,member,core,jetBounds,elected,half,installed⟩

end FiniteReachedTarget

section InstalledPolarRooms

local notation "H₀" => (n-2)*(n-1)/2
variable (materialHeight : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
  (heightSmooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ materialHeight)
  (h₇ : 7≤n) {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
  {collar : PrefixChartCollars atlas «D».beforePulse}
  (rooms : FundedPolarChartCover atlas collar (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds σ ε strength weight weak fields
    u materialHeight h₀ h₇ hu heightSmooth hi door rooms names)
local notation "materialHeight₀" => inventoryHeight «D» materialHeight
local notation "smoothHeight₀" => inventoryHeight_smooth «D» heightSmooth
local notation "polarGraph" => Reference.referenceGraph u materialHeight₀ h₀
local notation "polarCols" => actualGraphColumns data₁ f u materialHeight₀ h₀ hi door weak mem₄
local notation "polarStates" => realize (n:=n) data₁ polarCols polarGraph radii slopes rp up
variable (polarGap : ∀ k≤«D».beforePulse,
  let data₀ := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
  let graph₁ := Reference.referenceGraph u (inventoryHeight «D» materialHeight) h₀
  let cols₀ := actualGraphColumns data₀ f u (inventoryHeight «D» materialHeight) h₀ hi door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
  let st₀ := realize (n:=n) data₀ cols₀ graph₁ radii slopes rp up
  ProjectionDoor (n:=n) (st₀ k).F (st₀ (k+1)).F)

local notation "polarValid" => actualGraphColumns_valid data₁ f u materialHeight₀ h₀ hu smoothHeight₀ hi door weak mem₄ bound₄ unit₄
local notation "polarPulse" => incomingPulseMark data₁ polarCols polarGraph (polarStates «D».beforePulse) polarValid
  (realize_carries data₁ polarCols polarGraph radii slopes rp up polarValid polarGap «D».beforePulse) rp

/-- For each material point one polar chart serves both signs. The two
nominated Gaussian groups may belong to different rooms. The allowed
ratio uses only the original cutoff atlas and menu prices. -/
theorem OriginalPolarSeeds.installed_signed_targets
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (posMetric : ∀ Q : Fibre,Q≠0 → 0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (old : Par) (order : ℕ) (r κ jets total geometry : ℝ)
    (hr : 0≤r) (hk : 0<κ) (htotal : 0≤total) (hgeo : 0≤geometry) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let cores := originalCutoffBody atlas chart
    let inside := fun i => originalCutoffBody_source atlas chart i (valid i)
    let η := originalStructuredTolerance κ geometry
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii)
      (baseField:=baseField) (spray:=spray) (parameter:=parameter) atlas chart tensor b bound₄
      smoothWeight hf hd hflag hsite solved valid total η htotal (originalStructuredTolerance_pos hk hgeo)
    (∀ sign : ℝ,sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g tensor chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry) →
    0<early.choose ∧ ∃ last>0,∀ (s : Scale),(s:ℝ)/(rp:ℝ)<early.choose → (s:ℝ)<last →
      ∀ x : M,∃ a∈rooms.centers,∀ center : «ι»→Model,∃ y : Model,
        let i := rooms.chart a
        let point := center i+(s:ℝ) • y
        point=atlas.chart i x ∧ (extChartAt IM (chart i)).symm point=x ∧
        ∀ Y₀ : MovingMark,Y₀∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
          (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g materialRad baseField →
          Y₀.val.1=parameter → (Y₀.val.2.1.proj,Y₀.val.2.2)=(x,angles₀ s x,polarPulse x) →
          ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            InstalledReachedGaussian (b:=b) («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
              g imm old sign order κ jets tensor metric coords (chart i) (center i) s y Y₀ := by
  intro valid cores inside η early menus
  have hwidth := OriginalPolarSeeds.original_terminal_width («D»:=«D») (raw:=raw) (z:=z) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=materialHeight) (h₀:=h₀) (h₇:=h₇)
    (hu:=hu) (heightSmooth:=heightSmooth) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) tensor b href imm hf hd hflag hsite solved smoothWeight
    chart charts total η htotal (originalStructuredTolerance_pos hk hgeo)
  obtain ⟨hratio,last,hlast,small⟩ := hwidth
  refine ⟨hratio,last,hlast,?_⟩
  intro s ratio narrow x
  obtain ⟨a,ha,pay⟩ := funded_polar_material_full_jet («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=materialHeight) (h₀:=h₀) (h₇:=h₇)
    (hu:=hu) (heightSmooth:=heightSmooth) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (polarGap:=polarGap)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    tensor href hf solved hs rangeσ marked b g imm rad geom rot hd hflag hsite smoothWeight chart charts x
  refine ⟨a,ha,?_⟩
  intro center
  obtain ⟨y,hy,value,src,ball,full⟩ := pay center s
  refine ⟨y,value,src,?_⟩
  intro Y₀ unit index physical sign hsign
  let i := rooms.chart a
  let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
    materialRad baseField spray parameter (chart i) tensor smoothWeight hf hd hflag hsite solved (cores i)
    (originalCutoffBody_compact atlas chart i (valid i)) (inside i)
  have rates_pos : 0<rates.1 ∧ 0<rates.2 :=
    fundedObservationPrices_positive b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
      materialRad baseField spray parameter (chart i) tensor smoothWeight hf hd hflag hsite solved (cores i)
      (originalCutoffBody_compact atlas chart i (valid i)) (inside i)
  have within := rooms.supported a (atlas.chart i x)
    (Metric.closedBall_subset_closedBall
      (by linarith only [rooms.positive a] : rooms.radius a/8≤rooms.radius a)
      (Metric.ball_subset_closedBall ball))
  have point : x∈cores i := by
    refine ⟨atlas.chart i x,subset_tsupport _ (within.2.1.trans_ne one_ne_zero),?_⟩
    rw [←value]
    exact src
  have hfst : Y₀.val.2.1.proj = x := congrArg Prod.fst physical
  have base : Y₀.val.2.1.proj∈cores i := hfst.symm ▸ point
  have reached : (Y₀.val.2.1.proj,Y₀.val.2.2)=
      ((extChartAt IM (chart i)).symm (center i+(s:ℝ) • y),
        angles₀ s ((extChartAt IM (chart i)).symm (center i+(s:ℝ) • y)),
        polarPulse ((extChartAt IM (chart i)).symm (center i+(s:ℝ) • y))) :=
    physical.trans (congrArg (fun u : M => (u, angles₀ s u, polarPulse u)) src.symm)
  exact FiniteGaussianChartRooms.installed_reached_target (b:=b) («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    g imm old sign order r κ jets total geometry hr hk htotal hgeo tensor chart cores inside
    (menus sign hsign) hf geom metric posMetric coords i (center i) s y hy rates.1 rates.2
    (seeds.framePrice href imm chart charts a) rates_pos.1.le rates_pos.2.le
    (seeds.framePrice_pos href imm chart charts a).le full (small s rp ratio narrow a ha)
    Y₀ unit index base reached

end InstalledPolarRooms

end ReachedTime

#print axioms MaterialKernelPatch.RawSignedProgram.reached_contraction_error
#print axioms MaterialKernelPatch.RawSignedProgram.reached_structured_distance
#print axioms FiniteGaussianChartRooms.installed_reached_target
#print axioms OriginalPolarSeeds.installed_signed_targets

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
