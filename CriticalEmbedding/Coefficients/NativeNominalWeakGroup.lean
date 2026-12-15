import CriticalEmbedding.Coefficients.NativeNominalMaterialRows
import CriticalEmbedding.Coefficients.NativeTerminalGroupReadings

/-! Transfer all four contractions to the nominal packet at its elected
mark, with its actual kernel tensor and both independent weak readings. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => AngularPolynomial.Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I:=IM) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) «D» raw z m ρ θ d ds δ C code ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ


open Installation.FiniteInstallationFamily
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open CriticalEmbedding.ThirdBatch06
attribute [local instance] formAddGroup
set_option linter.unusedSectionVars false

variable (weight : Fin 4 → M → ℝ)
variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))) → ℝ)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

local notation "Vel" => (Fin (n/20)→ℝ)
local notation "Host₀" => HeldChartMark Model (n/20)
local notation "Paid₀" => EuclideanSpace ℝ (Fin («D».beforePulse+1))
local notation "Obs₀" => (Paid₀×Amb)
variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "chart₀" => extChartAt IM c
local notation "ord₄" => (materialPulseInterval 4).2.1.le
local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation "packetDerivative₀" => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j

local notation:max "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)
local notation "time₀" t => (fun x : M => freePacketTime weight bounded (x,t))
local notation "decode₀" => materialRawDecode (n:=n) parameter
local notation:max "cols₀" t:arg x:arg => (fun l => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray decode₀ (time₀ t) l x)
local notation "Par" => Parameter
local notation "width₄" => (materialPulseInterval 4).2.1
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv materialPencilRead
  physicalFastCovector originalFourierResidual NativeNormalCoefficients.coefficients
  MaterialKernelPatch.gaussianLeftTensor MaterialKernelPatch.gaussianLeftPrimitive

/-- The two named readers give exactly the elected entries on the common
branch. Compare there before applying the structured reading. -/
private theorem nominal_group_products_on_domain {I J : Type*} [Fintype I] [Fintype J]
    {active : Prop} [Decidable active] (here : active)
    (tab named : Fin 2 → Matrix I (Fin 96) ℝ × Matrix I (Fin 96) ℝ)
    (data : active → (Fin 2 → Matrix J (Fin 96) ℝ) × (Fin 2 → Matrix J (Fin 96) ℝ))
    (same : ∀ k,tab k=named k)
    (entries : let pair := if h : active then data h else 0
      ∀ ν σ i k, ((tab ν).1.transpose * (tab σ).2) i k = ((pair.1 ν).transpose * pair.2 σ) i k) :
    cubicStructuredReading (fun ν σ => (named ν).1.transpose * (named σ).2) =
      (if h : active then pairStructuredReading (data h) else 0) := by
  let pair := if h : active then data h else 0
  have supported : pairStructuredReading pair =
      (if h : active then pairStructuredReading (data h) else 0) := by
    dsimp only [pair]
    rw [dif_pos here,dif_pos here]
  refine Eq.trans ?_ ((pairStructuredReading_prod pair.1 pair.2).symm.trans supported)
  apply congrArg cubicStructuredReading
  funext ν σ
  rw [← same ν,← same σ]
  exact Matrix.ext (entries ν σ)

private theorem nominal_equal_within {Z₀ : Type*} [PseudoMetricSpace Z₀] {x y : Z₀}
    (same : x=y) {low : ℝ} (hlow : 0≤low) : dist x y ≤ low := by
  rw [same,dist_self]
  exact hlow

private theorem nominal_group_columns (mark : UnitMark) (t : ℝ)
    (pulse : sprayPulse lo₄ hi₄ ord₄ mark.1.2=pulseMark mark.1.1 t) :
    cols₀ t mark.1.1=materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter := by
  funext l
  let atPulse (s : Icc lo₄ hi₄) :=
    SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField spray decode₀ (fun _ => physicalPulseCoordinate width₄ s) l mark.1.1
  have eq := materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width₄
    materialRad baseField spray mark parameter l
  exact (congrArg atPulse pulse.symm).trans eq.symm

private theorem nominal_group_named_shape (mark : UnitMark)
    (hx : mark.1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=mark.2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ mark.1.2=pulseMark mark.1.1 t)
    (cols : cols₀ t mark.1.1=materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm mark.1.1) :
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
      materialRad baseField mark labels basis parameter
    (completeObservationMap labels (Nrm mark.1.1) basis).comp (C₀ (chart₀ mark.1.1,a,t)) =
      chartNamedShape j hx packet.toLinearMap := by
  intro packet
  let x := mark.1.1
  let ordered (angle : Angles) (phase : Icc lo₄ hi₄)
      (columns : OldLine n → FourEnergy →L[ℝ] Nrm x) :=
    chartNamedShape j hx (packetStratumRows labels basis (Hold (x,angle,phase)).toLinearMap
      (originalFourierResidual (I:=IM) «D» raw z sf ds x (fun l => (columns l).toLinearMap) angle))
  have named := nominalPacketShape_named_rows b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
    spray parameter bounded c j x hx a t hf solved labels basis
  have markEq := congrArg₂ (fun φ s => ordered φ s (cols₀ t x)) angular pulse.symm
  exact (named.trans markEq).trans (congrArg (ordered mark.2 (sprayPulse lo₄ hi₄ ord₄ mark.1.2)) cols)

private theorem nominal_group_kernel (mark : UnitMark)
    (hx : mark.1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=mark.2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ mark.1.2=pulseMark mark.1.1 t)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm mark.1.1)
    (σ : Old mark.1.1)
    (unitRow : σ∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) materialRad baseField decode₀ (sprayMark ord₄ mark)) :
    (completeObservationMap labels (Nrm mark.1.1) basis).comp (C₀ (chart₀ mark.1.1,a,t))
      (originalChartTensorEquiv j hx σ)=0 := by
  let x := mark.1.1
  let kerAt (φ : Angles) (s : Icc lo₄ hi₄) : Submodule ℝ (Old x) := materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code
    (f:=f) materialRad baseField decode₀ (x,φ,s)
  have eq := congrArg₂ kerAt angular pulse.symm
  have inv := (originalChartTensorEquiv j hx).symm_apply_apply σ
  have same := congrArg₂ (fun (Q : Old x) (S : Submodule ℝ (Old x)) => Q∈S) inv eq
  exact (nominalPacketShape_named_kernel b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j x hx a t hf solved labels basis
    (originalChartTensorEquiv j hx σ)).2 (same.mpr unitRow)


private theorem nominal_group_derivative (mark : UnitMark)
    (hx : mark.1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=mark.2)
    (cols : cols₀ t mark.1.1=materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm mark.1.1) (e : Fin h → ℝ)
    (Q : Old mark.1.1) (v : TangentSpace IM mark.1.1) :
    let T := originalChartTensorEquiv j hx
    let E₀ := (chart_tangent_equiv hx).choose
    let fr := completeObservationMap labels (Nrm mark.1.1) basis
    chartOutputCovector e (fr (packetDerivative₀ (chart₀ mark.1.1,a,t) (E₀ v) (T Q))) =
      physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 Q mark.2
        (materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter) labels basis e v := by
  intro T E₀ fr
  let x := mark.1.1
  have equal := nominalPacketDerivative_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j x hx smooth hf hd hsf hds solved a t labels basis e (T Q) (E₀ v)
  let read (Y : Old x) (φ : Angles) (col : OldLine n → FourEnergy →L[ℝ] Nrm x)
      (u : TangentSpace IM x) := physicalFastCovector «D» raw z sf d ds δ C code x Y φ col labels basis e u
  have first := congrArg₂ (fun Y φ => read Y φ (cols₀ t x) (E₀.symm (E₀ v)))
    (T.symm_apply_apply Q) angular
  have second := congrArg₂ (read Q mark.2) cols (E₀.symm_apply_apply v)
  exact (equal.trans first).trans second

section Core

-- Respect the existing named tensor and contraction interfaces. All data are
-- taken at the fixed mark below; none of these proofs needs their constructions.
set_option backward.isDefEq.respectTransparency true

variable {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable {P : MaterialKernelPatch (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin) (lo:=lo₄) (hi:=hi₄) «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField μ}
variable {old : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a₀ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha₀ : (old,a₀)∈P.rawSource}
variable {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)}
local notation:max "site₀" p:arg u:arg => (u,(P.rawRead (p,u)).2)
local notation "cmp₀" => P.cubicCompression b old (site₀ old a₀)
  (P.within_support (materialRawDecode (n:=n) old,a₀) ha₀) imm
variable {onto₀ : Surjective (P.cubicCompression b old (a₀,(P.rawRead (old,a₀)).2) (P.within_support (materialRawDecode (n:=n) old,a₀) ha₀) imm)}
variable {stress₀ : ((P.cubicCompression b old (a₀,(P.rawRead (old,a₀)).2) (P.within_support (materialRawDecode (n:=n) old,a₀) ha₀) imm)).ker} {sign : ℝ}
  {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))}
variable {F : RegularSignedGroupFamily (X:=CriticalEmbedding.E n →L[ℝ] ℝ) (E:=Fin (n-1) → ℝ) (J:=Fin (4*n))
    (materialCubicHeld (P.cubicOperator b (a₀,(P.rawRead (old,a₀)).2))) (P.cubicCompression b old (a₀,(P.rawRead (old,a₀)).2) (P.within_support (materialRawDecode (n:=n) old,a₀) ha₀) imm) onto₀ stress₀ sign
    plane (Submodule.span ℝ (range (P.cubicBeta (a₀,(P.rawRead (old,a₀)).2)))) (originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot)
    (P.cubicBeta (a₀,(P.rawRead (old,a₀)).2)) (P.cubicMask (a₀,(P.rawRead (old,a₀)).2)) n}
local notation:max "w₀" a:arg ξ:arg => ((parameter,a),ξ)

-- Keep the named contractions in the coordinate system of this one
-- patch. The raw source and the graph are fixed before the later frame.
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible] MaterialKernelPatch.RawSignedProgram.terminalGroupTarget
  physicalCubicTarget columnsOfRealImag fullShapeJetTableFor namedOriginalJetTable
local notation:max "terminalAt₀" hh₀:arg rr₀:arg =>
  MaterialKernelPatch.RawSignedProgram.terminalGroupTarget
    (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin) (b:=b) («D»:=«D»)
    (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (lo:=lo₄) (hi:=hi₄) (f:=f)
    (ord:=ord₄) (radius:=materialRad) (B:=baseField) (μ:=μ) (P:=P)
    (q:=old) (a:=a₀) (ha:=ha₀) (imm:=imm) (onto:=onto₀) (τ:=stress₀)
    (plane:=plane) (pivot:=pivot) (sign:=sign) (F:=F) (Fibre:=Fibre) (h:=hh₀) (r:=rr₀) (c:=c)

/-- Compare the four products at the actual lift. The direction of
differentiation and the named reader come from this very same mark. -/
private theorem nominal_group_target_at_mark
    (L : P.RawSignedProgram b old a₀ ha₀ imm (onto:=onto₀) (τ:=stress₀) (sign:=sign)
      (plane:=plane) (pivot:=originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F)
    (group : Fin (n/(17*96)))
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hreg : w₀ u ξ∈L.region) (hp : (parameter,u)∈P.rawSource)
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (cols : cols₀ t (μ u).1.1=materialMarkColumn (f:=f) ord₄ materialRad baseField (μ u) parameter)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (packetDerivative₀ z₀)
    terminalAt₀ h r L (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group := by
  intro mark x z₀ fr des
  let w := w₀ u ξ
  let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
    materialRad baseField mark labels basis parameter
  let shape := chartNamedShape j hx packet.toLinearMap
  let hs := P.within_support (materialRawDecode (n:=n) parameter,u) hp
  let cot := P.cotangentReindex (site₀ parameter u) hs
  let move := cot.trans (originalChartCotangentEquiv hx)
  let Y := fun i => P.gaussianLeftTensor b old a₀ ha₀ imm parameter u hp (L.left group w i)
  let T := originalChartTensorEquiv j hx
  let table := fun row => fullShapeJetTableFor j metric coords (shape,des) (move (L.u group w))
    (move (L.right group w row)) (fun i => T (Y i))
  let original := L.gaussianMatrices b P (completeOutputOrder «D».beforePulse (n-1))
    (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1) w group

  have matchEntry (ν row : Fin 2) (i k : Fin 96) :
      ((table ν).1.transpose*(table row).2) i k=((original.1 ν).transpose*original.2 row) i k := by
    let e := P.gaussianNormalRead parameter u hp labels basis (L.u group w) (L.right group w row)
    let tangent := originalStressTangent x (Y i) (cot (L.right group w ν))
    have left := L.terminal_contraction_apply w hreg hp group ν row i k width₄ spray gonto
      labels basis j metric positive coords hx des
    have right := L.product_fast_read w hreg hp group ν row i k width₄ spray hf gonto labels basis
    have equal := nominal_group_derivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded c j mark hx a t angular cols smooth hf hd hsf hds solved
      labels basis e (Y k) tangent
    calc
      ((table ν).1.transpose*(table row).2) i k =
          chartOutputCovector e
            (des ((chart_tangent_equiv hx).choose tangent) (T (Y k))) := left
      _ = physicalFastCovector «D» raw z sf d ds δ C code x (Y k) mark.2
          (materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter)
          labels basis e tangent := equal
      _ = ((original.1 ν).transpose*original.2 row) i k := right.symm
  let e := fun row => P.gaussianNormalRead parameter u hp labels basis (L.u group w) (L.right group w row)
  let named := fun row => namedOriginalJetTable j hx coords des (move (L.right group w row)) Y (e row)
  have terminal := L.terminal_group_named_transpose w hreg hp group width₄ spray gonto
    labels basis j metric positive coords hx des
  have same (row : Fin 2) : table row=named row := by
    have first := fullShapeJetTableFor_named j hx metric coords shape des (move (L.u group w))
      (move (L.right group w row)) Y
    exact first.trans (congrArg (namedOriginalJetTable j hx coords des (move (L.right group w row)) Y)
      (terminal.1 row))
  exact terminal.2.2.trans (nominal_group_products_on_domain (I:=Fin n) (J:=Fin n) hp table named
    (fun h => P.movingGaussianMatrices b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
      (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
      parameter u h (L.u group w) (L.right group w) (L.left group w)) same matchEntry)

/-- The signed point on the nominal full jet is purchased on the original
Gaussian core. All four contraction matrices are literally the elected
ones; neither a slow-jet error nor a cell-guard hypothesis enters here. -/
theorem MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel_of_rows
    (L : P.RawSignedProgram b old a₀ ha₀ imm (onto:=onto₀) (τ:=stress₀) (sign:=sign)
      (plane:=plane) (pivot:=originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (packetDerivative₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    terminalAt₀ h r L (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledWeakCubicSuccess labels j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign ∧
      (fr.comp (C₀ z₀)) (originalChartTensorEquiv j hx σ₀)=0 := by
  intro mark x z₀ fr des σ₀
  let w := w₀ u ξ
  let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
    materialRad baseField mark labels basis parameter
  let shape := chartNamedShape j hx packet.toLinearMap
  let hs := P.within_support (materialRawDecode (n:=n) parameter,u) hp
  let cot := P.cotangentReindex (site₀ parameter u) hs
  let move := cot.trans (originalChartCotangentEquiv hx)
  let Y := fun i => P.gaussianLeftTensor b old a₀ ha₀ imm parameter u hp (L.left group w i)
  let T := originalChartTensorEquiv j hx
  have gonto : Surjective (Hold (sprayMark ord₄ mark)) :=
    P.held_onto_from_dimensions (b:=b) imm u hs
  have cols := nominal_group_columns «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray
    parameter bounded mark t pulse
  have named : fr.comp (C₀ z₀)=shape :=
    nominal_group_named_shape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded c j mark hx a t angular pulse cols hf solved labels basis
  have eqTarget := nominal_group_target_at_mark b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j L group u ξ (sub hw) hp hx a t angular
    gonto cols smooth hf hd hsf hds solved labels basis metric positive coords
  refine ⟨eqTarget,?_,?_⟩
  · rw [named]
    have stored := L.installed_rows_at_core_of_jet_distance (g:=g) width₄ spray group v K low core sub w hw hp gonto
      labels basis j metric coords hx des (nominal_equal_within eqTarget hlow)
    have weak := L.high_named_weak_independent w (sub hw) hp group width₄ spray gonto labels basis j metric positive hx
    exact ⟨move (L.u group w),fun i => move (L.right group w i),fun i => T (Y i),stored,weak⟩
  · let moved := P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv _).symm ξ)
    exact nominal_group_kernel b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded c j mark hx a t angular pulse hf solved labels basis σ₀
      (P.nativeStressAtMark b parameter u hp imm moved).property

/-- The original interface at the same physical mark. -/
theorem MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
    (L : P.RawSignedProgram b old a₀ ha₀ imm (onto:=onto₀) (τ:=stress₀) (sign:=sign)
      (plane:=plane) (pivot:=originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (packetDerivative₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    terminalAt₀ h r L (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledWeakCubicSuccess labels j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign ∧
      (fr.comp (C₀ z₀)) (originalChartTensorEquiv j hx σ₀)=0 := by
  exact MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel_of_rows
    b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j L
    g group v K low core hlow sub u ξ hw hp hx a t angular pulse smooth hf hd hsf hds solved
    labels basis metric positive coords

theorem MaterialKernelPatch.RawSignedProgram.nominal_core_installed_and_kernel
    (L : P.RawSignedProgram b old a₀ ha₀ imm (onto:=onto₀) (τ:=stress₀) (sign:=sign)
      (plane:=plane) (pivot:=originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (packetDerivative₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    terminalAt₀ h r L (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledCubicSuccess j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign ∧
      (fr.comp (C₀ z₀)) (originalChartTensorEquiv j hx σ₀)=0 := by
  have ans := MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
    b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j L
    g group v K low core hlow sub u ξ hw hp gonto hx a t angular pulse smooth hf hd hsf hds solved
    labels basis metric positive coords
  exact ⟨ans.1,ans.2.1.forget,ans.2.2⟩

theorem MaterialKernelPatch.RawSignedProgram.nominal_core_installed
    (L : P.RawSignedProgram b old a₀ ha₀ imm (onto:=onto₀) (τ:=stress₀) (sign:=sign)
      (plane:=plane) (pivot:=originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (packetDerivative₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    terminalAt₀ h r L (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledCubicSuccess j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign := by
  let h := MaterialKernelPatch.RawSignedProgram.nominal_core_installed_and_kernel
    b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j L
    g group v K low core hlow sub u ξ hw hp gonto hx a t angular pulse smooth hf hd hsf hds solved
    labels basis metric positive coords
  exact ⟨h.1,h.2.1⟩

end Core

#print axioms MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel_of_rows
#print axioms MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
#print axioms MaterialKernelPatch.RawSignedProgram.nominal_core_installed_and_kernel
#print axioms MaterialKernelPatch.RawSignedProgram.nominal_core_installed

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
