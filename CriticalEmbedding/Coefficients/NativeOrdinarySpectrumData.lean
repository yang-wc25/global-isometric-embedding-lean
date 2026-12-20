import CriticalEmbedding.Coefficients.NativeGaussianCenterDerivative
import CriticalEmbedding.Coefficients.NativeOriginalOpenedReserve
import CriticalEmbedding.Coefficients.NativeOrdinaryGaussianReadings
import CriticalEmbedding.Coefficients.NativeGaussianUnitWitness
import CriticalEmbedding.Coefficients.NativePencilOpening
import CriticalEmbedding.Coefficients.NativeMovingGaussianMatrices
import CriticalEmbedding.Coefficients.NativePhysicalGaussianPhase
import CriticalEmbedding.Coefficients.NativeOrdinaryFormGroup

/-! Ordinary Gaussian spectra at an elected physical high group. The two
position and velocity matrices are evaluated in the original tangent
basis at this mark. Their ordinary rows are transported along a single
angular chart of the original compression. -/

noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option profiler true
set_option profiler.threshold 50
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter
open scoped Classical ContDiff BigOperators Topology


open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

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

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
@[instance_reducible] def ordinarySpectrumOldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
attribute [local instance] ordinarySpectrumOldNorm
@[instance_reducible] def ordinarySpectrumOldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
attribute [local instance] ordinarySpectrumOldSpace
@[instance_reducible] def ordinarySpectrumOldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
@[instance_reducible] def ordinarySpectrumStressNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
attribute [local instance] ordinarySpectrumStressNorm
@[instance_reducible] def ordinarySpectrumStressSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
attribute [local instance] ordinarySpectrumStressSpace
@[instance_reducible] def ordinarySpectrumStressFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] ordinarySpectrumOldNorm ordinarySpectrumOldSpace ordinarySpectrumOldFinite
  ordinarySpectrumStressNorm ordinarySpectrumStressSpace ordinarySpectrumStressFinite

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
@[instance_reducible] def ordinarySpectrumSprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)
attribute [local instance] ordinarySpectrumSprayTorusChart

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "OrdinaryPatch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

attribute [local instance] ordinaryFormAddGroup

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

attribute [local irreducible] MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur originalOpeningRiesz cubicKernelCoordinatesEquiv
  OriginalOpeningReserve OriginalOpeningSpectrum physicalFastCovector
  materialCompression originalIntegerHeld retainedPlaneExponent originalSquare
  materialSpray materialCubicForm

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation:max "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation:max "Native" w:arg hx:arg => P.intrinsicStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

local notation "Two" => (Fin 2 → ℝ)

/-- Read the actual two ordinary tensors against the physical directions.
The two matrices use the same material tangent and normal frames. -/
def MaterialKernelPatch.openedReadTables (P : OrdinaryPatch ord radius B μ) (b : Module.Basis (Fin n) ℝ Model)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (u : Cov) (r : Fin 2 → Cov)
    (l : Fin 2 → CubicKernelCoordinates (Module.Dual ℝ (P.cubicCompression b p ((x,Prod.snd (P.rawRead (p,x)))) (P.within_support (materialRawDecode (n := n) p,x) hx) imm).ker)) :
    (Two →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ) × (Two →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ) :=
  let k := μ x
  let co := P.cotangentReindex ((x,Prod.snd (P.rawRead (p,x)))) (P.within_support (materialRawDecode (n := n) p,x) hx)
  let T := fun i => (P.intrinsicStressAtMark b p x hx imm
    ((originalOpeningRiesz (Forms b P ((x,Prod.snd (P.rawRead (p,x))))) (P.cubicCompression b p ((x,Prod.snd (P.rawRead (p,x)))) (P.within_support (materialRawDecode (n := n) p,x) hx) imm)).symm (l i))).val
  let col := gaussianValueColumn (f := f) ord radius B k p
  (physicalPairMap fun ν => positionColumns basis (fun i => gaussianPolarTangent (n := n) (M := M) k.1.1 (T i) (co (r ν))),
   physicalPairMap fun ν => covectorColumns basis (fun i => physicalFastCovector «D» raw z sf d ds δ C code
     k.1.1 (T i) k.2 col names normal (P.gaussianNormalRead p x hx names normal u (r ν))))

attribute [local irreducible] MaterialKernelPatch.openedReadTables

/-- The sign and all the kinetic quantities refer to the original
covectors and the actual material stress at the nominated mark. -/
def MaterialKernelPatch.RawSignedProgram.ordinarySpectrumWhere (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1)) (test : ↥Tang → Prop → Prop) : Prop :=
  let u := L.u j w
  let τ' := (AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let nat := Native w hx
  let cot := Cot w hx
  let k := k₀ w
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  ∃ (ψ : ℝ×ℝ → ↥Tang) (r : ℝ×ℝ → Fin 2 → Cov) (l : ℝ×ℝ → Fin 2 → Y_at w hx)
    (d₂ : Two), (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
      let ξ (v : ℝ×ℝ) := u+(ψ v:Cov)
      let right (v : ℝ×ℝ) := (rightAt (W_at w) (C_at w hx) (ξ v)).map cot.toLinearMap
      let left (v : ℝ×ℝ) (i : Fin 2) := nat ((RieszAt w hx).symm (l v i))
      let tab (v : ℝ×ℝ) := P.openedReadTables b w.1.1 w.1.2 hx imm names normal basis (ξ v) (r v) (l v)
      (∀ t,ξ (0,t)=u ∧ r (0,t)=L.right j w) ∧
      ∀ α : ℝ,0<α → OriginalOpeningSpectrum (fun y => (tab y).1) (fun y => (tab y).2)
        ![Pi.single 0 (1:ℝ),d₂] (fun y => test (ψ y) (ξ y∈plane ∧ pivot.read (ξ y)=1 ∧
        0<sign*originalSquare (I := IM) k.1 (cot (ξ y)) (nat τ').val ∧ finrank ℝ (right y)=2 ∧
        (∀ i,cot (r y i)∈right y) ∧ (∀ η,η∈right y ↔ ∀ Q : K,packetPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η Q.val=0) ∧
        (∀ i η,packetPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η (left y i).val=0) ∧
        Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (ξ y)))) α

/-- The original high left coefficient injections and their gain are
retained together with the arithmetic reserve over the full interval. -/
def MaterialKernelPatch.RawSignedProgram.ordinaryReserveWhere (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1)) (test : ↥Tang → Prop → Prop) : Prop :=
  let u := L.u j w
  let τ' := (AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let nat := Native w hx
  let cot := Cot w hx
  let k := k₀ w
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  ∃ (ψ : ℝ×ℝ → ↥Tang) (r : ℝ×ℝ → Fin 2 → Cov) (l : ℝ×ℝ → Fin 2 → Y_at w hx)
    (d₂ : Two), (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
      let ξ (v : ℝ×ℝ) := u+(ψ v:Cov)
      let right (v : ℝ×ℝ) := (rightAt (W_at w) (C_at w hx) (ξ v)).map cot.toLinearMap
      let left (v : ℝ×ℝ) (i : Fin 2) := nat ((RieszAt w hx).symm (l v i))
      let tab (v : ℝ×ℝ) := P.openedReadTables b w.1.1 w.1.2 hx imm names normal basis (ξ v) (r v) (l v)
      (∀ t,ξ (0,t)=u ∧ r (0,t)=L.right j w) ∧
      ∃ (a₀ c₀ c₁ : Fin 96 → ℝ) (gainRadius gain : ℝ),
        LinearIndependent ℝ ![a₀,c₀] ∧ 0<gainRadius ∧ 0<gain ∧
        (∀ t : ℝ,|t|≤gainRadius → ∀ v : Fin 2 → ℝ,‖v‖=1 → gain≤‖∑ i,v i • ![a₀,c₀+t • c₁] i‖) ∧
        ((∀ t : ℝ,
          let ref := fun i : Fin 96 => (RieszAt w hx)
            ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i)))
          l (0,t)=![∑ i,a₀ i • ref i,∑ i,(c₀+t • c₁) i • ref i]) ∧
         (∀ y ∈ Metric.ball ((0,0):ℝ×ℝ) gainRadius,
           ContDiffAt ℝ ∞ ψ y ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) y) ∧
             (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
             (∀ i,cot (r y i)∈right y) ∧
             ∀ i η,packetPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η (left y i).val=0)) ∧
        ∀ α : ℝ,0<α → OriginalOpeningReserve (fun y => (tab y).1) (fun y => (tab y).2)
        ![Pi.single 0 (1:ℝ),d₂] (fun y => test (ψ y) (ξ y∈plane ∧ pivot.read (ξ y)=1 ∧
        0<sign*originalSquare (I := IM) k.1 (cot (ξ y)) (nat τ').val ∧ finrank ℝ (right y)=2 ∧
        (∀ i,cot (r y i)∈right y) ∧ (∀ η,η∈right y ↔ ∀ Q : K,packetPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η Q.val=0) ∧
        (∀ i η,packetPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η (left y i).val=0) ∧
        Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (ξ y)))) (min α gainRadius)

def MaterialKernelPatch.RawSignedProgram.ordinarySpectrumAt (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1)) : Prop :=
  L.ordinarySpectrumWhere w hx j names normal basis (fun _ good => good)

/-- Forget the interval while retaining its selected physical point. -/
theorem MaterialKernelPatch.RawSignedProgram.reserve_to_spectrum
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hx : w.1∈P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1)) (test : ↥Tang → Prop → Prop)
    (paid : L.ordinaryReserveWhere w hx j names normal basis test) :
    L.ordinarySpectrumWhere w hx j names normal basis test := by
  obtain ⟨ψ,r,l,d₂,dir,cent,a₀,c₀,c₁,radius,gain,ind,pr,pg,low,rows,buy⟩ := paid
  exact ⟨ψ,r,l,d₂,dir,cent,fun α hα => ((buy α hα).mono_radius (min_le_left _ _)).to_spectrum⟩


end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.openedReadTables
#print axioms MaterialKernelPatch.RawSignedProgram.ordinarySpectrumWhere
#print axioms MaterialKernelPatch.RawSignedProgram.ordinaryReserveWhere
#print axioms MaterialKernelPatch.RawSignedProgram.ordinarySpectrumAt
#print axioms MaterialKernelPatch.RawSignedProgram.reserve_to_spectrum
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
