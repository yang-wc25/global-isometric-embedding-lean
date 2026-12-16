import CriticalEmbedding.Coefficients.NativeProjectiveQuadraticHost
import CriticalEmbedding.Coefficients.NativeOriginalOrdinaryOpening
import CriticalEmbedding.Coefficients.NativePhysicalQuadraticHost
import CriticalEmbedding.Coefficients.NativeHeldTensorAgreement

/-!
# Physical quadratic tests at the elected material mark

Both cotangent tests use the same normalized direction as the original
ordinary opening. The two identifications of a tensor at the mark agree
by the held tensor formula, before choosing any basis of the kernel.
-/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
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

-- Fix a norm on the physical dual in this chart. We still transport the
-- actual covectors by cotangentReindex, including their full pencil values.
private local instance (priority := 2500) physicalCotangentNorm (x : M) :
    NormedAddCommGroup (TangentSpace IM x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] ℝ))
private local instance (priority := 2500) physicalCotangentSpace (x : M) :
    NormedSpace ℝ (TangentSpace IM x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))
private local instance (priority := 2500) physicalCotangentFinite (x : M) :
    FiniteDimensional ℝ (TangentSpace IM x →L[ℝ] ℝ) :=
  inferInstanceAs (FiniteDimensional ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))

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

set_option quotPrecheck false

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}


open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs

-- Reuse the canonical norm and keep the original tensor equivalence opaque.
-- The physical equalities below are supplied by the native reading lemmas.
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 GlobalEmbedding.Upgrade
open scoped ComplexOrder Matrix.Norms.Elementwise

attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex intrinsicTerminalSchur

/-- The chart-tensor stress and the original program stress are the same
physical vector in the same fiber. -/
theorem MaterialKernelPatch.ordinary_native_stress_eq_intrinsic
    (p : Parameter × ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (Q : (AtCompression p.1 p.2 hp imm).ker) :
    (P.nativeStressAtMark b p.1 p.2 hp imm Q).val =
      (P.intrinsicStressAtMark b p.1 p.2 hp imm Q).val :=
  (P.heldTensor_eq_native_at_mark b p hp imm Q).symm.trans
    (P.nativeStressAtMark_eq_tensor b p.1 p.2 hp imm Q).symm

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
local notation:max "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "Native" w:arg hx:arg => P.intrinsicStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

/-- A full ordinary chart at the selected point on the material sheet. -/
def MaterialKernelPatch.RawSignedProgram.originalHostAt
    (L : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ) (sign:=sign) (plane:=plane) (pivot:=pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) : Prop :=
  let k := k₀ w
  let K := NativeKer radius B (materialRawDecode (n:=n) w.1.1) k
  let polar := fun (v v' : TangentSpace IM k.1 →L[ℝ] ℝ) (t : K) =>
    HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1) t.val v v'
  let sq := fun (v : TangentSpace IM k.1 →L[ℝ] ℝ) (t : K) =>
    originalSquare (I:=IM) k.1 v t.val
  physicalQuadraticHost (X:=Cov) (E₀:=Fin (n-1) → ℝ) (K:=↥K)
    (Y:=TangentSpace IM k.1 →L[ℝ] ℝ) (W_at w) (C_at w hx)
    (Cot w hx).toContinuousLinearEquiv (Native w hx) polar sq pivot (L.u j w)
    ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)) sign n

theorem MaterialKernelPatch.RawSignedProgram.original_host_of_schur
    (L : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ) (sign:=sign) (plane:=plane) (pivot:=pivot) F)
    (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource)
    (j : G) (sur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w))) :
    L.originalHostAt w hx j := by
  let values : G → Cov := fun i => L.u i w
  let right : G → Fin 2 → Cov := fun i => L.right i w
  let left : G → Fin 96 → CubicKernelCoordinates (C₀).ker := fun i => L.left i w
  have group : P.rawSchurGroupAt b q a ha w.1.1 w.1.2 hx imm w.2 sign plane pivot
      values right left := (L.physical w hw).choose_spec.1
  have square₀ : finrank ℝ (C₀).ker=finrank ℝ Cov :=
    RegularSignedGroupFamily.square_at_group
      (X:=Cov) (E:=Fin (n-1) → ℝ) (J:=Label)
      (W:=Forms b P (MarkAt q a)) (C:=C₀) F j
  unfold MaterialKernelPatch.RawSignedProgram.originalHostAt
  intro k K polar sq
  let e := AtStress w hx
  let native := Native w hx
  let cot : Cov ≃L[ℝ] (TangentSpace IM k.1 →L[ℝ] ℝ) := (Cot w hx).toContinuousLinearEquiv
  have node := group.2.2 j
  exact physicalQuadraticHost_of_schur (X:=Cov) (E₀:=Fin (n-1) → ℝ) (K:=↥K)
    (Y:=TangentSpace IM k.1 →L[ℝ] ℝ) (W_at w) (C_at w hx) cot native polar sq pivot (L.u j w)
    (e ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)) sign n
    group.2.1 native.surjective
    (fun t v => HeldPencil.bilinear_diagonal
      (Stress.referenceNormalSprayStressQuadratic IM M k.1) t.val v)
    (originalCotangent_finrank (I:=IM) b k.1) (e.finrank_eq.symm.trans square₀)
    node.2.1 node.2.2.1 node.2.2.2.1 Tang sur

end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.ordinary_native_stress_eq_intrinsic
#print axioms MaterialKernelPatch.RawSignedProgram.originalHostAt
#print axioms MaterialKernelPatch.RawSignedProgram.original_host_of_schur

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
