import CriticalEmbedding.Coefficients.NativeRightPairIndependence
import CriticalEmbedding.Coefficients.NativeMovingGroupSchur
import CriticalEmbedding.Coefficients.NativePencilOpening
import CriticalEmbedding.Coefficients.NativeTransportedOpening
import CriticalEmbedding.Coefficients.NativeGroupOpeningReadings

/-! The corank-two opening of a continued signed group on the elected
original compression. The transverse coordinates stay inside the
original affine projective plane. The two right vectors and the
three prescribed left stresses are the ones at the elected high node. -/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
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

private theorem openingOnSameWindow {Z : Type*} [TopologicalSpace Z]
    {center : Z} {region : Set Z} {normal opening : Z → Prop}
    (atMark : ∀ w ∈ region, normal w → opening w)
    (window : ∃ O : Set Z, IsOpen O ∧ center ∈ O ∧ O ⊆ region ∧
      ∀ w ∈ O, normal w) :
    ∃ O : Set Z, IsOpen O ∧ center ∈ O ∧ O ⊆ region ∧
      ∀ w ∈ O, opening w := by
  obtain ⟨O, opened, atCenter, inside, paid⟩ := window
  exact ⟨O, opened, atCenter, inside, fun w hw => atMark w (inside hw) (paid w hw)⟩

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
local notation "Angles" => Torus (n/20)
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
set_option backward.isDefEq.respectTransparency true
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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
-- Use the same continuous-linear-map group as regular_schur_window.
-- Otherwise its kernel coordinates are compared through two instance paths.
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))

open CriticalEmbedding.SignedPencils.P04

attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  materialPencilRead intrinsicTerminalSchur SignedPencilScratch.pencilAt
  coefficientPair MaterialKernelPatch.rawSchurGroupAt MaterialKernelPatch.groupOpeningAt

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (AtCompression q a ha imm).ker)
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

-- Keep the native compression and the field instances of its signed
-- program fixed across the value, the pointwise result and the window.
variable (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ)
  (sign := sign) (plane := plane) (pivot := pivot) F)

local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)

/-- The full physical meaning of an ordinary opening of one specified
group and the two elected rows of left coefficients. -/
def MaterialKernelPatch.RawSignedProgram.ordinaryOpeningAt
    (w : Z) (hx : w.1∈P.rawSource) (j : G) : Prop :=
  P.groupOpeningAt b q a ha w.1.1 w.1.2 hx imm w.2 sign plane pivot
    (L.u j w) (L.right j w) (L.left j w)

local notation "programOpening" =>
  MaterialKernelPatch.RawSignedProgram.ordinaryOpeningAt
      (b := b) (P := P) (q := q) (a := a) (ha := ha) (imm := imm)
      (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) (F := F)

/-- Reuse the actual high-node group, including both nominated right
directions and the entire identified basis of original left stresses. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_opening_of_schur
    (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (normal : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w))) :
    programOpening L w hx j := by
  let values : G → Cov := fun i => L.u i w
  let right : G → Fin 2 → Cov := fun i => L.right i w
  let left : G → Fin 96 → CubicKernelCoordinates (C₀).ker := fun i => L.left i w
  have group : P.rawSchurGroupAt b q a ha w.1.1 w.1.2 hx imm w.2 sign plane pivot
      values right left := (L.physical w hw).choose_spec.1
  have square₀ : finrank ℝ (C₀).ker = finrank ℝ Cov :=
    RegularSignedGroupFamily.square_at_group
      (X := Cov) (E := Fin (n-1) → ℝ) (J := Label)
      (W := Forms b P (MarkAt q a)) (C := C₀) F j
  have indR : LinearIndependent ℝ (right j) :=
    MaterialKernelPatch.RawSignedProgram.rightPair_independent
      (b := b) (P := P) (q := q) (a := a) (ha := ha) (imm := imm)
      (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) (F := F)
      L w hw j
  exact P.groupOpeningAt_of_schur b q a ha w.1.1 w.1.2 hx imm w.2 sign plane pivot
    values right left group j square₀ indR normal

/-- In particular all groups have their prescribed ordinary opening at
every mark in one open neighborhood of the elected high group. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_opening_window
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) :
    ∃ O : Set Z,IsOpen O ∧ ((q,a),cubicKernelCoordinatesEquiv (C₀).ker τ)∈O ∧ O⊆L.region ∧
      ∀ w∈O,∃ hx : w.1∈P.rawSource,∀ j,programOpening L w hx j := by
  refine openingOnSameWindow (window :=
    MaterialKernelPatch.RawSignedProgram.regular_schur_window
      (b := b) (P := P) (q := q) (a := a) (ha := ha) (imm := imm)
      (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) (F := F)
      L width spray hf hflag hsite) ?_
  intro w hw paid
  obtain ⟨hx,normals⟩ := paid
  exact ⟨hx,fun j => MaterialKernelPatch.RawSignedProgram.ordinary_opening_of_schur
      (b := b) (P := P) (q := q) (a := a) (ha := ha) (imm := imm)
      (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) (F := F)
      L w hw hx j (normals j).1⟩

end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_opening_of_schur
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_opening_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
