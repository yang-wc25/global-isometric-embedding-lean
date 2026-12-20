import CriticalEmbedding.Coefficients.NativeOrdinaryReserveReadings
import CriticalEmbedding.Coefficients.NativeOrdinaryElectedSnd
import CriticalEmbedding.Coefficients.NativeOrdinaryScalarEntries

/-! Pointwise ordinary spectral reserve for an arbitrary marked group
`(q, a, p, x, v, u, right, left)`, completely decoupled from `RegularSignedGroupFamily`
and `RawSignedProgram` so Lean never carries program-level dependent parameters
into `reserve_of_physical_opening_from_scalar`. -/

noncomputable section
set_option cleanup.letToHave false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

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

local notation "Nrm" => normalSpace (I := IM) f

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

set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur MaterialKernelPatch.gaussianLeftTensor
  MaterialKernelPatch.gaussianNormalRead MaterialKernelPatch.movingGaussianMatrices
  MaterialKernelPatch.openedReadTables originalOpeningRiesz cubicKernelCoordinatesEquiv
  physicalFastCovector OriginalOpeningReserve
attribute [local irreducible] materialCompression originalIntegerHeld
  retainedPlaneExponent originalSquare materialSpray materialCubicForm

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
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation "Two" => (Fin 2 → ℝ)

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

/-- Rank and linear-independence condition on a pair of elected Gaussian tables,
written without `let` bindings so Lean's `let-to-have` pass does not traverse
program contexts. Definitionally equal to the `let pair / X / V` form. -/
def GoodGaussianPair {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (pair : (Fin 2 → Matrix I J ℝ) × (Fin 2 → Matrix I J ℝ)) : Prop :=
  9 ≤ ((phaseRowGram (columnsOfRealImag (pair.1 0) (pair.1 1))
        (columnsOfRealImag (pair.2 0) (pair.2 1))).map Complex.re).rank ∧
    ∃ v : J → ℝ, LinearIndependent ℝ
      (fun i => physicalReadingForms (columnsOfRealImag (pair.1 0) (pair.1 1))
        (columnsOfRealImag (pair.2 0) (pair.2 1)) i v)

attribute [local irreducible] phaseRowGram physicalReadingForms columnsOfRealImag

private theorem nhds_zero_of_norm_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) (test : ↥S → Prop → Prop)
    (hball : ∃ r : ℝ, 0 < r ∧ ∀ z : ↥S, ‖(z : X)‖ < r → ∀ g : Prop, g → test z g) :
    ∀ᶠ z in 𝓝 (0 : ↥S), ∀ g : Prop, g → test z g := by
  obtain ⟨r, hr, h⟩ := hball
  exact Metric.mem_nhds_iff.mpr ⟨r, hr, fun z hz => h z (by
    simpa only [Metric.mem_ball, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right] using hz)⟩

/-- Program-independent statement of the ordinary reserve at one marked group,
matching `RawSignedProgram.ordinaryReserveWhere` definitionally when specialized. -/
def MaterialKernelPatch.groupReserveAt
    (q : Parameter) (a : ChartSpace) (ha : (q,a) ∈ P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    (imm : ∀ t, Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : Cov) (right₀ : Fin 2 → Cov)
    (left₀ : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (test : ↥(plane ⊓ pivot.read.ker : Submodule ℝ Cov) → Prop → Prop) : Prop :=
  let s := MarkAt p x
  let C' := AtCompression p x hx imm
  let W' := Forms b P s
  let Y := CubicKernelCoordinates (Module.Dual ℝ C'.ker)
  let R := originalOpeningRiesz W' C'
  let Tang := (plane ⊓ pivot.read.ker : Submodule ℝ Cov)
  let frame := P.varyingStressEquiv b q a ha p x hx imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let τ' := frame (enc.symm v)
  let nat := P.intrinsicStressAtMark b p x hx imm
  let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p,x) hx)
  let k := sprayMark ord (μ x)
  let K := NativeKer radius B (materialRawDecode (n := n) p) k
  ∃ (ψ : ℝ×ℝ → ↥Tang) (r : ℝ×ℝ → Fin 2 → Cov) (l : ℝ×ℝ → Fin 2 → Y)
    (d₂ : Two), (d₂ = Pi.single 1 1 ∨ d₂ = -Pi.single 1 1) ∧
      let ξ (t : ℝ×ℝ) := u + (ψ t : Cov)
      let right (t : ℝ×ℝ) := (rightAt W' C' (ξ t)).map cot.toLinearMap
      let left (t : ℝ×ℝ) (i : Fin 2) := nat (R.symm (l t i))
      let tab (t : ℝ×ℝ) := P.openedReadTables b p x hx imm names normal basis (ξ t) (r t) (l t)
      (∀ t, ξ (0,t) = u ∧ r (0,t) = right₀) ∧
      ∃ (a₀ c₀ c₁ : Fin 96 → ℝ) (gainRadius gain : ℝ),
        LinearIndependent ℝ ![a₀,c₀] ∧ 0 < gainRadius ∧ 0 < gain ∧
        (∀ t : ℝ, |t| ≤ gainRadius → ∀ c : Fin 2 → ℝ, ‖c‖ = 1 →
          gain ≤ ‖∑ i, c i • ![a₀, c₀ + t • c₁] i‖) ∧
        ((∀ t : ℝ,
          let ref := fun i : Fin 96 => R (frame (enc.symm (left₀ i)))
          l (0,t) = ![∑ i, a₀ i • ref i, ∑ i, (c₀ + t • c₁) i • ref i]) ∧
         (∀ y ∈ Metric.ball ((0,0):ℝ×ℝ) gainRadius,
           ContDiffAt ℝ ∞ ψ y ∧ (∀ i, ContDiffAt ℝ ∞ (fun t => r t i) y) ∧
             (∀ i, ContDiffAt ℝ ∞ (fun t => l t i) y) ∧
             (∀ i, cot (r y i) ∈ right y) ∧
             ∀ i η, packetPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η (left y i).val = 0)) ∧
        ∀ α : ℝ, 0 < α → OriginalOpeningReserve (fun y => (tab y).1) (fun y => (tab y).2)
          ![Pi.single 0 (1:ℝ), d₂] (fun y => test (ψ y) (ξ y ∈ plane ∧ pivot.read (ξ y) = 1 ∧
            0 < sign * originalSquare (I := IM) k.1 (cot (ξ y)) (nat τ').val ∧
            finrank ℝ (right y) = 2 ∧
            (∀ i, cot (r y i) ∈ right y) ∧
            (∀ η, η ∈ right y ↔ ∀ Q : K, packetPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η Q.val = 0) ∧
            (∀ i η, packetPolarRow (n := n) (M := M) k.1 (cot (ξ y)) η (left y i).val = 0) ∧
            Surjective (intrinsicTerminalSchur W' Tang C' (ξ y)))) (min α gainRadius)

set_option maxHeartbeats 200000 in
/-- Buy the ordinary opening reserve at one marked group using pure scalar
entry linearity and the pre-proved elected matrix identifications. -/
theorem MaterialKernelPatch.groupReserveAt_of_opening
    (q : Parameter) (a : ChartSpace) (ha : (q,a) ∈ P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    (imm : ∀ t, Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : Cov) (right₀ : Fin 2 → Cov)
    (left₀ : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (y : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ y).1.1)
    (basis : (y : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ y).1.1))
    (opening : P.groupOpeningAt b q a ha p x hx imm v sign plane pivot u right₀ left₀)
    (test : ↥(plane ⊓ pivot.read.ker : Submodule ℝ Cov) → Prop → Prop)
    (hball : ∃ r : ℝ, 0 < r ∧ ∀ z : ↥(plane ⊓ pivot.read.ker : Submodule ℝ Cov),
      ‖(z : Cov)‖ < r → ∀ g : Prop, g → test z g)
    (good : GoodGaussianPair (P.movingGaussianMatrices b q a ha imm names normal basis p x hx u right₀ left₀)) :
    P.groupReserveAt b q a ha p x hx imm v sign plane pivot u right₀ left₀
      names (normal x) (basis x) test := by
  unfold MaterialKernelPatch.groupReserveAt
  intro s C' W' Y R Tang frame enc τ' nat cot k K
  have keep : ∀ᶠ z in 𝓝 (0 : ↥Tang), ∀ g : Prop, g → test z g :=
    nhds_zero_of_norm_ball (plane ⊓ pivot.read.ker) test hball
  let km := μ x
  let polar := fun (v₁ v₂ : TangentSpace IM k.1 →L[ℝ] ℝ) (t : K) =>
    HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1) t.val v₁ v₂
  let sq := fun (v₁ : TangentSpace IM k.1 →L[ℝ] ℝ) (t : K) =>
    originalSquare (I := IM) k.1 v₁ t.val
  let selected := fun i => frame (enc.symm (left₀ i))
  let pair := P.movingGaussianMatrices b q a ha imm names normal basis p x hx u right₀ left₀
  let tab := P.openedReadTables b p x hx imm names (normal x) (basis x)
  let read : Y → Old km.1.1 := fun y =>
    (P.intrinsicStressAtMark b p x hx imm (R.symm y)).val
  let row (i : Fin n) (w : Cov) (t : Old km.1.1) : ℝ :=
    (basis x).coord i (gaussianPolarTangent (n := n) (M := M) km.1.1 t (cot w))
  let speed (i : Fin n) (ξ w : Cov) (t : Old km.1.1) : ℝ :=
    physicalFastCovector «D» raw z sf d ds δ C code km.1.1 t km.2
      (gaussianValueColumn (f := f) ord radius B km p) names (normal x)
      (P.gaussianNormalRead p x hx names (normal x) ξ w) (basis x i)
  let original (t : Fin 96) : Old km.1.1 :=
    P.gaussianLeftTensor b q a ha imm p x hx (left₀ t)
  have hSame : ∀ t, read (R (selected t)) = original t := fun t =>
    P.ordinary_original_tensor b q a ha p x hx imm (left₀ t)
  have hLin := P.opening_entries_scalar_linear b p x hx imm names (normal x) (basis x)
  have hPair1 := P.elected_pair_fst_eq b q a ha p x hx imm names normal basis u right₀ left₀
  have hPair2 := P.elected_pair_snd_eq b q a ha p x hx imm names normal basis u right₀ left₀
  have hTab1 := P.elected_opened_fst_eq b p x hx imm names normal basis
  have hTab2 := P.elected_opened_snd_eq b p x hx imm names normal basis
  have hOpen : physicalOpeningReadings (X := Cov) (E₀ := Fin (n-1) → ℝ)
      (V := TangentSpace IM k.1 →L[ℝ] ℝ) (K := ↥K) W' C' cot nat polar sq
      plane pivot.read u τ' sign right₀ selected := opening
  have hRes := reserve_of_physical_opening_from_scalar (I := Fin n) (X := Cov) (E₀ := Fin (n-1) → ℝ)
    (V := TangentSpace IM k.1 →L[ℝ] ℝ) (K := ↥K)
    W' C' cot nat polar sq plane pivot.read
    u τ' sign right₀ selected
    nat.injective hOpen pair tab
    read row speed original hSame hLin hPair1 hPair2 hTab1 hTab2 test keep good
  exact hRes

end MaterialPatchProofs

#print axioms MaterialKernelPatch.groupReserveAt_of_opening

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
