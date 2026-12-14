import CriticalEmbedding.Coefficients.NativeRightPairIndependence
import CriticalEmbedding.Coefficients.NativeMovingGroupSchur
import CriticalEmbedding.Coefficients.NativePencilOpening
import CriticalEmbedding.Coefficients.NativeTransportedOpening

/-! The corank-two opening of a continued signed group on the elected
original compression. The transverse coordinates stay inside the
original affine projective plane. The two right vectors and the
three prescribed left stresses are the ones at the elected high node. -/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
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

section PhysicalReadings

open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04

variable {X E₀ V K : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E₀] [Module ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V] [Module ℝ V]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance physicalOpeningFormsGroup : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E₀) (cot : X ≃ₗ[ℝ] V) (nat : C.ker → K)
  (polar : V → V → K → ℝ)
  (squareRead : V → K → ℝ) (plane : Submodule ℝ X) (p : X →ₗ[ℝ] ℝ)
  (u : X) (τ : C.ker) (sign : ℝ) (r₀ : Fin 2 → X) (selected : Fin 96 → C.ker)

/-- Retain the prescribed ordered basis and every axial combination of the
actual left stresses in the two-dimensional opening. -/
def physicalOpeningReadings : Prop :=
  ∃ basis : Module.Basis (Fin 96) ℝ (leftAt W C u),
    (∀ i,(basis i:C.ker) = selected i) ∧
    ∀ a₀ c₀ c₁ : Fin 96 → ℝ, LinearIndependent ℝ ![a₀, c₀] →
      ∃ (ψ : ℝ × ℝ → ↥(plane ⊓ p.ker))
        (r : ℝ × ℝ → Fin 2 → X)
        (l : ℝ × ℝ → Fin 2 → CubicKernelCoordinates (Module.Dual ℝ C.ker)),
        let ξ (y : ℝ × ℝ) := u + (ψ y : X)
        let left (y : ℝ × ℝ) (i : Fin 2) :=
          nat ((originalOpeningRiesz W C).symm (l y i))
        let right (y : ℝ × ℝ) := (rightAt W C (ξ y)).map cot.toLinearMap
        (∀ t, ξ (0,t) = u ∧ r (0,t) = r₀) ∧
        (∀ t, (fun i => left (0,t) i) =
          ![nat ((basis.equivFun.symm a₀ : leftAt W C u).val),
            nat ((basis.equivFun.symm (c₀ + t • c₁) : leftAt W C u).val)]) ∧
        ∀ᶠ y in 𝓝 ((0,0) : ℝ × ℝ), ContDiffAt ℝ ∞ ψ y ∧
          (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) y) ∧
          (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
          ξ y ∈ plane ∧ p (ξ y) = 1 ∧
          0 < sign * squareRead (cot (ξ y)) (nat τ) ∧
          (∀ i, cot (r y i) ∈ right y) ∧
          (∀ η, η ∈ right y ↔ ∀ t : K, polar (cot (ξ y)) η t = 0) ∧
          (∀ i η, polar (cot (ξ y)) η (left y i) = 0) ∧
          Surjective (intrinsicTerminalSchur W (plane ⊓ p.ker) C (ξ y)) ∧
          (y.1 ≠ 0 → finrank ℝ (right y) = 2)

private theorem physicalOpeningReadings_of_schur
    (pair : ∀ Q v v', pencilAt W C v v' Q = polar (cot v) (cot v') (nat Q))
    (surNat : Surjective nat)
    (diagonal : ∀ t v, polar v v t = squareRead v t)
    (square : finrank ℝ C.ker = finrank ℝ X)
    (normal : Surjective (intrinsicTerminalSchur W (plane ⊓ p.ker) C u))
    (indR : LinearIndependent ℝ r₀)
    (elected : u ∈ plane ∧ p u = 1 ∧ 0 < sign * squareRead (cot u) (nat τ) ∧
      finrank ℝ (rightAt W C u) = 96 ∧ (∀ i, r₀ i ∈ rightAt W C u) ∧
      ∃ basis : Module.Basis (Fin 96) ℝ (leftAt W C u), ∀ i, (basis i : C.ker) = selected i) :
    physicalOpeningReadings W C cot nat polar squareRead plane p u τ sign r₀ selected := by
  obtain ⟨inPlane,gauge,positive,_,inRight,basis,atBasis⟩ := elected
  exact ⟨basis,atBasis,transported_original_pencil_opening W C cot nat polar pair
    surNat squareRead diagonal square plane p u τ sign inPlane gauge positive
    normal r₀ inRight indR basis⟩

end PhysicalReadings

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
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04

/-- At every admissible mark, the compressed pencil reads the original
polar row of the intrinsic tensor at that mark. -/
theorem MaterialKernelPatch.ordinary_pencil_read
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (Q : (AtCompression p x hx imm).ker) (u v : Cov) :
    let s := MarkAt p x
    let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p,x) hx)
    pencilAt (Forms b P s) (AtCompression p x hx imm) u v Q =
      packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot v)
        (P.intrinsicStressAtMark b p x hx imm Q).val := by
  intro s cot
  let σ := Stress.referenceNormalSprayStressQuadratic IM M (μ x).1.1
  exact (P.toOriginalForm_apply b s
    (P.within_support (materialRawDecode (n := n) p,x) hx) Q.val u v).trans
    (congrArg (fun t => HeldPencil.bilinear σ t (cot u) (cot v))
      (P.nativeStressAtMark_eq_tensor b p x hx imm Q).symm)

attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex
  MaterialKernelPatch.markTensorEquiv intrinsicTerminalSchur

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

local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation:max "Native" w:arg hx:arg => P.intrinsicStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

/-- The full physical meaning of an ordinary opening of one specified
group and the two elected rows of left coefficients. -/
def MaterialKernelPatch.RawSignedProgram.ordinaryOpeningAt (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) : Prop :=
  let k := k₀ w
  let e := AtStress w hx
  let nat := Native w hx
  let cot := Cot w hx
  let W' := W_at w
  let C' := C_at w hx
  let u := L.u j w
  let τ' := e ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  let polar (v v' : TangentSpace IM k.1 →L[ℝ] ℝ) (t : K) :=
    packetPolarRow (n := n) (M := M) k.1 v v' t.val
  let sq (v : TangentSpace IM k.1 →L[ℝ] ℝ) (t : K) :=
    originalSquare (I := IM) k.1 v t.val
  physicalOpeningReadings (X := Cov) (E₀ := Fin (n-1) → ℝ)
    (V := TangentSpace IM k.1 →L[ℝ] ℝ) (K := ↥K) W' C' cot nat polar sq plane pivot.read u τ' sign
    (L.right j w) (fun i => e ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i)))

/-- Reuse the actual high-node group, including both nominated right
directions and the entire identified basis of original left stresses. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_opening_of_schur
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (normal : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w))) :
    L.ordinaryOpeningAt w hx j := by
  classical
  let e := AtStress w hx
  let nat := Native w hx
  let cot := Cot w hx
  let W' := W_at w
  let C' := C_at w hx
  let k := k₀ w
  let u := L.u j w
  let τ' := e ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  let polar (v v' : TangentSpace IM k.1 →L[ℝ] ℝ) (t : K) :=
    packetPolarRow (n := n) (M := M) k.1 v v' t.val
  let sq (v : TangentSpace IM k.1 →L[ℝ] ℝ) (t : K) :=
    originalSquare (I := IM) k.1 v t.val
  have material := (L.physical w hw).choose_spec.1
  have pair (T : C'.ker) (v v' : Cov) :
      pencilAt W' C' v v' T = polar (cot v) (cot v') (nat T) :=
    material.2.1 T v v'
  have diagonal (t : K) (v : TangentSpace IM k.1 →L[ℝ] ℝ) : polar v v t = sq v t :=
    HeldPencil.bilinear_diagonal (Stress.referenceNormalSprayStressQuadratic IM M k.1) t.val v
  have square₀ := RegularSignedGroupFamily.square_at_group (W := Forms b P (MarkAt q a)) (C := C₀) F j
  have square : finrank ℝ C'.ker=finrank ℝ Cov := e.finrank_eq.symm.trans square₀
  exact physicalOpeningReadings_of_schur (X := Cov) (E₀ := Fin (n-1) → ℝ)
    (V := TangentSpace IM k.1 →L[ℝ] ℝ) (K := ↥K)
    W' C' cot nat polar sq plane pivot.read u τ' sign
    (L.right j w) (fun i => e ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i)))
    pair nat.surjective diagonal square normal (L.rightPair_independent w hw j) (material.2.2 j)

/-- In particular all groups have their prescribed ordinary opening at
every mark in one open neighborhood of the elected high group. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_opening_window
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) :
    ∃ O : Set Z,IsOpen O ∧ ((q,a),cubicKernelCoordinatesEquiv (C₀).ker τ)∈O ∧ O⊆L.region ∧
      ∀ w∈O,∃ hx : w.1∈P.rawSource,∀ j,L.ordinaryOpeningAt w hx j := by
  obtain ⟨O,opened,center,sub,epi⟩ := L.regular_schur_window width spray hf hflag hsite
  refine ⟨O,opened,center,sub,?_⟩
  intro w hw
  obtain ⟨hx,normals⟩ := epi w hw
  exact ⟨hx,fun j => L.ordinary_opening_of_schur w (sub hw) hx j (normals j).1⟩

end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.ordinary_pencil_read
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_opening_of_schur
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_opening_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
