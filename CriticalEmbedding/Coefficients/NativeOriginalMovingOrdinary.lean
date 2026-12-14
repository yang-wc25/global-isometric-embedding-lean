import CriticalEmbedding.Coefficients.NativeOriginalQuadraticSpectrum
import CriticalEmbedding.SignedPencils.P04.MovingOrdinaryHost
import CriticalEmbedding.Coefficients.NativeOrdinarySchurNormal
import CriticalEmbedding.Coefficients.NativeOrdinarySchurTransport
import CriticalEmbedding.Coefficients.NativeHeldTensorAgreement
import CriticalEmbedding.Coefficients.NativeTransportedOpening

/-! The opened angular locus on the actual original material charts.
Both sides of the Schur comparison use their own held and residual
stress kernels. The reference slice fixes every angular argument. -/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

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
set_option backward.isDefEq.respectTransparency false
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
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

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

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))

local notation "ChartParam" => (Parameter × ChartSpace)
local notation:max "MarkCompression" c:arg hc:arg im:arg => AtCompression (c).1 (c).2 hc im
local notation:max "MarkTensor" c:arg hc:arg im:arg => P.nativeStressAtMark b (c).1 (c).2 hc im
local notation:max "MarkCotangent" c:arg hc:arg =>
  P.cotangentReindex (MarkAt (c).1 (c).2) (P.within_support (materialRawDecode (n := n) (c).1,(c).2) hc)
local notation:max "CmpForms" c:arg => Forms b P (MarkAt (c).1 (c).2)

/-- The two presentations read the same original tensor at the same mark.
The equality is proved through the held tensor, rather than identifying
independently chosen equivalences by definitional reduction. -/
theorem MaterialKernelPatch.ordinary_native_stress_eq_intrinsic
    (p : ChartParam) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (Q : (MarkCompression p hp imm).ker) :
    (P.nativeStressAtMark b p.1 p.2 hp imm Q).val =
      (P.intrinsicStressAtMark b p.1 p.2 hp imm Q).val :=
  (P.heldTensor_eq_native_at_mark b p hp imm Q).symm.trans
    (P.nativeStressAtMark_eq_tensor b p.1 p.2 hp imm Q).symm

/-- Both entries of the moving polarization use the stress at the new
mark. The tensor is identified with the held reading before evaluation. -/
theorem MaterialKernelPatch.ordinary_native_pencil_read
    (p : ChartParam) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (Q : (MarkCompression p hp imm).ker) (u v : Cov) :
    pencilAt (CmpForms p) (MarkCompression p hp imm) u v Q =
      packetPolarRow (n := n) (M := M) (μ p.2).1.1 ((MarkCotangent p hp) u)
        ((MarkCotangent p hp) v) ((MarkTensor p hp imm) Q).val :=
  (P.ordinary_pencil_read b p.1 p.2 hp imm Q u v).trans
    (congrArg (packetPolarRow (n := n) (M := M) (μ p.2).1.1
      ((MarkCotangent p hp) u) ((MarkCotangent p hp) v))
      (P.ordinary_native_stress_eq_intrinsic b p hp imm Q).symm)

private theorem MaterialKernelPatch.ordinary_native_positive_iff
    (p : ChartParam) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (Q : (MarkCompression p hp imm).ker) (sign : ℝ) (v : Cov) :
    0<sign*pencilAt (CmpForms p) (MarkCompression p hp imm) v v Q ↔
      0<sign*originalSquare (I := IM) (μ p.2).1.1 ((MarkCotangent p hp) v)
        ((MarkTensor p hp imm) Q).val :=
  transportedOpening_positive_iff (V := TangentSpace IM (μ p.2).1.1 →L[ℝ] ℝ)
    (K := Old (μ p.2).1.1) (CmpForms p) (MarkCompression p hp imm) (MarkCotangent p hp)
    (fun t => ((MarkTensor p hp imm) t).val)
    (fun u w t => packetPolarRow (n := n) (M := M) (μ p.2).1.1 u w t)
    (P.ordinary_native_pencil_read b p hp imm)
    (fun u t => originalSquare (I := IM) (μ p.2).1.1 u t)
    (HeldPencil.bilinear_diagonal (Stress.referenceNormalSprayStressQuadratic IM M (μ p.2).1.1))
    Q sign v

/-- One local angular correction compares the actual right kernels.
It is anchored on the entire angular slice. The strict sign holds for
all original stresses with nearby coordinates in their own new kernels. -/
def MaterialKernelPatch.originalMovingOrdinaryAt
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (piv : CubicWitnessPivot Cov ℝ) (ξ : Cov) (σ : (MarkCompression c hc imm).ker) (sign : ℝ) : Prop :=
  let K := piv.read.ker
  let E₀ := CubicKernelCoordinates (MarkCompression c hc imm).ker
  let σ₀ := cubicKernelCoordinatesEquiv _ σ
  ∃ θ : ChartParam × K → K,(fun a => θ (c,a)) =ᶠ[𝓝 0] id ∧
    ∀ᶠ y : ((ChartParam × K) × E₀) in 𝓝 ((c,(0:K)),σ₀),
      ∃ h : y.1.1∈P.rawSource,
        let v := ξ+(θ y.1:Cov)
        let ref := ξ+(y.1.2:Cov)
        let mark := sprayMark ord (μ y.1.1.2)
        let Q := P.varyingStressEquiv b c.1 c.2 hc y.1.1.1 y.1.1.2 h imm
          ((cubicKernelCoordinatesEquiv _).symm y.2)
        ContDiffAt ℝ ∞ θ y.1 ∧ (fderiv ℝ (fun x => θ (y.1.1,x)) y.1.2).IsInvertible ∧
          piv.read v=1 ∧
          finrank ℝ (rightAt (CmpForms y.1.1) (MarkCompression y.1.1 h imm) v)=
            finrank ℝ (rightAt (CmpForms c) (MarkCompression c hc imm) ref) ∧
          0<sign*originalSquare (I := IM) mark.1 ((MarkCotangent y.1.1 h) v) ((MarkTensor y.1.1 h imm) Q).val

/-- Use the actual material zero-order pencil and its actual angular
normal. The full angular coordinates, the raw sphere parameter and the
material point all vary on the resulting neighborhood. -/
theorem MaterialKernelPatch.original_moving_ordinary_at_of_schur
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (piv : CubicWitnessPivot Cov ℝ) (ξ : Cov) (σ : (MarkCompression c hc imm).ker) (sign : ℝ)
    (gauge : piv.read ξ=1) (R : Submodule ℝ Cov) (inside : R≤piv.read.ker)
    (onto : Surjective (intrinsicTerminalSchur (CmpForms c) R (MarkCompression c hc imm) ξ))
    (positive : 0<sign*originalSquare (I := IM) (sprayMark ord (μ c.2)).1
      ((MarkCotangent c hc) ξ) ((MarkTensor c hc imm) σ).val) :
    P.originalMovingOrdinaryAt b c hc imm piv ξ σ sign := by
  let K := piv.read.ker
  let C₀ := MarkCompression c hc imm
  let S₀ := CubicKernelCoordinates C₀.ker
  let σ₀ : S₀ := cubicKernelCoordinatesEquiv _ σ
  obtain ⟨A,smooth,center,restore,_⟩ := P.fixed_value_direction_field b width spray c.1 c.2 hc imm hf hflag hsite
  have narrow : Surjective ((rankQNormalBlock (A c ξ)).comp ((A c).comp R.subtypeL)) := by
    rw [center]
    exact (original_schur_normal_onto_iff_rectangular (CmpForms c) C₀ R ξ).mpr onto
  have exactSign (p : ChartParam) (hp : p∈P.rawSource) (v : Cov) (s : S₀) :
      (0<sign*coefficientPair C₀.ker (A p v v) s) ↔
      0<sign*originalSquare (I := IM) (sprayMark ord (μ p.2)).1 ((MarkCotangent p hp) v)
        ((MarkTensor p hp imm) (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm
          ((cubicKernelCoordinatesEquiv _).symm s))).val := by
    let Q := P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm ((cubicKernelCoordinatesEquiv _).symm s)
    rw [coefficientPair_apply,(restore p.1 p.2 hp v).2]
    exact P.ordinary_native_positive_iff b p hp imm Q sign v
  have start : 0<sign*coefficientPair C₀.ker (A c ξ ξ) σ₀ := by
    apply (exactSign c hc ξ σ₀).mpr
    simpa only [σ₀,LinearEquiv.symm_apply_apply,P.varyingStressEquiv_self] using positive
  obtain ⟨angle,fixed,vary⟩ := original_signed_moving_schur_chart A P.rawSource P.raw_submersion.1
    c hc smooth ξ K R inside narrow (coefficientPair C₀.ker) σ₀ sign start
  refine ⟨angle,fixed,?_⟩
  filter_upwards [vary] with t ht
  obtain ⟨hp,ha,hInv,hDim,hPos⟩ := ht
  let v := ξ+(angle t.1:Cov)
  let w := ξ+(t.1.2:Cov)
  refine ⟨hp,ha,hInv,?_,?_,(exactSign _ hp v t.2).mp hPos⟩
  · change piv.read (ξ+(angle t.1:Cov))=1
    rw [map_add,show piv.read (angle t.1:Cov)=0 from (angle t.1).property,add_zero,gauge]
  · change finrank ℝ (rightAt (CmpForms t.1.1) (MarkCompression t.1.1 hp imm) v)=
      finrank ℝ (rightAt (CmpForms c) (MarkCompression c hc imm) w)
    rw [←(restore t.1.1.1 t.1.1.2 hp v).1,←(restore c.1 c.2 hc w).1]
    exact hDim

/-- The original interface for callers with a square pencil. -/
theorem MaterialKernelPatch.original_moving_ordinary_at
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (piv : CubicWitnessPivot Cov ℝ) (ξ : Cov) (σ : (MarkCompression c hc imm).ker) (sign : ℝ)
    (gauge : piv.read ξ=1) (R : Submodule ℝ Cov) (inside : R≤piv.read.ker)
    (square : finrank ℝ (MarkCompression c hc imm).ker=finrank ℝ Cov)
    (onto : Surjective (intrinsicTerminalSchur (CmpForms c) R (MarkCompression c hc imm) ξ))
    (positive : 0<sign*originalSquare (I := IM) (sprayMark ord (μ c.2)).1
      ((MarkCotangent c hc) ξ) ((MarkTensor c hc imm) σ).val) :
    P.originalMovingOrdinaryAt b c hc imm piv ξ σ sign := by
  exact P.original_moving_ordinary_at_of_schur b width spray c hc imm hf hflag hsite
    piv ξ σ sign gauge R inside onto positive

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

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
local notation:max "AtNative" w:arg hx:arg => P.nativeStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "AtCot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

local notation:max "TrueCov" w:arg => (TangentSpace IM (μ (w).1.2).1.1 →L[ℝ] ℝ)

def MaterialKernelPatch.RawSignedProgram.movingOrdinaryQuadraticReserveAt
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hx : w.1∈P.rawSource) (j : G)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1)) : Prop :=
  let u := L.u j w
  let cot := (AtCot w hx).toContinuousLinearEquiv
  let W' := W_at w
  let C' := C_at w hx
  let k := k₀ w
  let native := AtNative w hx
  let τ' := native ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))
  let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt W' C' (u+(x:Cov)))=2}
  ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),
    let chart := (originalAngularChart pivot u gauge).trans cot
    let ang (x : pivot.read.ker) := chart (1,x)
    IsOpen U ∧ 0∈U ∧ (0:pivot.read.ker)∈closure (U∩ordinary) ∧ finrank ℝ (TrueCov w)=n ∧
      (∀ x∈U,0<sign*originalSquare (I := IM) k.1 (ang x) τ'.val) ∧
      (∀ O : Set pivot.read.ker,IsOpen O → (O∩(U∩ordinary)).Nonempty →
        ∀ Q : QuadraticForm ℝ (TrueCov w),Q≠0 → ∃ x∈O∩(U∩ordinary),Q (ang x)≠0) ∧
      (∀ O O' : Set pivot.read.ker,IsOpen O → IsOpen O' →
        (O∩(U∩ordinary)).Nonempty → (O'∩(U∩ordinary)).Nonempty →
        ∀ B : QuadraticMap ℝ (TrueCov w) (QuadraticForm ℝ (TrueCov w)),B≠0 →
          ∃ x∈O∩(U∩ordinary),∃ x'∈O'∩(U∩ordinary),B (ang x) (ang x')≠0) ∧
      L.ordinaryReserveWhere w hx j names normal basis (fun v g =>
        let x : pivot.read.ker := ⟨(v:Cov),v.property.2⟩
        ((x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x) ∧ g) ∧
          P.originalMovingOrdinaryAt b w.1 hx imm pivot (u+(v:Cov))
            ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)) sign)

theorem MaterialKernelPatch.RawSignedProgram.moving_quadratic_reserve_of_winning_group
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource)
    (j : G) (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧
        ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.movingOrdinaryQuadraticReserveAt w hx j names (normal w.1.2) (basis w.1.2) := by

  obtain ⟨gauge,U,opened,origin,acc,dim,signs,single,mixed,branch⟩ :=
    L.ordinary_quadratic_reserve_of_winning_group w hw hx j hf names normal basis schur good
  obtain ⟨ψ,r,l,d₂,hd₂,center,a₀,c₀,c₁,radius',gain,ind,pr,pg,low,rows,bought⟩ := branch
  let σ := (AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  have native_pos (v : TrueCov w) :
      0<sign*originalSquare (I := IM) (k₀ w).1 v
        (P.intrinsicStressAtMark b w.1.1 w.1.2 hx imm σ).val →
      0<sign*originalSquare (I := IM) (k₀ w).1 v ((AtNative w hx) σ).val := by
    rw [P.ordinary_native_stress_eq_intrinsic b w.1 hx imm σ]
    exact id
  refine ⟨gauge,U,opened,origin,acc,dim,(fun x hx' => native_pos _ (signs x hx')),single,mixed,
    ψ,r,l,d₂,hd₂,center,a₀,c₀,c₁,radius',gain,ind,pr,pg,low,rows,?_⟩
  intro α hα
  apply (bought α hα).map
  intro y paid
  obtain ⟨planeMem,normalized,positive,rank,right,polar,left,regular⟩ := paid.2
  exact ⟨paid,P.original_moving_ordinary_at_of_schur b width spray w.1 hx imm hf hflag hsite pivot
    (L.u j w+(ψ y:Cov)) σ sign normalized Tang inf_le_right regular (native_pos _ positive)⟩

end Program
end MaterialPatchProofs

section PhysicalMarks

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)} {base : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {sign : ℝ}
local notation "At" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "Pick" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "OpAt" P:arg p:arg a:arg ha:arg => (P).cubicCompression b p (Pick P p a)
  ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
private local instance ordinaryMarkFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

theorem OriginalGaussianUnitAt.moving_ordinary_quadratic_reserve (y : At)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (success : OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm base sign y) :
    ∃ (μ : ChartSpace → UnitMark) (P : OrdinaryPatch ord radius B μ) (a : ChartSpace) (ha : (base,a)∈P.rawSource),
      let s := Pick P base a
      let cmp := OpAt P base a ha
      ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (piv : Fin (finrank ℝ Cov)),
        finrank ℝ plane=n/9 ∧
        ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b s)) cmp onto τ sign plane
            (Submodule.span ℝ (Set.range (P.cubicBeta s))) (originalMaterialPivot (X := Cov) piv) (P.cubicBeta s) (P.cubicMask s) n)
          (L : P.RawSignedProgram b base a ha imm F) (w : P.rawSource × CubicKernelCoordinates cmp.ker) (j : Fin (n/(17*96))),
          (w.1.val,w.2)∈L.region ∧ P.movingStressMarkMap b base a ha imm w=y ∧
          L.movingOrdinaryQuadraticReserveAt (w.1.val,w.2) w.1.property j Names
            (originalGaussianBasis (n := n) (M := M) (f := f) imm (μ w.1.val.2).1.1) (originalGaussianTangent b (μ w.1.val.2).1.1) := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,L,w,mem,hit,j,schur,_,rank,ind,_⟩ := success
  let normal := fun (x : ChartSpace) => originalGaussianBasis (n := n) (M := M) (f := f) imm (μ x).1.1
  let coords := fun (x : ChartSpace) => originalGaussianTangent b (μ x).1.1
  exact ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,L,w,j,mem,hit,
    L.moving_quadratic_reserve_of_winning_group (w.1.val,w.2) mem w.1.property j width spray hflag hsite hf Names normal coords schur ⟨rank,ind⟩⟩

end PhysicalMarks

#print axioms MaterialKernelPatch.ordinary_native_stress_eq_intrinsic
#print axioms MaterialKernelPatch.ordinary_native_pencil_read
#print axioms MaterialKernelPatch.original_moving_ordinary_at_of_schur
#print axioms MaterialKernelPatch.original_moving_ordinary_at
#print axioms MaterialKernelPatch.RawSignedProgram.moving_quadratic_reserve_of_winning_group
#print axioms OriginalGaussianUnitAt.moving_ordinary_quadratic_reserve

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
