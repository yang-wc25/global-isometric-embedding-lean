import CriticalEmbedding.Coefficients.NativeOrdinarySchurNormal
import CriticalEmbedding.Coefficients.NativeOrdinarySchurTransport
import CriticalEmbedding.Coefficients.NativeFixedValueDirectionField
import CriticalEmbedding.Coefficients.NativeSignedMarkNeighborhood
import CriticalEmbedding.Coefficients.NativeMaterialSignedNeighborhood

/-!
# Ordinary angular coordinates under motion of a material mark

The same fixed-value direction field gives the two actual kernels.
We apply the rectangular Schur comparison on the allowed variation
plane and then read the sign through the selected compression pencil.
The angular correction fixes the full central slice.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1800000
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

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.cotangentReindex
  MaterialKernelPatch.varyingStressEquiv intrinsicTerminalSchur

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
  let σ₀ : S₀ := cubicKernelCoordinatesEquiv C₀.ker σ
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
    let actual := MarkTensor p hp imm
    have signedRead := (P.compression_pencil_reads b p.1 (MarkAt p.1 p.2) hp imm).choose_spec.2.2
      (actual Q) v sign
    change (0<sign*kernelForm (CmpForms p) (MarkCompression p hp imm)
      (actual.symm (actual Q)) v v) ↔ _ at signedRead
    rw [actual.symm_apply_apply] at signedRead
    have same := (coefficientPair_apply C₀.ker (A p v v) s).trans
      ((restore p.1 p.2 hp v).2 v ((cubicKernelCoordinatesEquiv C₀.ker).symm s))
    rw [same]
    exact signedRead
  have start : 0<sign*coefficientPair C₀.ker (A c ξ ξ) σ₀ := by
    apply (exactSign c hc ξ σ₀).mpr
    have back : P.varyingStressEquiv b c.1 c.2 hc c.1 c.2 hc imm
        ((cubicKernelCoordinatesEquiv C₀.ker).symm σ₀) = σ := by
      rw [show (cubicKernelCoordinatesEquiv C₀.ker).symm σ₀=σ from
        (cubicKernelCoordinatesEquiv C₀.ker).symm_apply_apply σ]
      exact P.varyingStressEquiv_self b c.1 c.2 hc imm σ
    rw [back]
    exact positive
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

end MaterialPatchProofs

#print axioms MaterialKernelPatch.originalMovingOrdinaryAt
#print axioms MaterialKernelPatch.original_moving_ordinary_at_of_schur
#print axioms MaterialKernelPatch.original_moving_ordinary_at

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
