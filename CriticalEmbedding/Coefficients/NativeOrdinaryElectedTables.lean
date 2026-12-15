import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumWindow
import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumData

/-! The two elected Gaussian tables on the physical high-group kernel.
This leaf computes both contraction tables on the original physical mark,
without opening the Schur reserve or constructing a second output basis. -/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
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
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation:max "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "Native" w:arg hx:arg => P.intrinsicStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

local notation "Two" => (Fin 2 → ℝ)

/-- The same two smooth multilinear tables read both the actual elected
high rows and every pair of rows at an opened angular argument. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_elected_tables
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1)) :
  let Y := Y_at w hx
  let riesz := RieszAt w hx
  let u := L.u j w
  let v₀ := L.right j w
  let vec (i : Fin 96) := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
    ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i))
  let ref : Fin 96 → Y := fun i => riesz (vec i)
  let pair := L.gaussianMatrices b P names normal basis w j
  ∃ (X : Fin n → Cov →L[ℝ] Y →L[ℝ] ℝ) (V : Fin n → Cov →L[ℝ] Cov →L[ℝ] Y →L[ℝ] ℝ),
    (∀ ν : Fin 2, openingReadTable X v₀ ref (Pi.single ν 1) = pair.1 ν ∧
      openingReadTable (fun i => V i u) v₀ ref (Pi.single ν 1) = pair.2 ν) ∧
    ∀ (ξ : Cov) (r : Fin 2 → Cov) (l : Fin 2 → Y),
      let tab := P.openedReadTables b w.1.1 w.1.2 hx imm names (normal w.1.2) (basis w.1.2) ξ r l
      openingReadTable X r l = tab.1 ∧ openingReadTable (fun i => V i ξ) r l = tab.2 := by
  classical
  intro Y riesz u v₀ vec ref pair
  let nat := Native w hx
  let cot := Cot w hx
  let k := μ w.1.2
  obtain ⟨X,V,entries⟩ := P.opening_gaussian_entries b hf w.1.1 w.1.2 hx imm names (normal w.1.2) (basis w.1.2)
  have original (i : Fin 96) : (nat (riesz.symm (ref i))).val=
      P.gaussianLeftTensor b q a ha imm w.1.1 w.1.2 hx (L.left j w i) := by
    have held := P.nativeStressAtMark_eq_tensor b w.1.1 w.1.2 hx imm (vec i)
    have restored := P.gaussianLeftTensor_eq_heldTensor b q a ha imm w.1.1 w.1.2 hx (L.left j w i)
    exact (congrArg (fun Q => (nat Q).val) (riesz.symm_apply_apply (vec i))).trans
      (held.trans restored.symm)
  have pairEq : pair=P.movingGaussianMatrices b q a ha imm names normal basis w.1.1 w.1.2 hx u v₀ (L.left j w) := by
    simp only [pair,MaterialKernelPatch.RawSignedProgram.gaussianMatrices,dif_pos hx,u,v₀]
  refine ⟨X,V,?_,?_⟩
  · intro ν
    rw [pairEq]
    constructor
    · refine OrdinarySpectrumWindow.table_basis X v₀ ref ν _ ?_
      intro i t
      exact (entries i u (v₀ ν) (ref t)).1.trans (congrArg
        (fun Q => (basis w.1.2).coord i (gaussianPolarTangent (n := n) (M := M) k.1.1 Q (cot (v₀ ν)))) (original t))
    · refine OrdinarySpectrumWindow.table_basis (fun i => V i u) v₀ ref ν _ ?_
      intro i t
      exact (entries i u (v₀ ν) (ref t)).2.trans (congrArg
        (fun Q => physicalFastCovector «D» raw z sf d ds δ C code k.1.1 Q k.2
          (gaussianValueColumn (f := f) ord radius B k w.1.1) names (normal w.1.2)
          (P.gaussianNormalRead w.1.1 w.1.2 hx names (normal w.1.2) u (v₀ ν)) (basis w.1.2 i)) (original t))
  · intro ξ r l tab
    dsimp only [tab, MaterialKernelPatch.openedReadTables]
    constructor
    · refine OrdinarySpectrumWindow.table_eq X r l _ ?_
      intro ν i t
      exact (entries i ξ (r ν) (l t)).1
    · refine OrdinarySpectrumWindow.table_eq (fun i => V i ξ) r l _ ?_
      intro ν i t
      exact (entries i ξ (r ν) (l t)).2

end Program
end MaterialPatchProofs
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_elected_tables

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
