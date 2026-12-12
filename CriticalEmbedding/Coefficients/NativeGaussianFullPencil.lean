import CriticalEmbedding.Coefficients.NativeSchurCompressionTransfer
import CriticalEmbedding.Coefficients.NativePaidCubicMinors
import CriticalEmbedding.Coefficients.NativeSignedWeakReaders
import CriticalEmbedding.Coefficients.NativeGaussianSuccessNeighborhood
import CriticalEmbedding.SignedPencils.P04.GlobalInstalledMarkElection
import CriticalEmbedding.Coefficients.NativeFullShapePencilReadings
import CriticalEmbedding.Coefficients.NativeGaussianNormalRows

/-! The elected original Gaussian compression and the full terminal P04
pencil use the same mixed tensor on its whole stress kernel. Terminal
and Gaussian material charts may have different centers. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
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
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance fullChartCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section ChartDual
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

private def pencilDualPush (E : X ≃L[ℝ] Y) : StrongDual ℝ X ≃ₗ[ℝ] StrongDual ℝ Y :=
  { toFun := fun u => u.comp E.symm.toContinuousLinearMap
    invFun := fun u => u.comp E.toContinuousLinearMap
    left_inv := fun u => ContinuousLinearMap.ext fun a => congrArg u (E.symm_apply_apply a)
    right_inv := fun u => ContinuousLinearMap.ext fun a => congrArg u (E.apply_symm_apply a)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem pencilDualPush_pull (E : X ≃L[ℝ] Y) (u : StrongDual ℝ X) :
    (pencilDualPush E u).comp E.toContinuousLinearMap = u :=
  ContinuousLinearMap.ext fun x => congrArg u (E.symm_apply_apply x)

end ChartDual

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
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
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation:max "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)



open SignedPencils.P04

open Endpoint
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

section FullPencilChart
variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "Paid" => Fin («D».beforePulse+1) → ℝ
local notation "Obs" => (Paid × Amb)
local notation:max "MarkAt" p:arg x:arg => (x,Prod.snd (P.rawRead (p,x)))
local notation:max "AtCompression" p:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b p (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hx) imm
local notation:max "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)
local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- Covectors at an actual material point in any terminal chart. -/
def originalChartCotangentEquiv {c x : M} (hx : x∈(extChartAt IM c).source) :
    StrongDual ℝ (TangentSpace IM x) ≃ₗ[ℝ] Cov :=
  pencilDualPush (chart_tangent_equiv hx).choose

theorem original_polar_ext (j : S ≃ₗ[ℝ] SymmetricSquare Model) {c x : M}
    (hx : x∈(extChartAt IM c).source) {Q R : Old x}
    (same : ∀ u : StrongDual ℝ (TangentSpace IM x),pencilPolarRow x u u Q=pencilPolarRow x u u R) :
    Q=R := by
  let σ := Stress.referenceNormalSprayStressQuadratic IM M x
  apply (Stress.referenceNormalSprayStressQuadratic_spec (I := IM) (M := M) x).1
  apply QuadraticMap.ext
  intro u
  exact (HeldPencil.bilinear_diagonal σ Q u).symm.trans
    ((same u).trans (HeldPencil.bilinear_diagonal σ R u))

private theorem pencil_restricted_kernel {X U W : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (G : X →ₗ[ℝ] U) (R : X →ₗ[ℝ] W) (H : G.ker →ₗ[ℝ] W)
    (h : R.domRestrict G.ker = H) : G.ker ⊓ R.ker = H.ker.map G.ker.subtype := by
  subst H
  ext t
  constructor
  · intro ht
    exact ⟨⟨t,ht.1⟩,ht.2,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u.property,hu⟩

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1400000 in
/-- Cross-chart comparison for the very same elected full operator.
The stress equivalence sends the actual Schur left vectors to the
registered original material tensors, including their normalization. -/
theorem MaterialKernelPatch.gaussian_full_shape_pencil
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter) (a : ChartSpace) (hp : (p,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p a hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ a))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ a).1.1)
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) {c : M} (hx : (μ a).1.1∈(extChartAt IM c).source) :
    let mark := μ a
    let s := MarkAt p a
    let hs := P.within_support (materialRawDecode (n := n) p,a) hp
    let C₀ := AtCompression p a hp imm
    let W := Forms s
    let V := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B mark names basis p
    let shape := chartNamedShape j hx V.toLinearMap
    let cot := (originalChartCotangentEquiv (P.material_source a hs)).symm
    let L := cot.trans (originalChartCotangentEquiv hx)
    let held := fun T : W => (P.heldCoord a hs ((P.formEquiv b s hs).symm T)).val
    Surjective shape ∧ ∃ e : C₀.ker ≃ₗ[ℝ] shape.ker,
      (∀ Q : C₀.ker,(e Q).val=pencilChartEquiv j hx (held Q.val)) ∧
      ∀ (Q : C₀.ker) (u v : Cov),pencilAt W C₀ u v Q=mixedStressCovector j (L u) (L v) (e Q).val := by
  intro mark s hs C₀ W V shape cot L held
  let k := sprayMark ord mark
  let G₀ := (Hold k).toLinearMap
  let col := gaussianValueColumn (f := f) ord radius B mark p
  let R := originalFourierResidual «D» raw z sf ds mark.1.1 (fun i => (col i).toLinearMap) mark.2
  let mc := materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    radius B (materialRawDecode (n := n) p) k
  have restrict : R.domRestrict G₀.ker = mc.toLinearMap := by
    apply LinearMap.ext
    intro y
    simp only [mc,materialCompression,SmallEndpoint.weak,SmallEndpoint.operator_coordinates] <;> rfl
  let K := mc.toLinearMap.ker.map G₀.ker.subtype
  have exactKer : V.toLinearMap.ker = K :=
    (NativeStress.packetStratumRows_ker names basis G₀ R).trans
      (pencil_restricted_kernel G₀ R mc.toLinearMap restrict)
  let e := P.intrinsicStressAtMark b p a hp imm
  let lift : C₀.ker ≃ₗ[ℝ] shape.ker :=
    (e.trans (LinearEquiv.ofEq K V.toLinearMap.ker exactKer.symm)).trans
      (chartNamedKernelEquiv j hx V.toLinearMap)
  have lifted (Q : C₀.ker) :
      (lift Q).val = pencilChartEquiv j hx (held Q.val) :=
    congrArg (pencilChartEquiv j hx) (P.nativeStressAtMark_eq_tensor b p a hp imm Q)
  refine ⟨chartNamedShape_onto j hx V.toLinearMap
    (P.gaussianValuePacket_onto b width spray p a hp imm onto gonto names basis),
    lift,lifted,?_⟩
  intro Q u v
  let F := P.formEquiv b s hs
  have read : pencilAt W C₀ u v Q =
      pencilPolarRow mark.1.1 (cot u) (cot v) (held Q.val) :=
    (congrArg (fun T : W => T.val u v) (F.apply_symm_apply Q.val).symm).trans
      (P.materialForm_original b s hs (F.symm Q.val) u v)
  exact read.trans
    ((originalChartTensorEquiv_covectors j hx (held Q.val) (cot u) (cot v)).symm.trans
      (congrArg (mixedStressCovector j (L u) (L v)) (lifted Q).symm))

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1400000 in
/-- The canonical Gaussian reader is exactly P04's positive metric
row on the complete terminal output. Its value and position use the
same right covector and the nominated original left stresses. -/
theorem MaterialKernelPatch.gaussian_full_shape_tables
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter) (a : ChartSpace) (hp : (p,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p a hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ a))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ a).1.1)
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ t : S,t≠0 → 0<metric t t) {c : M} (hx : (μ a).1.1∈(extChartAt IM c).source)
    (u v : Cov) (right : v∈rightAt (Forms (MarkAt p a)) (AtCompression p a hp imm) u)
    (left : Fin 96 → Old (μ a).1.1) (coords : Module.Basis (Fin n) ℝ Model)
    (jet : Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E h) :
    let mark := μ a
    let s := MarkAt p a
    let hs := P.within_support (materialRawDecode (n := n) p,a) hp
    let V := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B mark names basis p
    let shape := chartNamedShape j hx V.toLinearMap
    let cot := (originalChartCotangentEquiv (P.material_source a hs)).symm
    let L := cot.trans (originalChartCotangentEquiv hx)
    let coeff := P.gaussianNormalRead p a hp names basis u v
    let T := pencilChartEquiv j hx
    let table := fullShapeJetTableFor j metric coords (shape,jet) (L u) (L v) (fun k => T (left k))
    L v∈(mixedStressPencil j shape (L u)).ker ∧
      metricRowCoefficient metric shape (mixedStressCovector j (L u) (L v))=chartOutputCovector coeff ∧
      (∀ i k,table.1 i k=coords.coord i ((chart_tangent_equiv hx).choose
        (pencilStressTangent mark.1.1 (left k) (cot v)))) ∧
      ∀ i k,table.2 i k=∑ l,coeff l*(jet (coords i) (T (left k))) l := by
  intro mark s hs V shape cot L coeff T table
  have full := P.gaussianValuePacket_onto b width spray p a hp imm onto gonto names basis
  obtain ⟨_,e,_,pair⟩ :=
    P.gaussian_full_shape_pencil b width spray p a hp imm onto gonto names basis j hx
  let polar := pencilPolarRow mark.1.1 (cot u) (cot v)
  have kill (Q : V.toLinearMap.ker) : polar Q.val = 0 := by
    obtain ⟨R,hr⟩ := e.surjective (chartNamedKernelEquiv j hx V.toLinearMap Q)
    have hz := (pair R u v).symm.trans
      (DFunLike.congr_fun
        (show pencilAt (Forms s) (AtCompression p a hp imm) u v = 0 from right) R)
    exact (originalChartTensorEquiv_covectors j hx Q.val (cot u) (cot v)).symm.trans
      ((congrArg (fun y : shape.ker => mixedStressCovector j (L u) (L v) y.val) hr.symm).trans hz)
  obtain ⟨e',exactRow,_⟩ := (packetNormalCoefficient_iff V.toLinearMap full polar).mpr kill
  have name : coeff=e' := P.gaussianNormalRead_unique b width spray p a hp imm onto gonto names basis u v e' exactRow
  let E := (chart_tangent_equiv hx).choose
  have pull (w : Cov) : (L w).comp E.toContinuousLinearMap=cot w :=
    pencilDualPush_pull E (cot w)
  have eq (t : Old mark.1.1) : ∑ i,coeff i*V t i=
      pencilPolarRow mark.1.1 ((L u).comp E.toContinuousLinearMap) ((L v).comp E.toContinuousLinearMap) t := by
    rw [name,pull u,pull v]
    exact exactRow t
  obtain ⟨right',row⟩ := chartNamedShape_coefficient j hx V.toLinearMap full metric hm (L u) (L v) coeff eq
  obtain ⟨position,covector⟩ := chartShape_full_table j hx V.toLinearMap full metric hm coords (L u) (L v) coeff eq jet left
  refine ⟨right',row,?_,covector⟩
  intro i k
  exact (position i k).trans (congrArg
    (fun ξ => coords.coord i (E (pencilStressTangent mark.1.1 (left k) ξ))) (pull v))

end FullPencilChart
#print axioms pencilDualPush
#print axioms pencilDualPush_pull
#print axioms originalChartCotangentEquiv
#print axioms original_polar_ext
#print axioms MaterialKernelPatch.gaussian_full_shape_pencil
#print axioms MaterialKernelPatch.gaussian_full_shape_tables

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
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
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private theorem surjective_on_radial_kernel {X₁ Y₁ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    (R : X₁ →L[ℝ] Y₁) (l : StrongDual ℝ X₁) (u : X₁)
    (hl : l u = 1) (hz : R u = 0) (hR : Surjective R) :
    Surjective (fun x : l.ker => R x.val) := by
  intro y
  obtain ⟨w,hw⟩ := hR y
  refine ⟨⟨w-l w • u,by change l (w-l w • u)=0; simp [hl]⟩,?_⟩
  change R (w-l w • u) = y
  rw [map_sub,map_smul,hz,smul_zero,sub_zero]
  exact hw

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance fullGrouprelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance fullGroupsqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance fullGroupoldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance fullGroupoldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance fullGroupoldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance fullGroupstressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance fullGroupstressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance fullGroupstressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] fullGroupoldNorm fullGroupoldSpace fullGroupoldFinite fullGroupstressFiberNorm fullGroupstressFiberSpace fullGroupstressFiberFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance fullGroupsprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation:max "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)


open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation:max "groupMark₀" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (groupMark₀ P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
private local instance fullGroupformGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

section Program
variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))} {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ} {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)} {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

/-- The installed high equations with the angle and all right and left vectors named. -/
def InstalledCubicRowsAt {V S N I : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [Fintype I] [DecidableEq I]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis I ℝ V) (shape : S→L[ℝ] N) (jet : V→L[ℝ] S→L[ℝ] N)
    (stress : S) (sign : ℝ) (u : StrongDual ℝ V) (b : Fin 2→StrongDual ℝ V)
    (Q : Fin 96→S) : Prop :=
    let tab := fun i => fullShapeJetTableFor j metric e (shape,jet) u (b i) Q
    let U := columnsOfRealImag (tab 0).1 (tab 1).1
    let «D» := columnsOfRealImag (tab 0).2 (tab 1).2
    Function.Surjective shape ∧ finrank ℝ (mixedStressPencil j shape u).ker = 96 ∧
      0 < sign * mixedStressCovector j u u stress ∧ (∀ i, mixedStressPencil j shape u (b i) = 0) ∧
      (∀ k, Q k ∈ shape.ker ∧ ∀ v, mixedStressCovector j u v (Q k) = 0) ∧
      LinearIndependent ℝ b ∧ LinearIndependent ℝ Q ∧
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j shape u)).comp (mixedStressRieszPencil j shape)) ∧
      9 ≤ ((phaseRowGram U «D»).map Complex.re).rank ∧
      ∃ a : Fin 96 → ℝ, LinearIndependent ℝ (fun k => physicalReadingForms U «D» k a)


/-- The whole high crossing survives a change of full output coordinates
with its original angle, two right vectors and all 96 left tensors. -/
theorem InstalledCubicRowsAt.output_change
    {V H N I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N] [Fintype I] [DecidableEq I]
    {j : H≃ₗ[ℝ] SymmetricSquare V} {metric : H≃L[ℝ] StrongDual ℝ H} {e : Basis I ℝ V}
    {C₁ : H→L[ℝ] N} {jet : V→L[ℝ] H→L[ℝ] N} {σ : H} {sign : ℝ}
    {u : StrongDual ℝ V} {v : Fin 2 → StrongDual ℝ V} {Q : Fin 96→H}
    (rows : InstalledCubicRowsAt j metric e C₁ jet σ sign u v Q)
    (positive : ∀ x:H,x≠0→0<metric x x) (T : N≃L[ℝ] N) :
    InstalledCubicRowsAt j metric e (T.toContinuousLinearMap.comp C₁)
      (outputChangedJet T.toContinuousLinearMap jet) σ sign u v Q := by
  obtain ⟨onto,corank,pos,right,left,vi,qi,normal,rank,a,forms⟩ := rows
  let C' := T.toContinuousLinearMap.comp C₁
  have K : C'.ker=C₁.ker := reindexed_shape_kernel C₁ T
  have k := same_shape_kernel_right j C₁ C' K u
  have tab (i : Fin 2) := fullShapeJetTableFor_output_change j metric positive e C₁ onto jet T u (v i) (right i) Q
  refine ⟨T.surjective.comp onto,?_,pos,?_,?_,vi,qi,same_shape_kernel_normal j C₁ C' K u normal,?_,a,?_⟩
  · change finrank ℝ (mixedStressPencil j C' u).ker=96
    rw [k,corank]
  · intro i
    change v i ∈ (mixedStressPencil j C' u).ker
    rw [k]
    exact right i
  · intro i
    exact ⟨K.ge (left i).1,(left i).2⟩
  · simpa only [tab 0,tab 1] using rank
  · simpa only [tab 0,tab 1] using forms

private def installedTableReadings {I : Type*} [Fintype I] [DecidableEq I]
    (tab : Fin 2 → Matrix I (Fin 96) ℝ × Matrix I (Fin 96) ℝ) : Prop :=
  let U := columnsOfRealImag (tab 0).1 (tab 1).1
  let W := columnsOfRealImag (tab 0).2 (tab 1).2
  9 ≤ ((phaseRowGram U W).map Complex.re).rank ∧
    ∃ a : Fin 96 → ℝ, LinearIndependent ℝ (fun k => physicalReadingForms U W k a)

private theorem installedReadings_of_tables {I : Type*} [Fintype I] [DecidableEq I]
    {T R : Fin 2 → Matrix I (Fin 96) ℝ × Matrix I (Fin 96) ℝ}
    (eq : ∀ i, T i = R i) (good : installedTableReadings R) : installedTableReadings T :=
  (congrArg installedTableReadings (funext eq)).mpr good

private theorem normal_on_angle_kernel {A V W : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L : A →L[ℝ] (V →L[ℝ] W)) (l : StrongDual ℝ A) (u : A) (hl : l u = 1)
    (onto : Function.Surjective ((rankQNormalBlock (L u)).comp L))
    (a : A) (ha : a = u) : Function.Surjective
      ((rankQNormalBlock (L a)).comp (L.comp l.ker.subtypeL)) := by
  subst a
  let R := (rankQNormalBlock (L u)).comp L
  have radial : R u = 0 := rankQBlockD_self (L u)
  change Function.Surjective (fun x : l.ker => R x.val)
  refine surjective_on_radial_kernel (X₁ := A) (Y₁ := (L u).ker →L[ℝ] (L u).rangeᗮ)
    R l u hl radial ?_
  exact onto

set_option maxHeartbeats 800000 in
private theorem native_target_tables
    {V S N I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N] [Fintype I] [DecidableEq I]
    {j : S≃ₗ[ℝ] SymmetricSquare V} {metric : S≃L[ℝ] StrongDual ℝ S} {e : Basis I ℝ V}
    {C₁ : S→L[ℝ] N} {jet : V→L[ℝ] S→L[ℝ] N} {σ : C₁.ker} {sign : ℝ}
    {u : StrongDual ℝ V} {b : Fin 2 → StrongDual ℝ V} {Q : Fin 96→S}
    (rows : InstalledCubicRowsAt j metric e C₁ jet σ sign u b Q)
    (dim : finrank ℝ S=finrank ℝ N+finrank ℝ V)
    : ∃ target : Basis (Fin 96) ℝ (mixedStressRieszPencil j C₁ u).rangeᗮ,
      let cov := fun k => (target.coord k).toContinuousLinearMap.comp
        (mixedStressRieszPencil j C₁ u).rangeᗮ.orthogonalProjectionOnto
      installedTableReadings (fun i => materialShapeTables j metric C₁ jet e u (b i) cov) := by
  classical
  obtain ⟨hon,rank,_,_,kl,_,ind,_,good⟩ := rows
  obtain ⟨target,hread⟩ := exists_native_target_reading_elected_stresses j C₁ hon dim
    u rank Q kl ind
  let cov := fun k => (target.coord k).toContinuousLinearMap.comp
    (mixedStressRieszPencil j C₁ u).rangeᗮ.orthogonalProjectionOnto
  have table (i : Fin 2) : materialShapeTables j metric C₁ jet e u (b i) cov=
      fullShapeJetTableFor j metric e (C₁,jet) u (b i) Q := by
    have same : (fun k => ((InnerProductSpace.toDual ℝ C₁.ker).symm (cov k):S))=Q := funext hread
    exact congrArg (fullShapeJetTableFor j metric e (C₁,jet) u (b i)) same
  exact ⟨target,installedReadings_of_tables table good⟩

set_option maxHeartbeats 800000 in
private theorem native_center_chart
    {V S N I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N] [Fintype I] [DecidableEq I]
    {j : S≃ₗ[ℝ] SymmetricSquare V} {metric : S≃L[ℝ] StrongDual ℝ S} {e : Basis I ℝ V}
    {C₁ : S→L[ℝ] N} {jet : V→L[ℝ] S→L[ℝ] N} {σ : C₁.ker} {sign : ℝ}
    {u : StrongDual ℝ V} {b : Fin 2 → StrongDual ℝ V} {Q : Fin 96→S}
    (rows : InstalledCubicRowsAt j metric e C₁ jet σ sign u b Q)
    (dim : finrank ℝ S=finrank ℝ N+finrank ℝ V)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (angular : (ℝ × Y) ≃L[ℝ] StrongDual ℝ V) (hc : angular (1,0)=u)
    (normOn : Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₁ (angular (1,0)))).comp
      ((mixedStressRieszPencil j C₁).comp (affineAngularSlice (V:=V) (P:=Y) (K:=Y)
        angular (ContinuousLinearMap.id ℝ Y))))) :
    ∃ s : NativeCubicCenter 96 j metric e C₁ jet Y Y (Fin 96),
      s.stress=σ ∧ s.sign=sign ∧ s.slice=ContinuousLinearMap.id ℝ Y ∧
      s.chart=angular ∧ ∀ i,(s.right i).val=b i := by
  classical
  subst u
  obtain ⟨target,readings⟩ := native_target_tables (σ:=σ) rows dim
  have hon := rows.1
  have rank := rows.2.1
  have signed := rows.2.2.1
  have rb := rows.2.2.2.1
  let slice := ContinuousLinearMap.id ℝ Y
  let rr : Fin 2 → (mixedStressRieszPencil j C₁ (angular (1,0))).ker :=
    fun i => ⟨b i,by rw [mixedStressRieszPencil_ker]; exact rb i⟩
  let s : NativeCubicCenter 96 j metric e C₁ jet Y Y (Fin 96) :=
    { chart := angular, slice := slice, stress := σ, sign := sign, onto := hon,
      positive := by simpa only [mixedStressPencil_apply,mixedStressCovector_apply] using signed,
      corank := rank, normal := normOn,
      right := rr, target := target, readings := readings }
  exact ⟨s,rfl,rfl,rfl,rfl,fun _ => rfl⟩

/-- Choosing the reciprocal target basis fixes both appointed right
vectors of the high crossing. In particular any joint assertion on
their two output covectors survives this first choice of center. -/
theorem InstalledCubicRowsAt.native_center
    {V S N I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N] [Fintype I] [DecidableEq I]
    {j : S≃ₗ[ℝ] SymmetricSquare V} {metric : S≃L[ℝ] StrongDual ℝ S} {e : Basis I ℝ V}
    {C₁ : S→L[ℝ] N} {jet : V→L[ℝ] S→L[ℝ] N} {σ : C₁.ker} {sign : ℝ}
    {u : StrongDual ℝ V} {b : Fin 2 → StrongDual ℝ V} {Q : Fin 96→S}
    (rows : InstalledCubicRowsAt j metric e C₁ jet σ sign u b Q)
    (dim : finrank ℝ S=finrank ℝ N+finrank ℝ V) :
    ∃ functional : StrongDual ℝ (StrongDual ℝ V),
      ∃ s : NativeCubicCenter 96 j metric e C₁ jet functional.ker functional.ker (Fin 96),
      s.stress=σ ∧ s.sign=sign ∧ s.slice=ContinuousLinearMap.id ℝ functional.ker ∧
      functional (s.chart (1,0))=1 ∧ s.chart (1,0)=u ∧ ∀ i,(s.right i).val=b i := by
  classical
  have signed := rows.2.2.1
  have un : u≠0 := by
    intro zero
    rw [mixedStressCovector_apply,zero,ContinuousLinearMap.zero_apply,mul_zero] at signed
    exact (lt_irrefl (0 : ℝ)) signed
  obtain ⟨l₀,_,hl₀⟩ := exists_dual_vector ℝ u (norm_ne_zero_iff.mpr un)
  let l := ‖u‖⁻¹ • l₀
  have hl : l u=1 := by simp [l,hl₀,norm_ne_zero_iff.mpr un]
  let angular := installedAngularCoordinates l u hl
  let slice := ContinuousLinearMap.id ℝ l.ker
  have hc : angular (1,0)=u := by change (1:ℝ) • u+0=u; simp
  have cut : affineAngularSlice angular slice=l.ker.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    change (0:ℝ) • u+(x : StrongDual ℝ V)=x
    simp
  have normOn : Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₁ (angular (1,0)))).comp
      ((mixedStressRieszPencil j C₁).comp (affineAngularSlice (V:=V) (P:=l.ker) (K:=l.ker) angular slice))) := by
    rw [cut]
    exact normal_on_angle_kernel (mixedStressRieszPencil j C₁) l u hl rows.2.2.2.2.2.2.2.1 _ hc
  obtain ⟨s,hσ,hsg,hsl,hch,hr⟩ := native_center_chart (σ:=σ) (Y:=l.ker) rows dim angular hc normOn
  have h : s.chart (1,0) = u := (congrArg (fun e : (ℝ × l.ker) ≃L[ℝ] StrongDual ℝ V => e (1,0)) hch).trans hc
  exact ⟨l,s,hσ,hsg,hsl,(congrArg l h).trans hl,h,hr⟩

/-- Restriction of a complete output covector to the actual weak slots,
in their named order. -/
def nativeWeakOutputRead {h p r : ℕ} (names : Fin h≃Fin p⊕(Unit⊕Fin r)) :
    StrongDual ℝ (CriticalEmbedding.E h) →L[ℝ] (Fin r→ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ
    ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i))))

/-- Installed high data whose two appointed rights have independent
weak components in the named output coordinates. -/
def InstalledWeakCubicSuccess {V H I : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype I] [DecidableEq I]
    {h p r : ℕ} (names : Fin h≃Fin p⊕(Unit⊕Fin r))
    (j : H≃ₗ[ℝ] SymmetricSquare V) (metric : H≃L[ℝ] StrongDual ℝ H) (e : Basis I ℝ V)
    (C₁ : H→L[ℝ] CriticalEmbedding.E h) (jet : V→L[ℝ] H→L[ℝ] CriticalEmbedding.E h)
    (σ : H) (sg : ℝ) : Prop :=
  ∃ u : StrongDual ℝ V,∃ v : Fin 2→StrongDual ℝ V,∃ Q : Fin 96→H,
    InstalledCubicRowsAt j metric e C₁ jet σ sg u v Q ∧ LinearIndependent ℝ (fun i : Fin 2 =>
      nativeWeakOutputRead names (metricRowCoefficient metric C₁ (mixedStressCovector j u (v i))))

section WeakInstalled

variable {V H I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype I] [DecidableEq I]
    {h p r : ℕ} {names : Fin h≃Fin p⊕(Unit⊕Fin r)}
    {j : H≃ₗ[ℝ] SymmetricSquare V} {metric : H≃L[ℝ] StrongDual ℝ H} {e : Basis I ℝ V}
    {C₁ : H→L[ℝ] CriticalEmbedding.E h} {jet : V→L[ℝ] H→L[ℝ] CriticalEmbedding.E h} {σ : H} {sg : ℝ}

theorem InstalledWeakCubicSuccess.forget (buy : InstalledWeakCubicSuccess names j metric e C₁ jet σ sg) :
    InstalledCubicSuccess j metric e C₁ jet σ sg := by
  obtain ⟨u,v,Q,rows,_⟩ := buy
  exact ⟨u,v,Q,rows⟩

theorem InstalledWeakCubicSuccess.native_center
    (buy : InstalledWeakCubicSuccess names j metric e C₁ jet σ sg) (ker : C₁ σ=0)
    (dim : finrank ℝ H=finrank ℝ (CriticalEmbedding.E h)+finrank ℝ V) :
    ∃ l : StrongDual ℝ (StrongDual ℝ V),
      ∃ s : NativeCubicCenter 96 j metric e C₁ jet l.ker l.ker (Fin 96),
      (s.stress:H)=σ ∧ s.sign=sg ∧ s.slice=ContinuousLinearMap.id ℝ l.ker ∧ l (s.chart (1,0))=1 ∧
        LinearIndependent ℝ (fun i : Fin 2 => nativeWeakOutputRead names
          (metricRowCoefficient metric C₁ (mixedStressCovector j (s.chart (1,0)) (s.right i).val))) := by
  obtain ⟨u,v,Q,rows,weak⟩ := buy
  obtain ⟨l,s,stress,sign,slice,equal,angle,rights⟩ :=
    InstalledCubicRowsAt.native_center (σ:=(⟨σ,ker⟩:C₁.ker)) rows dim
  exact ⟨l,s,congrArg Subtype.val stress,sign,slice,equal,by simpa only [angle,rights] using weak⟩

/-- At every output isometry (indeed every invertible full output change),
the first native center can be chosen with independent original weak
restrictions of its two actual right rows. -/
theorem InstalledWeakCubicSuccess.output_center
    (buy : InstalledWeakCubicSuccess names j metric e C₁ jet σ sg)
    (positive : ∀ x:H,x≠0→0<metric x x) (ker : C₁ σ=0)
    (dim : finrank ℝ H=finrank ℝ (CriticalEmbedding.E h)+finrank ℝ V)
    (T : CriticalEmbedding.E h ≃L[ℝ] CriticalEmbedding.E h) :
    let C' := T.toContinuousLinearMap.comp C₁
    let jet' := outputChangedJet T.toContinuousLinearMap jet
    ∃ l : StrongDual ℝ (StrongDual ℝ V),∃ s : NativeCubicCenter 96 j metric e C' jet' l.ker l.ker (Fin 96),
      (s.stress:H)=σ ∧ s.sign=sg ∧ s.slice=ContinuousLinearMap.id ℝ l.ker ∧ l (s.chart (1,0))=1 ∧
        LinearIndependent ℝ (fun i : Fin 2 => nativeWeakOutputRead names
          ((metricRowCoefficient metric C' (mixedStressCovector j (s.chart (1,0)) (s.right i).val)).comp
            T.toContinuousLinearMap)) := by
  intro C' jet'
  obtain ⟨u,v,Q,rows,weak⟩ := buy
  have k : C' σ=0 := by change T (C₁ σ)=0; rw [ker,map_zero]
  have rows' := rows.output_change positive T
  obtain ⟨l,s,stress,sign,slice,unit,angle,rights⟩ :=
    InstalledCubicRowsAt.native_center (σ:=(⟨σ,k⟩:C'.ker)) rows' dim
  have pair (i : Fin 2) :
      (metricRowCoefficient metric C' (mixedStressCovector j u (v i))).comp T.toContinuousLinearMap =
        metricRowCoefficient metric C₁ (mixedStressCovector j u (v i)) := by
    dsimp only [C']
    rw [metricRowCoefficient_output_change j metric positive C₁ rows.1 T u (v i) (rows.2.2.2.1 i)]
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (metricRowCoefficient metric C₁ (mixedStressCovector j u (v i))) (T.symm_apply_apply x)
  exact ⟨l,s,congrArg Subtype.val stress,sign,slice,unit,by simpa only [angle,rights,pair] using weak⟩

end WeakInstalled

private def weakDualOfCoefficients {r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (frame : CriticalEmbedding.E r≃ₗᵢ[ℝ] W) : (Fin r→ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
  ∑ i : Fin r,(LinearMap.proj i).smulRight
    (innerSL ℝ (frame ((EuclideanSpace.basisFun (Fin r) ℝ) i))).toLinearMap

theorem weakNormalCovector_from_native {h p r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin h≃Fin p⊕(Unit⊕Fin r)) (frame : CriticalEmbedding.E r≃ₗᵢ[ℝ] W)
    (row : StrongDual ℝ (CriticalEmbedding.E h)) :
    weakDualOfCoefficients frame (nativeWeakOutputRead names row)=weakNormalCovector names frame
      (fun i => row ((EuclideanSpace.basisFun (Fin h) ℝ) i)) := by
  simp only [weakDualOfCoefficients,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply] <;> rfl

private theorem packetSum_congr {I A : Type*} {h : ℕ}
    (R : (I → A) → Fin h → ℝ) (w : Fin h → ℝ) {a b : I → A}
    (hc : ∀ i, a i = b i) : (∑ j, w j * R a j) = ∑ j, w j * R b j :=
  congrArg (fun c => ∑ j, w j * R c j) (funext hc)

/-- The mixed coefficient of a true right vector restricts on the named
weak block to its original physical covector. Both identifications use
the same full packet on every stress tensor. -/
theorem MaterialKernelPatch.gaussian_metric_weak_read
    (P : Patch ord radius B μ)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (sur : Surjective (Cmp P p x hx imm))
    (gonto : Surjective (Hold (sprayMark ord (μ x))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)

    (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ A : Fibre,A≠0 → 0<metric A A) {c : M} (chart : (μ x).1.1∈(extChartAt IM c).source)
    (u : Cov) (v : rightAt (Forms P (groupMark₀ P p x)) (Cmp P p x hx imm) u) :
    let hs := P.within_support (materialRawDecode (n := n) p,x) hx
    let change := (P.cotangentReindex (groupMark₀ P p x) hs).trans (originalChartCotangentEquiv chart)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord) radius B (μ x) names frame p
    let shape := chartNamedShape j chart packet.toLinearMap
    let e := fun i => metricRowCoefficient metric shape (mixedStressCovector j (change u) (change v.val))
      ((EuclideanSpace.basisFun (Fin h) ℝ) i)
    e=P.gaussianNormalRead p x hx names frame u v.val ∧
      weakNormalCovector names frame e=P.physicalWeakReading b p (groupMark₀ P p x) hs imm sur u v := by
  intro hs change packet shape e
  have tables := P.gaussian_full_shape_tables b width spray p x hx imm sur gonto names frame j metric positive
    chart u v.val v.property (fun _ => 0) b 0
  have named : e=P.gaussianNormalRead p x hx names frame u v.val := by
    funext i
    change metricRowCoefficient metric shape (mixedStressCovector j (change u) (change v.val))
      ((EuclideanSpace.basisFun (Fin _) ℝ) i)=_
    have row : metricRowCoefficient metric shape (mixedStressCovector j (change u) (change v.val)) =
        chartOutputCovector (P.gaussianNormalRead p x hx names frame u v.val) := tables.2.1
    rw [row]
    simp [chartOutputCovector_apply,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  obtain ⟨e',⟨rep,correct⟩,_⟩ := P.signed_weak_vector b width p (groupMark₀ P p x) hs imm sur gonto spray names frame u v
  have rep' (Q : Old (μ x).1.1) :
      ∑ i,e' i*(packet Q) i=pencilPolarRow (μ x).1.1
        (P.cotangentReindex (groupMark₀ P p x) hs u) (P.cotangentReindex (groupMark₀ P p x) hs v.val) Q := by
    let mark := μ x
    let rows (c : OldLine n → FourEnergy →L[ℝ] Nrm mark.1.1) :=
      packetStratumRows names frame (Hold (sprayMark ord mark)).toLinearMap
        (originalFourierResidual «D» raw z sf ds mark.1.1 (fun l => (c l).toLinearMap) mark.2) Q
    exact (packetSum_congr rows e' (materialMarkColumn_elected «D» raw z m ρ sf θ d ds
      ε δ C code width radius B spray mark p)).trans (rep Q)
  have equal := P.gaussianNormalRead_unique b width spray p x hx imm sur gonto names frame u v.val e' rep'
  exact ⟨named,(congrArg (weakNormalCovector names frame) (named.trans equal)).trans correct⟩

end Program
#print axioms InstalledCubicRowsAt
#print axioms InstalledCubicRowsAt.output_change
#print axioms InstalledCubicRowsAt.native_center
#print axioms nativeWeakOutputRead
#print axioms InstalledWeakCubicSuccess
#print axioms InstalledWeakCubicSuccess.forget
#print axioms InstalledWeakCubicSuccess.native_center
#print axioms InstalledWeakCubicSuccess.output_center
#print axioms weakNormalCovector_from_native
#print axioms MaterialKernelPatch.gaussian_metric_weak_read
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
