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
