import CriticalEmbedding.Coefficients.NativeMovingSignedFloors
import CriticalEmbedding.Coefficients.NativeGaussianJointPacket

/-! Quantitative frame bounds in the prescribed stress metric and the original reference-normal space. -/

noncomputable section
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
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private theorem finite_probe_norm {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype I] [Fintype J]
    (probe : J → X) (weak : I → Module.Dual ℝ X) (row : I → J → ℝ)
    (same : ∀ i j,row i j=weak i (probe j)) {B : ℝ} (hB : 0≤B) (cap : ∀ j,‖probe j‖≤B) (v : I → ℝ) :
    ‖∑ i,v i • row i‖ ≤ ‖(∑ i,v i • weak i).toContinuousLinearMap‖*B := by
  let W := (∑ i,v i • weak i).toContinuousLinearMap
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg W) hB)).mpr
  intro j
  have value : (∑ i,v i • row i) j = W (probe j) := by
    change (∑ i,v i • row i) j = (∑ i,v i • weak i) (probe j)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,LinearMap.sum_apply,LinearMap.smul_apply,same]
  rw [value]
  exact (W.le_opNorm (probe j)).trans (mul_le_mul_of_nonneg_left (cap j) (norm_nonneg W))

/- The frame used by the moving mark and the elected frame may have
different codomains. Compare them in the original tensor space. -/
private theorem normPolarExt {H V X : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup V] [Module ℝ V]
    (read : H →ₗ[ℝ] LinearMap.BilinForm ℝ V) (inj : Injective read)
    (cot : X → V) (onto : Surjective cot) (a b : H)
    (eq : ∀ u v, read a (cot u) (cot v) = read b (cot u) (cot v)) : a=b := by
  apply inj
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := onto u
  obtain ⟨y,rfl⟩ := onto v
  exact eq x y

-- Work on a single marked fiber. Transport the one measured sum before
-- invoking linear independence, without identifying any distinct fibers.
private theorem normFrameRow {V A B H I Y : Type*} [Fintype I]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup H] [Module ℝ H]
    (S : Submodule ℝ H) (enc : A ≃ₗ[ℝ] V) (move : A ≃ₗ[ℝ] B)
    (native : B ≃ₗ[ℝ] S) (elected : B → H)
    (agree : ∀ Q, (native Q).val = elected Q)
    (energy : H → ℝ) (pos : ∀ h, h ≠ 0 → 0 < energy h)
    (display : V → Y) (pack : H → Y) (observe : Y → ℝ)
    (pair : ∀ h, observe (pack h) = energy h)
    (mark : V ≃ ↥S) (unpack : ∀ v, display v = pack (mark v).val)
    (read : ∀ v, mark v = native (move (enc.symm v)))
    (l : I → V) (ind : LinearIndependent ℝ (fun i => native (move (enc.symm (l i))))) :
    ∀ t : I → ℝ, ‖t‖ = 1 →
      let y := observe (display (∑ i,t i • l i))
      0 < y ∧ y = energy (∑ i,t i • elected (move (enc.symm (l i)))) := by
  intro t ht y
  let e : V ≃ₗ[ℝ] ↥S := enc.symm.trans (move.trans native)
  have transfer (v : V) : observe (display v) = energy (e v).val :=
    (congrArg observe (unpack v)).trans
      ((pair (mark v).val).trans (congrArg (fun s : S => energy s.val) (read v)))
  have measured : y = energy (e (∑ i,t i • l i)).val := transfer (∑ i,t i • l i)
  have eq : e (∑ i,t i • l i) = ∑ i,t i • e (l i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul e (t i) (l i)
  have nz : (e (∑ i,t i • l i)).val ≠ 0 := by
    intro zero
    have h : (∑ i,t i • e (l i)) = 0 := eq.symm.trans (Subtype.ext zero)
    have vanish : t=0 := funext ((Fintype.linearIndependent_iff.mp ind) t h)
    rw [vanish,norm_zero] at ht
    exact zero_ne_one ht
  refine ⟨lt_of_lt_of_eq (pos _ nz) measured.symm,measured.trans (congrArg energy ?_)⟩
  change S.subtype (e (∑ i,t i • l i)) = _
  rw [eq,map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (map_smul S.subtype (t i) (e (l i))).trans
      (congrArg (fun z : H => t i • z) (agree (move (enc.symm (l i)))))

private theorem compactFrameFloor {Z I V : Type*} [TopologicalSpace Z] [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K : Set Z) (compact : IsCompact K)
    (row : Z → I → V) (cr : ∀ i,ContinuousOn (fun z => row z i) K)
    (energy : K × V → ℝ) (ce : Continuous energy)
    (target : K → (I → ℝ) → ℝ)
    (read : ∀ z : K, ∀ t : I → ℝ, ‖t‖ = 1 →
      let y := energy (z,∑ i,t i • row z.val i)
      0 < y ∧ y = target z t) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z : K, ∀ t : I → ℝ, ‖t‖ = 1 → κ ≤ target z t := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let S := Metric.sphere (0:I → ℝ) 1
  let value (p : K × (I → ℝ)) := energy (p.1,∑ i,p.2 i • row p.1.val i)
  have term (i : I) : Continuous (fun p : K × (I → ℝ) => p.2 i • row p.1.val i) := by
    have coord : Continuous (fun p : K × (I → ℝ) => p.2 i) := (continuous_apply i).comp continuous_snd
    have base : Continuous (fun p : K × (I → ℝ) => p.1.val) := continuous_subtype_val.comp continuous_fst
    exact coord.smul ((cr i).comp_continuous base (fun p => p.1.property))
  have co : Continuous value :=
    ce.comp (continuous_fst.prodMk (continuous_finsetSum _ fun i _ => term i))
  have pos (p : K × (I → ℝ)) (hp : p ∈ univ ×ˢ S) : 0 < value p :=
    (read p.1 p.2 (by simpa only [S,Metric.mem_sphere,dist_zero_right] using hp.2)).1
  have compactSphere : IsCompact (univ ×ˢ S : Set (K × (I → ℝ))) :=
    isCompact_univ.prod (isCompact_sphere _ _)
  obtain ⟨c,hc,low⟩ := compact_positive_reading _ compactSphere
    value co.continuousOn pos
  exact ⟨c,hc,fun z t ht => (low (z,t) ⟨mem_univ _,by
    simpa only [S,Metric.mem_sphere,dist_zero_right] using ht⟩).trans_eq (read z t ht).2⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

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

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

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
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b:=basisArg) (P:=patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

local notation "Pos" => Fin (finrank ℝ P.domain)

private def MaterialKernelPatch.ambientWeakProbe (p : Parameter×ChartSpace) (j : Pos) : Amb :=
  (P.gaussianJointPacket b p (P.primitive b p.2 (finBasis ℝ P.domain j))).2

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
private theorem MaterialKernelPatch.ambientWeakProbe_smooth
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (j : Pos) :
    ContDiffOn ℝ ∞ (fun p => P.ambientWeakProbe b p j) P.rawSource := by
  have ready : MapsTo (Prod.snd : Parameter×ChartSpace → ChartSpace) P.rawSource P.support :=
    fun p hp => P.within_support (materialRawDecode (n := n) p.1,p.2) hp
  have atBasis : ContDiffOn ℝ ∞ (fun x => P.primitive b x (finBasis ℝ P.domain j)) P.support :=
    (P.primitive_smooth b).clm_apply contDiffOn_const
  exact ((P.gaussianJointPacket_smooth b spray hf hflag hsite hinner hsol).clm_apply
    (atBasis.comp contDiffOn_snd ready)).snd

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
private theorem MaterialKernelPatch.ambientWeakProbe_original (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource) (j : Pos) :
    let hs := P.within_support (materialRawDecode (n := n) p,x) hx
    let k := sprayMark ord (μ x)
    P.ambientWeakProbe b (p,x) j =
      (MC radius B (materialRawDecode (n := n) p) k (P.heldCoord x hs (finBasis ℝ P.domain j))).val := by
  intro hs k
  let v := μ x
  let co := originalStressCoordinates b (P.material_source x hs)
  let col (l : OldLine n) : FourEnergy →L[ℝ] normalSpace (I := IM) f v.1.1 :=
    (normalSpace (I := IM) f v.1.1).orthogonalProjectionOnto.comp
      (materialSpray (f := f) radius B (materialRawDecode (n := n) p) (spraySlow ord v.1) ((sprayLabel n).symm l))
  let R := originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col l).toLinearMap) v.2
  let T := P.heldCoord x hs (finBasis ℝ P.domain j)
  have restrict : R.domRestrict (Hold k).ker=(MC radius B (materialRawDecode (n := n) p) k).toLinearMap := by
    apply LinearMap.ext
    intro w
    simp only [materialCompression, SmallEndpoint.weak, SmallEndpoint.operator_coordinates] <;> rfl
  have probe : P.primitive b x (finBasis ℝ P.domain j) = co T.val :=
    P.primitive_original b x hs (finBasis ℝ P.domain j)
  have read : R T.val = MC radius B (materialRawDecode (n := n) p) k T :=
    DFunLike.congr_fun restrict T
  unfold MaterialKernelPatch.ambientWeakProbe MaterialKernelPatch.gaussianJointPacket
  rw [dif_pos hs,probe]
  change (R (co.symm (co T.val))).val=_
  rw [co.symm_apply_apply]
  exact congrArg Subtype.val read

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
private theorem MaterialKernelPatch.normAgreement
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ (Model →L[ℝ] ℝ)) (pivot : CubicWitnessPivot (Model →L[ℝ] ℝ) ℝ)
    (u : G → (Model →L[ℝ] ℝ)) (r : G → Fin 2 → (Model →L[ℝ] ℝ))
    (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (actual : P.rawSchurGroupAt b q a ha p x hx imm v sign plane pivot u r l)
    (Q : (AtCompression p x hx imm).ker) :
    (P.intrinsicStressAtMark b p x hx imm Q).val = (P.nativeStressAtMark b p x hx imm Q).val := by
  let s := MarkAt p x
  let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n:=n) p,x) hx)
  let form := Stress.referenceNormalSprayStressQuadratic IM M (μ x).1.1
  have mono := HeldPencil.bilinear_injective form
    (Stress.referenceNormalSprayStressQuadratic_spec (I:=IM) (M:=M) (μ x).1.1).1
  exact normPolarExt (HeldPencil.bilinear form) mono cot cot.surjective
    (P.intrinsicStressAtMark b p x hx imm Q).val (P.nativeStressAtMark b p x hx imm Q).val
    (fun i j => (actual.2.1 Q i j).symm.trans
      ((P.compression_pencil_reads b p s hx imm).choose_spec.1 Q i j))

section LeftReadings

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true

local notation "LeftTensor" => TotalSpace (SymmetricSquare Model) (fun u : M => Old u)
local notation:max "LeftCoords" q:arg a:arg ha:arg imm:arg =>
  CubicKernelCoordinates (AtCompression q a ha imm).ker

private def leftTensorEnergy (y : LeftTensor) : ℝ :=
  stressMetricForm g y.proj y.snd y.snd

private theorem leftTensorEnergy_mk (x : M) (v : Old x) :
    leftTensorEnergy g (TotalSpace.mk' (SymmetricSquare Model) (E:=fun u : M => Old u) x v) =
      stressMetricForm g x v v := rfl

-- Split the moving mark into its tensor and chart readings. The chart
-- reading uses exactly the graph equivalence of the continued program.
private theorem MaterialKernelPatch.leftTensor_chart
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (v : LeftCoords q a ha imm) :
    P.markTensorEquiv b q a ha p x hx imm v =
      P.intrinsicStressAtMark b p x hx imm
        (P.varyingStressEquiv b q a ha p x hx imm
          ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm v)) := by
  rfl

attribute [local irreducible] MaterialKernelPatch.markTensorEquiv

private theorem MaterialKernelPatch.leftTensor_at
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : P.rawSource) (v : LeftCoords q a ha imm) :
    (P.movingStressMarkMap b q a ha imm (t,v)).val.2.1 =
      TotalSpace.mk' (SymmetricSquare Model) (E:=fun u : M => Old u) (sprayMark ord (μ t.val.2)).1
        (P.markTensorEquiv b q a ha t.val.1 t.val.2 t.property imm v).val := by
  rfl

end LeftReadings

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X:=CriticalEmbedding.E n →L[ℝ] ℝ) (E:=Fin (n-1) → ℝ) (J:=Fin (4*n))
      (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (AtCompression q a ha imm).ker)
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

section LeftEnergy

attribute [local irreducible] MaterialKernelPatch.markTensorEquiv MaterialKernelPatch.movingStressMarkMap
set_option backward.isDefEq.respectTransparency true

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
/-- The norm is the one induced by the prescribed metric on genuine
stress tensors, even as their base point and kernel change. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_left_energy
    (L : P.RawSignedProgram b q a ha imm F) (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,∃ hx : w.1∈P.rawSource,
      let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
      let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
      let frame := fun i : G×Fin 96 => (nat (e ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left i.1 w i.2)))).val
      ∀ t : G×Fin 96 → ℝ,‖t‖=1 → κ≤stressMetricForm g (k₀ w).1 (∑ i,t i • frame i) (∑ i,t i • frame i) := by
  classical
  let row (w : Z) (i : G×Fin 96) := L.left i.1 w i.2
  let point (w : K) : P.rawSource := ⟨w.val.1,(L.physical w.val (sub w.property)).choose⟩
  let energy (p : K × CubicKernelCoordinates (C₀).ker) :=
    leftTensorEnergy g (P.movingStressMarkMap b q a ha imm (point p.1,p.2)).val.2.1
  have cp : Continuous point := (continuous_fst.comp
    (continuous_subtype_val : Continuous (Subtype.val : ↥K → Z))).subtype_mk
      (fun w => (L.physical w.val (sub w.property)).choose)
  have ce₀ : Continuous (leftTensorEnergy g) := originalStressEnergy_continuous g
  have ce : Continuous energy := ce₀.comp (continuous_fst.comp
    (continuous_snd.comp (continuous_subtype_val.comp ((P.movingStressMarkMap_continuous b q a ha imm).comp
      ((cp.comp continuous_fst).prodMk continuous_snd)))))
  let target (w : K) (t : G×Fin 96 → ℝ) :=
    let move := P.varyingStressEquiv b q a ha w.val.1.1 w.val.1.2 (point w).property imm
    let nat := P.nativeStressAtMark b w.val.1.1 w.val.1.2 (point w).property imm
    let frame := fun i => (nat (move ((cubicKernelCoordinatesEquiv (C₀).ker).symm (row w.val i)))).val
    stressMetricForm g (μ w.val.1.2).1.1 (∑ i,t i • frame i) (∑ i,t i • frame i)
  have read (w : K) (t : G×Fin 96 → ℝ) (ht : ‖t‖ = 1) :
      let y := energy (w,∑ i,t i • row w.val i)
      0 < y ∧ y = target w t := by
    let p := w.val.1.1
    let x := w.val.1.2
    let hx := (point w).property
    have actual := (L.physical w.val (sub w.property)).choose_spec.1
    exact normFrameRow (NativeKer radius B (materialRawDecode (n:=n) p) (sprayMark ord (μ x)))
      (cubicKernelCoordinatesEquiv (C₀).ker) (P.varyingStressEquiv b q a ha p x hx imm)
      (P.intrinsicStressAtMark b p x hx imm) (fun Q => (P.nativeStressAtMark b p x hx imm Q).val)
      (P.normAgreement b q a ha p x hx imm w.val.2 sign plane pivot
        (fun j => L.u j w.val) (fun j => L.right j w.val) (fun j => L.left j w.val) actual)
      (fun y => stressMetricForm g (μ x).1.1 y y) (stressMetricForm_pos g (μ x).1.1)
      (fun v => (P.movingStressMarkMap b q a ha imm (point w,v)).val.2.1)
      (TotalSpace.mk' (SymmetricSquare Model) (E:=fun u : M => Old u) (sprayMark ord (μ x)).1)
      (leftTensorEnergy g) (leftTensorEnergy_mk g (sprayMark ord (μ x)).1)
      (P.markTensorEquiv b q a ha p x hx imm) (P.leftTensor_at b q a ha imm (point w))
      (P.leftTensor_chart b q a ha p x hx imm)
      (row w.val) actual.1 t ht
  obtain ⟨κ,hκ,low⟩ := compactFrameFloor K compact row
    (fun i => ((L.smooth i.1).2.2 i.2).continuousOn.mono sub) energy ce target read
  exact ⟨κ,hκ,fun w hw => ⟨(point ⟨w,hw⟩).property,low ⟨w,hw⟩⟩⟩

end LeftEnergy

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
/-- The uniform probe cap is at least one, so dividing the table floor
by it preserves the other three lower bounds as well. -/
private theorem MaterialKernelPatch.RawSignedProgram.compact_weak_with_floors
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,∃ hx : w.1∈P.rawSource,
      let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
      L.floorAt w hx κ ∧ ∃ (onto' : Surjective (C_at w hx)) (right : ∀ j i,L.right j w i∈rightAt (W_at w) (C_at w hx) (L.u j w)),
        let weak := fun i : G×Fin 2 => P.physicalWeakReading b w.1.1 (mark₀ w) hs imm onto' (L.u i.1 w) ⟨_,right i.1 i.2⟩
        ∀ v : G×Fin 2 → ℝ,‖v‖=1 → κ≤‖(∑ i,v i • weak i).toContinuousLinearMap‖ := by
  classical
  let samples (w : Z) (j : Pos) := P.ambientWeakProbe b w.1 j
  have cont : ContinuousOn samples K := continuousOn_pi.mpr fun j =>
    ((P.ambientWeakProbe_smooth b spray hf hflag hsite hinner hsol j).comp
      contDiffOn_fst (fun w hw => (L.physical w (sub hw)).choose)).continuousOn
  obtain ⟨bound,hbound⟩ := compact.bddAbove_image cont.norm
  let T := max 1 bound
  have posT : 0<T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have cap (w : Z) (hw : w∈K) (j : Pos) : ‖samples w j‖≤T := by
    have component : ‖samples w j‖ ≤ ‖samples w‖ := norm_le_pi_norm (samples w) j
    exact component.trans ((hbound ⟨w,hw,rfl⟩).trans (le_max_right _ _))
  obtain ⟨c,pc,low⟩ := L.compact_floors width spray hf hflag hsite K compact sub
  have smaller : c/T ≤ c := div_le_self pc.le (le_max_left _ _)
  refine ⟨c/T,div_pos pc posT,?_⟩
  intro w hw
  obtain ⟨hx,floors⟩ := low w hw
  have actual := (L.physical w (sub hw)).choose_spec
  obtain ⟨sur,right,_,polar⟩ := actual.2.2.2.2
  refine ⟨hx,L.floorAt_mono smaller floors,sur,right,?_⟩
  intro weak v hv
  let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
  let probe (j : Pos) := MC radius B (materialRawDecode (n := n) w.1.1) (k₀ w) (P.heldCoord w.1.2 hs (finBasis ℝ P.domain j))
  have cap' (j : Pos) : ‖probe j‖≤T := by
    change ‖(probe j).val‖≤T
    have eq := P.ambientWeakProbe_original b width spray w.1.1 w.1.2 hx j
    change P.ambientWeakProbe b w.1 j=(probe j).val at eq
    rw [←eq]
    exact cap w hw j
  have same (i : G×Fin 2) (j : Pos) : L.weakValues w i j=weak i (probe j) := by
    let s := mark₀ w
    let Q := finBasis ℝ P.domain j
    refine (congrFun (actual.2.2.1 i) j).trans ?_
    refine Eq.trans ?_ (polar i (P.heldCoord w.1.2 hs Q)).symm
    exact P.materialForm_original b s hs Q (L.u i.1 w) (L.right i.1 w i.2)
  exact (div_le_iff₀ posT).mpr ((floors.2.2.1 v hv).trans
    (finite_probe_norm probe weak (L.weakValues w) same posT.le cap' v))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
/-- The operator norms are on the actual reference-normal fibers. The
uniform upper bound for all basis probes comes from the smooth ambient
packet over the same compact core. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_weak_norm
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,∃ hx : w.1∈P.rawSource,
      let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
      ∃ (onto' : Surjective (C_at w hx)) (right : ∀ j i,L.right j w i∈rightAt (W_at w) (C_at w hx) (L.u j w)),
        let weak := fun i : G×Fin 2 => P.physicalWeakReading b w.1.1 (mark₀ w) hs imm onto' (L.u i.1 w) ⟨_,right i.1 i.2⟩
        ∀ v : G×Fin 2 → ℝ,‖v‖=1 → κ≤‖(∑ i,v i • weak i).toContinuousLinearMap‖ := by
  obtain ⟨κ,hκ,readings⟩ := L.compact_weak_with_floors width spray hf hflag hsite hinner hsol K compact sub
  refine ⟨κ,hκ,?_⟩
  intro w hw
  obtain ⟨hx,read⟩ := readings w hw
  exact ⟨hx,read.2⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
/-- The four numerical inequalities and both original geometric norms
hold on the same compact set with a single strictly positive constant. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_group_norms
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,∃ hx : w.1∈P.rawSource,
      let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
      let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
      let frame := fun i : G×Fin 96 => (nat (e ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left i.1 w i.2)))).val
      let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
      L.floorAt w hx κ ∧
        (∀ t : G×Fin 96 → ℝ,‖t‖=1 → κ≤stressMetricForm g (k₀ w).1 (∑ i,t i • frame i) (∑ i,t i • frame i)) ∧
        ∃ (onto' : Surjective (C_at w hx)) (right : ∀ j i,L.right j w i∈rightAt (W_at w) (C_at w hx) (L.u j w)),
          let weak := fun i : G×Fin 2 => P.physicalWeakReading b w.1.1 (mark₀ w) hs imm onto' (L.u i.1 w) ⟨_,right i.1 i.2⟩
          ∀ t : G×Fin 2 → ℝ,‖t‖=1 → κ≤‖(∑ i,t i • weak i).toContinuousLinearMap‖ := by
  obtain ⟨a₁,p₁,energy⟩ := L.compact_original_left_energy g K compact sub
  obtain ⟨a₂,p₂,dual⟩ := L.compact_weak_with_floors width spray hf hflag hsite hinner hsol K compact sub
  have le₁ : min a₁ a₂ ≤ a₁ := min_le_left _ _
  have le₂ : min a₁ a₂ ≤ a₂ := min_le_right _ _
  refine ⟨min a₁ a₂,lt_min p₁ p₂,?_⟩
  intro w hw
  obtain ⟨_,low₁⟩ := energy w hw
  obtain ⟨hx,bound,sur,right,low₂⟩ := dual w hw
  refine ⟨hx,L.floorAt_mono le₂ bound,fun t ht => le₁.trans (low₁ t ht),sur,right,?_⟩
  intro weak t ht
  exact le₂.trans (low₂ t ht)

end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_left_energy
#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_weak_norm
#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_group_norms

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
