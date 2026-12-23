import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings

/-! Combine `L.compact_original_group_norms` (for floors and weak norms), a direct
compact left-energy floor matching `NativeGaussianCoreReadings`'s exact `WithLp`/`formGroup`
instances, pointwise Schur surjectivity, and the structured-target success ball into
`L.gaussianCoreReadings`. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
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
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private theorem clm_norm_le_op_to_normed {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ a₀ : ℝ} (hle : κ ≤ a₀) (T : E →L[ℝ] F)
    (h : a₀ ≤ ‖T‖) :
    κ ≤ @Norm.norm (E →L[ℝ] F)
      (@SeminormedAddCommGroup.toNorm _
        (@NormedAddCommGroup.toSeminormedAddCommGroup _ ContinuousLinearMap.toNormedAddCommGroup)) T :=
  hle.trans h

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private theorem coreNormPolarExt {H V X : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup V] [Module ℝ V]
    (read : H →ₗ[ℝ] LinearMap.BilinForm ℝ V) (inj : Injective read)
    (cot : X → V) (onto : Surjective cot) (a b : H)
    (eq : ∀ u v, read a (cot u) (cot v) = read b (cot u) (cot v)) : a = b := by
  apply inj
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := onto u
  obtain ⟨y, rfl⟩ := onto v
  exact eq x y

private theorem coreNormFrameRow {V A B H I Y : Type*} [Fintype I]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup H] [Module ℝ H]
    (l : I → V)
    (S : Submodule ℝ H) (enc : A ≃ₗ[ℝ] V) (move : A ≃ₗ[ℝ] B)
    (native : B ≃ₗ[ℝ] S) (elected : B → H)
    (agree : ∀ Q, (native Q).val = elected Q)
    (energy : H → ℝ) (pos : ∀ h, h ≠ 0 → 0 < energy h)
    (display : V → Y) (pack : H → Y) (observe : Y → ℝ)
    (pair : ∀ h, observe (pack h) = energy h)
    (mark : V ≃ ↥S) (unpack : ∀ v, display v = pack (mark v).val)
    (read : ∀ v, mark v = native (move (enc.symm v)))
    (ind : LinearIndependent ℝ (fun i => native (move (enc.symm (l i))))) :
    ∀ t : I → ℝ, ‖t‖ = 1 →
      let y := observe (display (∑ i, t i • l i))
      0 < y ∧ y = energy (∑ i, t i • elected (move (enc.symm (l i)))) := by
  intro t ht y
  let e : V ≃ₗ[ℝ] ↥S := enc.symm.trans (move.trans native)
  have transfer (v : V) : observe (display v) = energy (e v).val :=
    (congrArg observe (unpack v)).trans
      ((pair (mark v).val).trans (congrArg (fun s : S => energy s.val) (read v)))
  have measured : y = energy (e (∑ i, t i • l i)).val := transfer (∑ i, t i • l i)
  have eq : e (∑ i, t i • l i) = ∑ i, t i • e (l i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul e (t i) (l i)
  have nz : (e (∑ i, t i • l i)).val ≠ 0 := by
    intro zero
    have h : (∑ i, t i • e (l i)) = 0 := eq.symm.trans (Subtype.ext zero)
    have vanish : t = 0 := funext ((Fintype.linearIndependent_iff.mp ind) t h)
    rw [vanish, norm_zero] at ht
    exact zero_ne_one ht
  refine ⟨lt_of_lt_of_eq (pos _ nz) measured.symm, measured.trans (congrArg energy ?_)⟩
  change S.subtype (e (∑ i, t i • l i)) = _
  rw [eq, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (map_smul S.subtype (t i) (e (l i))).trans
      (congrArg (fun z : H => t i • z) (agree (move (enc.symm (l i)))))

private theorem coreCompactFrameFloor {Z I V : Type*} [TopologicalSpace Z] [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K : Set Z) (compact : IsCompact K)
    (row : Z → I → V) (cr : ∀ i, ContinuousOn (fun z => row z i) K)
    (energy : K × V → ℝ) (ce : Continuous energy)
    (domain : Z → Prop) (inside : ∀ z : K, domain z.val)
    (target : ∀ z, domain z → (I → ℝ) → ℝ)
    (read : ∀ z : K, ∀ t : I → ℝ, ‖t‖ = 1 →
      let y := energy (z, ∑ i, t i • row z.val i)
      0 < y ∧ y = target z.val (inside z) t) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ K, ∃ hz : domain z, ∀ t : I → ℝ, ‖t‖ = 1 → κ ≤ target z hz t := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let S := Metric.sphere (0 : I → ℝ) 1
  let value (p : K × (I → ℝ)) := energy (p.1, ∑ i, p.2 i • row p.1.val i)
  have term (i : I) : Continuous (fun p : K × (I → ℝ) => p.2 i • row p.1.val i) := by
    have coord : Continuous (fun p : K × (I → ℝ) => p.2 i) := (continuous_apply i).comp continuous_snd
    have base : Continuous (fun p : K × (I → ℝ) => p.1.val) := continuous_subtype_val.comp continuous_fst
    exact coord.smul ((cr i).comp_continuous base (fun p => p.1.property))
  have co : Continuous value :=
    ce.comp (continuous_fst.prodMk (continuous_finsetSum _ fun i _ => term i))
  have pos (p : K × (I → ℝ)) (hp : p ∈ univ ×ˢ S) : 0 < value p :=
    (read p.1 p.2 (by simpa only [S, Metric.mem_sphere, dist_zero_right] using hp.2)).1
  have compactSphere : IsCompact (univ ×ˢ S : Set (K × (I → ℝ))) :=
    isCompact_univ.prod (isCompact_sphere _ _)
  obtain ⟨c, hc, low⟩ := compact_positive_reading _ compactSphere
    value co.continuousOn pos
  refine ⟨c, hc, ?_⟩
  intro w hw
  let z : K := ⟨w, hw⟩
  refine ⟨inside z, ?_⟩
  intro t ht
  exact (low (z, t) ⟨mem_univ _, by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using ht⟩).trans_eq (read z t ht).2

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

open CategoryTheory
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

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation:max "SiteAt" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (SiteAt P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)

section CoreLeftEnergy

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo ≤ hi} {radius : OldLine n → M × ℝ → ℝ}
  {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "Groups" => Fin (n / (17 * 96))
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation:max "Mark" w:arg => sprayMark ord (μ (w).1.2)
local notation "LeftTensor" => TotalSpace (SymmetricSquare Model) (fun u : M => Old u)

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 3600000 in
private theorem MaterialKernelPatch.coreNormAgreement
    (q : Parameter) (a : ChartSpace) (ha : (q, a) ∈ P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p, x) ∈ P.rawSource)
    (imm : ∀ t, Injective (mfderiv IM 𝓘(ℝ, Amb) f t))
    (v : CubicKernelCoordinates (Cmp P q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ (Model →L[ℝ] ℝ)) (pivot : CubicWitnessPivot (Model →L[ℝ] ℝ) ℝ)
    (u : Groups → (Model →L[ℝ] ℝ)) (r : Groups → Fin 2 → (Model →L[ℝ] ℝ))
    (l : Groups → Fin 96 → CubicKernelCoordinates (Cmp P q a ha imm).ker)
    (actual : P.rawSchurGroupAt b q a ha p x hx imm v sign plane pivot u r l)
    (Q : (Cmp P p x hx imm).ker) :
    (P.intrinsicStressAtMark b p x hx imm Q).val = (P.nativeStressAtMark b p x hx imm Q).val := by
  let s := SiteAt P p x
  let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p, x) hx)
  let form := Stress.referenceNormalSprayStressQuadratic IM M (μ x).1.1
  have mono := HeldPencil.bilinear_injective form
    (Stress.referenceNormalSprayStressQuadratic_spec (I := IM) (M := M) (μ x).1.1).1
  exact coreNormPolarExt (HeldPencil.bilinear form) mono cot cot.surjective
    (P.intrinsicStressAtMark b p x hx imm Q).val (P.nativeStressAtMark b p x hx imm Q).val
    (fun i j => (actual.2.1 Q i j).symm.trans
      ((P.compression_pencil_reads b p s hx imm).choose_spec.1 Q i j))

private def coreLeftTensorEnergy (y : LeftTensor) : ℝ :=
  stressMetricForm g y.proj y.snd y.snd

private theorem coreLeftTensorEnergy_mk (x : M) (v : Old x) :
    coreLeftTensorEnergy g (TotalSpace.mk' (SymmetricSquare Model) (E := fun u : M => Old u) x v) =
      stressMetricForm g x v v := rfl

section CoreLeftProgram

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)}
  {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))}
  {ha : (q, a) ∈ P.rawSource}
  {imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
  {onto : Surjective (P.cubicCompression b q (a, (P.rawRead (q, a)).2) (P.within_support (materialRawDecode (n := n) q, a) ha) imm)}
  {τ : (P.cubicCompression b q (a, (P.rawRead (q, a)).2) (P.within_support (materialRawDecode (n := n) q, a) ha) imm).ker}
  {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)}
  {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))} {sign : ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n - 1) → ℝ) (J := Fin (4*n))
    (materialCubicHeld (P.cubicOperator b (a, (P.rawRead (q, a)).2)))
    (P.cubicCompression b q (a, (P.rawRead (q, a)).2) (P.within_support (materialRawDecode (n := n) q, a) ha) imm)
    onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a, (P.rawRead (q, a)).2)))) (originalMaterialPivot pivot)
    (P.cubicBeta (a, (P.rawRead (q, a)).2)) (P.cubicMask (a, (P.rawRead (q, a)).2)) n}

local notation "Zcore" => ((Parameter × ChartSpace) × CubicKernelCoordinates (P.cubicCompression b q (a, (P.rawRead (q, a)).2) (P.within_support (materialRawDecode (n := n) q, a) ha) imm).ker)
variable {b P}

section CoreLeftValues

private theorem coreLeftTensor_chart
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign)
      (plane := plane) (pivot := originalMaterialPivot pivot) F)
    (w : Zcore) (hx : w.1 ∈ P.rawSource) (v : _) :
    let _ := L.left
    P.markTensorEquiv b q a ha w.1.1 w.1.2 hx imm v =
      P.intrinsicStressAtMark b w.1.1 w.1.2 hx imm
        (P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
          ((cubicKernelCoordinatesEquiv _).symm v)) :=
  rfl

attribute [local irreducible] MaterialKernelPatch.markTensorEquiv

private theorem coreLeftTensor_at
    (t : P.rawSource) (v : CubicKernelCoordinates (Cmp P q a ha imm).ker) :
    (P.movingStressMarkMap b q a ha imm (t, v)).val.2.1 =
      TotalSpace.mk' (SymmetricSquare Model) (E := fun u : M => Old u) (sprayMark ord (μ t.val.2)).1
        (P.markTensorEquiv b q a ha t.val.1 t.val.2 t.property imm v).val :=
  rfl

attribute [local irreducible] MaterialKernelPatch.movingStressMarkMap
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cubicCompression

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2600000 in
private def coreLeftFrameValues
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign)
      (plane := plane) (pivot := originalMaterialPivot pivot) F)
    (w : Zcore) (hx : w.1 ∈ P.rawSource)
    (actual : P.rawSchurGroupAt b q a ha w.1.1 w.1.2 hx imm w.2 sign plane (originalMaterialPivot pivot)
      (fun j => L.u j w) (fun j => L.right j w) (fun j => L.left j w)) :=
  let start := coreNormFrameRow (I := Groups × Fin 96)
    (Y := LeftTensor)
    (fun i : Groups × Fin 96 => L.left i.1 w i.2)
    (NativeKer radius B (materialRawDecode (n := n) w.1.1) (Mark w))
    (cubicKernelCoordinatesEquiv _) (P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm)
  let nat := start (P.intrinsicStressAtMark b w.1.1 w.1.2 hx imm)
    (fun Q => (P.nativeStressAtMark b w.1.1 w.1.2 hx imm Q).val)
  let agree := P.coreNormAgreement b q a ha w.1.1 w.1.2 hx imm w.2 sign plane (originalMaterialPivot pivot)
    (fun j => L.u j w) (fun j => L.right j w) (fun j => L.left j w) actual
  let together := nat agree
  let metric := together (fun y => stressMetricForm g (Mark w).1 y y) (stressMetricForm_pos g (Mark w).1)
  let display := metric (fun v => (P.movingStressMarkMap b q a ha imm (⟨w.1, hx⟩, v)).val.2.1)
    (TotalSpace.mk' (SymmetricSquare Model) (E := fun u : M => Old u) (Mark w).1)
  let observed := display (coreLeftTensorEnergy g) (coreLeftTensorEnergy_mk g (Mark w).1)
  let mark := observed (P.markTensorEquiv b q a ha w.1.1 w.1.2 hx imm)
    (coreLeftTensor_at (b := b) (P := P) (q := q) (a := a) (ha := ha) (imm := imm) ⟨w.1, hx⟩)
  let chart := mark (coreLeftTensor_chart (b := b) (P := P) L w hx)
  chart actual.1

end CoreLeftValues

attribute [local irreducible] MaterialKernelPatch.markTensorEquiv MaterialKernelPatch.movingStressMarkMap

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 3600000 in
private theorem compact_core_left_energy
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign)
      (plane := plane) (pivot := originalMaterialPivot pivot) F)
    (K : Set Zcore) (compact : IsCompact K) (sub : K ⊆ L.region) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ w ∈ K, ∃ hx : w.1 ∈ P.rawSource,
      let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
      let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
      let frame := fun i : Groups × Fin 96 => (nat (e ((cubicKernelCoordinatesEquiv _).symm (L.left i.1 w i.2)))).val
      ∀ t : Groups × Fin 96 → ℝ, ‖t‖ = 1 → κ ≤ stressMetricForm g (Mark w).1 (∑ i, t i • frame i) (∑ i, t i • frame i) := by
  classical
  let row (w : Zcore) (i : Groups × Fin 96) := L.left i.1 w i.2
  let point (w : K) : P.rawSource := ⟨w.val.1, (L.physical w.val (sub w.property)).choose⟩
  let energy (p : K × CubicKernelCoordinates (Cmp P q a ha imm).ker) :=
    coreLeftTensorEnergy g (P.movingStressMarkMap b q a ha imm (point p.1, p.2)).val.2.1
  have cp : Continuous point := (continuous_fst.comp
    (continuous_subtype_val : Continuous (Subtype.val : ↥K → Zcore))).subtype_mk
      (fun w => (L.physical w.val (sub w.property)).choose)
  have ce₀ : Continuous (coreLeftTensorEnergy g) := originalStressEnergy_continuous g
  have ce : Continuous energy := ce₀.comp (continuous_fst.comp
    (continuous_snd.comp (continuous_subtype_val.comp ((P.movingStressMarkMap_continuous b q a ha imm).comp
      ((cp.comp continuous_fst).prodMk continuous_snd)))))
  let target (w : Zcore) (hx : w.1 ∈ P.rawSource) (t : Groups × Fin 96 → ℝ) :=
    let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
    let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
    let frame := fun i : Groups × Fin 96 => (nat (e ((cubicKernelCoordinatesEquiv _).symm (L.left i.1 w i.2)))).val
    stressMetricForm g (Mark w).1 (∑ i, t i • frame i) (∑ i, t i • frame i)
  let read := fun w : K => coreLeftFrameValues (g := g) L w.val (point w).property
    (L.physical w.val (sub w.property)).choose_spec.1
  exact coreCompactFrameFloor K compact row
    (fun i => ((L.smooth i.1).2.2 i.2).continuousOn.mono sub) energy ce
    (fun w => w.1 ∈ P.rawSource) (fun w => (point w).property) target read

end CoreLeftProgram
end CoreLeftEnergy

attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  MaterialKernelPatch.nativeStressAtMark MaterialKernelPatch.physicalWeakReading
  MaterialKernelPatch.RawSignedProgram.floorAt
  materialPencilRead

theorem paid_room_core_from_group_norms
    (width : lo < hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (q : Parameter) (sign : ℝ)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    {μ : ChartSpace → UnitMark}
    {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B μ}
    {a : ChartSpace} {ha : (q,a) ∈ P.rawSource}
    {onto : Surjective (Cmp P q a ha imm)} {τ : (Cmp P q a ha imm).ker}
    {plane : Submodule ℝ (Model →L[ℝ] ℝ)} {piv : Fin (Module.finrank ℝ (Model →L[ℝ] ℝ))}
    {F : RegularSignedGroupFamily (X := Model →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Label)
      (materialCubicHeld (P.cubicOperator b (SiteAt P q a))) (Cmp P q a ha imm) onto τ sign plane
      (Submodule.span ℝ (Set.range (P.cubicBeta (SiteAt P q a)))) (originalMaterialPivot (X := Model →L[ℝ] ℝ) piv)
      (P.cubicBeta (SiteAt P q a)) (P.cubicMask (SiteAt P q a)) n}
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign)
      (plane := plane) (pivot := originalMaterialPivot (X := Model →L[ℝ] ℝ) piv) F)
    (j : Fin (n / (17 * 96))) (v : Fin 96 → ℝ)
    (K : Set ((Parameter × ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker))
    (kc : IsCompact K) (ks : K ⊆ L.region)
    (r : ℝ) (hr : 0 < r)
    (hball : ∀ w ∈ K, ∀ a₀ : ℝ, Metric.closedBall
      (P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left w j) (min a₀ (r / 2))
      ⊆ gaussianSuccessWindow v)
    (hschur : ∀ w ∈ K, ∃ hx : w.1 ∈ P.rawSource,
      let s'' := SiteAt P w.1.1 w.1.2
      let W'' := materialCubicHeld (P.cubicOperator b s'')
      let C'' := Cmp P w.1.1 w.1.2 hx imm
      Surjective (intrinsicTerminalSchur W'' (plane ⊓ (originalMaterialPivot (X := Model →L[ℝ] ℝ) piv).read.ker) C'' (L.u j w)) ∧
      Surjective (intrinsicTerminalSchur W'' (Submodule.span ℝ (Set.range (P.cubicBeta s''))) C'' (L.u j w))) :
    ∃ κ : ℝ, 0 < κ ∧ L.gaussianCoreReadings g j v K κ := by
  have hn := L.compact_original_group_norms g width spray hf hflag hsite hinner hsol K kc ks
  have hl := compact_core_left_energy (g := g) L K kc ks
  let a₀ := hn.choose
  let a₁ := hl.choose
  have ha₀ : 0 < a₀ := hn.choose_spec.1
  have ha₁ : 0 < a₁ := hl.choose_spec.1
  have hbounds := hn.choose_spec.2
  have hlefts := hl.choose_spec.2
  have hle₀ : min (min a₀ a₁) (r / 2) ≤ a₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₁ : min (min a₀ a₁) (r / 2) ≤ a₁ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨min (min a₀ a₁) (r / 2), lt_min (lt_min ha₀ ha₁) (half_pos hr), fun w hw => ?_⟩
  have hx := (hbounds w hw).choose
  have sp := (hbounds w hw).choose_spec
  have hlt := (hlefts w hw).choose_spec
  have two := (hschur w hw).choose_spec
  have hweak := sp.2.2
  have sur := hweak.choose
  have hright := hweak.choose_spec
  have right := hright.choose
  have weak := hright.choose_spec
  exact ⟨hx, hball w hw (min a₀ a₁), two.1, two.2, L.floorAt_mono hle₀ sp.1,
    fun t ht => hle₁.trans (hlt t ht),
    sur, right, fun t ht => clm_norm_le_op_to_normed hle₀ _ (weak t ht)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
