import CriticalEmbedding.Coefficients.NativeOriginalStressFrame
import CriticalEmbedding.Coefficients.NativeGaussianSpeedContraction

/-! The masked cubic columns are continued from their original full
span. A single open set retains all of the finite groups and each
entry is an original stress and covector contraction. -/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section ColumnPersistence

variable {Z Y J : Type*} [TopologicalSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Fix a spanning subfamily at the center and retain that very same
subfamily throughout the neighborhood. -/
theorem spanning_columns_neighborhood (z : Z) (U : Set Z) (op : IsOpen U) (hz : z∈U)
    (col : Z → J → Y) (cont : ∀ j,ContinuousOn (fun w => col w j) U)
    (full : Submodule.span ℝ (range (col z))=⊤) :
    ∃ A : Set Z,IsOpen A ∧ z∈A ∧ A⊆U ∧ ∀ w∈A,Submodule.span ℝ (range (col w))=⊤ := by
  have basis := Submodule.exists_fun_fin_finrank_span_eq ℝ (range (col z))
  rw [full,finrank_top] at basis
  obtain ⟨v,src,_,ind⟩ := basis
  let index (i : Fin (finrank ℝ Y)) := (src i).choose
  have pick : (fun i => col z (index i))=v := funext fun i => (src i).choose_spec
  let A := U ∩ {w | LinearIndependent ℝ (fun i => col w (index i))}
  have c : ContinuousOn (fun w i => col w (index i)) U := continuousOn_pi.mpr fun i => cont (index i)
  have oA : IsOpen A := c.isOpen_inter_preimage op isOpen_setOfPred_linearIndependent
  have base : LinearIndependent ℝ (fun i => col z (index i)) := by rw [pick]; exact ind
  refine ⟨A,oA,⟨hz,base⟩,inter_subset_left,?_⟩
  intro w hw
  have h : Submodule.span ℝ (range (fun i => col w (index i)))=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have independent : LinearIndependent ℝ (fun i => col w (index i)) := hw.2
    rw [finrank_span_eq_card independent,Fintype.card_fin]
  apply top_unique
  rw [←h]
  exact Submodule.span_mono fun _ ⟨i,hi⟩ => ⟨index i,hi⟩

end ColumnPersistence

private theorem commonSpanningNeighborhood {Z Y J I : Type*} [Finite I]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (z₀ : Z) (U : Set Z) (op : IsOpen U) (hz : z₀∈U)
    (atMark : ∀ w,w∈U → I → J → Y)
    (full : ∀ g,Submodule.span ℝ (range (atMark z₀ hz g))=⊤)
    (smooth : ∀ g,∃ col : Z → J → Y,(∀ j,ContDiffOn ℝ ∞ (fun w => col w j) U) ∧
      ∀ w (hw : w∈U) j,col w j=atMark w hw g j) :
    ∃ (A : Set Z) (col : Z → I → J → Y),IsOpen A ∧ z₀∈A ∧ A⊆U ∧
      (∀ g j,ContDiffOn ℝ ∞ (fun w => col w g j) A) ∧
      ∀ w∈A,∃ hw : w∈U,∀ g,col w g=atMark w hw g ∧ Submodule.span ℝ (range (col w g))=⊤ := by
  choose col sm eq using smooth
  have paid (g : I) : Submodule.span ℝ (range (col g z₀))=⊤ := by
    rw [show col g z₀=atMark z₀ hz g from funext (eq g z₀ hz)]
    exact full g
  choose O opened base sub stays using fun g => spanning_columns_neighborhood z₀ U op hz (col g)
    (fun j => (sm g j).continuousOn) (paid g)
  let A := U ∩ ⋂ g,O g
  have inside : A⊆U := inter_subset_left
  have inside' (g : I) : A⊆O g := fun _ h => mem_iInter.mp h.2 g
  refine ⟨A,fun w g => col g w,op.inter (isOpen_iInter_of_finite opened),⟨hz,mem_iInter.mpr base⟩,
    inside,fun g j => (sm g j).mono inside,?_⟩
  exact fun w hw => ⟨inside hw,fun g => ⟨funext (eq g w (inside hw)),stays g w (inside' g hw)⟩⟩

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

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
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

set_option quotPrecheck false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Marks" => PaidMark n M lo hi

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "SF" => SymmetricSquare Model

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Nrm" => normalSpace (I := IM) f
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "BaseOp" P:arg => ((P).compression (P).center)
local notation:max "ModelKer" P:arg => (BaseOp P).ker
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)

private local instance cubicNeighborhoodFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "Vel" => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation:max "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)
local notation "G" => Fin (n/(17*96))
private def MaterialKernelPatch.columnCotangent (s : ChartSpace × Vel) (hx : s.1∈P.support) : Cov ≃ₗ[ℝ] (TangentSpace IM (μ s.1).1.1 →L[ℝ] ℝ) :=
  let e := (chart_tangent_equiv (P.material_source s.1 hx)).choose
  { toFun := fun u => u.comp e.toContinuousLinearMap
    invFun := fun u => u.comp e.symm.toContinuousLinearMap
    left_inv := fun u => ContinuousLinearMap.ext fun v => congrArg u (e.apply_symm_apply v)
    right_inv := fun u => ContinuousLinearMap.ext fun v => congrArg u (e.symm_apply_apply v)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private abbrev MaterialKernelPatch.columnHeldTensor (s : ChartSpace × Vel) (hs : s.1∈P.support) :
    Forms s →ₗ[ℝ] Old (μ s.1).1.1 :=
  (Hold (sprayMark ord (μ s.1))).ker.subtype.comp ((P.heldCoord s.1 hs).toLinearMap.comp (P.formEquiv b s hs).symm.toLinearMap)

private theorem MaterialKernelPatch.columnHeldTensor_read (s : ChartSpace × Vel)
    (hs : s.1∈P.support) (Q : Forms s) (u v : Cov) :
    Q.val u v = HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M (μ s.1).1.1)
      (P.columnHeldTensor b s hs Q) (P.columnCotangent s hs u) (P.columnCotangent s hs v) := by
  obtain ⟨w,rfl⟩ := (P.formEquiv b s hs).surjective Q
  have read : P.columnHeldTensor b s hs (P.formEquiv b s hs w)=(P.heldCoord s.1 hs w).val := by
    change (P.heldCoord s.1 hs ((P.formEquiv b s hs).symm (P.formEquiv b s hs w))).val=_
    rw [LinearEquiv.symm_apply_apply]
  rw [read]
  exact P.materialForm_original b s hs w u v

private theorem cubicPolarTangent_read (x : M) (Q : Old x) (η ξ : TangentSpace IM x →L[ℝ] ℝ) :
    ξ (gaussianPolarTangent x Q η) = packetPolarRow x ξ η Q := by
  let A := (LinearMap.toContinuousLinearMap : Module.Dual ℝ (TangentSpace IM x) ≃ₗ[ℝ] (TangentSpace IM x →L[ℝ] ℝ))
  let L := ((HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q).flip η).comp A.toLinearMap
  exact DFunLike.congr_fun ((Module.evalEquiv ℝ (TangentSpace IM x)).apply_symm_apply L) ξ.toLinearMap


private theorem weighted_cubic_entry {x y u v : ℝ} (t : ℝ) (mixed : x = u) (square : y = v) :
    t * (x * y) = t * v * u := by rw [mixed,square,mul_comm u,← mul_assoc]

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

def MaterialKernelPatch.signedMaterialCubic (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (l : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (right : Fin 2 → Cov) (j : Label) : Table :=
  let s := MarkAt q x
  let C' := AtCompression q x hx imm
  let e := P.frameBetweenMarks b q a ha x hx imm
  let dec := (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm
  P.cubicMask s j • markedCubicColumn (fun i => kernelForm (Forms s) C' (e (dec (l i)))) right (P.cubicBeta s j)

set_option maxHeartbeats 1100000 in
theorem MaterialKernelPatch.signedMaterialCubic_entry
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (l : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (right : Fin 2 → Cov) (j : Label) (ν : Fin 2) (c h : Fin 96) :
    let s := MarkAt q x
    let hs := P.within_support (materialRawDecode (n := n) q,x) hx
    let e := P.frameBetweenMarks b q a ha x hx imm
    let Q := fun i => e ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm (l i))
    let p := (μ x).1.1
    let Y := fun i => P.columnHeldTensor b s hs (Q i).val
    let cov := terminalCovector (I := IM) «D» raw z p (sprayLabel n j)
    P.signedMaterialCubic b q a ha x hx imm l right j ν c h=
      installedOptionalMask «D» sf ds (sprayLabel n j) p * originalSquare (I := IM) p cov (Y h) *
      cov (gaussianPolarTangent p (Y c) (P.columnCotangent s hs (right ν))) := by
  intro s hs e Q p Y cov
  let β := P.cubicBeta s j
  let cot := P.columnCotangent s hs
  let H := HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M p)
  have pull : cot β = cov :=
    materialCovectorInChart_pullback «D» raw z P.anchor p (P.material_source x hs) hf j
  have read (i : Fin 96) (v : Cov) :
      (Q i).val.val β v = H (Y i) cov (cot v) :=
    (P.columnHeldTensor_read b s hs (Q i).val β v).trans
      (congrArg (fun r => H (Y i) r (cot v)) pull)
  have sq : (Q h).val.val β β = originalSquare (I := IM) p cov (Y h) :=
    (read h β).trans ((congrArg (H (Y h) cov) pull).trans
      (HeldPencil.bilinear_diagonal (Stress.referenceNormalSprayStressQuadratic IM M p) (Y h) cov))
  have mixed : (Q c).val.val β (right ν) = cov (gaussianPolarTangent p (Y c) (cot (right ν))) :=
    (read c (right ν)).trans (cubicPolarTangent_read p (Y c) (cot (right ν)) cov).symm
  exact weighted_cubic_entry (P.cubicMask s j) mixed sq

section CubicTableRegularity
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance cubicFormGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance cubicFormSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance cubicOpGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance cubicOpSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

section Family

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
/-- A single genuine cubic table in fixed real coordinates. The square
factor and the mixed factor evaluate the same continued original left
tensors, against the actual label covector and nominated right pair. -/
theorem MaterialKernelPatch.smooth_signed_cubic_columns
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (U : Set Z) (x : Z → ChartSpace) (hx : ∀ w∈U,(q,x w)∈P.rawSource) (sx : ContDiffOn ℝ ∞ x U)
    (l : Z → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (right : Z → Fin 2 → Cov) (sl : ∀ i,ContDiffOn ℝ ∞ (fun w => l w i) U)
    (sr : ∀ i,ContDiffOn ℝ ∞ (fun w => right w i) U) :
    ∃ col : Z → Label → Table,(∀ j,ContDiffOn ℝ ∞ (fun w => col w j) U) ∧
      ∀ w (hw : w∈U) j,col w j=P.signedMaterialCubic b q a ha (x w) (hx w hw) imm (l w) (right w) j := by
  let C₀ := AtCompression q a ha imm
  let enc := cubicKernelCoordinatesEquiv C₀.ker
  let e := P.graphFrameEquiv b q a ha imm
  let decode := (enc.symm.trans e.symm).toContinuousLinearEquiv.toContinuousLinearMap
  let split := (Split P).toContinuousLinearMap
  let s (w : Z) := MarkAt q (x w)
  let K (w : Z) (i : Fin 96) := decode (l w i)
  let left (w : Z) (i : Fin 96) :=
    split (K w i, (P.rawRead (q,x w)).1 (K w i))
  have rawSm : ContDiffOn ℝ ∞ (fun w => P.rawRead (q,x w)) U :=
    P.raw_submersion.2.1.comp (contDiffOn_const.prodMk sx) hx
  have sk (i : Fin 96) : ContDiffOn ℝ ∞ (fun w => K w i) U :=
    decode.contDiff.comp_contDiffOn (sl i)
  have sleft (i : Fin 96) : ContDiffOn ℝ ∞ (fun w => left w i) U :=
    split.contDiff.comp_contDiffOn ((sk i).prodMk (rawSm.fst.clm_apply (sk i)))
  have ms : ContDiffOn ℝ ∞ s U := sx.prodMk rawSm.snd
  obtain ⟨_,sc,sb,sm,images⟩ := P.cubic_inputs b hf hflag hsite
  have inside : MapsTo s U (P.support ×ˢ (univ : Set Vel)) :=
    fun w hw => images (q,x w) (hx w hw)
  let A (w : Z) := P.cubicOperator b (s w)
  have sa : ContDiffOn ℝ ∞ A U := sc.comp ms inside
  let col (w : Z) (j : Label) : Table := fun ν c h =>
    let β := P.cubicBeta (s w) j
    P.cubicMask (s w) j *
      (A w (left w c) β (right w ν) * A w (left w h) β β)
  refine ⟨col,?_,?_⟩
  · intro j
    have beta := (sb j).comp ms inside
    have mask := (sm j).comp ms inside
    have ev (i : Fin 96) := (sa.clm_apply (sleft i)).clm_apply beta
    exact contDiffOn_pi.mpr fun ν => contDiffOn_pi.mpr fun c =>
      contDiffOn_pi.mpr fun h =>
        mask.mul (((ev c).clm_apply (sr ν)).mul ((ev h).clm_apply beta))
  · intro w hw j
    funext ν c h
    rfl

set_option maxHeartbeats 900000 in
/-- Every original full-span cubic group persists on the same open
set. The mask is allowed to vanish, and no new labels or rotation
are chosen. -/
theorem MaterialKernelPatch.cubic_group_window
    (q : Parameter) (z₀ : Z) (U : Set Z) (op : IsOpen U) (hz : z₀∈U)
    (x : Z → ChartSpace) (hx : ∀ w∈U,(q,x w)∈P.rawSource) (sx : ContDiffOn ℝ ∞ x U)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (l : G → Z → Fin 96 → CubicKernelCoordinates (AtCompression q (x z₀) (hx z₀ hz) imm).ker)
    (r : G → Z → Fin 2 → Cov) (sl : ∀ g i,ContDiffOn ℝ ∞ (fun w => l g w i) U)
    (sr : ∀ g i,ContDiffOn ℝ ∞ (fun w => r g w i) U) :
    let atMark := fun w (hw : w∈U) g => P.signedMaterialCubic b q (x z₀) (hx z₀ hz) (x w) (hx w hw) imm
      (l g w) (r g w)
    (∀ g,Submodule.span ℝ (range (atMark z₀ hz g))=⊤) →
      ∃ (A : Set Z) (col : Z → G → Label → Table),IsOpen A ∧ z₀∈A ∧ A⊆U ∧
        (∀ g j,ContDiffOn ℝ ∞ (fun w => col w g j) A) ∧
        ∀ w∈A,∃ hw : w∈U,∀ g,col w g=atMark w hw g ∧ Submodule.span ℝ (range (col w g))=⊤ := by
  intro atMark full
  exact commonSpanningNeighborhood z₀ U op hz atMark full fun g =>
    P.smooth_signed_cubic_columns b q (x z₀) (hx z₀ hz) imm hf hflag hsite
      U x hx sx (l g) (r g) (sl g) (sr g)

end Family
end CubicTableRegularity
end MaterialPatchProofs

#print axioms spanning_columns_neighborhood
#print axioms MaterialKernelPatch.signedMaterialCubic
#print axioms MaterialKernelPatch.signedMaterialCubic_entry
#print axioms MaterialKernelPatch.smooth_signed_cubic_columns
#print axioms MaterialKernelPatch.cubic_group_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
