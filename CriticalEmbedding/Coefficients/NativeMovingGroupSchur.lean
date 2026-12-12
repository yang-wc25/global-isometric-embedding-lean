import CriticalEmbedding.Coefficients.NativeMovingSignedAtlas
import CriticalEmbedding.Coefficients.NativeMovingSchurReadings

/-! The same continued high direction remains Schur-regular for both the normalized direction plane and the varying register. -/

noncomputable section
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

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

section Algebra

variable {L R : Type*} [AddCommGroup L] [Module ℝ L] [AddCommGroup R] [Module ℝ R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

private def readSchurBasis (left : Module.Basis ι ℝ L) (right : Module.Basis κ ℝ R) :
    (L →ₗ[ℝ] Module.Dual ℝ R) →ₗ[ℝ] (ι → κ → ℝ) where
  toFun T i k := T (left i) (right k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem readSchurBasis_bijective (left : Module.Basis ι ℝ L) (right : Module.Basis κ ℝ R) :
    Bijective (readSchurBasis left right) := by
  constructor
  · intro T S h
    apply left.ext
    intro i
    apply right.ext
    intro k
    exact congrFun (congrFun h i) k
  · intro v
    refine ⟨left.constr ℝ (fun i => right.constr ℝ (v i)),?_⟩
    funext i k
    change left.constr ℝ (fun j => right.constr ℝ (v j)) (left i) (right k)=v i k
    simp only [Module.Basis.constr_basis]

private theorem schur_spans_from_axes {«D» : Type*} [AddCommGroup «D»] [Module ℝ «D»] {J : Type*}
    (T : «D» →ₗ[ℝ] L →ₗ[ℝ] Module.Dual ℝ R) (left : Module.Basis ι ℝ L) (right : Module.Basis κ ℝ R) (axes : J → «D»)
    (hT : Surjective T) (full : Submodule.span ℝ (range axes)=⊤) :
    Submodule.span ℝ (range (fun j i k => T (axes j) (left i) (right k)))=⊤ := by
  let A := (readSchurBasis left right).comp T
  change Submodule.span ℝ (range (A ∘ axes))=⊤
  rw [Set.range_comp,←Submodule.map_span,full,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr ((readSchurBasis_bijective left right).surjective.comp hT)

private theorem schur_onto_from_axes {«D» : Type*} [AddCommGroup «D»] [Module ℝ «D»] {J : Type*}
    (T : «D» →ₗ[ℝ] L →ₗ[ℝ] Module.Dual ℝ R) (left : Module.Basis ι ℝ L) (right : Module.Basis κ ℝ R) (axes : J → «D»)
    (full : Submodule.span ℝ (range (fun j i k => T (axes j) (left i) (right k)))=⊤) :
    Surjective T := by
  let e := readSchurBasis left right
  let A := e.comp T
  have le : Submodule.span ℝ (range (fun j i k => T (axes j) (left i) (right k)))≤A.range :=
    Submodule.span_le.mpr (fun _ ⟨j,eq⟩ => ⟨axes j,eq⟩)
  rw [full] at le
  have sur := LinearMap.range_eq_top.mp (top_le_iff.mp le)
  intro v
  obtain ⟨h,hh⟩ := sur (e v)
  exact ⟨h,(readSchurBasis_bijective left right).injective hh⟩

end Algebra

section Right
variable {X H T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A complete frame for the moving right kernel is obtained by applying
the rank-chart graph to a basis at the given center. -/
private theorem continue_right_kernel_frame (A : T → X →L[ℝ] H) (U : Set T) (opened : IsOpen U)
    (z : T) (hz : z∈U) (sm : ContDiffOn ℝ ∞ A U) (rank : ∀ w∈U,finrank ℝ (A w).ker=finrank ℝ (A z).ker) :
    let κ := Fin (finrank ℝ (A z).ker)
    ∃ (V : Set T) (v : T → κ → X),IsOpen V ∧ z∈V ∧ V⊆U ∧
      (∀ i,ContDiffOn ℝ ∞ (fun w => v w i) V) ∧
      ∀ w∈V,∃ frame : Module.Basis κ ℝ (A w).ker,∀ i,(frame i : X)=v w i := by
  classical
  intro κ
  let B := A z
  let b := finBasis ℝ B.ker
  let v (w : T) (i : κ) := rankQKernelGraph B (A w) (b i)
  have piv : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let O := U∩{w | (rankQBlockA B (A w)).IsInvertible}
  have oO : IsOpen O := sm.continuousOn.isOpen_inter_preimage opened
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (rankQBlockA_contDiff B).continuous)
  have hO : z∈O := ⟨hz,piv⟩
  have sv (i : κ) : ContDiffOn ℝ ∞ (fun w => v w i) O := fun w hw =>
    ((original_kernel_graph_analytic B (A w) hw.2 (b i)).contDiffAt.comp w
      (sm.contDiffAt (opened.mem_nhds hw.1))).contDiffWithinAt
  have initial : v z=(fun i => (b i : X)) :=
    funext (fun i => (kernelGraph_continues_on_equal_rank B (b i)).1)
  have start : LinearIndependent ℝ (v z) := by
    rw [initial]
    exact b.linearIndependent.map' B.ker.subtype (LinearMap.ker_eq_bot.mpr B.ker.subtype_injective)
  have cont : ContinuousOn v O := continuousOn_pi.mpr (fun i => (sv i).continuousOn)
  let V := O∩v ⁻¹' {v' | LinearIndependent ℝ v'}
  refine ⟨V,v,cont.isOpen_inter_preimage oO isOpen_setOfPred_linearIndependent,⟨hO,start⟩,
    (fun _ h => h.1.1),fun i => (sv i).mono inter_subset_left,?_⟩
  intro w hw
  have same := rank w hw.1.1
  have zero := schur_zero_of_same_kernel_finrank B (A w) hw.1.2 same
  have mem (i : κ) : v w i∈(A w).ker := by
    apply (rankQKernelGraph_mem_ker_iff B (A w) hw.1.2 (b i)).mpr
    simp only [zero,ContinuousLinearMap.zero_apply]
  let columns (i : κ) : (A w).ker := ⟨v w i,mem i⟩
  have li : LinearIndependent ℝ columns := LinearIndependent.of_comp (A w).ker.subtype hw.2
  have dim : Fintype.card κ=finrank ℝ (A w).ker := (Fintype.card_fin _).trans same.symm
  let frame := Module.Basis.mk li (li.span_eq_top_of_card_eq_finrank' dim).ge
  exact ⟨frame,fun i => by simp [frame,columns]⟩

end Right

section ColumnFrames

/-- Persist a spanning table while continuing a basis of the actual right kernel. -/
private theorem schur_columns_near
    {Z X H K ι J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [Fintype ι]
    (op : Z → X →L[ℝ] H) (U : Set Z) (oU : IsOpen U) (z : Z) (hz : z∈U)
    (sop : ContDiffOn ℝ ∞ op U) (rank : ∀ w∈U,finrank ℝ (op w).ker=finrank ℝ (op z).ker)
    (axisOp : Z → J → X →L[ℝ] H) (sa : ∀ h,ContDiffOn ℝ ∞ (fun w => axisOp w h) U)
    (left : Z → ι → K) (sl : ∀ i,ContDiffOn ℝ ∞ (fun w => left w i) U)
    (pairing : H →L[ℝ] K →L[ℝ] ℝ)
    (central : ∀ r : Module.Basis (Fin (finrank ℝ (op z).ker)) ℝ (op z).ker,
      Submodule.span ℝ (Set.range (fun h i k => pairing (axisOp z h (r k : X)) (left z i)))=⊤) :
    ∃ O : Set Z,IsOpen O ∧ z∈O ∧ O⊆U ∧
      ∀ w∈O,∃ r : Module.Basis (Fin (finrank ℝ (op z).ker)) ℝ (op w).ker,
        Submodule.span ℝ (Set.range (fun h i k => pairing (axisOp w h (r k : X)) (left w i)))=⊤ := by
  let κ := Fin (finrank ℝ (op z).ker)
  obtain ⟨V,v,oV,here,sub,sv,bases⟩ := continue_right_kernel_frame op U oU z hz sop rank
  let table (w : Z) (h : J) (i : ι) (k : κ) := pairing (axisOp w h (v w k)) (left w i)
  have ct (h : J) : ContinuousOn (fun w => table w h) V := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro k
    exact ((pairing.contDiff.comp_contDiffOn (((sa h).mono sub).clm_apply (sv k))).clm_apply
      ((sl i).mono sub)).continuousOn
  have actual (w : Z) (hw : w∈V) :
      ∃ r : Module.Basis κ ℝ (op w).ker,
        table w=(fun h i k => pairing (axisOp w h (r k : X)) (left w i)) := by
    obtain ⟨r,hr⟩ := bases w hw
    refine ⟨r,?_⟩
    funext h i k
    exact congrArg (fun x => pairing (axisOp w h x) (left w i)) (hr k).symm
  have full : Submodule.span ℝ (Set.range (table z))=⊤ := by
    obtain ⟨r,eq⟩ := actual z here
    rw [eq]
    exact central r
  obtain ⟨O,oO,mem,inside,persists⟩ := spanning_columns_neighborhood z V oV here table ct full
  refine ⟨O,oO,mem,inside.trans sub,?_⟩
  intro w hw
  obtain ⟨r,eq⟩ := actual w (inside hw)
  refine ⟨r,?_⟩
  rw [← eq]
  exact persists w hw

end ColumnFrames

/-- Intersect the projective and registered windows for all groups,
using the common source proof at the chosen point. -/
private theorem simultaneous_schur_windows {Z J : Type*} [TopologicalSpace Z] [Finite J]
    (U : Set Z) (op : IsOpen U) (c : Z) (hc : c ∈ U)
    (source : Z → Prop) (admitted : ∀ w ∈ U, source w)
    (A B : ∀ w, source w → J → Prop)
    (first : ∀ j, ∃ V : Set Z, IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ ∀ w ∈ V, ∃ h : source w, A w h j)
    (second : ∀ j, ∃ V : Set Z, IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ ∀ w ∈ V, ∃ h : source w, B w h j) :
    ∃ O : Set Z, IsOpen O ∧ c ∈ O ∧ O ⊆ U ∧ ∀ w ∈ O, ∃ h : source w, ∀ j, A w h j ∧ B w h j := by
  choose V oV cV _subV epiV using first
  choose W oW cW _subW epiW using second
  let O := U ∩ ⋂ j, V j ∩ W j
  refine ⟨O,op.inter (isOpen_iInter_of_finite (fun j => (oV j).inter (oW j))),
    ⟨hc,mem_iInter.mpr (fun j => ⟨cV j,cW j⟩)⟩,inter_subset_left,?_⟩
  intro w hw
  refine ⟨admitted w hw.1,?_⟩
  intro j
  obtain ⟨hv,hw'⟩ := mem_iInter.mp hw.2 j
  exact ⟨(epiV j w hv).choose_spec,(epiW j w hw').choose_spec⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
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

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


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

local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation:max "Pressed" ord:arg v:arg => (Hold (sprayMark ord v)).ker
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

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

local notation "Moving" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation:max "AtMark" t:arg => sprayMark ord (μ t)


section Programs

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (AtCompression q a ha imm).ker)
local notation "center₀" => ((q,a),cubicKernelCoordinatesEquiv (C₀).ker τ)
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "W_at" w:arg => materialCubicHeld (P.cubicOperator b ((w).1.2,(P.rawRead (w).1).2))
local notation:max "C_at" w:arg h:arg =>
  P.cubicCompression b (w).1.1 ((w).1.2,(P.rawRead (w).1).2)
    (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) h) imm
variable {b P}

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Continue a finite collection of tangent axes spanning the requested
plane at the center. At a later point membership of the axes in the
allowed plane suffices, including at jumps of the register dimension. -/
private theorem one_group_schur_window (L : P.RawSignedProgram b q a ha imm F) (j : G)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    {J : Type*} (T : Z → Submodule ℝ Cov) (axes : Z → J → Cov)
    (belongs : ∀ w i,axes w i∈T w) (sm : ∀ i,ContDiffOn ℝ ∞ (fun w => axes w i) L.region)
    (full : Submodule.span ℝ (range (fun i => (⟨axes center₀ i,belongs center₀ i⟩ : T center₀)))=⊤)
    (atCenter : Surjective (intrinsicTerminalSchur (Forms b P (MarkAt q a)) (T center₀) C₀ (L.u j center₀))) :
    ∃ O : Set Z,IsOpen O ∧ center₀∈O ∧ O⊆L.region ∧ ∀ w∈O,∃ hx : w.1∈P.rawSource,
      Surjective (intrinsicTerminalSchur (W_at w) (T w) (C_at w hx) (L.u j w)) := by
  classical
  let c : Z := center₀
  let ux := L.u j
  let hx (w : Z) (hw : w∈L.region) := (L.physical w hw).choose
  have group (w : Z) (hw : w∈L.region) := (L.physical w hw).choose_spec.1.2.2 j
  obtain ⟨A,sA,_,read,_⟩ := P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite
  let op (w : Z) := A w.1 (ux w)
  have opKer (w : Z) (hw : w∈L.region) :
      (op w).ker=rightAt (W_at w) (C_at w (hx w hw)) (ux w) :=
    (read w.1.1 w.1.2 (hx w hw) (ux w)).1
  have dA : ContDiffOn ℝ ∞ (fun w : Z => A w.1) L.region :=
    sA.comp contDiffOn_fst hx
  have sop : ContDiffOn ℝ ∞ op L.region := dA.clm_apply (L.smooth j).1
  have rank (w : Z) (hw : w∈L.region) : finrank ℝ (op w).ker=96 := by
    rw [opKer w hw]
    exact (group w hw).2.2.2.1
  let κ := Fin (finrank ℝ (op c).ker)
  let axisOp (w : Z) (h : J) := A w.1 (axes w h)
  let pairing := coefficientPair (C₀).ker
  have rows (w : Z) (hw : w∈L.region) (r : Module.Basis κ ℝ (op w).ker) :
      let C' := C_at w (hx w hw)
      let W' := W_at w
      let dir := fun i => (⟨axes w i,belongs w i⟩ : T w)
      ∃ (left : Module.Basis (Fin 96) ℝ (leftAt W' C' (ux w))) (right : Module.Basis κ ℝ (rightAt W' C' (ux w))),
        (fun h i k => pairing (axisOp w h (r k : Cov)) (L.left j w i)) =
          (fun h i k => intrinsicTerminalSchur W' (T w) C' (ux w) (dir h) (left i) (right k)) := by
    intro C' W' dir
    obtain ⟨left,leftEq⟩ := (group w hw).2.2.2.2.2
    let right := r.map (LinearEquiv.ofEq _ _ (opKer w hw))
    have actualR (k : κ) : (right k : Cov)=(r k : Cov) := by
      simp only [right,Module.Basis.map_apply] <;> rfl
    refine ⟨left,right,?_⟩
    funext h i k
    change coefficientPair (C₀).ker (A w.1 (axes w h) (r k : Cov)) (L.left j w i)=
      (kernelForm W' C' (left i : C'.ker)) (axes w h) (right k : Cov)
    rw [coefficientPair_apply,actualR k,leftEq i]
    exact (read w.1.1 w.1.2 (hx w hw) (axes w h)).2 (r k : Cov)
      ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i))
  have central (r : Module.Basis κ ℝ (op c).ker) :
      Submodule.span ℝ (range (fun h i k => pairing (axisOp c h (r k : Cov)) (L.left j c i)))=⊤ := by
    obtain ⟨l,r',eq⟩ := rows c L.center r
    rw [eq]
    exact schur_spans_from_axes (intrinsicTerminalSchur (W_at c) (T c) C₀ (ux c)) l r'
      (fun h => ⟨axes c h,belongs c h⟩) atCenter full
  obtain ⟨O,opened,center,sub,persists⟩ := schur_columns_near op L.region L.opened c L.center sop
    (fun w hw => (rank w hw).trans (rank c L.center).symm) axisOp (fun h => dA.clm_apply (sm h))
    (L.left j) (L.smooth j).2.2 pairing central
  refine ⟨O,opened,center,sub,?_⟩
  intro w hw
  obtain ⟨r,span⟩ := persists w hw
  obtain ⟨left,right,eq⟩ := rows w (sub hw) r
  rw [eq] at span
  exact ⟨hx w (sub hw),schur_onto_from_axes
    (intrinsicTerminalSchur (W_at w) (T w) (C_at w (hx w (sub hw))) (ux w))
    left right (fun h => ⟨axes w h,belongs w h⟩) span⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
/-- On one open set about the original tested stress the complete
projective and registered Schur differentials at every previously
chosen direction are onto for the actual varying compression. -/
theorem MaterialKernelPatch.RawSignedProgram.regular_schur_window
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) :
    ∃ O : Set Z,IsOpen O ∧ center₀∈O ∧ O⊆L.region ∧ ∀ w∈O,∃ hx : w.1∈P.rawSource,∀ j,
      Surjective (intrinsicTerminalSchur (W_at w) (plane⊓pivot.read.ker) (C_at w hx) (L.u j w)) ∧
      Surjective (intrinsicTerminalSchur (W_at w) (Reg (mark₀ w)) (C_at w hx) (L.u j w)) := by
  classical
  let c : Z := center₀
  let H := plane⊓pivot.read.ker
  let S (w : Z) := mark₀ w
  let R (w : Z) := Reg (S w)
  let reg := materialSchurAxes P.cubicBeta (S c)
  obtain ⟨atC,mem,sm⟩ := P.registered_schur_axes b (S c) hf hflag hsite
  have admitted (w : Z) (hw : w∈L.region) := (L.physical w hw).choose
  have rs := P.raw_submersion.2.1.comp (contDiffOn_fst : ContDiffOn ℝ ∞ Prod.fst L.region) admitted
  have ss : ContDiffOn ℝ ∞ S L.region := contDiff_fst.snd.contDiffOn.prodMk rs.snd
  obtain ⟨_,_,_,_,inChart⟩ := P.cubic_inputs b hf hflag hsite
  let haAxis (_ : Z) (i : Fin (finrank ℝ H)) := (finBasis ℝ H i : Cov)
  let regAxis (w : Z) := reg (S w)
  have hMem (w : Z) (i) : haAxis w i∈H := (finBasis ℝ H i).property
  have rMem (w : Z) (i) : regAxis w i∈R w := mem (S w) i
  have hSpan : Submodule.span ℝ (range (fun i => (⟨haAxis c i,hMem c i⟩ : H)))=⊤ :=
    (finBasis ℝ H).span_eq
  have rSpan : Submodule.span ℝ (range (fun i => (⟨regAxis c i,rMem c i⟩ : R c)))=⊤ := by
    have equal : (fun i => (⟨regAxis c i,rMem c i⟩ : R c))=finBasis ℝ (R c) :=
      funext fun i => Subtype.ext (atC i)
    rw [equal]
    exact (finBasis ℝ (R c)).span_eq
  have rsmooth (i) : ContDiffOn ℝ ∞ (fun w => regAxis w i) L.region :=
    (sm i).comp ss (fun w hw => inChart w.1 (admitted w hw))
  have centerNormal (j : G) :
      Surjective (intrinsicTerminalSchur (W_at c) H C₀ (L.u j c)) ∧
        Surjective (intrinsicTerminalSchur (W_at c) (R c) C₀ (L.u j c)) := by
    rw [(L.initial j).1]
    exact (RegularSignedGroupFamily.at_mark (W := Forms b P (MarkAt q a)) (C := C₀) F j).2
  have hProgram (j : G) := one_group_schur_window L j width spray hf hflag hsite
    (fun _ => H) haAxis hMem (fun _ => contDiffOn_const) hSpan (centerNormal j).1
  have rProgram (j : G) := one_group_schur_window L j width spray hf hflag hsite
    R regAxis rMem rsmooth rSpan (centerNormal j).2
  exact simultaneous_schur_windows (J := G) L.region L.opened c L.center
    (fun w => w.1 ∈ P.rawSource) admitted
    (fun w hx j => Surjective (intrinsicTerminalSchur (W_at w) H (C_at w hx) (L.u j w)))
    (fun w hx j => Surjective (intrinsicTerminalSchur (W_at w) (R w) (C_at w hx) (L.u j w)))
    hProgram rProgram

end Programs
end MaterialPatchProofs

#print axioms MaterialKernelPatch.RawSignedProgram.regular_schur_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
