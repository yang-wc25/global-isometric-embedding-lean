import CriticalEmbedding.Coefficients.NativeMaterialSignedNeighborhood
import CriticalEmbedding.Coefficients.NativeOriginalCubicColumns

/-! The masked cubic columns are continued from their original full
span. A single open set retains all of the finite groups and each
entry is an original stress and covector contraction. -/

noncomputable section
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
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

/-- Smoothness of both moving factors of a cubic column, in their fixed
coefficient and stress coordinates. -/
private theorem smooth_cubic_table {T X H K : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {U : Set T} (pair : H →L[ℝ] K →L[ℝ] ℝ) (A : T → X →L[ℝ] X →L[ℝ] H)
    (β : T → X) (mask : T → ℝ) (right : T → Fin 2 → X) (left : T → Fin 96 → K)
    (sA : ContDiffOn ℝ ∞ A U) (sb : ContDiffOn ℝ ∞ β U) (sm : ContDiffOn ℝ ∞ mask U)
    (sr : ∀ i, ContDiffOn ℝ ∞ (fun w => right w i) U)
    (sl : ∀ i, ContDiffOn ℝ ∞ (fun w => left w i) U) :
    ContDiffOn ℝ ∞ (fun w ν c a => mask w *
      (pair (A w (β w) (right w ν)) (left w c) * pair (A w (β w) (β w)) (left w a))) U := by
  have smooth (v : T → X) (sv : ContDiffOn ℝ ∞ v U) (i : Fin 96) :
      ContDiffOn ℝ ∞ (fun w => pair (A w (β w) (v w)) (left w i)) U :=
    (pair.contDiff.comp_contDiffOn ((sA.clm_apply sb).clm_apply sv)).clm_apply (sl i)
  exact contDiffOn_pi.mpr fun ν => contDiffOn_pi.mpr fun c => contDiffOn_pi.mpr fun a =>
    sm.mul ((smooth _ (sr ν) c).mul (smooth β sb a))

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
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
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
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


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

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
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
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance cubicNeighborhoodFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

def MaterialKernelPatch.signedMaterialCubic (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (l : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (right : Fin 2 → Cov) (j : Label) : Table :=
  let s := MarkAt q x
  let C' := AtCompression q x hx imm
  let e := P.stress_between_marks b q a ha x hx imm
  let dec := (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm
  P.cubicMask s j • markedCubicColumn (fun i => kernelForm (Forms b P s) C' (e (dec (l i)))) right (P.cubicBeta s j)

theorem MaterialKernelPatch.signedMaterialCubic_entry
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (l : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (right : Fin 2 → Cov) (j : Label) (ν : Fin 2) (c h : Fin 96) :
    let s := MarkAt q x
    let hs := P.within_support (materialRawDecode (n := n) q,x) hx
    let e := P.stress_between_marks b q a ha x hx imm
    let Q := fun i => e ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm (l i))
    let p := (μ x).1.1
    let Y := fun i => P.heldTensor b s hs (Q i).val
    let cov := terminalCovector «D» raw z p (sprayLabel n j)
    P.signedMaterialCubic b q a ha x hx imm l right j ν c h=
      installedOptionalMask «D» sf ds (sprayLabel n j) p * originalSquare (I := IM) p cov (Y h) *
      cov (originalStressTangent p (Y c) (P.cotangentReindex s hs (right ν))) := by
  intro s hs e Q p Y cov
  exact P.actual_cubic_column b hf q s hs imm Q right j ν c h

section Family

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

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
  let em := P.signedMarkInput q
  let z₀ := em a
  have mark₀ := P.signedMarkInput_in q a ha
  obtain ⟨A,sa,center,read⟩ := P.augmented_direction_family (d₀ := 0) b z₀ mark₀ imm hf hflag hsite
  let s (w : Z) := MarkAt q (x w)
  have arg : ContDiffOn ℝ ∞ (fun w => em (x w)) U :=
    (contDiffOn_const.prodMk contDiffOn_const).prodMk (sx.prodMk contDiffOn_const)
  have sA : ContDiffOn ℝ ∞ (fun w => A (em (x w))) U :=
    sa.comp arg fun w hw => P.signedMarkInput_in q (x w) (hx w hw)
  have rawSm : ContDiffOn ℝ ∞ (fun w => P.rawRead (q,x w)) U :=
    P.raw_submersion.2.1.comp (contDiffOn_const.prodMk sx) hx
  have ms : ContDiffOn ℝ ∞ s U := sx.prodMk rawSm.snd
  obtain ⟨_,_,sb,sm,images⟩ := P.cubic_inputs b hf hflag hsite
  have beta (j : Label) : ContDiffOn ℝ ∞ (fun w => P.cubicBeta (s w) j) U :=
    (sb j).comp ms fun w hw => images (q,x w) (hx w hw)
  have mask (j : Label) : ContDiffOn ℝ ∞ (fun w => P.cubicMask (s w) j) U :=
    (sm j).comp ms fun w hw => images (q,x w) (hx w hw)
  let val (w : Z) (u v : Cov) (i : Fin 96) :=
    coefficientPair C₀.ker (A (em (x w)) u v) (l w i)
  let col (w : Z) (j : Label) : Table := fun ν c h =>
    P.cubicMask (s w) j * (val w (P.cubicBeta (s w) j) (right w ν) c *
      val w (P.cubicBeta (s w) j) (P.cubicBeta (s w) j) h)
  refine ⟨col,?_,?_⟩
  · intro j
    exact smooth_cubic_table (coefficientPair C₀.ker) (fun w => A (em (x w)))
      (fun w => P.cubicBeta (s w) j) (fun w => P.cubicMask (s w) j)
      right l sA (beta j) (mask j) sr sl
  · intro w hw j
    have hh := P.signedMarkInput_in q (x w) (hx w hw)
    let e := P.stress_between_marks b q a ha (x w) (hx w hw) imm
    let C' := AtCompression q (x w) (hx w hw) imm
    let β := P.cubicBeta (s w) j
    let R := fun i => e ((cubicKernelCoordinatesEquiv C₀.ker).symm (l w i))
    have hrow (i : Fin 96) (v : Cov) : val w β v i=kernelForm (Forms b P (s w)) C' (R i) β v :=
      (read (em (x w)) hh β).2 v ((cubicKernelCoordinatesEquiv C₀.ker).symm (l w i))
    funext ν c h
    change P.cubicMask (s w) j * (val w β (right w ν) c * val w β β h)=
      P.cubicMask (s w) j * (kernelForm (Forms b P (s w)) C' (R c) β (right w ν) *
        kernelForm (Forms b P (s w)) C' (R h) β β)
    rw [hrow,hrow]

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
end MaterialPatchProofs

#print axioms spanning_columns_neighborhood
#print axioms MaterialKernelPatch.signedMaterialCubic
#print axioms MaterialKernelPatch.signedMaterialCubic_entry
#print axioms MaterialKernelPatch.smooth_signed_cubic_columns
#print axioms MaterialKernelPatch.cubic_group_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
