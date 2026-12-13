import CriticalEmbedding.Coefficients.NativeMovingSignedAtlas
import CriticalEmbedding.Coefficients.NativeSignedGroupFloors

/-! The four uniform bounds on a compact core of one moving signed program. -/

noncomputable section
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

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private theorem movingFloorSmooth {Z X Y K : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (pair : Y →L[ℝ] K →L[ℝ] ℝ) (A : Z → X →L[ℝ] X →L[ℝ] Y)
    {V : Set Z} (sm : ContDiffOn ℝ ∞ A V) (s : ℝ) (U : Set (Z × K))
    (adm : ∀ w ∈ U,w.1 ∈ V) (u : Z × K → X) (su : ContDiffOn ℝ ∞ u U) :
    ContinuousOn (fun w : Z × K => s * pair (A w.1 (u w) (u w)) w.2) U := by
  have rawSm : ContDiffOn ℝ ∞ (fun w : Z × K => A w.1) U :=
    sm.comp contDiffOn_fst adm
  exact ((contDiffOn_const (c := s)).mul ((pair.contDiff.comp_contDiffOn
    ((rawSm.clm_apply su).clm_apply su)).clm_apply contDiffOn_snd)).continuousOn

private theorem movingFloorLeft {K V W H I : Type*}
    [AddCommMonoid K] [Module ℝ K] [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] [AddCommMonoid H] [Module ℝ H]
    (enc : K ≃ₗ[ℝ] V) (move : K ≃ₗ[ℝ] W) (tensor : W ≃ₗ[ℝ] H) (l : I → V)
    (ind : LinearIndependent ℝ (fun i => tensor (move (enc.symm (l i))))) :
    LinearIndependent ℝ l :=
  LinearIndependent.of_comp (enc.symm.trans (move.trans tensor)).toLinearMap ind


/-- Combine the four estimates in fixed coordinates before identifying the
signed reading with its physical expression. -/
private theorem moving_table_floor {Z G I A B V : Type*} [TopologicalSpace Z] [Fintype G] [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (K : Set Z) (compact : IsCompact K)
    (val : Z → G → ℝ) (left : Z → G×Fin 96 → A) (weak : Z → G×Fin 2 → B) (col : Z → G → I → V)
    (smooth : ∀ j, ContinuousOn (fun w => val w j) K)
    (positive : ∀ w∈K,∀ j,0<val w j)
    (cl : ∀ i,ContinuousOn (fun w => left w i) K) (li : ∀ w∈K,LinearIndependent ℝ (left w))
    (cw : ∀ i,ContinuousOn (fun w => weak w i) K) (wi : ∀ w∈K,LinearIndependent ℝ (weak w))
    (cc : ∀ j h,ContinuousOn (fun w => col w j h) K)
    (span : ∀ w∈K,∀ j,Submodule.span ℝ (range (col w j))=⊤) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,
      (∀ j,κ≤val w j) ∧
      (∀ t : G×Fin 96 → ℝ,‖t‖=1 → κ≤‖∑ i,t i • left w i‖) ∧
      (∀ t : G×Fin 2 → ℝ,‖t‖=1 → κ≤‖∑ i,t i • weak w i‖) ∧
      (∀ j,∀ χ : V →L[ℝ] ℝ,‖χ‖=1 → κ≤∑ h,(χ (col w j h))^2) := by
  have signed (j : G) : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ K, c ≤ val w j :=
    compact_positive_reading K compact (fun w => val w j) (smooth j) (fun w hw => positive w hw j)
  choose sg hsg lowSign using signed
  obtain ⟨a,ha,eachS⟩ := finite_reading_floor sg hsg
  obtain ⟨b,hb,lowL⟩ := compact_synthesis_floor K compact left cl li
  obtain ⟨c,hc,lowW⟩ := compact_synthesis_floor K compact weak cw wi
  have cubic (j : G) := compact_column_gram_floor K compact (fun w => col w j)
    (cc j) (fun w hw => span w hw j)
  choose fC posC lowC using cubic
  obtain ⟨d,hd,eachC⟩ := finite_reading_floor fC posC
  let κ := min (min a b) (min c d)
  have ab : κ≤min a b := min_le_left _ _
  have cd : κ≤min c d := min_le_right _ _
  refine ⟨κ,lt_min (lt_min ha hb) (lt_min hc hd),?_⟩
  intro w hw
  exact ⟨fun j => (ab.trans (min_le_left _ _)).trans ((eachS j).trans (lowSign j w hw)),
    fun t ht => (ab.trans (min_le_right _ _)).trans (lowL w hw t ht),
    fun t ht => (cd.trans (min_le_left _ _)).trans (lowW w hw t ht),
    fun j χ hχ => (cd.trans (min_le_right _ _)).trans ((eachC j).trans (lowC j w hw χ hχ))⟩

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
private local instance movingFloorNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance movingFloorSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance movingFloorFiniteDim (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite movingFloorNorm movingFloorSpace movingFloorFiniteDim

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
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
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
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  materialPencilRead coefficientPair SignedPencilScratch.pencilAt
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)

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

local notation "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

local notation "Moving" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation:max "AtMark" t:arg => sprayMark ord (μ t)

/-- Signed evaluation uses the original stress over the varied raw parameter. -/
def MaterialKernelPatch.movingSignedValue (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker) (sign : ℝ) (u : Cov) : ℝ :=
  let s := MarkAt p x
  let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p,x) hx)
  let e := P.varyingStressEquiv b q a ha p x hx imm
  let Q := P.nativeStressAtMark b p x hx imm (e ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm v))
  sign * originalSquare (I := IM) (AtMark x).1 (cot u) Q.val


-- The chart program uses the intrinsic frame. The public value uses
-- the elected frame. Both polarizations read this same pencil entry.
set_option maxHeartbeats 1000000 in
private theorem MaterialKernelPatch.movingFloorDiagonal
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov)
    (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (actual : P.rawSchurGroupAt b q a ha p x hx imm v sign plane pivot u r l)
    (j : G)
    (value : CubicKernelCoordinates (Module.Dual ℝ (AtCompression q a ha imm).ker))
    (read : ∀ Q : (AtCompression q a ha imm).ker,
        (cubicKernelCoordinatesEquiv (Module.Dual ℝ (AtCompression q a ha imm).ker)).symm value Q =
        pencilAt (Forms b P (MarkAt p x)) (AtCompression p x hx imm) (u j) (u j)
          (P.varyingStressEquiv b q a ha p x hx imm Q)) :
    0 < sign * coefficientPair (AtCompression q a ha imm).ker value v ∧
      sign * coefficientPair (AtCompression q a ha imm).ker value v =
        P.movingSignedValue b q a ha p x hx imm v sign (u j) := by
  let s := MarkAt p x
  let C₀ := AtCompression q a ha imm
  let Q := P.varyingStressEquiv b q a ha p x hx imm ((cubicKernelCoordinatesEquiv C₀.ker).symm v)
  let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p,x) hx)
  let σ := Stress.referenceNormalSprayStressQuadratic IM M (AtMark x).1
  let intrinsic := P.intrinsicStressAtMark b p x hx imm
  let elected := P.nativeStressAtMark b p x hx imm
  have hi := (actual.2.1 Q (u j) (u j)).trans
    (HeldPencil.bilinear_diagonal σ (intrinsic Q).val (cot (u j)))
  have he := ((P.compression_pencil_reads b p s hx imm).choose_spec.1 Q (u j) (u j)).trans
    (HeldPencil.bilinear_diagonal σ (elected Q).val (cot (u j)))
  have pairRead := (coefficientPair_apply C₀.ker value v).trans
    (read ((cubicKernelCoordinatesEquiv C₀.ker).symm v))
  exact ⟨lt_of_lt_of_eq ((actual.2.2 j).2.2.1) (congrArg (fun z : ℝ => sign*z) (pairRead.trans hi).symm),
    congrArg (fun z : ℝ => sign*z) (pairRead.trans he)⟩

-- The linear equivalences already retain independence on each raw fibre.
-- There is no compactness argument in this algebraic step.
private theorem MaterialKernelPatch.movingLeftIndependent
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov)
    (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (actual : P.rawSchurGroupAt b q a ha p x hx imm v sign plane pivot u r l) :
    LinearIndependent ℝ (fun i : G × Fin 96 => l i.1 i.2) :=
  movingFloorLeft (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker)
    (P.varyingStressEquiv b q a ha p x hx imm)
    (P.intrinsicStressAtMark b p x hx imm) (fun i : G × Fin 96 => l i.1 i.2) actual.1

section Program
set_option linter.unusedSectionVars false

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "Z" => Zraw (AtCompression q a ha imm)
variable {b P}

/-- The four lower bounds are evaluated using one program and one material point. -/
def MaterialKernelPatch.RawSignedProgram.floorAt (L : P.RawSignedProgram b q a ha imm F) (w : Z)
    (hx : w.1∈P.rawSource) (κ : ℝ) : Prop :=
  (∀ j,κ≤P.movingSignedValue b q a ha w.1.1 w.1.2 hx imm w.2 sign (L.u j w)) ∧
  (∀ v : G×Fin 96 → ℝ,‖v‖=1 → κ≤‖∑ i,v i • L.left i.1 w i.2‖) ∧
  (∀ v : G×Fin 2 → ℝ,‖v‖=1 → κ≤‖∑ i,v i • L.weakValues w i‖) ∧
  (∀ j,∀ χ : Table →L[ℝ] ℝ,‖χ‖=1 → κ≤∑ h,(χ (L.columns w j h))^2)

theorem MaterialKernelPatch.RawSignedProgram.floorAt_mono
    (L : P.RawSignedProgram b q a ha imm F) {w : Z} {hx : w.1∈P.rawSource} {κ η : ℝ}
    (small : η≤κ) (h : L.floorAt w hx κ) : L.floorAt w hx η :=
  ⟨fun j => small.trans (h.1 j),fun v hv => small.trans (h.2.1 v hv),
   fun v hv => small.trans (h.2.2.1 v hv),fun j χ hχ => small.trans (h.2.2.2 j χ hχ)⟩

attribute [local irreducible] MaterialKernelPatch.movingSignedValue
set_option maxHeartbeats 4300000 in
/-- Compactness is taken in the full space of raw parameters, material coordinates and
stress coordinates. Thus the quantitative bounds include variations in the raw parameter. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_floors
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,∃ hx : w.1∈P.rawSource,L.floorAt w hx κ := by
  classical
  let C₀ := AtCompression q a ha imm
  have hx (w : Z) (hw : w∈K) : w.1 ∈ P.rawSource := (L.physical w (sub hw)).choose
  have actual (w : Z) (hw : w∈K) := (L.physical w (sub hw)).choose_spec
  refine Exists.elim (P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite) ?_
  intro A cert
  let value (w : Z) (j : G) := sign * coefficientPair C₀.ker (A (w.1.1,w.1.2) (L.u j w) (L.u j w)) w.2
  have physical (w : Z) (hw : w∈K) (j : G) :
      0 < value w j ∧ value w j=P.movingSignedValue b q a ha w.1.1 w.1.2 (hx w hw) imm w.2 sign (L.u j w) := by
    have read := (cert.2.2.1 w.1.1 w.1.2 (hx w hw) (L.u j w)).2 (L.u j w)
    exact P.movingFloorDiagonal b q a ha w.1.1 w.1.2 (hx w hw) imm w.2 sign plane pivot
      (fun i => L.u i w) (fun i => L.right i w) (fun i => L.left i w) (actual w hw).1 j
      (A (w.1.1,w.1.2) (L.u j w) (L.u j w)) read
  have continuous (j : G) := movingFloorSmooth (coefficientPair C₀.ker) A cert.1 sign K hx
    (L.u j) (((L.smooth j).1).mono sub)
  let left (w : Z) (i : G×Fin 96) := L.left i.1 w i.2
  have leftInd (w : Z) (hw : w∈K) :=
    P.movingLeftIndependent b q a ha w.1.1 w.1.2 (hx w hw) imm w.2 sign plane pivot
      (fun j => L.u j w) (fun j => L.right j w) (fun j => L.left j w) (actual w hw).1
  have price := moving_table_floor K compact value left L.weakValues L.columns
    continuous (fun w hw j => (physical w hw j).1)
    (fun i => ((L.smooth i.1).2.2 i.2).continuousOn.mono sub) leftInd
    (fun i => ((contDiffOn_pi.mp L.smoothWeak) i).continuousOn.mono sub)
    (fun w hw => (actual w hw).2.1)
    (fun j i => ((contDiffOn_pi.mp ((contDiffOn_pi.mp L.smoothColumns) j)) i).continuousOn.mono sub)
    (fun w hw j => ((actual w hw).2.2.2.1 j).1)
  refine ⟨price.choose,price.choose_spec.1,?_⟩
  intro w hw
  have floors := price.choose_spec.2 w hw
  exact ⟨hx w hw,fun j => (floors.1 j).trans (le_of_eq (physical w hw j).2),floors.2⟩

end Program

end MaterialPatchProofs

#print axioms MaterialKernelPatch.movingSignedValue
#print axioms MaterialKernelPatch.RawSignedProgram.floorAt
#print axioms MaterialKernelPatch.RawSignedProgram.floorAt_mono
#print axioms MaterialKernelPatch.RawSignedProgram.compact_floors

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
