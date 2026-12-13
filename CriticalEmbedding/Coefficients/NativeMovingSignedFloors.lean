import CriticalEmbedding.Coefficients.NativeMovingSignedAtlas
import CriticalEmbedding.Coefficients.NativeSignedGroupFloors

/-! Uniform signed quadratic, left, weak, and masked cubic bounds on the entire moving unit-stress family. -/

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


private theorem movingFloorFinite {I : Type*} [Fintype I] (test : I → ℝ → Prop)
    (each : ∀ i,∃ κ : ℝ,0 < κ ∧ ∀ η ≤ κ,test i η) :
    ∃ κ : ℝ,0 < κ ∧ ∀ η ≤ κ,∀ i,test i η := by
  choose value pos bound using each
  obtain ⟨κ,hκ,le⟩ := finite_reading_floor value pos
  exact ⟨κ,hκ,fun η hη i => bound i η (hη.trans (le i))⟩

/-- Combine the four estimates in fixed coordinates before identifying the
signed reading with its physical expression. -/
private theorem moving_table_floor {Z G I A B V : Type*} [TopologicalSpace Z] [Fintype G] [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (K : Set Z) (compact : IsCompact K)
    (val : Z → G → ℝ) (left : Z → G×Fin 96 → A) (weak : Z → G×Fin 2 → B) (col : Z → G → I → V)
    (signed : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ K, c ≤ val w j)
    (cl : ∀ i,ContinuousOn (fun w => left w i) K) (li : ∀ w∈K,LinearIndependent ℝ (left w))
    (cw : ∀ i,ContinuousOn (fun w => weak w i) K) (wi : ∀ w∈K,LinearIndependent ℝ (weak w))
    (cc : ∀ j h,ContinuousOn (fun w => col w j h) K)
    (span : ∀ w∈K,∀ j,Submodule.span ℝ (range (col w j))=⊤) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,
      (∀ j,κ≤val w j) ∧
      (∀ t : G×Fin 96 → ℝ,‖t‖=1 → κ≤‖∑ i,t i • left w i‖) ∧
      (∀ t : G×Fin 2 → ℝ,‖t‖=1 → κ≤‖∑ i,t i • weak w i‖) ∧
      (∀ j,∀ χ : V →L[ℝ] ℝ,‖χ‖=1 → κ≤∑ h,(χ (col w j h))^2) := by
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

private theorem shared_signed_floor (P : ℝ → ℝ → Prop)
    (price : ∀ sign : ℝ, sign = 1 ∨ sign = -1 → ∃ κ : ℝ, 0 < κ ∧ ∀ η ≤ κ, P sign η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ sign : ℝ, sign = 1 ∨ sign = -1 → P sign κ := by
  obtain ⟨k₁,h₁,p₁⟩ := price 1 (Or.inl rfl)
  obtain ⟨k₂,h₂,p₂⟩ := price (-1) (Or.inr rfl)
  refine ⟨min k₁ k₂,lt_min h₁ h₂,?_⟩
  intro s hs
  rcases hs with rfl | rfl
  · exact p₁ _ (min_le_left _ _)
  · exact p₂ _ (min_le_right _ _)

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
    (j : G) :
    let s := MarkAt p x
    let C₀ := AtCompression q a ha imm
    let T := AtCompression p x hx imm
    let Q := P.varyingStressEquiv b q a ha p x hx imm ((cubicKernelCoordinatesEquiv C₀.ker).symm v)
    let d₀ := sign * pencilAt (Forms b P s) T (u j) (u j) Q
    0 < d₀ ∧ d₀ = P.movingSignedValue b q a ha p x hx imm v sign (u j) := by
  intro s C₀ T Q d₀
  let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p,x) hx)
  let σ := Stress.referenceNormalSprayStressQuadratic IM M (AtMark x).1
  let intrinsic := P.intrinsicStressAtMark b p x hx imm
  let elected := P.nativeStressAtMark b p x hx imm
  have hi := (actual.2.1 Q (u j) (u j)).trans
    (HeldPencil.bilinear_diagonal σ (intrinsic Q).val (cot (u j)))
  have he := ((P.compression_pencil_reads b p s hx imm).choose_spec.1 Q (u j) (u j)).trans
    (HeldPencil.bilinear_diagonal σ (elected Q).val (cot (u j)))
  exact ⟨lt_of_lt_of_eq ((actual.2.2 j).2.2.1) (congrArg (fun z : ℝ => sign*z) hi.symm),
    congrArg (fun z : ℝ => sign*z) he⟩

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

set_option maxHeartbeats 1300000 in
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
  let enc := cubicKernelCoordinatesEquiv C₀.ker
  let hx (w : Z) (hw : w∈K) := (L.physical w (sub hw)).choose
  have actual (w : Z) (hw : w∈K) := (L.physical w (sub hw)).choose_spec
  refine Exists.elim (P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite) ?_
  intro A cert
  let value (w : Z) (j : G) := sign * coefficientPair C₀.ker (A w.1 (L.u j w) (L.u j w)) w.2
  have physical (w : Z) (hw : w∈K) (j : G) :
      0 < value w j ∧ value w j=P.movingSignedValue b q a ha w.1.1 w.1.2 (hx w hw) imm w.2 sign (L.u j w) := by
    let u := L.u j w
    have diagonal := P.movingFloorDiagonal b q a ha w.1.1 w.1.2 (hx w hw) imm w.2 sign plane pivot
      (fun i => L.u i w) (fun i => L.right i w) (fun i => L.left i w) (actual w hw).1 j
    have eq := congrArg (fun y : ℝ => sign*y)
      ((coefficientPair_apply C₀.ker (A w.1 u u) w.2).trans
        ((cert.2.2.1 w.1.1 w.1.2 (hx w hw) u).2 u (enc.symm w.2)))
    exact ⟨lt_of_lt_of_eq diagonal.1 eq.symm,eq.trans diagonal.2⟩
  have signed (j : G) : ∃ c : ℝ,0<c ∧ ∀ w∈K,c≤value w j :=
    compact_positive_reading K compact (fun w => value w j)
      (movingFloorSmooth (coefficientPair C₀.ker) A cert.1 sign K hx
        (L.u j) (((L.smooth j).1).mono sub))
      (fun w hw => (physical w hw j).1)
  let left (w : Z) (i : G×Fin 96) := L.left i.1 w i.2
  have leftInd (w : Z) (hw : w∈K) : LinearIndependent ℝ (left w) :=
    movingFloorLeft enc (P.varyingStressEquiv b q a ha w.1.1 w.1.2 (hx w hw) imm)
      (P.intrinsicStressAtMark b w.1.1 w.1.2 (hx w hw) imm) (left w) (actual w hw).1.1
  obtain ⟨κ,pos,low⟩ := moving_table_floor K compact value left L.weakValues L.columns signed
    (fun i => ((L.smooth i.1).2.2 i.2).continuousOn.mono sub) leftInd
    (fun i => ((contDiffOn_pi.mp L.smoothWeak) i).continuousOn.mono sub)
    (fun w hw => (actual w hw).2.1)
    (fun j i => ((contDiffOn_pi.mp ((contDiffOn_pi.mp L.smoothColumns) j)) i).continuousOn.mono sub)
    (fun w hw j => ((actual w hw).2.2.2.1 j).1)
  refine ⟨κ,pos,?_⟩
  intro w hw
  have floors := low w hw
  exact ⟨hx w hw,fun j => (floors.1 j).trans (le_of_eq (physical w hw j).2),floors.2⟩

end Program

/-- All stresses in the open set can be lifted to the compact core of one
fixed program. Every point in that core satisfies the same four estimates. -/
def MaterialKernelPatch.movingSignedFloorPatch (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (y : Moving) (sign : ℝ) (O : Set Moving) (κ : ℝ) : Prop :=
  let C₀ := AtCompression q a ha imm
  let W₀ := Forms b P (MarkAt q a)
  let «π» := P.movingStressMarkMap b q a ha imm
  ∃ (onto : Surjective C₀) (τ : C₀.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
    finrank ℝ plane=n/9 ∧
    ∃ F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) (originalMaterialPivot (X := Cov) pivot)
      (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n,
      ∃ program : P.RawSignedProgram b q a ha imm F,
        let c := ((q,a),cubicKernelCoordinatesEquiv C₀.ker τ)
        ∃ core : Set (Zraw C₀),IsCompact core ∧ c∈core ∧ core⊆program.region ∧
          «π» (⟨(q,a),ha⟩,c.2)=y ∧
          (∀ y'∈O,∃ w : P.rawSource × CubicKernelCoordinates C₀.ker,
            (w.1.val,w.2)∈core ∧ «π» w=y') ∧
          ∀ w∈core,∃ hx : w.1∈P.rawSource,program.floorAt w hx κ

theorem MaterialKernelPatch.movingSignedPatch.uniform_floor
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (y : Moving) (sign : ℝ) (O : Set Moving) (data : P.movingSignedPatch b q a ha imm y sign O) :
    ∃ κ : ℝ,0<κ ∧ ∀ η≤κ,P.movingSignedFloorPatch b q a ha imm y sign O η := by
  obtain ⟨onto,τ,plane,pivot,dim,F,program,core,compact,center,sub,hit,lifts⟩ := data
  obtain ⟨κ,pos,low⟩ := program.compact_floors width spray hf hflag hsite core compact sub
  refine ⟨κ,pos,fun η hη => ⟨onto,τ,plane,pivot,dim,F,program,core,compact,center,sub,hit,lifts,?_⟩⟩
  intro w hw
  obtain ⟨hx,hw'⟩ := low w hw
  exact ⟨hx,program.floorAt_mono hη hw'⟩

end MaterialPatchProofs

/-- A single radius, a single lower bound, and finitely many continued
physical programs. Both numerical coordinates and physical right inverses
are retained in each patch. -/
def MovingSignedFloorAtlas (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (q : Parameter) (sign r κ : ℝ) : Prop :=
  let Y := MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B
  let K := movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) g (lo := lo) (hi := hi) radius B
  let J := {y : Y // y∈K ∧ y.val.1=q}
  ∃ (s : Finset J) (O : J → Set Y),
    (∀ y∈s,IsOpen (O y) ∧ y.val∈O y ∧
      ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
        sprayMark ord (μ a)=(y.val.val.2.1.proj,y.val.val.2.2) ∧
        P.movingSignedFloorPatch b q a ha imm y.val sign (O y) κ) ∧
    ∀ y∈K,y.val.1∈Metric.closedBall q r → ∃ j∈s,y∈O j

theorem MovingSignedAtlas.uniform_floor
    (ord : lo≤hi) (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (q : Parameter) (sign r : ℝ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (atlas : MovingSignedAtlas b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign r) :
    ∃ κ : ℝ,0<κ ∧ ∀ η≤κ,MovingSignedFloorAtlas b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign r η := by
  classical
  obtain ⟨s,O,localData,cover⟩ := atlas
  let test (j : s) (η : ℝ) :=
    ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
      sprayMark ord (μ a)=(j.val.val.val.2.1.proj,j.val.val.val.2.2) ∧
      P.movingSignedFloorPatch b q a ha imm j.val.val sign (O j.val) η
  have perCore (j : s) : ∃ κ : ℝ,0 < κ ∧ ∀ η ≤ κ,test j η := by
    obtain ⟨μ,P,a,ha,hit,data⟩ := (localData j.val j.property).2.2
    obtain ⟨κ,hκ,low⟩ := MaterialKernelPatch.movingSignedPatch.uniform_floor b P width spray
      hf hflag hsite q a ha imm j.val.val sign (O j.val) data
    exact ⟨κ,hκ,fun η hη => ⟨μ,P,a,ha,hit,low η hη⟩⟩
  obtain ⟨κ,hκ,low⟩ := movingFloorFinite test perCore
  exact ⟨κ,hκ,fun η hη => ⟨s,O,fun y hy =>
    ⟨(localData y hy).1,(localData y hy).2.1,low η hη ⟨y,hy⟩⟩,cover⟩⟩

/-- The raw ball is chosen about the original elected rotation. Both
signs share its radius and the strict lower bound for all four tests. -/
theorem OriginalRegularSignedGroupRotation.moving_signed_floor_atlas_both
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (q : Parameter) (room : 17*96≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (elected : StressMarkRotation b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm q) :
    ∃ r κ : ℝ,0<r ∧ 0<κ ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      MovingSignedFloorAtlas b «D» raw z m ρ sf θ d ds ε δ C code g width.le radius B imm q sign r κ := by
  obtain ⟨r,pos,programs⟩ := OriginalRegularSignedGroupRotation.moving_signed_atlas_both b «D» raw z m ρ sf θ d ds
    ε δ C code g width radius B spray imm q room hf hflag hsite elected
  have price (sign : ℝ) (hs : sign=1 ∨ sign= -1) := MovingSignedAtlas.uniform_floor b «D» raw z m ρ sf θ d ds
    ε δ C code g width.le width radius B spray imm q sign r hf hflag hsite (programs sign hs)
  obtain ⟨κ,good,both⟩ := shared_signed_floor
    (fun sign => MovingSignedFloorAtlas b «D» raw z m ρ sf θ d ds ε δ C code g width.le radius B imm q sign r)
    price
  exact ⟨r,κ,pos,good,both⟩

#print axioms MaterialKernelPatch.movingSignedValue
#print axioms MaterialKernelPatch.RawSignedProgram.floorAt
#print axioms MaterialKernelPatch.RawSignedProgram.floorAt_mono
#print axioms MaterialKernelPatch.RawSignedProgram.compact_floors
#print axioms MaterialKernelPatch.movingSignedFloorPatch
#print axioms MaterialKernelPatch.movingSignedPatch.uniform_floor
#print axioms MovingSignedFloorAtlas
#print axioms MovingSignedAtlas.uniform_floor
#print axioms OriginalRegularSignedGroupRotation.moving_signed_floor_atlas_both

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
