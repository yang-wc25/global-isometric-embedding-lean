import CriticalEmbedding.Coefficients.NativeMovingSignedAtlas
import CriticalEmbedding.Coefficients.NativeSignedGroupFloors

/-! Uniform signed quadratic, left, weak, and masked cubic bounds on the entire moving unit-stress family. -/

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

local notation "SF" => SymmetricSquare Model
local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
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
local notation:max "Velocities" P:arg => (Label → Nrm (μ (P).center.2).1.1)
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation:max "BaseOp" P:arg => ((P).compression (P).center)
local notation:max "ModelKer" P:arg => (BaseOp P).ker
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation:max "Kmark" s:arg => sprayMark ord (μ (s).1)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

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
  let Q := P.nativeStressAtMark b p x hx imm (e ((cubicKernelCoordinatesEquiv _).symm v))
  sign * originalSquare (I := IM) (AtMark x).1 (cot u) Q.val

section Program

variable {q : Parameter} {a : ChartSpace} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)}
  {onto : Surjective (AtCompression q a ha imm)} {τ : (AtCompression q a ha imm).ker}
  {sign : ℝ} {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
  {F : RegularSignedGroupFamily (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign plane
    (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n}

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
  obtain ⟨A,smA,_,read,_⟩ :=
    P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite
  let value (w : Z) (j : G) := sign * coefficientPair C₀.ker (A w.1 (L.u j w) (L.u j w)) w.2
  have physical (w : Z) (hw : w∈K) (j : G) :
      value w j=P.movingSignedValue b q a ha w.1.1 w.1.2 (hx w hw) imm w.2 sign (L.u j w) := by
    let u := L.u j w
    let t := P.varyingStressEquiv b q a ha w.1.1 w.1.2 (hx w hw) imm (enc.symm w.2)
    have r := (read w.1.1 w.1.2 (hx w hw) u).2 u (enc.symm w.2)
    have pol := (actual w hw).1.2.1 t u u
    change sign * coefficientPair C₀.ker (A w.1 u u) w.2=sign * _
    rw [coefficientPair_apply]
    exact congrArg (fun v : ℝ => sign*v) (r.trans (pol.trans (HeldPencil.bilinear_diagonal _ _ _)))
  have sA : ContDiffOn ℝ ∞ (fun w : Z => A w.1) K :=
    smA.comp contDiffOn_fst (fun w hw => hx w hw)
  have signed (j : G) : ∃ c : ℝ,0<c ∧ ∀ w∈K,c≤value w j := by
    have su := ((L.smooth j).1).mono sub
    have sv : ContDiffOn ℝ ∞ (fun w => value w j) K :=
      contDiffOn_const.mul (((coefficientPair C₀.ker).contDiff.comp_contDiffOn
        ((sA.clm_apply su).clm_apply su)).clm_apply contDiffOn_snd)
    refine compact_positive_reading K compact _ sv.continuousOn ?_
    intro w hw
    rw [physical w hw j]
    exact ((actual w hw).1.2.2 j).2.2.1
  choose cS posS signFloor using signed
  obtain ⟨kS,hs,sLe⟩ := finite_reading_floor cS posS
  let left (w : Z) (i : G×Fin 96) := L.left i.1 w i.2
  have leftInd (w : Z) (hw : w∈K) : LinearIndependent ℝ (left w) := by
    let e := enc.symm.trans ((P.varyingStressEquiv b q a ha w.1.1 w.1.2 (hx w hw) imm).trans
      (P.nativeStressAtMark b w.1.1 w.1.2 (hx w hw) imm))
    exact LinearIndependent.of_comp e.toLinearMap (actual w hw).1.1
  obtain ⟨kL,hl,leftFloor⟩ := compact_synthesis_floor K compact left
    (fun i => ((L.smooth i.1).2.2 i.2).continuousOn.mono sub) leftInd
  obtain ⟨kW,hwk,weakFloor⟩ := compact_synthesis_floor K compact L.weakValues
    (fun i => ((contDiffOn_pi.mp L.smoothWeak) i).continuousOn.mono sub)
    (fun w hw => (actual w hw).2.1)
  have gram (j : G) : ∃ c : ℝ,0<c ∧ ∀ w∈K,∀ dual : Table →L[ℝ] ℝ,‖dual‖=1 →
      c≤∑ h,(dual (L.columns w j h))^2 := by
    refine compact_column_gram_floor K compact (fun w => L.columns w j) ?_ ?_
    · intro i
      exact ((contDiffOn_pi.mp ((contDiffOn_pi.mp L.smoothColumns) j)) i).continuousOn.mono sub
    · exact fun w hw => ((actual w hw).2.2.2.1 j).1
  choose cC posC gramFloor using gram
  obtain ⟨kC,hc,cLe⟩ := finite_reading_floor cC posC
  refine ⟨min (min kS kL) (min kW kC),lt_min (lt_min hs hl) (lt_min hwk hc),?_⟩
  intro w hw
  refine ⟨hx w hw,?_,?_,?_,?_⟩
  · intro j
    rw [←physical w hw j]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans ((sLe j).trans (signFloor j w hw))
  · exact fun v hv => ((min_le_left _ _).trans (min_le_right _ _)).trans (leftFloor w hw v hv)
  · exact fun v hv => ((min_le_right _ _).trans (min_le_left _ _)).trans (weakFloor w hw v hv)
  · exact fun j dual hdual => ((min_le_right _ _).trans (min_le_right _ _)).trans
        ((cLe j).trans (gramFloor j w hw dual hdual))

end Program

/-- All stresses in the open set can be lifted to the compact core of one
fixed program. Every point in that core satisfies the same four estimates. -/
def MaterialKernelPatch.movingSignedFloorPatch (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (y : Moving) (sign : ℝ) (O : Set Moving) (κ : ℝ) : Prop :=
  let C₀ := AtCompression q a ha imm
  let W₀ := Forms b P (MarkAt q a)
  let π := P.movingStressMarkMap b q a ha imm
  ∃ (onto : Surjective C₀) (τ : C₀.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
    finrank ℝ plane=n/9 ∧
    ∃ F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) (originalMaterialPivot pivot)
      (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n,
      ∃ program : P.RawSignedProgram b q a ha imm F,
        let c := ((q,a),cubicKernelCoordinatesEquiv _ τ)
        ∃ core : Set (Zraw C₀),IsCompact core ∧ c∈core ∧ core⊆program.region ∧
          π (⟨(q,a),ha⟩,c.2)=y ∧
          (∀ y'∈O,∃ w : P.rawSource × CubicKernelCoordinates C₀.ker,
            (w.1.val,w.2)∈core ∧ π w=y') ∧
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
  have forCore (j : s) := (localData j.val j.property).2.2
  choose chart patch a ha hit signedPatch using forCore
  have perCore (j : s) := MaterialKernelPatch.movingSignedPatch.uniform_floor b (patch j) width spray
    hf hflag hsite q (a j) (ha j) imm j.val.val sign (O j.val) (signedPatch j)
  choose price pos bound using perCore
  obtain ⟨κ,hκ,le⟩ := finite_reading_floor price pos
  refine ⟨κ,hκ,?_⟩
  intro η hη
  refine ⟨s,O,?_,cover⟩
  intro y hy
  let j : s := ⟨y,hy⟩
  exact ⟨(localData y hy).1,(localData y hy).2.1,chart j,patch j,a j,ha j,hit j,
    bound j η (hη.trans (le j))⟩

/-- The raw ball is chosen about the original elected rotation. Both
signs share its radius and the strict lower bound for all four tests. -/
theorem OriginalRegularSignedGroupRotation.moving_signed_floor_atlas_both
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (q : Parameter) (room : 17*96≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm q) :
    ∃ r κ : ℝ,0<r ∧ 0<κ ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      MovingSignedFloorAtlas b «D» raw z m ρ sf θ d ds ε δ C code g width.le radius B imm q sign r κ := by
  obtain ⟨r,pos,programs⟩ := OriginalRegularSignedGroupRotation.moving_signed_atlas_both b «D» raw z m ρ sf θ d ds
    ε δ C code g width radius B spray imm q room hf hflag hsite elected
  have price (sign : ℝ) (hs : sign=1 ∨ sign= -1) := MovingSignedAtlas.uniform_floor b «D» raw z m ρ sf θ d ds
    ε δ C code g width.le width radius B spray imm q sign r hf hflag hsite (programs sign hs)
  obtain ⟨k₁,h₁,p₁⟩ := price 1 (Or.inl rfl)
  obtain ⟨k₂,h₂,p₂⟩ := price (-1) (Or.inr rfl)
  refine ⟨r,min k₁ k₂,pos,lt_min h₁ h₂,?_⟩
  intro s hs
  rcases hs with rfl | rfl
  · exact p₁ _ (min_le_left _ _)
  · exact p₂ _ (min_le_right _ _)

#print axioms MaterialKernelPatch.RawSignedProgram.compact_floors
#print axioms OriginalRegularSignedGroupRotation.moving_signed_floor_atlas_both

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
