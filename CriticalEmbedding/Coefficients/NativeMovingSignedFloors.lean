import CriticalEmbedding.Coefficients.NativeMovingCompactFloor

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

private theorem movingFloorFinite {I : Type*} [Fintype I] (test : I → ℝ → Prop)
    (each : ∀ i,∃ κ : ℝ,0 < κ ∧ ∀ η ≤ κ,test i η) :
    ∃ κ : ℝ,0 < κ ∧ ∀ η ≤ κ,∀ i,test i η := by
  choose value pos bound using each
  obtain ⟨κ,hκ,le⟩ := finite_reading_floor value pos
  exact ⟨κ,hκ,fun η hη i => bound i η (hη.trans (le i))⟩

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

set_option maxHeartbeats 2600000 in
theorem MaterialKernelPatch.movingSignedPatch.uniform_floor
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (y : Moving) (sign : ℝ) (O : Set Moving) (data : P.movingSignedPatch b q a ha imm y sign O) :
    ∃ κ : ℝ,0<κ ∧ ∀ η≤κ,P.movingSignedFloorPatch b q a ha imm y sign O η := by
  obtain ⟨onto,τ,plane,pivot,dim,F,program,core,compact,center,sub,hit,lifts⟩ := data
  have floors := program.compact_floors width spray hf hflag hsite core compact sub
  refine ⟨floors.choose,floors.choose_spec.1,
    fun η hη => ⟨onto,τ,plane,pivot,dim,F,program,core,compact,center,sub,hit,lifts,?_⟩⟩
  intro w hw
  have onCore := floors.choose_spec.2 w hw
  exact ⟨onCore.choose,program.floorAt_mono hη onCore.choose_spec⟩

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

set_option maxHeartbeats 2500000 in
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

#print axioms MaterialKernelPatch.movingSignedFloorPatch
#print axioms MaterialKernelPatch.movingSignedPatch.uniform_floor
#print axioms MovingSignedFloorAtlas
#print axioms MovingSignedAtlas.uniform_floor
#print axioms OriginalRegularSignedGroupRotation.moving_signed_floor_atlas_both

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
