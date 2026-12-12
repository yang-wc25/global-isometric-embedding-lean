import CriticalEmbedding.Coefficients.NativeFullGroupNeighborhood

/-! Quantitative lower bounds on compact subsets of the elected material
and stress charts. Both the physical probe readings and the masked cubic
columns retain their original coordinate functions. -/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module
open scoped Classical BigOperators ContDiff Topology

section Floors

variable {Z V I : Type*} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]

theorem compact_positive_reading {Z : Type*} [TopologicalSpace Z] (K : Set Z)
    (compact : IsCompact K) (f : Z → ℝ) (cont : ContinuousOn f K) (pos : ∀ z∈K,0<f z) :
    ∃ c : ℝ,0<c ∧ ∀ z∈K,c≤f z := by
  by_cases inhabited : K.Nonempty
  · obtain ⟨x,hx,minimum⟩ := compact.exists_isMinOn inhabited cont
    exact ⟨f x,pos x hx,fun _ hy => minimum hy⟩
  · exact ⟨1,zero_lt_one,fun x hx => (inhabited ⟨x,hx⟩).elim⟩

theorem finite_reading_floor (p : I → ℝ) (hp : ∀ i,0<p i) :
    ∃ κ : ℝ,0<κ ∧ ∀ i,κ≤p i := by
  classical
  have each (s : Finset I) : ∃ κ : ℝ,0<κ ∧ ∀ i∈s,κ≤p i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨κ,hκ,h⟩ := ih
      refine ⟨min (p i) κ,lt_min (hp i) hκ,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | old
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (h j old)
  obtain ⟨κ,hκ,low⟩ := each Finset.univ
  exact ⟨κ,hκ,fun i => low i (Finset.mem_univ i)⟩

/-- The same lower singular value applies throughout the compact material
set, also when families are supplied in a fixed, nonorthonormal chart. -/
theorem compact_synthesis_floor (K : Set Z) (compact : IsCompact K) (row : Z → I → V)
    (cont : ∀ i,ContinuousOn (fun z => row z i) K)
    (ind : ∀ z∈K,LinearIndependent ℝ (row z)) :
    ∃ κ : ℝ,0<κ ∧ ∀ z∈K,∀ t : I → ℝ,‖t‖=1 → κ≤‖∑ i,t i • row z i‖ := by
  let sphere := Metric.sphere (0:I → ℝ) 1
  let value (p : Z×(I → ℝ)) := ‖∑ i,p.2 i • row p.1 i‖
  have compact' : IsCompact (K ×ˢ sphere) := compact.prod (isCompact_sphere _ _)
  have term (i : I) : ContinuousOn (fun p : Z×(I → ℝ) => p.2 i • row p.1 i) (K ×ˢ sphere) := by
    have coord : Continuous (fun p : Z×(I → ℝ) => p.2 i) := (continuous_apply i).comp continuous_snd
    exact coord.continuousOn.smul ((cont i).comp continuous_fst.continuousOn (fun _ h => h.1))
  have c : ContinuousOn value (K ×ˢ sphere) :=
    (continuousOn_finsetSum _ fun i _ => term i).norm
  have pos (p : Z×(I → ℝ)) (hp : p∈K ×ˢ sphere) : 0<value p := by
    apply norm_pos_iff.mpr
    intro zero
    have eq : p.2=0 := funext ((Fintype.linearIndependent_iff.mp (ind p.1 hp.1)) p.2 zero)
    have unit : ‖p.2‖=1 := by simpa only [sphere,Metric.mem_sphere,dist_zero_right] using hp.2
    rw [eq,norm_zero] at unit
    exact zero_ne_one unit
  obtain ⟨κ,hκ,estimate⟩ := compact_positive_reading _ compact' value c pos
  exact ⟨κ,hκ,fun z hz t ht => estimate (z,t) ⟨hz,by simpa only [sphere,Metric.mem_sphere,dist_zero_right] using ht⟩⟩

/-- The smallest eigenvalue of the masked column Gram is bounded below
on the unit dual sphere. A zero mask contributes its literal zero. -/
theorem compact_column_gram_floor [FiniteDimensional ℝ V]
    (K : Set Z) (compact : IsCompact K) (col : Z → I → V) (cont : ∀ i,ContinuousOn (fun z => col z i) K)
    (span : ∀ z∈K,Submodule.span ℝ (range (col z))=⊤) :
    ∃ κ : ℝ,0<κ ∧ ∀ z∈K,∀ χ : V →L[ℝ] ℝ,‖χ‖=1 → κ≤∑ i,(χ (col z i))^2 := by
  let S := Metric.sphere (0 : V →L[ℝ] ℝ) 1
  let W := K ×ˢ S
  let value (p : Z×(V →L[ℝ] ℝ)) := ∑ i,(p.2 (col p.1 i))^2
  have term (i : I) : ContinuousOn (fun p : Z×(V →L[ℝ] ℝ) => (p.2 (col p.1 i))^2) W := by
    have coord : ContinuousOn (fun p : Z×(V →L[ℝ] ℝ) => p.2) W := continuous_snd.continuousOn
    exact (coord.clm_apply ((cont i).comp continuous_fst.continuousOn (fun _ h => h.1))).pow 2
  have c : ContinuousOn value W := continuousOn_finsetSum _ fun i _ => term i
  have pos (p : Z×(V →L[ℝ] ℝ)) (hp : p∈W) : 0<value p := by
    refine lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_
    intro zero
    change 0 = value p at zero
    have each (i : I) : p.2 (col p.1 i)=0 := by
      have le : (p.2 (col p.1 i))^2≤value p :=
        Finset.single_le_sum (s := Finset.univ) (f := fun j => (p.2 (col p.1 j))^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (le.trans (le_of_eq zero.symm)) (sq_nonneg _))
    have all : Submodule.span ℝ (range (col p.1))≤p.2.ker :=
      Submodule.span_le.mpr (by
        rintro _ ⟨i,rfl⟩
        exact each i)
    rw [span p.1 hp.1] at all
    have gone : p.2=0 := ContinuousLinearMap.ext fun v => all (show v∈(⊤ : Submodule ℝ V) from trivial)
    have unit : ‖p.2‖=1 := by simpa only [S,Metric.mem_sphere,dist_zero_right] using hp.2
    rw [gone,norm_zero] at unit
    exact zero_ne_one unit
  obtain ⟨κ,hκ,estimate⟩ := compact_positive_reading W (compact.prod (isCompact_sphere _ _)) value c pos
  exact ⟨κ,hκ,fun z hz χ hχ => estimate (z,χ) ⟨hz,by simpa only [S,Metric.mem_sphere,dist_zero_right] using hχ⟩⟩

private theorem compact_joint_floor {G A B : Type*} [Fintype G] [FiniteDimensional ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (K : Set Z) (compact : IsCompact K)
    (val : Z → G → ℝ) (left : Z → G×Fin 96 → A) (weak : Z → G×Fin 2 → B) (col : Z → G → I → V)
    (cv : ∀ j,ContinuousOn (fun w => val w j) K) (pos : ∀ w∈K,∀ j,0<val w j)
    (cl : ∀ i,ContinuousOn (fun w => left w i) K) (li : ∀ w∈K,LinearIndependent ℝ (left w))
    (cw : ∀ i,ContinuousOn (fun w => weak w i) K) (wi : ∀ w∈K,LinearIndependent ℝ (weak w))
    (cc : ∀ j h,ContinuousOn (fun w => col w j h) K)
    (span : ∀ w∈K,∀ j,Submodule.span ℝ (range (col w j))=⊤) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,
      (∀ j,κ≤val w j) ∧
      (∀ t : G×Fin 96 → ℝ,‖t‖=1 → κ≤‖∑ i,t i • left w i‖) ∧
      (∀ t : G×Fin 2 → ℝ,‖t‖=1 → κ≤‖∑ i,t i • weak w i‖) ∧
      (∀ j,∀ χ : V →L[ℝ] ℝ,‖χ‖=1 → κ≤∑ h,(χ (col w j h))^2) := by
  have signed (j : G) := compact_positive_reading K compact (fun w => val w j)
    (cv j) (fun w hw => pos w hw j)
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

end Floors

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
end
attribute [local instance] oldNorm oldSpace oldFinite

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

private local instance fullNeighborhoodFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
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

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

/-- The signed physical quadratic value, evaluated on the transported
tested stress. The encoded stress is converted back into the material
fiber at the point where the sign is read. -/
def MaterialKernelPatch.signedRoomValue (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (t : CubicKernelCoordinates (AtCompression q a ha imm).ker) (s : ℝ) (u : Cov) : ℝ :=
  let mark := MarkAt q x
  let cot := P.cotangentReindex mark (P.within_support (materialRawDecode (n := n) q,x) hx)
  let tensor := P.nativeStressAtMark b q x hx imm
    (P.stress_between_marks b q a ha x hx imm ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm t))
  s * originalSquare (I := IM) (sprayMark ord (μ x)).1 (cot u) tensor.val

private theorem MaterialKernelPatch.fixed_reading_independent
    (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {J : Type*} (u : J → Cov) (v : J → Cov)
    (onto : Surjective (AtCompression q x hx imm))
    (right : ∀ i,v i∈rightAt (Forms b P (MarkAt q x)) (AtCompression q x hx imm) (u i))
    (ind : LinearIndependent ℝ (fun i => P.physicalWeakReading b q (MarkAt q x)
      (P.within_support (materialRawDecode (n := n) q,x) hx) imm onto (u i) ⟨v i,right i⟩)) :
    LinearIndependent ℝ (fun i => P.weakBasisValues b q x (u i) (v i)) := by
  let s := MarkAt q x
  let hs := P.within_support (materialRawDecode (n := n) q,x) hx
  let C' := AtCompression q x hx imm
  let Y := Forms b P s
  let read := fun i => weakReading Y C' onto (u i) ⟨v i,right i⟩
  have h : LinearIndependent ℝ read :=
    LinearIndependent.of_comp (P.normalCoord s imm).toLinearMap.dualMap ind
  let f₀ := P.formEquiv b s hs
  let obs := weakBasisRead (finBasis ℝ P.domain) (C'.comp f₀.toLinearMap)
  have hi := h.map' obs (LinearMap.ker_eq_bot.mpr (weakBasisRead_injective _ _ (onto.comp f₀.surjective)))
  have eq : (obs ∘ read) = (fun i => P.weakBasisValues b q x (u i) (v i)) :=
    funext fun i => P.weakBasisValues_read b q x hx imm onto (u i) ⟨v i,right i⟩
  exact (congrArg (fun v => LinearIndependent ℝ v) eq).mp hi

/-- All physically calibrated quantitative tests at one point of the
same window. The left and weak tests use the complete fixed array of
coordinates, while the cubic test retains every label. -/
def MaterialKernelPatch.groupChartFloor (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (t : CubicKernelCoordinates (AtCompression q a ha imm).ker) (s κ : ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (col : G → Label → Table) : Prop :=
  (∀ j,κ≤P.signedRoomValue b q a ha x hx imm t s (u j)) ∧
  (∀ v : G×Fin 96 → ℝ,‖v‖=1 → κ≤‖∑ i,v i • l i.1 i.2‖) ∧
  (∀ v : G×Fin 2 → ℝ,‖v‖=1 → κ≤‖∑ i,v i • P.weakBasisValues b q x (u i.1) (r i.1 i.2)‖) ∧
  (∀ j,∀ χ : Table →L[ℝ] ℝ,‖χ‖=1 → κ≤∑ h,(χ (col j h))^2)

/-- The same continued physical groups on the original chart have one
strict margin on every compact subset. All price statements use the
same directions, left bases, weak readings, and masked cubic columns. -/
theorem MaterialKernelPatch.compact_full_group_floors
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf j))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let Z := ChartSpace×CubicKernelCoordinates C₀.ker
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily (Forms b P (MarkAt q a)) C₀ onto τ sign plane
        (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n),
      ∃ (V : Set Z) (u : G → Z → Cov) (r : G → Z → Fin 2 → Cov)
        (l : G → Z → Fin 96 → CubicKernelCoordinates C₀.ker) (col : Z → G → Label → Table),
        IsOpen V ∧ (a,cubicKernelCoordinatesEquiv C₀.ker τ)∈V ∧
        (∀ j,let c := (a,cubicKernelCoordinatesEquiv C₀.ker τ)
          u j c=(F.mark j).u ∧ (∀ i,r j c i=((F.mark j).rightPair i).val) ∧
            ∀ i,l j c i=cubicKernelCoordinatesEquiv C₀.ker ((F.mark j).leftVector i)) ∧
        (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
          (∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
          (∀ i,ContDiffOn ℝ ∞ (fun w => P.weakBasisValues b q w.1 (u j w) (r j w i)) V) ∧
          ∀ h,ContDiffOn ℝ ∞ (fun w => col w j h) V) ∧
        (∀ w∈V,∃ hx : (q,w.1)∈P.rawSource,
          P.fullGroupAt b q a ha w.1 hx imm w.2 sign plane pivot (fun j => u j w) (fun j => r j w)
            (fun j => l j w) (col w)) ∧
        ∀ K : Set Z,IsCompact K → K⊆V → ∃ κ : ℝ,0<κ ∧ ∀ w (hw:w∈K),∃ hx : (q,w.1)∈P.rawSource,
          P.groupChartFloor b q a ha w.1 hx imm w.2 sign κ (fun j => u j w) (fun j => r j w)
            (fun j => l j w) (col w) := by
  intro C₀ Z onto τ sign plane pivot F
  obtain ⟨V,u,r,l,col,op,center,initial,sm,«on»⟩ :=
    P.full_group_neighborhood b room q a ha imm hf hflag hsite onto τ sign plane pivot F
  refine ⟨V,u,r,l,col,op,center,initial,sm,«on»,?_⟩
  intro K compact sub
  let inc := P.signedMarkInput q
  obtain ⟨A,sA,_,eval⟩ := P.augmented_direction_family b (inc a) (P.signedMarkInput_in q a ha) imm hf hflag hsite
  let all (w : Z) (hw : w∈K) := «on» w (sub hw)
  let hx (w : Z) (hw : w∈K) := (all w hw).choose
  have actual (w : Z) (hw : w∈K) := (all w hw).choose_spec
  let co := cubicKernelCoordinatesEquiv C₀.ker
  let val (w : Z) (j : G) := sign * coefficientPair C₀.ker (A (inc w.1) (u j w) (u j w)) w.2
  have same (w : Z) (hw : w∈K) (j : G) :
      val w j=P.signedRoomValue b q a ha w.1 (hx w hw) imm w.2 sign (u j w) := by
    let h := hx w hw
    let s := MarkAt q w.1
    let tested := P.stress_between_marks b q a ha w.1 h imm (co.symm w.2)
    have value := (eval (inc w.1) (P.signedMarkInput_in q w.1 h) (u j w)).2 (u j w) (co.symm w.2)
    have real := (actual w hw).2.1 tested (u j w) (u j w)
    change sign * coefficientPair C₀.ker (A (inc w.1) (u j w) (u j w)) w.2=sign*_
    rw [coefficientPair_apply]
    exact congrArg (fun z : ℝ => sign*z) (value.trans (real.trans (HeldPencil.bilinear_diagonal _ _ _)))
  have mapInc : ContDiff ℝ ∞ inc :=
    (contDiff_const.prodMk contDiff_const).prodMk (contDiff_id.prodMk contDiff_const)
  have rawSm : ContDiffOn ℝ ∞ (fun w : Z => A (inc w.1)) K :=
    sA.comp (mapInc.comp contDiff_fst).contDiffOn (fun w h => P.signedMarkInput_in q w.1 (hx w h))
  have valSm (j : G) : ContDiffOn ℝ ∞ (fun w => val w j) K := by
    have d := ((sm j).1).mono sub
    exact contDiffOn_const.mul (((coefficientPair C₀.ker).contDiff.comp_contDiffOn
      ((rawSm.clm_apply d).clm_apply d)).clm_apply contDiffOn_snd)
  have positive (w : Z) (hw : w∈K) (j : G) : 0<val w j := by
    rw [same w hw j]
    exact ((actual w hw).2.2.1 j).2.2.1
  let left (w : Z) (i : G×Fin 96) := l i.1 w i.2
  have leftI (w : Z) (hw : w∈K) : LinearIndependent ℝ (left w) := by
    let e := co.symm.trans ((P.stress_between_marks b q a ha w.1 (hx w hw) imm).trans
      (P.nativeStressAtMark b q w.1 (hx w hw) imm))
    exact LinearIndependent.of_comp e.toLinearMap (actual w hw).1
  let weak (w : Z) (i : G×Fin 2) := P.weakBasisValues b q w.1 (u i.1 w) (r i.1 w i.2)
  have weakI (w : Z) (hw : w∈K) : LinearIndependent ℝ (weak w) := by
    obtain ⟨sur,right,ind,_,_,_⟩ := (actual w hw).2.2.2
    exact P.fixed_reading_independent b q w.1 (hx w hw) imm
      (fun i : G×Fin 2 => u i.1 w) (fun i => r i.1 w i.2) sur (fun i => right i.1 i.2) ind
  have span (w : Z) (hw : w∈K) (j : G) : Submodule.span ℝ (range (col w j))=⊤ := by
    obtain ⟨_,_,_,_,_,columns⟩ := (actual w hw).2.2.2
    exact (columns j).1
  obtain ⟨κ,hκ,low⟩ := compact_joint_floor K compact val left weak col
    (fun j => (valSm j).continuousOn) positive
    (fun i => ((sm i.1).2.2.1 i.2).continuousOn.mono sub) leftI
    (fun i => ((sm i.1).2.2.2.1 i.2).continuousOn.mono sub) weakI
    (fun j h => ((sm j).2.2.2.2 h).continuousOn.mono sub) span
  refine ⟨κ,hκ,?_⟩
  intro w hw
  exact ⟨hx w hw,fun j => ((low w hw).1 j).trans (le_of_eq (same w hw j)),(low w hw).2⟩

end MaterialPatchProofs

#print axioms compact_positive_reading
#print axioms finite_reading_floor
#print axioms compact_synthesis_floor
#print axioms compact_column_gram_floor
#print axioms MaterialKernelPatch.signedRoomValue
#print axioms MaterialKernelPatch.groupChartFloor
#print axioms MaterialKernelPatch.compact_full_group_floors

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
