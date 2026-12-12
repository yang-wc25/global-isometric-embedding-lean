import CriticalEmbedding.Coefficients.NativeOriginalOrdinarySpectrum
import CriticalEmbedding.NewBatch01.ActualHosts.Projective
import CriticalEmbedding.NewBatch01.Continuation.ProjectivePencil

/-! Ambient ordinary charts for the angular pencil of a winning material
group. The direction variable ranges over the full normalized cotangent
hyperplane. Both angular labels in the mixed test are physical covectors. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

section Projective

variable {X Y K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]

/-- Include the radial coefficient explicitly, using the selected
direction as its section. The free variables are the full pivot kernel. -/
def originalAngularChart (piv : CubicWitnessPivot X ℝ) (u : X) (hu : piv.read u=1) :
    (ℝ×piv.read.ker) ≃L[ℝ] X :=
  let e : (ℝ×piv.read.ker) ≃ₗ[ℝ] X := {
    toFun := fun s => s.1 • u+(s.2:X)
    invFun := fun x => (piv.read x,⟨x-piv.read x • u,by simp [hu]⟩)
    left_inv := by
      rintro ⟨t,v⟩
      have hzero : piv.read (v:X)=0 := v.property
      apply Prod.ext
      · simp [hu,hzero]
      · apply Subtype.ext
        simp [hu,hzero]
    right_inv := by
      intro x
      change piv.read x • u + (x-piv.read x • u)=x
      abel
    map_add' := by
      rintro ⟨t,v⟩ ⟨t',v'⟩
      change (t+t') • u+((v+v':piv.read.ker):X)=(t • u+(v:X))+(t' • u+(v':X))
      simp only [add_smul,Submodule.coe_add]
      abel
    map_smul' := by
      rintro a ⟨t,v⟩
      change (a*t) • u+((a • v:piv.read.ker):X)=a • (t • u+(v:X))
      simp only [Submodule.coe_smul,smul_add,smul_smul] }
  e.toContinuousLinearEquiv

theorem originalAngularChart_affine (piv : CubicWitnessPivot X ℝ) (u : X) (hu : piv.read u=1)
    (x : piv.read.ker) : originalAngularChart piv u hu (1,x)=u+(x:X) := by
  change (1:ℝ) • u+(x:X)=_
  rw [one_smul]

variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance signedHostFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] K)

local notation "Coord" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "Op" => originalDirectionOperator W C
local notation "Display" r:arg d:arg => (RectPivotData (r-2) 2 2 × (Fin d → ℝ))

/-- A closed neighborhood in an analytic chart of the whole ordinary
sheet. The same finite list tests every normalized physical quadratic. -/
def OriginalOrdinaryJetAt {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (r : ℕ) (co : (ℝ×U) ≃L[ℝ] Y) (ordinary : Set U) (domain : Set U) (x : U) : Prop :=
  ∃ d : ℕ,∃ H : OpenPartialHomeomorph (Display r d) ordinary,∃ z : Display r d,∃ rad : ℝ,
    ∃ menu : Finset (ℕ×Display r d),∃ order : ℕ,∃ price : ℝ,
      finrank ℝ (Display r d)+5=finrank ℝ Y ∧ 0<rad ∧ z∈H.source ∧ (H z).val=x ∧
      IsCompact (Metric.closedBall z rad) ∧ Metric.closedBall z rad⊆H.source ∧
      (∀ t∈Metric.closedBall z rad,(H t).val∈domain) ∧
      AnalyticOnNhd ℝ (fun t => (H t).val) H.source ∧ 0<price ∧
      ∀ Q : QuadraticForm ℝ Y,homogeneousCoefficientNorm (Q.comp co.toLinearMap)=1 →
        ∀ t∈Metric.closedBall z rad,∃ m∈menu,m.1≤order ∧
          price < |iteratedFDeriv ℝ m.1 (fun v => Q (co (1,(H v).val))) t (fun _ => m.2)|

private theorem ordinary_two_quadratic_tests {P : Type*} [TopologicalSpace P]
    (co : P → Y) (O : Set P)
    (singles : ∀ G : Set P,IsOpen G → (G∩O).Nonempty → ∀ Q : QuadraticForm ℝ Y,Q≠0 →
      ∃ p∈G∩O,Q (co p)≠0)
    (G G' : Set P) (g : IsOpen G) (g' : IsOpen G') (hit : (G∩O).Nonempty) (hit' : (G'∩O).Nonempty)
    (B : QuadraticMap ℝ Y (QuadraticForm ℝ Y)) (nz : B≠0) :
    ∃ p∈G∩O,∃ p'∈G'∩O,B (co p) (co p')≠0 := by
  obtain ⟨x,hx⟩ : ∃ x,B x≠0 := by
    by_contra! h
    exact nz (DFunLike.ext _ _ h)
  obtain ⟨y,hy⟩ : ∃ y,B x y≠0 := by
    by_contra! h
    exact hx (DFunLike.ext _ _ h)
  let ev : QuadraticForm ℝ Y →ₗ[ℝ] ℝ := {
    toFun := fun Q => Q y
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have neQ : ev.compQuadraticMap B≠0 := fun hz => hy (DFunLike.congr_fun hz x)
  obtain ⟨p,pm,pv⟩ := singles G g hit _ neQ
  have neB : B (co p)≠0 := fun hz => pv (DFunLike.congr_fun hz y)
  obtain ⟨p',pm',pv'⟩ := singles G' g' hit' _ neB
  exact ⟨p,pm,p',pm',pv'⟩

/-- Start with any genuine surjective Schur normal on a permitted
variation subspace. The high and ordinary nullities, the two tests and
the finite jet list refer to the entire original pencil. -/
theorem original_quadratic_host (piv : CubicWitnessPivot X ℝ) (u : X) (hu : piv.read u=1)
    (co : X ≃L[ℝ] Y) (plane : Submodule ℝ X)
    (square : finrank ℝ C.ker=finrank ℝ X) {r : ℕ} (hr : 4≤r)
    (rank : finrank ℝ (rightAt W C u)=r) (onto : Surjective (intrinsicTerminalSchur W plane C u))
    (guard : Set piv.read.ker) (opGuard : IsOpen guard) (center : 0∈guard) :
    let chart := (originalAngularChart piv u hu).trans co
    let ordinary := {p : piv.read.ker | finrank ℝ (rightAt W C (u+(p:X)))=2}
    ∃ U : Set piv.read.ker,IsOpen U ∧ 0∈U ∧ U⊆guard ∧ (0:piv.read.ker)∈closure (U∩ordinary) ∧
      (∀ x∈U∩ordinary,OriginalOrdinaryJetAt r chart ordinary U x) ∧
      (∀ O : Set piv.read.ker,IsOpen O → (O∩(U∩ordinary)).Nonempty →
        ∀ Q : QuadraticForm ℝ Y,Q≠0 → ∃ p∈O∩(U∩ordinary),Q (chart (1,p))≠0) ∧
      ∀ O O' : Set piv.read.ker,IsOpen O → IsOpen O' →
        (O∩(U∩ordinary)).Nonempty → (O'∩(U∩ordinary)).Nonempty →
        ∀ B : QuadraticMap ℝ Y (QuadraticForm ℝ Y),B≠0 →
          ∃ p∈O∩(U∩ordinary),∃ p'∈O'∩(U∩ordinary),B (chart (1,p)) (chart (1,p'))≠0 := by
  classical
  intro chart ordinary
  let L : Y →L[ℝ] X →L[ℝ] Coord := (Op).comp co.symm.toContinuousLinearMap
  have pull (p : piv.read.ker) : L (chart (1,p))=Op (u+(p:X)) := by
    change Op (co.symm (co (originalAngularChart piv u hu (1,p))))=_
    rw [co.symm_apply_apply,originalAngularChart_affine]
  have radial : L (chart (1,0))=Op u := by simpa only [Submodule.coe_zero,add_zero] using pull 0
  have rk (p : piv.read.ker) : (L (chart (1,p))).ker=rightAt W C (u+(p:X)) := by
    rw [pull,originalDirectionOperator_ker]
  have sr : finrank ℝ X=finrank ℝ Coord :=
    square.symm.trans (Subspace.dual_finrank_eq.symm.trans (cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)).finrank_eq)
  have hcor : finrank ℝ (L (chart (1,0))).ker=r := by rw [radial,originalDirectionOperator_ker,rank]
  have hN : Surjective ((rankQNormalBlock (L (chart (1,0)))).comp L) := by
    rw [radial]
    have restrict := (original_schur_normal_onto_iff W C square plane u).mpr onto
    intro t
    obtain ⟨w,hw⟩ := restrict t
    refine ⟨co (w:X),?_⟩
    change rankQNormalBlock (Op u) (Op (co.symm (co (w:X))))=t
    rw [co.symm_apply_apply]
    exact hw
  obtain ⟨d,J,oJ,zJ,dim,acc,jets⟩ := exists_homogeneous_pencil_host_jet_floor hr L chart sr hcor hN
  obtain ⟨V,oV,zV,tests⟩ := ordinary_test_of_homogeneous_square_pencil hr L chart sr hcor hN
  let U := (J∩V)∩guard
  have oU : IsOpen U := (oJ.inter oV).inter opGuard
  have zU : (0:piv.read.ker)∈U := ⟨⟨zJ,zV⟩,center⟩
  let old := {p : piv.read.ker | finrank ℝ (L (chart (1,p))).ker=2}
  have sets : old=ordinary := by ext p; change finrank ℝ (L (chart (1,p))).ker=2 ↔ _; rw [rk]
  change (0:piv.read.ker)∈closure old at acc
  have hitO : (0:piv.read.ker)∈closure (U∩ordinary) := by
    rw [sets,mem_closure_iff] at acc
    rw [mem_closure_iff]
    intro O hO h₀
    obtain ⟨p,⟨hp,inU⟩,ord⟩ := acc (O∩U) (hO.inter oU) ⟨h₀,zU⟩
    exact ⟨p,hp,inU,ord⟩
  have single (O : Set piv.read.ker) (oO : IsOpen O) (hit : (O∩(U∩ordinary)).Nonempty)
      (Q : QuadraticForm ℝ Y) (nz : Q≠0) : ∃ p∈O∩(U∩ordinary),Q (chart (1,p))≠0 := by
    obtain ⟨x,hx,hU,ord⟩ := hit
    have oldx : x∈old := sets.symm ▸ ord
    obtain ⟨p,hp,ordinaryP,nonzero⟩ := tests (O∩U) (oO.inter oU) ⟨x,⟨⟨hx,hU⟩,hU.1.2⟩,oldx⟩ Q nz
    exact ⟨p,⟨hp.1.1,hp.1.2,sets ▸ (show p∈old from ordinaryP)⟩,nonzero⟩
  refine ⟨U,oU,zU,fun _ h => h.2,hitO,?_,single,ordinary_two_quadratic_tests (fun p => chart (1,p)) _ single⟩
  intro x hx
  have oldx : x∈old := sets.symm ▸ hx.2
  obtain ⟨H,z,rad,menu,N,c,hrad,hz,atx,_,sub,_,regular,cp,floors⟩ := jets x hx.1.1.1 oldx
  let F := H.transHomeomorph (Homeomorph.setCongr sets)
  have atx' : (F z).val=x := atx
  have nearU := (continuous_subtype_val.continuousAt.comp (F.continuousAt hz)).eventually
    (oU.mem_nhds (atx'.symm ▸ hx.1))
  obtain ⟨η,hη,neighborhood⟩ := Metric.mem_nhds_iff.mp nearU
  let rad' := min rad η/2
  have pos : 0<rad' := half_pos (lt_min hrad hη)
  have smaller : rad'≤rad := (half_le_self (lt_min hrad hη).le).trans (min_le_left _ _)
  have strict : rad'<η := (half_lt_self (lt_min hrad hη)).trans_le (min_le_right _ _)
  have into := Metric.closedBall_subset_closedBall (x := z) smaller
  exact ⟨d,F,z,rad',menu,N,c,dim,pos,hz,atx',isCompact_closedBall z _,into.trans sub,
    fun t ht => neighborhood (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp ht).trans_lt strict)),
    regular,cp,fun Q hQ t ht => floors Q hQ t (into ht)⟩

end Projective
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

private theorem mappedPolarCriterion {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y)
    (R : Submodule ℝ X) (criterion : Y → Prop)
    (reads : ∀ v, v ∈ R ↔ criterion (e v)) :
    ∀ y, y ∈ R.map e.toLinearMap ↔ criterion y := by
  intro y
  obtain ⟨v,rfl⟩ := e.surjective y
  refine Iff.trans ?_ (reads v)
  constructor
  · rintro ⟨w,hw,h⟩
    exact e.injective h ▸ hw
  · exact fun hv => ⟨v,hv,rfl⟩

set_option maxRecDepth 8192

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
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "ProbeCoordinates" => (Probe «D».atlas → ℝ)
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
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => (Hold (sprayMark ord v)).ker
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
local notation "Velocities" P:arg => (Label → Nrm (μ (P).center.2).1.1)
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => ((P).compression (P).center)
local notation "ModelKer" P:arg => (BaseOp P).ker
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (s).1)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

local notation "Moving" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation "AtMark" t:arg => sprayMark ord (μ t)




open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation "W_at" w:arg => Forms b P (mark₀ w)
local notation "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}


local notation "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker)
local notation "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation "Native" w:arg hx:arg => P.nativeStressAtMark b (w).1.1 (w).1.2 hx imm
local notation "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)



local notation "TrueCov" w:arg => (TangentSpace IM (μ (w).1.2).1.1 →L[ℝ] ℝ)

/-- The measured high direction supplies the centered homogeneous chart.
Every point of the open ordinary sheet has the paid finite jet menu for
quadratics on the actual cotangent space at this mark. -/
def MaterialKernelPatch.RawSignedProgram.originalHostAt
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hx : w.1∈P.rawSource) (j : G) : Prop :=
  let W' := W_at w
  let C' := C_at w hx
  let k := k₀ w
  let u := L.u j w
  let cot := (Cot w hx).toContinuousLinearEquiv
  let τ' := (Native w hx) ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),
    let chart := (originalAngularChart pivot u gauge).trans cot
    let ang (x : pivot.read.ker) := chart (1,x)
    let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt W' C' (u+(x:Cov)))=2}
    IsOpen U ∧ 0∈U ∧ (0:pivot.read.ker)∈closure (U∩ordinary) ∧
      finrank ℝ (TrueCov w)=n ∧
      (∀ x∈U,0<sign*originalSquare (I := IM) k.1 (ang x) τ'.val) ∧
      (∀ x∈U∩ordinary,
        let actual := (rightAt W' C' (u+(x:Cov))).map cot.toLinearMap
        finrank ℝ actual=2 ∧
        (∀ η,η∈actual ↔ ∀ Q : K,originalPolarRow k.1 (ang x) η Q.val=0) ∧
        OriginalOrdinaryJetAt 96 chart ordinary U x) ∧
      (∀ O : Set pivot.read.ker,IsOpen O → (O∩(U∩ordinary)).Nonempty →
        ∀ Q : QuadraticForm ℝ (TrueCov w),Q≠0 → ∃ x∈O∩(U∩ordinary),Q (ang x)≠0) ∧
      ∀ O O' : Set pivot.read.ker,IsOpen O → IsOpen O' →
        (O∩(U∩ordinary)).Nonempty → (O'∩(U∩ordinary)).Nonempty →
        ∀ B : QuadraticMap ℝ (TrueCov w) (QuadraticForm ℝ (TrueCov w)),B≠0 →
          ∃ x∈O∩(U∩ordinary),∃ x'∈O'∩(U∩ordinary),B (ang x) (ang x')≠0

theorem MaterialKernelPatch.RawSignedProgram.original_host_of_schur
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource)
    (j : G) (sur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w))) :
    L.originalHostAt w hx j := by
  let W' := W_at w
  let C' := C_at w hx
  let k := k₀ w
  let u := L.u j w
  let cot := (Cot w hx).toContinuousLinearEquiv
  let e := AtStress w hx
  let native := Native w hx
  let τ' := e ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  obtain ⟨_,gauge,positive,rank,_,_,_⟩ := (L.physical w hw).choose_spec.1.2.2 j
  have square₀ := RegularSignedGroupFamily.square_at_group (W := Forms b P (MarkAt q a)) (C := C₀) F j
  have square : finrank ℝ C'.ker=finrank ℝ Cov := e.finrank_eq.symm.trans square₀
  let chart := (originalAngularChart pivot u gauge).trans cot
  let shift : pivot.read.ker → Cov := fun x => u+(x:Cov)
  let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt W' C' (shift x))=2}
  let guard := {x : pivot.read.ker | 0<sign*kernelForm W' C' τ' (shift x) (shift x)}
  have hsign (x : Cov) : 0<sign*kernelForm W' C' τ' x x ↔
      0<sign*originalSquare (I := IM) k.1 (cot x) (native τ').val := by
    have eq := (P.compression_pencil_reads b w.1.1 (mark₀ w) hx imm).choose_spec.2.2 (native τ') x sign
    change 0<sign*kernelForm W' C' (native.symm (native τ')) x x ↔ _ at eq
    rwa [native.symm_apply_apply] at eq
  have hguard : IsOpen guard := by
    let Bf := kernelForm W' C' τ'
    let M : Cov →L[ℝ] Cov →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
      toFun := fun x => (Bf x).toContinuousLinearMap
      map_add' := fun x y => by ext v; exact DFunLike.congr_fun (map_add Bf x y) v
      map_smul' := fun r x => by ext v; exact DFunLike.congr_fun (map_smul Bf r x) v }
    have sh : Continuous shift := continuous_const.add pivot.read.ker.subtypeL.continuous
    exact isOpen_Ioi.preimage (continuous_const.mul ((M.continuous.comp sh).clm_apply sh))
  have zero : 0∈guard := by
    change 0<sign*kernelForm W' C' τ' (u+((0:pivot.read.ker):Cov)) (u+((0:pivot.read.ker):Cov))
    simpa only [Submodule.coe_zero,add_zero] using (hsign u).mpr positive
  obtain ⟨U,oU,zU,inside,acc,jets,single,pair⟩ :=
    original_quadratic_host W' C' pivot u gauge cot Tang square (by decide : 4≤96) rank sur guard hguard zero
  have chartValue (x : pivot.read.ker) : chart (1,x)=cot (shift x) :=
    congrArg cot (originalAngularChart_affine pivot u gauge x)
  refine ⟨gauge,U,oU,zU,acc,originalCotangent_finrank (I := IM) b k.1,?_,?_,single,pair⟩
  · intro x hx'
    change 0<sign*originalSquare (I := IM) k.1 (chart (1,x)) (native τ').val
    rw [chartValue]
    exact (hsign _).mp (inside hx')
  · intro x hx'
    let R := rightAt W' C' (shift x)
    have rankTwo : finrank ℝ R=2 := hx'.2
    refine ⟨(R.equivMapOfInjective cot.toLinearMap cot.injective).finrank_eq.symm.trans rankTwo,?_,jets x hx'⟩
    refine mappedPolarCriterion cot R (fun η => ∀ Q : K,originalPolarRow k.1 (chart (1,x)) η Q.val=0) ?_
    intro v
    rw [chartValue]
    exact (P.compression_pencil_reads b w.1.1 (mark₀ w) hx imm).choose_spec.2.1 (shift x) v

end Program
end MaterialPatchProofs

#print axioms originalAngularChart_affine
#print axioms original_quadratic_host
#print axioms MaterialKernelPatch.RawSignedProgram.original_host_of_schur

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
