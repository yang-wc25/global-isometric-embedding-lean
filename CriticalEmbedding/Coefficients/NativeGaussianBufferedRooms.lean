import CriticalEmbedding.Coefficients.NativeGaussianRoomCover
import CriticalEmbedding.Coefficients.NativeFiniteGaussianRooms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings
import CriticalEmbedding.Coefficients.NativeGaussianSuccessNeighborhood
import CriticalEmbedding.Coefficients.NativePersistentMaterialPoint
import CriticalEmbedding.Coefficients.NativeGaussianUnitElection
import CriticalEmbedding.Coefficients.NativeElectedSchurGroups
import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeGaussianCoreJets

/-! Select the original endpoint and one persistent rotation for all finite Gaussian room budgets.
The local compact-core and finite-cover proofs are in `NativeGaussianRoomCover`. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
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

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε'


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => IM.prod (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => UnitModel.prod 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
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


open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation:max "SiteAt" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (SiteAt P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)


/-- Select the original endpoint and a persistent regular rotation before drawing the
final material parameter. All orders of the finite room budget then apply to the
two signs on every unit stress, with the same final rotation and the same endpoint. -/
theorem elect_original_buffered_gaussian_rooms
    (hn : max nativeComplexDirectionThreshold physicalSchurThreshold ≤ n)
    (width : lo < hi) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (full : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (upper : ℝ) (hu : 0 < upper) :
    100*(13603*(Nat.sqrt n+1)) < n ∧
    ∃ e ∈ Ioo 0 upper, ∃ (κ : ℝ) (E : Endp e), 0 < κ ∧
      NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        «D» raw z m ρ sf θ d ds b g lo hi δ C code e κ ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds e) ∧
      (∀ k : Marks,Surjective (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C e k)) ∧
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0 < radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr), IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ (y : Slo) k, 2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C e y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds e δ C code (f := f) width.le radius B ∧
          ∀ (extra : Parameter → Prop), (∀ᵐ p : Parameter,extra p) →
            ∀ R : Set Parameter, IsOpen R → 0∈R →
            ∃ q∈R, ∃ σ>0, ∃ p∈R, p∈Metric.ball q σ ∧ extra p ∧
              OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e width.le radius B imm p ∧
              OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds e δ C code width.le radius B imm p ∧
              OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code e width.le radius B imm p ∧
              MaterialPairRegular z (f := f) width.le radius B p ∧
              (∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds e δ C code (f := f) (lo := lo) (hi := hi) g radius B,
                y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
                OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds e δ C code width.le radius B imm q sign y) ∧
              ∀ order : ℕ, ∃ r κ price : ℝ, 0<r ∧ 0<κ ∧ 0<price ∧ ∀ sign : ℝ, sign=1 ∨ sign= -1 →
                FiniteGaussianRooms b «D» raw z m ρ sf θ d ds e δ C code g width.le radius B imm q p
                  sign order r κ price := by
  obtain ⟨slack,e,he,κ,E,hκ,geom,hs,held,fields⟩ :=
    elect_original_signed_regular_directions b «D» raw z m ρ sf θ d ds δ C code seed g hn width.le
      href imm hf hflag hsite hinner full numeric sw K O η installed upper hu
  refine ⟨slack,e,he,κ,E,hκ,geom,hs,held,?_⟩
  intro radius rad hr
  obtain ⟨V,B,op,slab,sm,norm,compare,spray,draw⟩ := fields radius rad hr
  refine ⟨V,B,op,slab,sm,norm,compare,spray,?_⟩
  intro extra ae R hR h₀
  obtain ⟨N,hN,atN,pairRegular⟩ :=
    materialPairRegular_near «D» raw z m ρ sf θ d ds e δ C code width.le radius B spray
  let keep := fun p : Parameter =>
    OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e width.le radius B imm p ∧
    OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds e δ C code width.le radius B imm p ∧
    OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code e width.le radius B imm p
  have first (test : Parameter → Prop) (valid : ∀ᵐ p : Parameter,test p) :
      ∃ p∈R∩N,test p ∧ keep p := draw test valid (R∩N) (hR.inter hN) ⟨h₀,atN⟩
  obtain ⟨q,hq,_,kept,persist⟩ := elect_persistent_material_point volume first ae
  have large := (physicalSchurThreshold_spec ((le_max_right _ _).trans hn)).1
  obtain ⟨σ,hσ,event⟩ :=
    OriginalRegularSignedGroupRotation.ae_gaussian_neighborhood_both b «D» raw z m ρ sf θ d ds
      e δ C code g ((by decide : 16320 ≤ 1000000000000).trans large)
      width radius B spray imm q (pairRegular q hq.2)
      hf hflag hsite hinner hs held kept.2.1
  let passed (p : Parameter) := ∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds e δ C code
    (f := f) (lo := lo) (hi := hi) g radius B, y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
    OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds e δ C code width.le radius B imm q sign y
  have late : ∀ᵐ p : Parameter, p∈Metric.ball q σ → passed p :=
    event.mono fun _ h hp => h (Metric.ball_subset_closedBall hp)
  obtain ⟨p,«near»,saved,success⟩ := PersistentMaterialPoint.choose_inside volume persist (Metric.ball q σ)
    Metric.isOpen_ball (Metric.mem_ball_self hσ) passed late
  obtain ⟨hp,test,rotation,groups,complexCharts⟩ := saved
  refine ⟨q,hq.1,σ,hσ,p,hp.1,«near»,test,rotation,groups,complexCharts,pairRegular p hp.2,success,?_⟩
  intro order
  exact finite_gaussian_rooms_both_signs b «D» raw z m ρ sf θ d ds e δ C code g width radius B
    spray imm q p hf hflag hsite hinner hs held groups order success


#print axioms elect_original_buffered_gaussian_rooms

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
