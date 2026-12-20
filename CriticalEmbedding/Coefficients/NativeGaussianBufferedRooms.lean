import CriticalEmbedding.Coefficients.NativeGaussianPaidRoom
import CriticalEmbedding.Coefficients.NativePersistentMaterialPoint
import CriticalEmbedding.Coefficients.NativeGaussianUnitElection
import CriticalEmbedding.Coefficients.NativeElectedSchurGroups

/-! Finite compact neighborhoods for the actual selected Gaussian groups, with lower and upper bounds on the same programs. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option profiler true
set_option profiler.threshold 500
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
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

section BufferedRoomsLift

private theorem buffered_rooms_lift
    {Slack : Prop} {upper : ℝ} {Endp : ℝ → Type*} {Rad : Type*} {PRad1 PRad2 : Rad → Prop}
    {VTy BTy : Type*}
    {G1 : ℝ → ℝ → Prop} {G2 G3 : ℝ → Prop}
    {P1 P2 P3 P4 : ℝ → Rad → VTy → BTy → Prop}
    {P5 : ∀ e, Endp e → Rad → VTy → BTy → Prop}
    {Sp : ℝ → Rad → VTy → BTy → Prop}
    {Draw Out : ℝ → Rad → VTy → BTy → Prop}
    (h : Slack ∧ ∃ e ∈ Ioo (0 : ℝ) upper, ∃ (κ : ℝ) (E : Endp e), 0 < κ ∧
      G1 e κ ∧ G2 e ∧ G3 e ∧
      ∀ rad : Rad, PRad1 rad → PRad2 rad →
        ∃ (V : VTy) (B : BTy),
          P1 e rad V B ∧ P2 e rad V B ∧ P3 e rad V B ∧ P4 e rad V B ∧
          P5 e E rad V B ∧ Sp e rad V B ∧ Draw e rad V B)
    (step : ∀ e, G2 e → G3 e → ∀ rad V B, Sp e rad V B → Draw e rad V B → Out e rad V B) :
    Slack ∧ ∃ e ∈ Ioo (0 : ℝ) upper, ∃ (κ : ℝ) (E : Endp e), 0 < κ ∧
      G1 e κ ∧ G2 e ∧ G3 e ∧
      ∀ rad : Rad, PRad1 rad → PRad2 rad →
        ∃ (V : VTy) (B : BTy),
          P1 e rad V B ∧ P2 e rad V B ∧ P3 e rad V B ∧ P4 e rad V B ∧
          P5 e E rad V B ∧ Sp e rad V B ∧ Out e rad V B := by
  obtain ⟨slack, e, he, κ, E, hκ, g1, g2, g3, fields⟩ := h
  refine ⟨slack, e, he, κ, E, hκ, g1, g2, g3, fun rad h1 h2 => ?_⟩
  obtain ⟨V, B, p1, p2, p3, p4, p5, sp, dr⟩ := fields rad h1 h2
  exact ⟨V, B, p1, p2, p3, p4, p5, sp, step e g2 g3 rad V B sp dr⟩

end BufferedRoomsLift

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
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
local notation "Arr" => FourColumnFamily n Amb

section StressFiberNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private abbrev bufRoomModelNorm : NormedAddCommGroup (SymmetricSquare Model) := sqNorm (V := Model)
private abbrev bufRoomModelSpace : NormedSpace ℝ (SymmetricSquare Model) := inferInstance
private abbrev bufRoomModelFinite : FiniteDimensional ℝ (SymmetricSquare Model) := inferInstance
end StressFiberNorms

attribute [local instance] bufRoomModelNorm bufRoomModelSpace bufRoomModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)

open CategoryTheory
open scoped Manifold

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Label" => Fin (4*n)
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06

local notation:max "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation:max "Stable" ord:arg radius:arg B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
  ord radius B imm q sign y
local notation:max "Atlas" ord:arg radius:arg B:arg imm:arg q:arg p:arg sign:arg order:arg r:arg low:arg high:arg => FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code
  g ord radius B imm q p sign order r low high

attribute [local irreducible]
  nativeGoodPairArrow NativePhysicalSprayAt
  NativeMainlineWindow NativeMainlineGeometry
  OriginalFourRotation OriginalRegularSignedGroupRotation OriginalSignedComplexCharts
  MaterialPairRegular originalIntegerHeld terminalSolvedScalars
  OriginalGaussianNeighborhoodAt PaidGaussianRoom FiniteGaussianRooms movingUnitStressMarks

theorem finite_gaussian_rooms_at_rotation
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (q p : Parameter) (sign : ℝ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : Marks,Surjective (Hold k))
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm p)
    (order : ℕ) (success : ∀ y∈UnitAt radius B,y.val.1=p → Stable width.le radius B imm q sign y) :
    ∃ r κ price : ℝ,0<r ∧ 0<κ ∧ 0<price ∧ Atlas width.le radius B imm q p sign order r κ price := by
  apply finiteGaussianRooms_of_local b «D» raw z m ρ sf θ d ds ε δ C code g width radius B imm q p sign elected order
  intro y hy atP
  exact OriginalGaussianNeighborhoodAt.paid_room b «D» raw z m ρ sf θ d ds ε δ C code g
    width radius B spray imm q sign hf hflag hsite hinner hsol gonto order y (success y hy atP)

theorem finite_gaussian_rooms_both_signs
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (q p : Parameter)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : Marks,Surjective (Hold k))
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm p)
    (order : ℕ) (success : ∀ y∈UnitAt radius B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      Stable width.le radius B imm q sign y) :
    ∃ r κ price : ℝ,0<r ∧ 0<κ ∧ 0<price ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      Atlas width.le radius B imm q p sign order r κ price := by
  let chooseRoom := fun sign (h : sign=1 ∨ sign= -1) =>
    finite_gaussian_rooms_at_rotation b «D» raw z m ρ sf θ d ds ε δ C code g width radius B spray imm q p sign
      hf hflag hsite hinner hsol gonto elected order (fun y hy atP => success y hy atP sign h)
  exact finiteGaussianRooms_of_two_signs b «D» raw z m ρ sf θ d ds ε δ C code g width radius B imm q p order chooseRoom

private theorem buffered_rooms_inner
    (hSchur : physicalSchurThreshold ≤ n) (width : lo < hi)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (e : ℝ)
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds e))
    (held : ∀ k : Marks,Surjective (originalIntegerHeld «D» raw z m ρ θ d ds δ C code e k))
    (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds e δ C code (f := f) width.le radius B)
    (draw : ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter, extra q) →
      ∀ R : Set Parameter, IsOpen R → 0∈R → ∃ q∈R, extra q ∧
        OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e width.le radius B imm q ∧
        OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds e δ C code width.le radius B imm q ∧
        OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code e width.le radius B imm q) :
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
  have large := (physicalSchurThreshold_spec hSchur).1
  obtain ⟨σ,hσ,event⟩ :=
    OriginalRegularSignedGroupRotation.ae_gaussian_neighborhood_both b «D» raw z m ρ sf θ d ds
      e δ C code g (by omega) width radius B spray imm q (pairRegular q hq.2)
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

/-- Select the original endpoint and a persistent regular rotation before drawing the
final material parameter. All orders of the finite room budget then apply to the
two signs on every unit stress, with the same final rotation and the same endpoint. -/
theorem elect_original_buffered_gaussian_rooms
    (hn : max nativeComplexDirectionThreshold physicalSchurThreshold ≤ n)
    (width : lo < hi) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (full : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (upper : ℝ) (hu : 0 < upper) :
    100*(13603*(Nat.sqrt n+1)) < n ∧
    ∃ e ∈ Ioo 0 upper, ∃ (κ : ℝ) (E : Endp e), 0 < κ ∧
      NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code e κ ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds e) ∧
      (∀ k : Marks,Surjective (originalIntegerHeld «D» raw z m ρ θ d ds δ C code e k)) ∧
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
                  sign order r κ price :=
  buffered_rooms_lift
    (elect_original_signed_regular_directions b «D» raw z m ρ sf θ d ds δ C code seed g hn width.le
      href imm hf hflag hsite hinner full numeric sw K O η installed upper hu)
    (fun e hs held radius _ B spray draw =>
      buffered_rooms_inner b «D» raw z m ρ sf θ d ds δ C code g ((le_max_right _ _).trans hn)
        width imm hf hflag hsite hinner e hs held radius B spray draw)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
