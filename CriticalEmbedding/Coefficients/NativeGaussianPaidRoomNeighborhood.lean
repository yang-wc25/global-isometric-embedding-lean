import CriticalEmbedding.Coefficients.NativeGaussianPaidRoomCore
import CriticalEmbedding.Coefficients.NativeGaussianGroupRegularity

/-! Compact chart neighborhood and structured-target success ball for a single
witness of `OriginalGaussianNeighborhoodAt`. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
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
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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
end StressFiberNorms
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "SiteAt" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (SiteAt P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

attribute [local irreducible]
  MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap
  MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex
  MaterialKernelPatch.movingGaussianMatrices
  materialPencilRead
  pairStructuredReading
  columnsOfRealImag phaseRowGram physicalReadingForms physicalCubicTarget gaussianSuccessWindow
  MaterialKernelPatch.RawSignedProgram.gaussianMatrices
  MaterialKernelPatch.continuedGaussianTarget
  SmallEndpoint.weak
  NativePhysicalSprayAt
  originalIntegerHeld terminalSolvedScalars

theorem paid_room_neighborhood_for_witness
    (width : lo < hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter) (sign : ℝ)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : Marks, Surjective (Hold k))
    (y : Moving radius B)
    (μ : ChartSpace → UnitMark)
    (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B μ)
    (a : ChartSpace) (ha : (q,a) ∈ P.rawSource)
    (onto : Surjective (Cmp P q a ha imm)) (τ : (Cmp P q a ha imm).ker)
    (plane : Submodule ℝ (Model →L[ℝ] ℝ))
    (piv : CubicWitnessPivot (Model →L[ℝ] ℝ) ℝ)
    (F : RegularSignedGroupFamily (X := Model →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Label)
      (materialCubicHeld (P.cubicOperator b (SiteAt P q a))) (Cmp P q a ha imm) onto τ sign plane
      (Submodule.span ℝ (Set.range (P.cubicBeta (SiteAt P q a)))) piv
      (P.cubicBeta (SiteAt P q a)) (P.cubicMask (SiteAt P q a)) n)
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign)
      (plane := plane) (pivot := piv) F)
    {h r' : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r'))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r' ≃ₗᵢ[ℝ] normalSpace (I := IM) f (μ x).1.1)
    (coords : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (w0 : P.rawSource × CubicKernelCoordinates (Cmp P q a ha imm).ker)
    (h0 : (w0.1.val, w0.2) ∈ L.region)
    (hit : P.movingStressMarkMap b q a ha imm w0 = y)
    (j : Fin (n / (17 * 96)))
    (rank : 9 ≤ ((phaseRowGram
      (columnsOfRealImag ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).1 0)
                         ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).1 1))
      (columnsOfRealImag ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).2 0)
                         ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).2 1))).map Complex.re).rank)
    (ind : ∃ v : Fin 96 → ℝ, LinearIndependent ℝ (fun k =>
      physicalReadingForms
        (columnsOfRealImag ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).1 0)
                           ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).1 1))
        (columnsOfRealImag ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).2 0)
                           ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).2 1)) k v))
    (V : Set ((Parameter × ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker))
    (opV : IsOpen V) (atV : (w0.1.val, w0.2) ∈ V) (inReg : V ⊆ L.region) :
    ∃ (O : Set (Moving radius B))
      (K : Set ((Parameter × ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker))
      (v : Fin 96 → ℝ) (r : ℝ),
      IsOpen O ∧ y ∈ O ∧ 0 < r ∧ IsCompact K ∧ K ⊆ L.region ∧
      (∀ w ∈ K, w ∈ V ∧ ∀ a₀ : ℝ,
        Metric.closedBall (P.continuedGaussianTarget b q a ha imm names basis coords L.u L.right L.left w j)
          (min a₀ (r / 2)) ⊆ gaussianSuccessWindow v) ∧
      (∀ y' ∈ O, ∃ w : P.rawSource × CubicKernelCoordinates (Cmp P q a ha imm).ker,
        (w.1.val, w.2) ∈ K ∧ P.movingStressMarkMap b q a ha imm w = y') :=
  paid_room_neighborhood_core_eq
    (E := (Parameter × ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)
    (inferInstance : TopologicalSpace ((Parameter × ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker))
    (prod_top_eq_normed
      (prod_top_eq_normed (pi_top_eq_normed real_top_eq_normed)
        (prod_top_eq_normed (euclidean_top_eq_normed n)
          (prod_top_eq_normed real_top_eq_normed (pi_top_eq_normed (euclidean_top_eq_normed 1)))))
      (euclidean_top_eq_normed _))
    (fun w : P.rawSource × CubicKernelCoordinates (Cmp P q a ha imm).ker => (w.1.val, w.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    w0 (P.movingStressMarkMap b q a ha imm) y hit
    (fun s hs => (P.moving_stress_mark_section b q a ha imm w0).image_mem_nhds hs)
    (P.continuedGaussianTarget b q a ha imm names basis coords L.u L.right L.left)
    L.region L.opened h0
    (L.structured_smooth b P names basis coords width spray hf hflag hsite hinner hsol gonto)
    j V opV atV inReg
    (paid_room_ball_for_witness b «D» raw z m ρ sf θ d ds ε δ C code L names basis coords w0 j rank ind)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
