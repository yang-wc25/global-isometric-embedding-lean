import CriticalEmbedding.Coefficients.NativeGaussianGroupRegularity
import CriticalEmbedding.SignedPencils.P04.CubicMarkedProjection
import CriticalEmbedding.SignedPencils.P04.PhysicalCubicElection

/-! One true raw rotation avoids simultaneous failure at every marking of a neighborhood of the signed center. -/

noncomputable section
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
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section GaussianChart

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

private theorem ae_gaussian_chart_of_submersion {p : ℕ} {A K G I : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [Fintype G] [Fintype I]
    (q : Fin p → ℝ) (a : A) (k : K) (R : Set (((Fin p → ℝ) × A) × K))
    (opened : IsOpen R) (center : ((q, a), k) ∈ R)
    (matrices : (((Fin p → ℝ) × A) × K) → G →
      (Fin 2 → Matrix I (Fin 96) ℝ) × (Fin 2 → Matrix I (Fin 96) ℝ))
    (obs : (((Fin p → ℝ) × A) × K) → G → CubicStructuredTarget)
    (ident : ∀ z ∈ R, ∀ j, pairStructuredReading (matrices z j) = obs z j)
    (smObs : ContDiffOn ℝ ∞ obs R)
    (onto : DifferentiableAt ℝ (fun u => obs ((u, a), k)) q →
      Surjective (fderiv ℝ (fun u => obs ((u, a), k)) q))
    (dim : finrank ℝ (A × K) < Fintype.card G * 3916) :
    ∃ U : Set (((Fin p → ℝ) × A) × K), IsOpen U ∧ ((q, a), k) ∈ U ∧ U ⊆ R ∧
      ∀ᵐ u : Fin p → ℝ, ∀ x t, ((u, x), t) ∈ U → ∃ j : G,
        let pair := matrices ((u, x), t) j
        let X := columnsOfRealImag (pair.1 0) (pair.1 1)
        let Y := columnsOfRealImag (pair.2 0) (pair.2 1)
        9 ≤ ((phaseRowGram X Y).map Complex.re).rank ∧
          ∃ v : Fin 96 → ℝ, LinearIndependent ℝ (fun l => physicalReadingForms X Y l v) := by
  let host (w : (Fin p → ℝ) × (A × K)) := ((w.1, w.2.1), w.2.2)
  let flat (w : ((Fin p → ℝ) × A) × K) := (w.1.1, w.1.2, w.2)
  have sh : ContDiff ℝ ∞ host := (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have sf : ContDiff ℝ ∞ flat := contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
  let c := (q, a, k)
  let U := host ⁻¹' R
  have op : IsOpen U := opened.preimage sh.continuous
  have mc : c ∈ U := center
  let pos (w : (Fin p → ℝ) × (A × K)) (j : G) :=
    columnsOfRealImag ((matrices (host w) j).1 0) ((matrices (host w) j).1 1)
  let cov (w : (Fin p → ℝ) × (A × K)) (j : G) :=
    columnsOfRealImag ((matrices (host w) j).2 0) ((matrices (host w) j).2 1)
  let read (w : (Fin p → ℝ) × (A × K)) (j : G) := physicalCubicTarget (pos w j) (cov w j)
  have eq : EqOn read (obs ∘ host) U := fun w hw => funext (ident (host w) hw)
  have sm : ContDiffOn ℝ ∞ read U := (smObs.comp sh.contDiffOn (fun _ h => h)).congr eq
  let ins (u : Fin p → ℝ) := (u, c.2)
  have si : HasFDerivAt ins (ContinuousLinearMap.inl ℝ (Fin p → ℝ) (A × K)) q :=
    hasFDerivAt_prodMk_left (𝕜 := ℝ) q c.2
  have total := (sm.contDiffAt (op.mem_nhds mc)).differentiableAt (by simp)
  have chain := total.hasFDerivAt.comp q si
  have localEq : (read ∘ ins) =ᶠ[𝓝 q] (fun u => obs ((u, a), k)) := by
    filter_upwards [si.continuousAt (op.mem_nhds mc)] with u hu
    exact eq hu
  have rawOnto := onto (chain.differentiableAt.congr_of_eventuallyEq localEq.symm)
  have sub : Surjective (fderiv ℝ read c) := by
    intro v
    obtain ⟨t, ht⟩ := rawOnto v
    rw [← localEq.fderiv_eq (𝕜 := ℝ), chain.fderiv] at ht
    exact ⟨(t, 0), ht⟩
  have stable := ((sm.contDiffAt (op.mem_nhds mc)).continuousAt_fderiv (by simp))
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds sub)
  obtain ⟨V, inside, openV, hV⟩ := mem_nhds_iff.mp (Filter.inter_mem (op.mem_nhds mc) stable)
  have within : V ⊆ U := fun _ hw => (inside hw).1
  have null := physical_all_groups_failure_projection_null V V openV Subset.rfl pos cov
    (sm.mono within) (fun _ hw => (inside hw).2) dim
  refine ⟨flat ⁻¹' V, openV.preimage sf.continuous, hV, fun _ hw => within hw, ae_iff.mpr ?_⟩
  refine measure_mono_null ?_ null
  intro u hu
  by_contra miss
  apply hu
  intro x t hit
  by_contra bad
  exact miss ⟨(u, x, t), ⟨hit, fun j hj => bad ⟨j, hj⟩⟩, rfl⟩

private theorem gaussian_chart_dimension {n : ℕ} {A K : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (hn : 16320 ≤ n) (ha : finrank ℝ A = n + 1 + n / 20)
    (hk : ∀ _ : Fin (n / (17 * 96)), finrank ℝ K = n) :
    finrank ℝ (A × K) < Fintype.card (Fin (n / (17 * 96))) * 3916 := by
  let i : Fin (n / (17 * 96)) := ⟨0, Nat.div_pos (by omega : 17 * 96 ≤ n) (by decide)⟩
  rw [Module.finrank_prod, ha, hk i, Fintype.card_fin]
  have budget := charged_full_mark_dimension n hn
  omega

end GaussianChart

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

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
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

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
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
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
local notation "GaussianPatch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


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
  materialPencilRead
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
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

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation:max "Kmark" s:arg => sprayMark ord (μ (s).1)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))




open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Gamma" => Fin (n/(17*96))
local notation:max "Zmark" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)


variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ y,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f y)} {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker} {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
  (prog : P.RawSignedProgram b q a ha imm F)
  {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (μ x).1.1)
  (coords : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) → Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) (μ x).1.1))

local notation "Z" => Zmark (AtCompression q a ha imm)
local notation:max "Pair" w:arg hx:arg j:arg => P.movingGaussianMatrices b q a ha imm names basis coords (w).1.1 (w).1.2 hx
  (prog.u j w) (prog.right j w) (prog.left j w)

/-- Matrices are ordered by the two nominated right directions and the 96 original left tensors. -/
def MaterialKernelPatch.RawSignedProgram.gaussianMatrices (w : Z) (j : Gamma) :
    (Fin 2 → Matrix (Fin n) (Fin 96) ℝ) × (Fin 2 → Matrix (Fin n) (Fin 96) ℝ) :=
  if hx : w.1∈P.rawSource then Pair w hx j else 0

def MaterialKernelPatch.RawSignedProgram.gaussianSuccessAt (w : Z) : Prop :=
  ∃ j : Gamma,let pair := prog.gaussianMatrices b P names basis coords w j
    let X := columnsOfRealImag (pair.1 0) (pair.1 1)
    let F' := columnsOfRealImag (pair.2 0) (pair.2 1)
    9≤((phaseRowGram X F').map Complex.re).rank ∧
      ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun k => physicalReadingForms X F' k v)

private theorem MaterialKernelPatch.RawSignedProgram.gaussian_matrix_read
    (w : Z) (hw : w ∈ prog.region) (j : Gamma) :
    pairStructuredReading (prog.gaussianMatrices b P names basis coords w j) =
      P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left w j := by
  have hx := (prog.physical w hw).choose
  simp only [MaterialKernelPatch.RawSignedProgram.gaussianMatrices,
    MaterialKernelPatch.continuedGaussianTarget, dif_pos hx]

/-- The neighborhood is chosen before taking the finite cover of
material marks. The exceptional set concerns the raw coordinates only. -/
theorem MaterialKernelPatch.RawSignedProgram.ae_gaussian_chart
    (hn : 16320≤n) (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (regular : MaterialPairRegular z (f := f) ord radius B q)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k)) :
    ∃ U : Set Z,IsOpen U ∧ ((q,a),cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker τ)∈U ∧ U⊆prog.region ∧
      ∀ᵐ p : Parameter,∀ x t,((p,x),t)∈U → prog.gaussianSuccessAt b P names basis coords ((p,x),t) := by
  exact ae_gaussian_chart_of_submersion q a (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker τ) prog.region prog.opened prog.center
    (prog.gaussianMatrices b P names basis coords)
    (P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left)
    (prog.gaussian_matrix_read b P names basis coords)
    (prog.structured_smooth b P names basis coords width spray hf hflag hsite hinner hsol gonto)
    (P.continuedGaussianTarget_raw_onto b width spray q a ha imm regular hf onto (gonto (sprayMark ord (μ a))) names basis coords
      F (U := prog.region) prog.u prog.right prog.left prog.fixed prog.initial)
    (gaussian_chart_dimension hn (materialChartSpace_finrank (n := n)) (fun i =>
      (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).finrank_eq.symm.trans ((RegularSignedGroupFamily.square_at_group (W := Forms b P (MarkAt q a)) (C := AtCompression q a ha imm) F i).trans
        (by simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis (modelCotangentBasis b)))))

/-- Once a group succeeds, its original left tensors and fast rows
give the complex scalar Gaussian phase for every prescribed linear term. -/
theorem MaterialKernelPatch.RawSignedProgram.gaussian_phase_of_success
    (w : Z) (hgood : prog.gaussianSuccessAt b P names basis coords w)
    (ξ : (Fin n → ℝ) →L[ℝ] ℝ) :
    ∃ j : Gamma,let pair := prog.gaussianMatrices b P names basis coords w j
      HasMarkedPhysicalPhase (physicalPairMap pair.1) (physicalPairMap pair.2) (Pi.single 0 1) (Pi.single 1 1) ξ := by
  obtain ⟨j,rank,ind⟩ := hgood
  refine ⟨j,?_⟩
  let pair := prog.gaussianMatrices b P names basis coords w j
  apply exists_elected_scalar_phase_and_correction (physicalPairMap pair.1) (physicalPairMap pair.2)
    (Pi.single 0 1) (Pi.single 1 1) ξ
  · simpa only [physicalPairMap_single] using rank
  · simpa only [physicalPairMap_single] using ind

end MaterialPatchProofs
#print axioms MaterialKernelPatch.RawSignedProgram.ae_gaussian_chart
#print axioms MaterialKernelPatch.RawSignedProgram.gaussian_phase_of_success

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
