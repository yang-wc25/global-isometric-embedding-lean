import CriticalEmbedding.Coefficients.NativeGaussianAmbientCoefficients
import CriticalEmbedding.Coefficients.NativeFrozenMaterialRows
import CriticalEmbedding.Coefficients.NativeComparisonPrices
import CriticalEmbedding.Coefficients.NativeSpatialOperatorPrice
import CriticalEmbedding.Coefficients.NativeCompactKernelRecovery
import CriticalEmbedding.Coefficients.NativeCompactMeanReaderPrices
import CriticalEmbedding.Coefficients.NativeCompactFullRowPrices
import CriticalEmbedding.Coefficients.NativePhysicalRowRank
import CriticalEmbedding.Convergence.Smoothing.FrozenProjectionPrice
import CriticalEmbedding.Convergence.Smoothing.MetricRowGramOperators
import CriticalEmbedding.Coefficients.NativeReachedPacketObservation
import CriticalEmbedding.Coefficients.NativePaidCubicMinors
import CriticalEmbedding.Coefficients.NativeGaussianFullShapeGroup
import CriticalEmbedding.SignedPencils.P04.NormalizedStressTransport
import CriticalEmbedding.Coefficients.NativeMaterialSpectralTime
import CriticalEmbedding.Coefficients.NativeOrdinaryReadCoordinates
import CriticalEmbedding.Coefficients.NativeElectedTerminalDisplacement
import CriticalEmbedding.Convergence.PhysicalTerminalReferenceJets
import CriticalEmbedding.Convergence.PhysicalAnalyticClass
import CriticalEmbedding.Convergence.PhysicalShapeRowInverse
import CriticalEmbedding.Installation.NativeJointFrameJets
import CriticalEmbedding.Installation.UniformPolar
import CriticalEmbedding.NewBatch08.PacketFamilyJets
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import GlobalEmbedding.Offline.LocalKernelGain
import GlobalEmbedding.Offline.LocalSmoothingEstimates
import GlobalEmbedding.Offline.FixedSmoothingKernel
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The normalized closed spectral bracket on the ordinary physical
right and left null spaces of the originally elected group. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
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
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) («D» : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatch
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr} {μ : ChartSpace → UnitMark}
variable (P : Patch ord radius B μ)

include b in
/-- The existing center and kernel-graph dimensions force the original held
rows to be onto throughout the same patch support. -/
private theorem MaterialKernelPatch.held_onto_from_dimensions
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (u : ChartSpace) (hu : u∈P.support) : Surjective (Hold (sprayMark ord (μ u))) := by
  let T := P.compression P.center
  have normal : finrank ℝ (Nrm (μ P.center.2).1.1)=n-1 :=
    referenceHorizontalNormal_finrank (I:=IM) (n:=n) f (by simp [CriticalEmbedding.E]) _ (imm _)
  have rank : n-1+finrank ℝ T.ker=finrank ℝ P.domain := by
    have onto : Surjective T.toLinearMap := P.center_onto
    have hr := T.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,normal] at hr
    exact hr
  have split := T.ker.finrank_add_finrank_orthogonal
  have perp : finrank ℝ T.kerᗮ=n-1 := by omega
  let toCL : (T.ker →ₗ[ℝ] T.kerᗮ) ≃ₗ[ℝ] (T.ker →L[ℝ] T.kerᗮ) :=
    LinearMap.toContinuousLinearMap
  have graph : finrank ℝ (T.ker →L[ℝ] T.kerᗮ)=n*(n-1) := P.dim
  rw [←toCL.finrank_eq,Module.finrank_linearMap,perp] at graph
  have count := «D».heldCount
  have nz : n-1≠0 := by
    intro bad
    rw [bad] at count
    simp at count
  have center : finrank ℝ T.ker=n := mul_right_cancel₀ nz graph
  have dom : finrank ℝ P.domain=n+(n-1) := by omega
  let G := (Hold (sprayMark ord (μ u))).toLinearMap
  have ker : finrank ℝ G.ker=n+(n-1) :=
    (P.heldCoord u hu).symm.finrank_eq.trans dom
  have oldDim : finrank ℝ (Old (μ u).1.1)=(n+1).choose 2 :=
    (originalStressCoordinates b (mem_extChartAt_source (I:=IM) (μ u).1.1)).finrank_eq.trans (by simp)
  have total := stressHeldCount pos
  have row : finrank ℝ G.range+finrank ℝ G.ker=finrank ℝ (Old (μ u).1.1) :=
    G.finrank_range_add_finrank_ker
  change Surjective G
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun]
  omega
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld (P.cubicOperator b s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))

local notation "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode q,x) hx) imm

local notation "ChartParam" => (Parameter × ChartSpace)
local notation "MarkCmp" c:arg hc:arg im:arg => AtCompression c.1 c.2 hc im
local notation "MarkTensor" c:arg hc:arg im:arg => P.nativeStressAtMark b c.1 c.2 hc im
local notation "MarkCot" c:arg hc:arg =>
  P.cotangentReindex (MarkAt c.1 c.2) (P.within_support (materialRawDecode c.1,c.2) hc)
local notation "MarkForms" c:arg => Forms b P (MarkAt c.1 c.2)
local notation "MarkRiesz" c:arg h:arg im:arg => originalOpeningRiesz (MarkForms c) (MarkCmp c h im)
local notation "LeftSpace" c:arg h:arg im:arg => CubicKernelCoordinates (Module.Dual ℝ (MarkCmp c h im).ker)

local notation "ParamTime" => ChartParam×ℝ
local notation "AngularTime" => ℝ×ℝ
local notation "Pairs" => ((Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ)
local notation "Enc" c:arg h:arg im:arg => cubicKernelCoordinatesEquiv (MarkCmp c h im).ker
local notation "Sig" c:arg h:arg im:arg => CubicKernelCoordinates (MarkCmp c h im).ker

theorem MaterialKernelPatch.original_moving_ordinary_center_values
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (piv : CubicWitnessPivot Cov ℝ) (ξ : Cov) (σ : (MarkCmp c hc imm).ker) (sign : ℝ)
    (moving : P.originalMovingOrdinaryAt b c hc imm piv ξ σ sign) :
    piv.read ξ=1 ∧ 0<sign*originalSquare (I := IM) (μ c.2).1.1 ((MarkCot c hc) ξ)
      ((MarkTensor c hc imm) σ).val := by
  obtain ⟨θ,fixed,«near»⟩ := moving
  have f₀ : θ (c,0)=0 := fixed.self_of_nhds
  obtain ⟨_,_,_,projective,_,positive⟩ := «near».self_of_nhds
  constructor
  · simpa only [f₀,Submodule.coe_zero,add_zero] using projective
  · simpa only [f₀,Submodule.coe_zero,add_zero,LinearEquiv.symm_apply_apply,P.varyingStressEquiv_self] using positive

/-- Preserve the strict signed inequality for the actual stress represented
by arbitrary nearby coordinates in its own moving kernel. -/
theorem MaterialKernelPatch.ordinary_signed_square_near
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    {V : Type*} [TopologicalSpace V] (π : V → ChartParam) (ξ : V → Cov) (σ : V → Sig c hc imm)
    (x : V) (hπ : π x=c) (sπ : ContinuousAt π x) (sξ : ContinuousAt ξ x) (sσ : ContinuousAt σ x)
    (sign : ℝ) (positive : 0<sign*originalSquare (I := IM) (μ c.2).1.1 ((MarkCot c hc) (ξ x))
      ((MarkTensor c hc imm) ((Enc c hc imm).symm (σ x))).val) :
    ∀ᶠ y in 𝓝 x,∃ h : π y∈P.rawSource,
      let Q := P.varyingStressEquiv b c.1 c.2 hc (π y).1 (π y).2 h imm ((Enc c hc imm).symm (σ y))
      0<sign*originalSquare (I := IM) (μ (π y).2).1.1 ((MarkCot (π y) h) (ξ y))
        ((MarkTensor (π y) h imm) Q).val := by
  obtain ⟨A,sA,_,read,_⟩ := P.fixed_value_direction_field b width spray c.1 c.2 hc imm hf hflag hsite
  let score (y : V) := sign*coefficientPair (MarkCmp c hc imm).ker (A (π y) (ξ y) (ξ y)) (σ y)
  have spec (p : ChartParam) (hp : p∈P.rawSource) (v : Cov) (σ' : Sig c hc imm) :
      0<sign*coefficientPair (MarkCmp c hc imm).ker (A p v v) σ' ↔
        0<sign*originalSquare (I := IM) (μ p.2).1.1 ((MarkCot p hp) v)
          ((MarkTensor p hp imm) (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm
            ((Enc c hc imm).symm σ'))).val := by
    let Q := P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm ((Enc c hc imm).symm σ')
    have t := (P.compression_pencil_reads b p.1 (MarkAt p.1 p.2) hp imm).choose_spec.2.2 ((MarkTensor p hp imm) Q) v sign
    change 0<sign*kernelForm (MarkForms p) (MarkCmp p hp imm)
      ((MarkTensor p hp imm).symm ((MarkTensor p hp imm) Q)) v v ↔ _ at t
    rw [(MarkTensor p hp imm).symm_apply_apply] at t
    rw [coefficientPair_apply,(read p.1 p.2 hp v).2]
    exact t
  have inside : π x∈P.rawSource := by rwa [hπ]
  have atX : 0<score x := by
    change 0<sign*coefficientPair (MarkCmp c hc imm).ker (A (π x) (ξ x) (ξ x)) (σ x)
    rw [hπ]
    exact (spec c hc _ _).mpr (by simpa only [P.varyingStressEquiv_self] using positive)
  have op := (sA.continuousOn.continuousAt (P.raw_submersion.1.mem_nhds inside)).comp sπ
  have sc : ContinuousAt score x :=
    continuousAt_const.mul (((coefficientPair (MarkCmp c hc imm).ker).continuousAt.comp
      ((op.clm_apply sξ).clm_apply sξ)).clm_apply sσ)
  filter_upwards [sπ.eventually (P.raw_submersion.1.mem_nhds inside),sc.eventually (Ioi_mem_nhds atX)] with y hp pos
  exact ⟨hp,(spec _ hp _ _).mp pos⟩

/-- Exact original table and both original null equations at a single member
of the material bracket. The stress that determines the sign is allowed to
vary in the true moving kernel. -/
def MaterialKernelPatch.PhysicalOrdinaryTimeAt
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (basis : Basis (Fin n) ℝ Model) {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (pivot : CubicWitnessPivot Cov ℝ) (sign : ℝ) (p : ChartParam) (σ : Sig c hc imm)
    (u : Cov) (v : Fin 2 → Cov) (l : Fin 2 → LeftSpace c hc imm) (table : Pairs×Pairs) : Prop :=
  ∃ hp : p∈P.rawSource,
    let e := P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm
    let mat := MarkTensor p hp imm
    let cot := MarkCot p hp
    let coords := P.ordinaryMaterialBasis basis p.2 (P.within_support _ hp)
    let K := rightAt (MarkForms p) (MarkCmp p hp imm) u
    let originals := fun i => mat (e ((MarkRiesz c hc imm).symm (l i)))
    let frame := fun i => (MarkRiesz p hp imm) (e ((MarkRiesz c hc imm).symm (l i)))
    table=P.openedReadTables b p.1 p.2 hp imm names (normal p.2) coords u v frame ∧
      0<pivot.read u ∧ 0<sign*originalSquare (I := IM) (μ p.2).1.1 (cot u) (mat (e ((Enc c hc imm).symm σ))).val ∧
      finrank ℝ K=2 ∧ (∀ i,v i∈K) ∧ ∀ i η,originalPolarRow (μ p.2).1.1 (cot u) η (originals i).val=0

/-- Convert smooth entrywise real readings to the two physical complex columns. -/
private theorem material_complex_columns_smoothAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tab : V → Pairs) (β : Fin 2 → Fin 2 → ℝ) (y : V)
    (read : ∀ ν i k,ContDiffAt ℝ ∞ (fun v => tab v (β ν) i k) y) :
    ContDiffAt ℝ ∞ (fun v => physicalRightColumns (tab v) β) y := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro k
  have e : (fun v => physicalRightColumns (tab v) β i k)=
      fun v => (tab v (β 0) i k : ℂ)+(tab v (β 1) i k : ℂ)*Complex.I :=
    funext fun v => (Complex.re_add_im (physicalRightColumns (tab v) β i k)).symm
  rw [e]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y (read 0 i k)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp y (read 1 i k)).mul contDiffAt_const)

/-- A room in the actual raw, material and stress chart. A single positive
opening is kept fixed. The exact original reference angles, right vectors,
left stress coefficients and both tables are retained on the reference time
germ before selecting the new exact time. -/
def MaterialKernelPatch.OriginalSignedMaterialTime
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (σ : (MarkCmp c hc imm).ker) (sign : ℝ) (pivot : CubicWitnessPivot Cov ℝ)
    (basis : Basis (Fin n) ℝ (TangentSpace IM (μ c.2).1.1))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (ξ : AngularTime → Cov) (r₀ : AngularTime → Fin 2 → Cov) (l₀ : AngularTime → Fin 2 → LeftSpace c hc imm)
    (β : Fin 2 → Fin 2 → ℝ) (α : ℝ) (seedWhere : AngularTime → Prop) : Prop :=
  let domain := ChartParam×Sig c hc imm
  let base : domain := (c,(Enc c hc imm) σ)
  let model := basis.map (chart_tangent_equiv (P.material_source c.2 (P.within_support _ hc))).choose.toLinearEquiv
  ∃ (opening L t R : ℝ) (d' : ℚ) (u : ParamTime → Cov) (v : ParamTime → Fin 2 → Cov)
    (l : ParamTime → Fin 2 → LeftSpace c hc imm) (table : ParamTime → Pairs×Pairs)
    (root : domain×ℝ → ℂ) (H : domain×ℝ → Matrix (Fin n) (Fin n) ℂ),
    let project (y : domain×ℝ) : ParamTime := (y.1.1,y.2)
    let X (y : domain×ℝ) := physicalRightColumns (table (project y)).1 β
    let F (y : domain×ℝ) := physicalRightColumns (table (project y)).2 β
    let U (y : domain×ℝ) := rightChartColumns (X y) (root y)
    let Z (y : domain×ℝ) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
    0<opening ∧ opening<α ∧ 0<L ∧ L<t ∧ t<R ∧ R<α ∧ seedWhere (opening,t) ∧
      (∀ᶠ s in 𝓝 t,u (c,s)=ξ (opening,s) ∧ v (c,s)=r₀ (opening,s) ∧ l (c,s)=l₀ (opening,s) ∧
        table (c,s)=P.openedReadTables b c.1 c.2 hc imm names (normal c.2) basis (ξ (opening,s))
          (r₀ (opening,s)) (l₀ (opening,s))) ∧
      OriginalMaterialTimeWindow (fun y => spectralPlus (gramCross (Z y)) (gramDet (Z y)))
        (fun y => spectralMinus (gramCross (Z y)) (gramDet (Z y)))
        (fun y => P.PhysicalOrdinaryTimeAt b c hc imm model names normal pivot sign y.1.1 y.1.2
          (u (project y)) (v (project y)) (l (project y)) (table (project y)) ∧
          OriginalMaterialPhaseAt X F root H y) base L t R d'

/-- A purchased angular bracket, its exact null frames and the positive
physical Gauss inequality give the full material bracket. -/
theorem MaterialKernelPatch.signed_material_time_of_reserve
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (σ : (MarkCmp c hc imm).ker) (sign : ℝ) (pivot : CubicWitnessPivot Cov ℝ)
    (basis : Basis (Fin n) ℝ (TangentSpace IM (μ c.2).1.1))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (ξ : AngularTime → Cov) (r₀ : AngularTime → Fin 2 → Cov) (l₀ : AngularTime → Fin 2 → LeftSpace c hc imm)
    (β : Fin 2 → Fin 2 → ℝ) (α : ℝ) (seedWhere : AngularTime → Prop)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (onto : ∀ᶠ p in 𝓝 c,∃ hp : p∈P.rawSource,Surjective (MarkCmp p hp imm))
    (reserve : let base (t : AngularTime) := P.openedReadTables b c.1 c.2 hc imm names (normal c.2) basis (ξ t) (r₀ t) (l₀ t)
      OriginalOpeningReserve (fun t => (base t).1) (fun t => (base t).2) β (fun t =>
        seedWhere t ∧ finrank ℝ (rightAt (MarkForms c) (MarkCmp c hc imm) (ξ t))=2 ∧
        P.originalMovingOrdinaryAt b c hc imm pivot (ξ t) σ sign ∧ P.originalMovingRows b c hc imm t ξ r₀ l₀) α) :
    P.OriginalSignedMaterialTime b c hc imm σ sign pivot basis names normal ξ r₀ l₀ β α seedWhere := by
  classical
  obtain ⟨p,L,t,R,slope,gap,low,upper,price,q,s₀,H₀,hp,pα,hL,lt,tr,Rα,hslope,_,_,_,_,_,_,hit,_,_,_,on,_⟩ := reserve
  let old (w : AngularTime) := P.openedReadTables b c.1 c.2 hc imm names (normal c.2) basis (ξ w) (r₀ w) (l₀ w)
  have center := on t ⟨lt.le,tr.le⟩
  let model := basis.map (chart_tangent_equiv (P.material_source c.2 (P.within_support _ hc))).choose.toLinearEquiv
  obtain ⟨ua,va,la,ta,fixed,physical⟩ := P.ordinary_moving_read_germ_with_frames b c hc imm (p,t) ξ r₀ l₀
    center.1.2.2.2 onto basis names normal href width spray hf hflag hsite hinner hsol gonto
  let pin (y : ParamTime) : ChartParam×AngularTime := (y.1,(p,y.2))
  have spin : ContDiff ℝ ∞ pin := contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  let u (w : ParamTime) := ua (pin w)
  let v (w : ParamTime) := va (pin w)
  let l (w : ParamTime) := la (pin w)
  let table (w : ParamTime) := ta (pin w)
  let domain := ChartParam×Sig c hc imm
  let base : domain := (c,(Enc c hc imm) σ)
  let project (w : domain×ℝ) : ParamTime := (w.1.1,w.2)
  have spr : ContDiff ℝ ∞ project := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  let map' (w : domain×ℝ) := pin (project w)
  have smap : ContDiff ℝ ∞ map' := spin.comp spr
  let X (w : domain×ℝ) := physicalRightColumns (table (project w)).1 β
  let F (w : domain×ℝ) := physicalRightColumns (table (project w)).2 β
  have atRef : ∀ᶠ s in 𝓝 t,u (c,s)=ξ (p,s) ∧ v (c,s)=r₀ (p,s) ∧ l (c,s)=l₀ (p,s) ∧
        table (c,s)=old (p,s) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually fixed
  have contMap : ContinuousAt map' (base,t) := smap.continuous.continuousAt
  have atPoint := contMap.tendsto.eventually physical
  have joint : ∀ᶠ y in 𝓝 (base,t),ContDiffAt ℝ ∞ X y ∧ ContDiffAt ℝ ∞ F y := by
    filter_upwards [atPoint] with y hy
    obtain ⟨_,_,_,_,_,_,_,_,st⟩ := hy
    constructor
    · exact material_complex_columns_smoothAt (fun y => (ta (map' y)).1) β y
        (fun ν i k => ((st (β ν) i k).fst).comp y smap.contDiffAt)
    · exact material_complex_columns_smoothAt (fun y => (ta (map' y)).2) β y
        (fun ν i k => ((st (β ν) i k).snd).comp y smap.contDiffAt)
  have sv := P.original_moving_ordinary_center_values b c hc imm pivot (ξ (p,t)) σ sign center.1.2.2.1
  have current := atRef.self_of_nhds
  have anchor : ua (map' (base,t))=ξ (p,t) := current.1
  have values := atPoint.self_of_nhds
  obtain ⟨_,_,_,_,_,sua,_⟩ := values
  have su : ContinuousAt (fun w => ua (map' w)) (base,t) := (sua.comp (base,t) smap.contDiffAt).continuousAt
  have pivPos : 0<pivot.read (ua (map' (base,t))) := by rw [anchor,sv.1]; exact zero_lt_one
  have readPositive := (pivot.read.toContinuousLinearMap.continuousAt.comp su).eventually (Ioi_mem_nhds pivPos)
  have signed := P.ordinary_signed_square_near b c hc imm width spray hf hflag hsite
    (fun w : domain×ℝ => w.1.1) (fun w => ua (map' w)) (fun w => w.1.2) (base,t) rfl
    (continuousAt_fst.comp continuousAt_fst) su (continuousAt_snd.comp continuousAt_fst) sign
    (by simpa only [anchor,base,LinearEquiv.symm_apply_apply] using sv.2)
  let good (w : domain×ℝ) := P.PhysicalOrdinaryTimeAt b c hc imm model names normal pivot sign
    w.1.1 w.1.2 (u (project w)) (v (project w)) (l (project w)) (table (project w))
  have inTime : ∀ᶠ w : domain×ℝ in 𝓝 (base,t),w.2∈Icc L R :=
    continuousAt_snd.tendsto.eventually (Icc_mem_nhds lt tr)
  have eligible : ∀ᶠ w in 𝓝 (base,t),good w := by
    filter_upwards [atPoint,signed,readPositive,inTime] with w hw hs hproj htime
    obtain ⟨hx,hrow,dim,hr,left,_⟩ := hw
    obtain ⟨_,hpos⟩ := hs
    exact ⟨hx,hrow,hproj,hpos,dim.trans (on w.2 htime).1.2.1,hr,left⟩
  let saved (s : ℝ) := rightChartColumns (physicalRightColumns (old (p,s)).1 β) (s₀ (p,s))
  let savedV (s : ℝ) := rightChartColumns (physicalRightColumns (old (p,s)).2 β) (s₀ (p,s))
  let seedZ (s : ℝ) := sqrtWeightedColumns (phaseImaginaryWeight (H₀ (p,s))) (saved s)
  let f₀ (s : ℝ) := spectralRatio (gramCross (seedZ s)) (gramDet (seedZ s))
  have timeMem : ∀ᶠ s in 𝓝 t,s∈Icc L R := Icc_mem_nhds lt tr
  have trace (s : ℝ) (h : table (c,s)=old (p,s)) :
      rightChartColumns (X (base,s)) (s₀ (p,s))=saved s ∧
      rightChartColumns (F (base,s)) (s₀ (p,s))=savedV s := by
    change rightChartColumns (physicalRightColumns (table (c,s)).1 β) _=saved s ∧
      rightChartColumns (physicalRightColumns (table (c,s)).2 β) _=savedV s
    rw [h]; exact ⟨rfl,rfl⟩
  obtain ⟨root,H,_,room⟩ := original_phase_material_time_price X F (fun s => s₀ (p,s)) (fun s => H₀ (p,s)) base t
    good eligible joint (by
      filter_upwards [timeMem] with s hs
      exact ((on s hs).2.2.2.1.comp s (contDiffAt_const.prodMk contDiffAt_id)))
    center.2.2.2.2.1 (by
      filter_upwards [atRef,timeMem] with s hh hs
      have eq := trace s hh.2.2.2
      dsimp only
      rw [eq.1,eq.2]
      obtain ⟨_,_,_,_,_,_,_,compat,_,_,_,_,_,gpos,gEq,_⟩ := on s hs
      exact ⟨compat,gpos,gEq⟩) q lt tr hslope f₀ (fun s hs => (on s hs).2.1.le) hit (by
      filter_upwards [atRef] with s hh
      simpa only [f₀,seedZ,(trace s hh.2.2.2).1])
  exact ⟨p,L,t,R,q,u,v,l,table,root,H,hp,pα,hL,lt,tr,Rα,center.1.1,atRef,room⟩

section ElectedGroup

variable {q : Parameter} {a : ChartSpace} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)}
  {onto : Surjective (AtCompression q a ha imm)} {τ : (AtCompression q a ha imm).ker}
  {sign : ℝ} {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
  {F : RegularSignedGroupFamily (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign plane
    (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n}
local notation "C₀" => AtCompression q a ha imm
local notation "Z" => (ChartParam×CubicKernelCoordinates (C₀).ker)
local notation "Tang" => plane⊓pivot.read.ker
variable {b P}

/-- From the already winning group on the original spray, obtain the
transverse material-stress bracket with its exact quadratic target. There
is one choice of the small positive opening and one actual Hessian on the
whole nearby family. -/
theorem MaterialKernelPatch.RawSignedProgram.winning_original_material_time
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource)
    (j : Fin (n/(17*96))) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (MarkForms w.1) Tang (MarkCmp w.1 hx imm) (L.u j w)))
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧
        ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    let c := w.1
    let u := L.u j w
    let σ := P.varyingStressEquiv b q a ha c.1 c.2 hx imm ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
    let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt (MarkForms c) (MarkCmp c hx imm) (u+(x:Cov)))=2}
    ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),IsOpen U ∧ 0∈U ∧
      ∃ (ψ : AngularTime → Tang) (r : AngularTime → Fin 2 → Cov) (l : AngularTime → Fin 2 → LeftSpace c hx imm)
        (d₂ : Fin 2 → ℝ), (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
        let chart := (originalAngularChart pivot u gauge).trans (MarkCot c hx).toContinuousLinearEquiv
        ∀ α : ℝ,0<α → P.OriginalSignedMaterialTime b c hx imm σ sign pivot (basis c.2) names normal
          (fun y => u+(ψ y:Cov)) r l ![Pi.single 0 (1:ℝ),d₂] α (fun y =>
            let x : pivot.read.ker := ⟨(ψ y:Cov),(ψ y).property.2⟩
            x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x) := by
  intro c u σ ordinary
  obtain ⟨gauge,U,openU,zero,ψ,r,l,d₂,orientation,available⟩ :=
    L.original_row_reserve_of_winning_group w hw hx j width spray hflag hsite hf names normal basis schur good
  refine ⟨gauge,U,openU,zero,ψ,r,l,d₂,orientation,?_⟩
  dsimp only
  intro α positive
  apply P.signed_material_time_of_reserve b c hx imm σ sign pivot (basis c.2) names normal
    (fun y => u+(ψ y:Cov)) r l ![Pi.single 0 (1:ℝ),d₂] α _ href width spray hf hflag hsite hinner hsol gonto
    (MaterialKernelPatch.RawSignedProgram.ordinary_nearby_compression (P := P) (b := b) L w hw)
  apply (available α positive).map
  intro y h
  exact ⟨⟨h.1,h.2.1⟩,h.1.2,h.2.2.1,h.2.2.2⟩

open CriticalEmbedding.ThirdBatch06 in
/-- The normalized original bracket, based at this marked parameter and its actual
stress. The two continued rows and the ordinary opening use the elected group. -/
def MaterialKernelPatch.RawSignedProgram.originalTimeBracket
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hx : w.1∈P.rawSource)
    (j : Fin (n/(17*96))) : Prop :=
    let c := w.1
    let u := L.u j w
    let σ := P.varyingStressEquiv b q a ha c.1 c.2 hx imm ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
    let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt (MarkForms c) (MarkCmp c hx imm) (u+(x:Cov)))=2}
    ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),IsOpen U ∧ 0∈U ∧
      ∃ (ψ : AngularTime → Tang) (r : AngularTime → Fin 2 → Cov) (l : AngularTime → Fin 2 → LeftSpace c hx imm)
        (d₂ : Fin 2 → ℝ), (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
        let chart := (originalAngularChart pivot u gauge).trans (MarkCot c hx).toContinuousLinearEquiv
        ∀ α : ℝ,0<α → P.OriginalSignedMaterialTime b c hx imm σ sign pivot (originalGaussianTangent b (μ c.2).1.1) (completeOutputOrder «D».beforePulse (n-1))
          (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
          (fun y => u+(ψ y:Cov)) r l ![Pi.single 0 (1:ℝ),d₂] α (fun y =>
            let x : pivot.read.ker := ⟨(ψ y:Cov),(ψ y).property.2⟩
            x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x)

end ElectedGroup
end MaterialPatch

section UnitMarkTime

open CriticalEmbedding.ThirdBatch06

variable {«D» raw z m ρ sf θ d ds ε δ C code}
attribute [local instance] formAddGroup

local notation:max "sitePoint" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "siteForms" P:arg p:arg a:arg => materialCubicHeld ((P).cubicOperator b (sitePoint P p a))
local notation:max "siteCmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (sitePoint P p a)
  ((P).within_support (materialRawDecode p,a) ha) imm
local notation:max "markedSpace" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B

/-- Read the closed spectral bracket at the elected physical stress. The program is
based at `q`; the time window is centered at the raw parameter of `y`. -/
theorem OriginalGaussianUnitAt.material_time
    {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
    {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {q : Parameter} {sign : ℝ}
    {y : markedSpace radius B}
    (success : OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q sign y)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k)) :
    ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
      let s := sitePoint P q a
      let cmp := siteCmp P q a ha imm
      ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (piv : Fin (finrank ℝ Cov)),
        finrank ℝ plane=n/9 ∧
        ∃ (F : RegularSignedGroupFamily (siteForms P q a) cmp onto τ sign plane
            (Submodule.span ℝ (Set.range (P.cubicBeta s))) (originalMaterialPivot piv)
            (P.cubicBeta s) (P.cubicMask s) n)
          (prog : P.RawSignedProgram b q a ha imm F) (w : P.rawSource × CubicKernelCoordinates cmp.ker),
          let c := w.1.val
          let t := (c,w.2)
          t∈prog.region ∧ P.movingStressMarkMap b q a ha imm w=y ∧ c.1=y.val.1 ∧ ∃ j : Fin (n/(17*96)),
            let pivot := originalMaterialPivot piv
            let u := prog.u j t
            let cmp' := siteCmp P c.1 c.2 w.1.property imm
            let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt (siteForms P c.1 c.2) cmp' (u+(x:Cov)))=2}
            let σ := P.varyingStressEquiv b q a ha c.1 c.2 w.1.property imm
              ((cubicKernelCoordinatesEquiv cmp.ker).symm w.2)
            ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),IsOpen U ∧ 0∈U ∧
              ∃ (ψ : ℝ×ℝ → ↥(plane⊓pivot.read.ker)) (r : ℝ×ℝ → Fin 2 → Cov)
                (l : ℝ×ℝ → Fin 2 → CubicKernelCoordinates (Module.Dual ℝ cmp'.ker)) (d₂ : Fin 2 → ℝ),
                (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
                let cot := P.cotangentReindex (sitePoint P c.1 c.2) (P.within_support _ w.1.property)
                let chart := (originalAngularChart pivot u gauge).trans cot.toContinuousLinearEquiv
                ∀ α : ℝ,0<α → P.OriginalSignedMaterialTime b c w.1.property imm σ sign pivot
                  (originalGaussianTangent b (μ c.2).1.1) (completeOutputOrder «D».beforePulse (n-1))
                  (fun x => originalGaussianBasis (f := f) imm (μ x).1.1) (fun v => u+(ψ v:Cov)) r l
                  ![Pi.single 0 (1:ℝ),d₂] α (fun v =>
                    let x : pivot.read.ker := ⟨(ψ v:Cov),(ψ v).property.2⟩
                    x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x) := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,mem,hit,j,schur,_,rank,ind,_⟩ := success
  have rawAt : w.1.val.1=y.val.1 := congrArg (fun v : markedSpace radius B => v.val.1) hit
  refine ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,mem,hit,rawAt,j,?_⟩
  exact prog.winning_original_material_time (w.1.val,w.2) mem w.1.property j href width spray
    hf hflag hsite hinner hsol gonto (completeOutputOrder «D».beforePulse (n-1))
    (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
    (fun x => originalGaussianTangent b (μ x).1.1) schur ⟨rank,ind⟩

end UnitMarkTime


section CoordinateChanges

local notation "SF₁" => SymmetricSquare Model
local notation "TrS" c => trivializationAt SF₁ (fun x : M => Old x) c
local notation "TrV" c => trivializationAt Model (TangentSpace IM) c
local notation "Anchored" c:arg x:arg => x∈(extChartAt IM c).source

private theorem spectral_stress_base {c x : M} (hx : Anchored c x) : x∈(TrS c).baseSet := by
  change x∈(chartAt Model c).source
  simpa only [extChartAt_source] using hx

private theorem spectral_tangent_base {c x : M} (hx : Anchored c x) : x∈(TrV c).baseSet := by
  simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using hx

private theorem spectral_tangent_trivialization {c x : M} (hx : Anchored c x) (v : TangentSpace IM x) :
    (chart_tangent_equiv hx).choose v=(TrV c).continuousLinearEquivAt ℝ x (spectral_tangent_base hx) v := by
  let t := TrV c
  have ordinary : x∈(chartAt Model c).source := by simpa only [extChartAt_source] using hx
  have eq : t.continuousLinearMapAt ℝ x=mvfderiv IM (extChartAt IM c) x :=
    (TangentBundle.continuousLinearMapAt_trivializationAt (I:=IM) ordinary).trans
      (ContinuousLinearMap.ext fun _ => rfl)
  calc
    _ = mvfderiv IM (extChartAt IM c) x v := DFunLike.congr_fun (chart_tangent_equiv hx).choose_spec v
    _ = t.continuousLinearMapAt ℝ x v := DFunLike.congr_fun eq.symm v
    _ = _ := t.continuousLinearMapAt_apply_of_mem (spectral_tangent_base hx) v

private theorem spectral_tangent_change {a c x : M} (ha : Anchored a x) (hc : Anchored c x)
    (v : TangentSpace IM x) :
    (chart_tangent_equiv hc).choose v=(TrV a).coordChangeL ℝ (TrV c) x ((chart_tangent_equiv ha).choose v) := by
  rw [spectral_tangent_trivialization ha,spectral_tangent_trivialization hc,
    ←Trivialization.comp_continuousLinearEquivAt_eq_coord_change (R:=ℝ) (TrV a) (TrV c)
      ⟨spectral_tangent_base ha,spectral_tangent_base hc⟩]
  exact congrArg _ (((TrV a).continuousLinearEquivAt ℝ x (spectral_tangent_base ha)).symm_apply_apply v).symm

private theorem spectral_stress_change {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (j : H ≃ₗ[ℝ] SF₁) {a c x : M} (ha : Anchored a x) (hc : Anchored c x)
    (v : StressCoordinateModel n) :
    originalChartTensorEquiv j hc (originalStressFrame b a x ha v)=
      chartMaterialStressFrame j b c ((NativeStress.coordinateEquiv b)
        ((TrS a).coordChangeL ℝ (TrS c) x ((NativeStress.coordinateEquiv b).symm v))) := by
  let ta := (TrS a).continuousLinearEquivAt ℝ x (spectral_stress_base ha)
  let tc := (TrS c).continuousLinearEquivAt ℝ x (spectral_stress_base hc)
  let e := NativeStress.coordinateEquiv b
  have eq : (TrS a).coordChangeL ℝ (TrS c) x ((NativeStress.coordinateEquiv b).symm v)=
      tc (ta.symm (e.symm v)) :=
    DFunLike.congr_fun (Trivialization.comp_continuousLinearEquivAt_eq_coord_change (R:=ℝ) (TrS a) (TrS c)
      ⟨spectral_stress_base ha,spectral_stress_base hc⟩).symm _
  rw [eq,←chartMaterialStressFrame_original j b hc]
  apply congrArg (originalChartTensorEquiv j hc)
  change ta.symm (e.symm v)=tc.symm (e.symm (e (tc (ta.symm (e.symm v)))))
  rw [e.symm_apply_apply,tc.symm_apply_apply]

end CoordinateChanges

section BufferedCore

open CriticalEmbedding.ThirdBatch06
local notation:max "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a)
  ((P).within_support (materialRawDecode p,a) ha) imm
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation "TC" μ => (fun x => originalGaussianTangent b (μ x).1.1)
attribute [local instance] formAddGroup

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
  {μ : ChartSpace → UnitMark} {P : Patch ord radius B μ} {q : Parameter} {a : ChartSpace} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {onto : Surjective (Cmp P q a ha imm)}
  {τ : (Cmp P q a ha imm).ker} {plane : Submodule ℝ Cov} {pivot : Fin (finrank ℝ Cov)} {sign : ℝ}
  {F : RegularSignedGroupFamily (Forms P (S P q a)) (Cmp P q a ha imm) onto τ sign plane (Register P (S P q a))
    (originalMaterialPivot pivot) (P.cubicBeta (S P q a)) (P.cubicMask (S P q a)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)
local notation "Groups" => Fin (n/(17*96))
local notation "Mark" w:arg => sprayMark ord (μ (w).1.2)
local notation "At" w:arg => S P (w).1.1 (w).1.2
local notation "CmpAt" w:arg hx:arg => Cmp P (w).1.1 (w).1.2 hx imm
local notation:max "Target" L:arg => P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) (L).u (L).right (L).left


variable {b}
  {g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _)}


/-- The linear map used to store the physical cubic coordinates controls
both tangent bases by the same absolute operator norm. -/
theorem pairStructuredReading_dist_of_contraction_bound {I J : Type*} [Fintype I] [Fintype J]
    (X Y : Fin 2 → Matrix I (Fin 96) ℝ) (X' Y' : Fin 2 → Matrix J (Fin 96) ℝ)
    (fee : ℝ) (nonnegative : 0≤fee)
    (entries : ∀ ν σ i k,‖((X ν).transpose*Y σ) i k-((X' ν).transpose*Y' σ) i k‖≤fee) :
    dist (pairStructuredReading (X,Y)) (pairStructuredReading (X',Y')) ≤
      ‖cubicStructuredReading‖*fee := by
  let A : RawPhysicalCubic := fun ν σ => (X ν).transpose*Y σ
  let B : RawPhysicalCubic := fun ν σ => (X' ν).transpose*Y' σ
  have norm : ‖A-B‖≤fee := by
    apply (pi_norm_le_iff_of_nonneg nonnegative).mpr
    intro ν
    apply (pi_norm_le_iff_of_nonneg nonnegative).mpr
    intro σ
    apply (Matrix.norm_le_iff nonnegative).mpr
    exact entries ν σ
  rw [pairStructuredReading_prod,pairStructuredReading_prod,dist_eq_norm]
  change ‖cubicStructuredReading A-cubicStructuredReading B‖≤_
  rw [←map_sub]
  exact (cubicStructuredReading.le_opNorm (A-B)).trans
    (mul_le_mul_of_nonneg_left norm (norm_nonneg _))


private theorem MaterialKernelPatch.gaussian_anchor_tangent
    (point : Parameter×ChartSpace) (hs : point.2∈P.support) (A : Primitives) (η : Cov) :
    let x := (μ point.2).1.1
    let h := P.material_source point.2 hs
    let e := (chart_tangent_equiv h).choose
    let Q := (originalStressCoordinates b h).symm A
    e (originalStressTangent x Q (η.comp e.toContinuousLinearMap))=
      ∑ i,materialPencilRead b A (b.coord i).toContinuousLinearMap η • b i := by
  intro x h e Q
  rw [←b.sum_repr (e (originalStressTangent x Q (η.comp e.toContinuousLinearMap)))]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun t : ℝ => t • b i)
  change ((b.coord i).toContinuousLinearMap.comp e.toContinuousLinearMap)
    (originalStressTangent x Q (η.comp e.toContinuousLinearMap))=_
  rw [originalStressTangent_read]
  exact (P.gaussianPrimitivePolar b point.2 hs A (b.coord i).toContinuousLinearMap η).symm

/-- Before any rotation widths are chosen, price the chart coordinates of
all actual left tensors and both right contractions on the overlap of the
elected compact core with a compact material chart core. The latter uses
its own preferred tangent and stress trivializations. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_terminal_geometry
    (L : P.RawSignedProgram b q a ha imm F) (j : Groups)
    (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (c : M)
    (D₀ : Set M) (compactD : IsCompact D₀) (inChart : D₀⊆(extChartAt IM c).source) :
    ∃ price>0,∀ w∈K,∀ base : (μ w.1.2).1.1∈D₀,∀ hp : w.1∈P.rawSource,
      let hs := P.within_support (materialRawDecode w.1.1,w.1.2) hp
      let cot := P.cotangentReindex (At w) hs
      let mark := μ w.1.2
      let source := inChart base
      let Y := fun k => P.gaussianLeftTensor b q a ha imm w.1.1 w.1.2 hp (L.left j w k)
      (∑ ν : Fin 2,∑ i : Fin 96,‖(chart_tangent_equiv source).choose
        (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν)))‖) *
        (∑ k : Fin 96,‖originalChartTensorEquiv tensor source (Y k)‖) ≤ price := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let foot (w : K) := (μ w.val.1.2).1.1
  have supp (w : K) : w.val.1.2∈P.support :=
    P.within_support _ (L.physical w.val (sub w.property)).choose
  have cf : Continuous foot := ((P.mark_smooth.continuousOn.comp_continuous
    (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)) supp).fst).fst
  let A₀ := foot ⁻¹' D₀
  have compA : IsCompact A₀ := (compactD.isClosed.preimage cf).isCompact
  let t₀ := trivializationAt Model (TangentSpace IM) P.anchor
  let t₁ := trivializationAt Model (TangentSpace IM) c
  let s₀ := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) P.anchor
  let s₁ := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
  let dv (w : K) : Model →L[ℝ] Model := t₀.coordChangeL ℝ t₁ (foot w)
  let dt (w : K) : SymmetricSquare Model →L[ℝ] SymmetricSquare Model := s₀.coordChangeL ℝ s₁ (foot w)
  have cv : ContinuousOn dv A₀ :=
    (continuousOn_coordChange (R:=ℝ) t₀ t₁).comp cf.continuousOn
      (fun w hw => ⟨spectral_tangent_base (P.material_source _ (supp w)),spectral_tangent_base (inChart hw)⟩)
  have cs : ContinuousOn dt A₀ :=
    (continuousOn_coordChange (R:=ℝ) s₀ s₁).comp cf.continuousOn
      (fun w hw => ⟨spectral_stress_base (P.material_source _ (supp w)),spectral_stress_base (inChart hw)⟩)
  let U (i : Fin 96) (w : Z) := P.gaussianLeftPrimitive b q a ha imm w.1 (L.left j w i)
  have cu (i : Fin 96) : Continuous fun w : K => U i w.val := by
    have gU : ContinuousOn (U i) K := by
      intro w hw
      have smooth := P.gaussianLeftPrimitive_smoothAt b q a ha imm Prod.fst (fun v => L.left j v i)
        w (L.physical w (sub hw)).choose contDiffAt_fst (((L.smooth j).2.2 i).contDiffAt (L.opened.mem_nhds (sub hw)))
      exact smooth.continuousAt.continuousWithinAt
    exact gU.domRestrict
  let R (ν : Fin 2) (w : K) := L.right j w.val ν
  have cr (ν : Fin 2) : Continuous (R ν) :=
    ((L.smooth j).2.1 ν).continuousOn.comp_continuous continuous_subtype_val (fun w => sub w.property)
  let tv (ν : Fin 2) (i : Fin 96) (w : K) := ∑ h : Fin n,
    materialPencilRead b (U i w.val) (b.coord h).toContinuousLinearMap (R ν w) • b h
  have ctv (ν : Fin 2) (i : Fin 96) : Continuous (tv ν i) := by
    apply continuous_finsetSum
    intro h _
    exact ((((materialPencilRead b).continuous.comp (cu i)).clm_apply continuous_const).clm_apply (cr ν)).smul continuous_const
  let model := modelPrimitiveCoordinates (I:=IM) b P.anchor
  let e := NativeStress.coordinateEquiv b
  let castStress := (chartMaterialStressFrame tensor b c).toContinuousLinearEquiv
  let stress (i : Fin 96) (w : K) := castStress (e (dt w (e.symm (model.symm (U i w.val)))))
  have cstress (i : Fin 96) : ContinuousOn (stress i) A₀ :=
    castStress.continuous.comp_continuousOn (e.continuous.comp_continuousOn (cs.clm_apply
      ((e.symm.continuous.comp (model.symm.continuous.comp (cu i))).continuousOn)))
  let cost (w : K) := (∑ ν : Fin 2,∑ i : Fin 96,‖dv w (tv ν i w)‖)*(∑ i : Fin 96,‖stress i w‖)
  have continuousCost : ContinuousOn cost A₀ := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun w : A₀ =>
      (∑ ν : Fin 2,∑ i : Fin 96,‖dv w.val (tv ν i w.val)‖) * (∑ i : Fin 96,‖stress i w.val‖))
    exact (continuous_finsetSum _ (fun ν _ => continuous_finsetSum _ (fun i _ =>
      (cv.domRestrict.clm_apply ((ctv ν i).comp continuous_subtype_val)).norm))).mul
      (continuous_finsetSum _ (fun i _ => (cstress i).domRestrict.norm))
  obtain ⟨lim,paid⟩ := compA.bddAbove_image continuousCost
  refine ⟨max lim 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro w hw base hp hs cot mark source Y
  let t : K := ⟨w,hw⟩
  let h₀ := P.material_source w.1.2 hs
  let e₀ := (chart_tangent_equiv h₀).choose
  let co := originalStressCoordinates b h₀
  have primitive (i : Fin 96) : co.symm (U i w)=Y i := by
    have id₀ := P.gaussianLeftPrimitive_original b q a ha imm w.1 hp (L.left j w i)
    change U i w=co (Y i) at id₀
    rw [id₀,co.symm_apply_apply]
  have tangent (ν : Fin 2) (i : Fin 96) : (chart_tangent_equiv source).choose
      (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν)))=dv t (tv ν i t) := by
    rw [spectral_tangent_change h₀ source]
    apply congrArg (dv t)
    have id₀ := P.gaussian_anchor_tangent (b:=b) w.1 hs (U i w) (L.right j w ν)
    simpa only [primitive] using id₀
  have chartStress (i : Fin 96) : originalChartTensorEquiv tensor source (Y i)=stress i t := by
    let v := model.symm (U i w)
    have frame : originalStressFrame b P.anchor mark.1.1 h₀ v=Y i := by
      apply co.injective
      rw [←modelPrimitiveCoordinates_original b h₀ v]
      exact (model.apply_symm_apply (U i w)).trans
        (P.gaussianLeftPrimitive_original b q a ha imm w.1 hp (L.left j w i))
    rw [←frame]
    exact spectral_stress_change b tensor h₀ source v
  simp only [tangent,chartStress]
  exact (paid ⟨t,base,rfl⟩).trans (le_max_left _ _)

/-- Every point of the paid compact core has a spectral bracket for the original
rows. The vector nominating the three independent forms comes from that core. -/
theorem MaterialKernelPatch.RawSignedProgram.material_time_of_gaussian_core
    (L : P.RawSignedProgram b q a ha imm F) (j : Groups) {v : Fin 96 → ℝ} {K : Set Z} {κ : ℝ}
    (core : L.gaussianCoreReadings g j v K κ) (sub : K⊆L.region) (low : 0≤κ)
    (w : Z) (hw : w∈K) (hp : w.1∈P.rawSource)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k)) :
    L.originalTimeBracket w hp j := by
  obtain ⟨_,ball,normal,_⟩ := core w hw
  let pair := L.gaussianMatrices b P Names (NB imm μ) (TC μ) w j
  let X := columnsOfRealImag (pair.1 0) (pair.1 1)
  let V := columnsOfRealImag (pair.2 0) (pair.2 1)
  have target : Target L w j=physicalCubicTarget X V := by
    simp only [X,V,pair,MaterialKernelPatch.RawSignedProgram.gaussianMatrices,
      MaterialKernelPatch.continuedGaussianTarget,dif_pos hp,pairStructuredReading]
  have physical : physicalCubicTarget X V∈gaussianSuccessWindow v := by
    rw [←target]
    exact ball (Metric.mem_closedBall.mpr ((dist_self _).trans_le low))
  obtain ⟨rank,ind⟩ := (gaussianSuccessWindow_physical X V v).mp physical
  exact L.winning_original_material_time w (sub hw) hp j href width spray hf hflag hsite hinner
    hsol gonto Names (NB imm μ) (TC μ) normal ⟨rank,v,ind⟩

/-- A Gaussian contraction in the coordinates that bought the room equals
the actual fast covector in any later paid-row order and normal frame. -/
theorem MaterialKernelPatch.RawSignedProgram.product_fast_read
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hp : w.1∈P.rawSource)
    (j : Groups) (ν σ : Fin 2) (i k : Fin 96)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (gonto : Surjective (Hold (Mark w)))
    {t r : ℕ} (later : Fin t ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1) :
    let pair := L.gaussianMatrices b P Names (NB imm μ) (TC μ) w j
    let p := w.1.1
    let x := w.1.2
    let mark := μ x
    let cot := P.cotangentReindex (At w) (P.within_support (materialRawDecode p,x) hp)
    let Y := fun l => P.gaussianLeftTensor b q a ha imm p x hp (L.left j w l)
    let e := P.gaussianNormalRead p x hp later normal (L.u j w) (L.right j w σ)
    (((pair.1 ν).transpose*(pair.2 σ)) i k)=
      physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 (Y k) mark.2
        (materialMarkColumn (f := f) ord radius B mark p) later normal e
        (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν))) := by
  intro pair p x mark cot Y e
  obtain ⟨_,_,_,_,_,onto',members,_⟩ := L.physical w hw
  let hs := P.within_support (materialRawDecode p,x) hp
  let co := originalStressCoordinates b (P.material_source x hs)
  let A := fun l => P.gaussianLeftPrimitive b q a ha imm w.1 (L.left j w l)
  let speed := P.gaussianSpeedPacket b w.1 (A i) (A k) (L.right j w ν)
  obtain ⟨Q,hQ⟩ := (P.gaussianJointPacket_image b width spray w.1 hp imm onto' gonto speed).mpr
    (P.gaussianSpeedPacket_normal b w.1 (A i) (A k) (L.right j w ν))
  have tensor (l : Fin 96) : co.symm (A l)=Y l := by
    rw [show A l=co (Y l) from P.gaussianLeftPrimitive_original b q a ha imm w.1 hp _]
    exact co.symm_apply_apply _
  have sameRead {t' r' : ℕ} (names : Fin t' ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r'))
      (frame : CriticalEmbedding.E r' ≃ₗᵢ[ℝ] Nrm mark.1.1) :
      let read := P.gaussianNormalRead p x hp names frame (L.u j w) (L.right j w σ)
      physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 (Y k) mark.2
        (materialMarkColumn (f := f) ord radius B mark p) names frame read
        (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν))) =
        materialPencilRead b Q (L.u j w) (L.right j w σ) := by
    simpa only [tensor] using
      P.gaussianSpeedPacket_lift_reads b width spray hf w.1 hp imm onto' gonto names frame
        (L.u j w) (L.right j w σ) (L.right j w ν) (members j σ) (A i) (A k) Q hQ
  simp only [pair,MaterialKernelPatch.RawSignedProgram.gaussianMatrices,dif_pos hp,
    MaterialKernelPatch.movingGaussianMatrices,position_covector_matrix]
  exact (sameRead Names (originalGaussianBasis (f := f) imm mark.1.1)).trans (sameRead later normal).symm

/-- The four real matrix contractions for the complete shape jet in a reached
chart. Both matrix bases cancel from each entry, leaving the original named
row applied to the actual chart tensor and the actual tangent. -/
theorem MaterialKernelPatch.RawSignedProgram.terminal_contraction_apply
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hp : w.1∈P.rawSource)
    (group : Groups) (ν σ : Fin 2) (i k : Fin 96)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (gonto : Surjective (Hold (Mark w)))
    {t r : ℕ} (later : Fin t ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (j : H ≃ₗ[ℝ] SymmetricSquare Model) (metric : H ≃L[ℝ] StrongDual ℝ H)
    (positive : ∀ Q : H,Q≠0 → 0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    {c : M} (source : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model →L[ℝ] H →L[ℝ] CriticalEmbedding.E t) :
    let p := w.1.1
    let x := w.1.2
    let mark := μ x
    let hs := P.within_support (materialRawDecode p,x) hp
    let cot := P.cotangentReindex (At w) hs
    let change := cot.trans (originalChartCotangentEquiv source)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B mark later frame p
    let shape := chartNamedShape j source packet.toLinearMap
    let Y := fun l => P.gaussianLeftTensor b q a ha imm p x hp (L.left group w l)
    let T := originalChartTensorEquiv j source
    let table := fun row => fullShapeJetTableFor j metric coords (shape,jet) (change (L.u group w))
      (change (L.right group w row)) (fun l => T (Y l))
    let e := P.gaussianNormalRead p x hp later frame (L.u group w) (L.right group w σ)
    let v := (chart_tangent_equiv source).choose (originalStressTangent mark.1.1 (Y i) (cot (L.right group w ν)))
    (((table ν).1.transpose*(table σ).2) i k) = chartOutputCovector e (jet v (T (Y k))) := by
  intro p x mark hs cot change packet shape Y T table e v
  obtain ⟨_,_,_,_,_,onto',members,_⟩ := L.physical w hw
  have readings (row : Fin 2) :=
    P.gaussian_full_shape_tables b width spray p x hp imm onto' gonto later frame j metric positive source
      (L.u group w) (L.right group w row) (members group row) Y coords jet
  let V := fun l : Fin 96 => (chart_tangent_equiv source).choose
    (originalStressTangent mark.1.1 (Y l) (cot (L.right group w ν)))
  let row : Fin 96 → Module.Dual ℝ Model := fun l =>
    (chartOutputCovector e).toLinearMap.comp (jet.flip (T (Y l))).toLinearMap
  have pos : (table ν).1=positionColumns coords V := by
    ext h l
    exact (readings ν).2.2.1 h l
  have dual : (table σ).2=covectorColumns coords row := by
    ext h l
    change (table σ).2 h l=chartOutputCovector e (jet (coords h) (T (Y l)))
    rw [chartOutputCovector_apply]
    exact (readings σ).2.2.2 h l
  rw [pos,dual,position_covector_matrix] <;> rfl


/-- The geometry cost for this particular group in an actual preferred chart
of the material atlas. Empty overlaps require no lower bound on a point. -/
def MaterialKernelPatch.RawSignedProgram.chartGeometryOn
    (L : P.RawSignedProgram b q a ha imm F) (j : Groups) (K : Set Z)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (D₀ : Set M)
    (inChart : D₀⊆(extChartAt IM c).source) (price : ℝ) : Prop :=
  ∀ w∈K,∀ base : (μ w.1.2).1.1∈D₀,∀ hp : w.1∈P.rawSource,
    let hs := P.within_support (materialRawDecode w.1.1,w.1.2) hp
    let cot := P.cotangentReindex (At w) hs
    let mark := μ w.1.2
    let source := inChart base
    let Y := fun k => P.gaussianLeftTensor b q a ha imm w.1.1 w.1.2 hp (L.left j w k)
    (∑ ν : Fin 2,∑ i : Fin 96,‖(chart_tangent_equiv source).choose
      (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν)))‖) *
      (∑ k : Fin 96,‖originalChartTensorEquiv tensor source (Y k)‖) ≤ price

end BufferedCore

section JointFiniteRooms

open CriticalEmbedding.ThirdBatch06
attribute [local instance] formAddGroup

variable (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation:max "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a) ((P).within_support (materialRawDecode p,a) ha) imm
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation "TC" μ => (fun x => originalGaussianTangent b (μ x).1.1)


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : Type*} [Fintype J] (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (center : J → M)
  (core₀ : J → Set M) (inChart : ∀ i,core₀ i⊆(extChartAt IM (center i)).source)

def PaidGaussianChartRoom (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (sign : ℝ)
    (order : ℕ) (O : Set (Moving radius B)) (κ price bound geometry : ℝ) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
    let s := S P q a
    let cmp := Cmp P q a ha imm
    ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (Forms P s) cmp onto τ sign plane (Register P s) (originalMaterialPivot pivot)
        (P.cubicBeta s) (P.cubicMask s) n) (prog : P.RawSignedProgram b q a ha imm F) (j : Fin (n/(17*96)))
        (v : Fin 96 → ℝ) (K : Set ((Parameter×ChartSpace)×CubicKernelCoordinates cmp.ker)),
        IsCompact K ∧ K⊆prog.region ∧ prog.gaussianCoreReadings g j v K κ ∧
          prog.gaussianJetBounds Names (NB imm μ) (TC μ) order K price ∧
          (∀ w∈K,prog.originalReaderBoundAt w j bound) ∧
          (∀ i : J,prog.chartGeometryOn j K tensor (center i) (core₀ i) (inChart i) geometry) ∧
          ∀ y∈O,∃ w : P.rawSource × CubicKernelCoordinates cmp.ker,(w.1.val,w.2)∈K ∧
            P.movingStressMarkMap b q a ha imm w=y

def FiniteGaussianChartRooms (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q p : Parameter) (sign : ℝ)
    (order : ℕ) (r κ price bound geometry : ℝ) : Prop :=
  ∃ count : ℕ,∃ O : Fin count → Set (Moving radius B),
    (∀ i,IsOpen (O i) ∧ ∃ low high cost : ℝ,κ≤low ∧ high≤price ∧ cost≤bound ∧
      PaidGaussianChartRoom b «D» raw z m ρ sf θ d ds ε δ C code g tensor center core₀ inChart
        ord radius B imm q sign order (O i) low high cost geometry) ∧
    ∀ y∈UnitAt radius B,y.val.1∈Metric.closedBall p r → ∃ i,y∈O i

variable {b «D» raw z m ρ sf θ d ds ε δ C code g}
  {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {q p : Parameter} {order : ℕ}
  {r κ price bound sign : ℝ}

local notation "OldAtlas" sg => FiniteGaussianReaderRooms b «D» raw z m ρ sf θ d ds ε δ C code g
  ord radius B imm q p sg order r κ price bound
local notation:max "OldRoom" sg:arg O:arg low:arg high:arg cap:arg => PaidGaussianReaderRoom b «D» raw z m ρ sf θ d ds ε δ C code g
  ord radius B imm q sg order O low high cap
local notation:max "ChartRoom" sg:arg O:arg low:arg high:arg cap:arg geom:arg => PaidGaussianChartRoom b «D» raw z m ρ sf θ d ds ε δ C code g
  tensor center core₀ inChart ord radius B imm q sg order O low high cap geom
local notation:max "ChartMenus" sg:arg geom:arg => FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g
  tensor center core₀ inChart ord radius B imm q p sg order r κ price bound geom

theorem PaidGaussianReaderRoom.with_chart_geometry
    (closedCore : ∀ i,IsCompact (core₀ i)) {O : Set (Moving radius B)} {low high cap : ℝ}
    (room : OldRoom sign O low high cap) :
    ∃ threshold>0,∀ geometry≥threshold,ChartRoom sign O low high cap geometry := by
  classical
  obtain ⟨μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,compact,sub,core,jets,reader,hit⟩ := room
  have localFee (i : J) : ∃ G>0,L.chartGeometryOn j K tensor (center i) (core₀ i) (inChart i) G :=
    L.compact_terminal_geometry j K compact sub tensor (center i) (core₀ i) (closedCore i) (inChart i)
  choose G positive pay using localFee
  let total := 1+∑ i,G i
  have nonneg : 0≤∑ i,G i := Finset.sum_nonneg fun i _ => (positive i).le
  refine ⟨total,by dsimp [total]; linarith,?_⟩
  intro geometry ample
  refine ⟨μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,compact,sub,core,jets,reader,?_,hit⟩
  intro i w hw base hp
  have le : G i≤∑ k,G k :=
    Finset.single_le_sum (f:=G) (fun k _ => (positive k).le) (Finset.mem_univ i)
  have reserve : G i≤total := by dsimp [total]; linarith
  exact (pay i w hw base hp).trans (reserve.trans ample)

/-- The geometry menu has the same rooms, nominations, floors, raw center,
and preselected reader price. The sum also covers an empty site family. -/
theorem FiniteGaussianReaderRooms.with_chart_geometry
    (closedCore : ∀ i,IsCompact (core₀ i)) (menu : OldAtlas sign) :
    ∃ threshold>0,∀ geometry≥threshold,ChartMenus sign geometry := by
  classical
  obtain ⟨count,O,funded,cover⟩ := menu
  have selected (i : Fin count) : ∃ low high cost G : ℝ,κ≤low ∧ high≤price ∧ cost≤bound ∧
      0<G ∧ ∀ geometry≥G,ChartRoom sign (O i) low high cost geometry := by
    obtain ⟨_,low,high,cost,hl,hh,hc,room⟩ := funded i
    obtain ⟨G,hG,pay⟩ := room.with_chart_geometry tensor center core₀ inChart closedCore
    exact ⟨low,high,cost,G,hl,hh,hc,hG,pay⟩
  choose low high cost G hl hh hc posG pay using selected
  let total := 1+∑ i,G i
  have nonneg : 0≤∑ i,G i := Finset.sum_nonneg fun i _ => (posG i).le
  refine ⟨total,by dsimp [total]; linarith,?_⟩
  intro geometry ample
  refine ⟨count,O,?_,cover⟩
  intro i
  have le : G i≤∑ k,G k :=
    Finset.single_le_sum (f:=G) (fun k _ => (posG k).le) (Finset.mem_univ i)
  have reserve : G i≤total := by dsimp [total]; linarith
  exact ⟨(funded i).1,low i,high i,cost i,hl i,hh i,hc i,pay i geometry (reserve.trans ample)⟩

/-- Both signs share this geometry budget before choosing either physical
scale or the subsequent polar frame. -/
theorem finite_signed_chart_geometry (closedCore : ∀ i,IsCompact (core₀ i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 → OldAtlas sg) :
    ∃ geometry>0,∀ sg : ℝ,sg=1 ∨ sg= -1 → ChartMenus sg geometry := by
  obtain ⟨plus,hp,plusRoom⟩ :=
    (menus 1 (Or.inl rfl)).with_chart_geometry tensor center core₀ inChart closedCore
  obtain ⟨minus,hm,minusRoom⟩ :=
    (menus (-1) (Or.inr rfl)).with_chart_geometry tensor center core₀ inChart closedCore
  refine ⟨max plus minus,hp.trans_le (le_max_left _ _),?_⟩
  intro sg hs
  rcases hs with rfl | rfl
  · exact plusRoom _ (le_max_left _ _)
  · exact minusRoom _ (le_max_right _ _)

end JointFiniteRooms

section EarlySignedHistory

open NativeStress
variable (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i


open Endpoint CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
variable (χ : Site → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation "Units" B => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation:max "Reads" spray:arg q:arg => OriginalGaussianReads («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
  (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (χ := χ)
  (weight := weight) (weak := weak) (fields := fields) spray q


local notation:max "Stable" B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B imm q sign y
local notation:max "Signed" B:arg imm:arg q:arg sign:arg y:arg => SignedGaussianDirection (b := b) (imm := imm) (radius := radius₁)
  (B := B) (q := q) (sign := sign) (ord := orderₚ) y

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : Type*} [Fintype J] (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (center : J → M)
  (core₀ : J → Set M) (inChart : ∀ i,core₀ i⊆(extChartAt IM (center i)).source)

/-- The full history chooses the two common prices once for this finite material
atlas. The subsequent normal frames and widths are absent from that choice. -/
def BufferedGaussianChartProgram (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (f := f) «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ U : Set Parameter,IsOpen U → 0∈U →
          ∃ q∈U,∃ p∈U,extra p ∧ Regular B p imm ∧ Rotation B p imm ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B p y i)=1) ∧ Reads spray p ∧
            MaterialPairRegular z (f := f) orderₚ radius₁ B p ∧
            (∀ y∈Units B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Stable B imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
              (lo := lowerₚ) (hi := upperₚ) radius₁ B,y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 → Signed B imm q sign y) ∧
            ∀ order : ℕ,∃ r κ cap bound geometry : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧ 0<bound ∧ 0<geometry ∧
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
                FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g tensor center core₀ inChart orderₚ radius₁ B imm q p sign
                  order r κ cap bound geometry


theorem BufferedGaussianReaderProgram.with_chart_geometry (closedCore : ∀ i,IsCompact (core₀ i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (program : BufferedGaussianReaderProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    BufferedGaussianChartProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields
      tensor center core₀ inChart imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,compare,spray,pick⟩ := program
  refine ⟨E,V,B,opened,slab,smooth,norm,compare,spray,?_⟩
  intro extra ae U openU zero
  obtain ⟨q,hq,p,hp,allowed,regular,rotation,energy,reads,pair,stable,signed,menus⟩ := pick extra ae U openU zero
  refine ⟨q,hq,p,hp,allowed,regular,rotation,energy,reads,pair,stable,signed,?_⟩
  intro order
  obtain ⟨r,κ,cap,bound,hr,hκ,hc,hb,original⟩ := menus order
  obtain ⟨geometry,hG,all⟩ := finite_signed_chart_geometry tensor center core₀ inChart closedCore original
  exact ⟨r,κ,cap,bound,geometry,hr,hκ,hc,hb,hG,all⟩

/-- Apply the early chart estimate to the actual preferred chart cutoffs.
The original positive radii and cutoff supports give the compact overlaps
before any scaled terminal chart is selected. -/
theorem BufferedGaussianProgram.with_preferred_chart_prices
    (closedCore : ∀ i,IsCompact (core₀ i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    {base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)} {sw : Fin 2 → M → ℝ}
    {cores supports : Site → Set M} {margin : ℝ}
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw cores supports d ds margin)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    BufferedGaussianChartProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields
      tensor center core₀ inChart imm := by
  have original := BufferedGaussianProgram.with_original_reader_bound
    b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields
    imm href hf hflag sites solved geom program
  exact BufferedGaussianReaderProgram.with_chart_geometry
    b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields
    tensor center core₀ inChart closedCore imm original

end EarlySignedHistory


section ReachedTime

open Endpoint Convergence NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open Installation.FiniteInstallationFamily CriticalEmbedding.ThirdBatch06
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype formAddGroup

variable (seed : UnitReferenceSeed (E := Model) f)
local notation "Rest" => Fin ((2*n-1)-n)
local notation:max "angles₀" s:arg x:arg => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x
variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "bound₄" => (fun i x => (fields.2.1 i x).2)
local notation "unit₄" => fields.2.2.2.2.1

local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin «D».beforePulse → TerminalMetricBudget.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : TerminalMetricBudget.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n) (states j).F (states (j+1)).F)
local notation "priorStageₜ" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ priorStageₜ graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Rest))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := IM) graph₀ x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
local notation "ord₄" => (materialPulseInterval 4).2.1.le
variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → Arr)
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord₄ materialRad baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] Amb)) → ℝ)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "MovingMark" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) materialRad baseField
local notation:max "fullAt" j:arg b:arg c:arg pt:arg s:arg y:arg hy:arg P:arg A:arg L:arg => ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c pt s y hy P A L
local notation:max "paidAt" j:arg b:arg c:arg pt:arg s:arg y:arg hy:arg e:arg k:arg => ElectedPricedJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c pt s y hy e k


local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ i.castSucc

local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols priorStageₜ (x,(rp:ℝ)⁻¹*(data₁).pulsePhase x)
local notation:max "fullFrame" inv:arg point:arg => recipeTerminalFrame names data₁ fraction inv point
  (fun y => carried (inv (point y))) pulseVector

local notation "time₁" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse₁ x))
local notation "electedField" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray (materialRawDecode parameter) time₁
local notation "chartFourier" π => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray (materialRawDecode parameter) time₁ π
local notation "debit" => electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength


local notation "Par" => Parameter
/-- The actual scaled terminal model whose derivative enters the two funded
reads. Its value includes the registered model and the packet acceleration. -/
def reachedMaterialModel (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M)
    (center : Model) (s : TerminalMetricBudget.Scale) (y : Model) : Fibre →L[ℝ] CriticalEmbedding.E q :=
  let inv := (extChartAt IM c).symm
  let point := fun v : Model => center+(s:ℝ) • v
  let packet := carriedMainPacket (chartFourier inv) (materialChartDebit debit inv)
    (fun v : Model => splitAt (inv v)) id
  let F := fullFrame inv point
  terminalTensorStressRead j
    (F.model strength point y+readTensor (F.reader strength y) (packetAcceleration packet center s y))

local notation:max "ActualJet" j:arg c:arg center:arg s:arg y:arg => (fderiv ℝ (reachedMaterialModel («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
    (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap) (names:=names) (S:=S)
    (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
    (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j c center s) y)

/-- Evaluate the physical estimate on an original tensor and tangent, using the
actual unit pulse of the chart and the angle of the reached correction. -/
theorem ElectedPricedJetReadAt.original_tensor_direction
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (center : Model) (s : TerminalMetricBudget.Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target) (e : Fin q → ℝ) (cap : ℝ)
    (read : paidAt j b c center s y hy e cap)
    (mark : UnitMark) (loc : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      sprayMark ord₄ mark=(x,angles₀ s x,pulse₁ x))
    (source : mark.1.1∈(extChartAt IM c).source) (Q : Old mark.1.1) (v : TangentSpace IM mark.1.1) :
    let X := (chart_tangent_equiv source).choose v
    let A := originalChartTensorEquiv j source Q
    let val := physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 Q mark.2
      (materialMarkColumn (f := f) ord₄ materialRad baseField mark parameter) names (basis mark.1.1) e v
    ‖chartOutputCovector e (ActualJet j c center s y X A)-val‖≤cap*‖X‖*‖A‖ := by
  rcases mark with ⟨⟨x,t⟩,a⟩
  have pointEq : x=(extChartAt IM c).symm (center+(s:ℝ) • y) := congrArg Prod.fst loc
  subst x
  let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
  let Φ := masterSlowMap (fundedTorusAxis n) raw
  have ae : a=angles₀ s x := congrArg (fun k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) => k.2.1) loc
  have te : sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ t=pulse₁ x :=
    congrArg (fun k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) => k.2.2) loc
  have torusEq : (fun i => ((centeredMaterialAngle Φ (s:ℝ) x) i : Real.Angle))=a := by
    rw [ae]
    simpa only [sub_self,smul_zero,add_zero] using centeredMaterialAngle_reduces Φ (s:ℝ) x x
  have cols : (fun i => electedField i x)=materialMarkColumn (f := f) ord₄ materialRad baseField ((x,t),a) parameter := by
    funext i
    rw [materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1 materialRad baseField spray]
    rw [te] <;> rfl
  let X := (chart_tangent_equiv source).choose v
  let A := originalChartTensorEquiv j source Q
  have amount := (read A X).2
  change ‖chartOutputCovector e (ActualJet j c center s y X A)-
    physicalFastCovector «D» raw z sf d ds δ C code x ((originalChartTensorEquiv j source).symm A)
      (fun i => ((centeredMaterialAngle Φ (s:ℝ) x) i : Real.Angle))
      (fun i => electedField i x) names (basis x) e ((chart_tangent_equiv source).choose.symm X)‖≤_ at amount
  simpa only [X,A,LinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,torusEq,cols] using amount


/-- A reached mark carries the two priced full jet readings and the ordinary
signed time bracket for those same physical rows, based at that stress. -/
theorem FiniteGaussianReaderRooms.reached_material_time
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par) (sign : ℝ) (order : ℕ)
    (r κ jets total : ℝ) (hr : 0≤r)
    (menu : FiniteGaussianReaderRooms b «D» raw z m ρ sf θ d ds ε δ C code g ord₄ materialRad baseField
      imm old parameter sign order r κ jets total)
    (positive : 0<κ) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (center : Model) (s : TerminalMetricBudget.Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target) (price valPrice framePrice : ℝ)
    (hprice : 0≤price) (hval : 0≤valPrice) (hframe : 0≤framePrice)
    (full : fullAt j b c center s y hy price valPrice framePrice)
    (Y₀ : MovingMark) (unit : Y₀∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g materialRad baseField)
    (rawEq : Y₀.val.1=parameter)
    (physical : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      (Y₀.val.2.1.proj,Y₀.val.2.2)=(x,angles₀ s x,pulse₁ x)) :
    ∃ (μ : ChartSpace → UnitMark)
      (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord₄ materialRad baseField μ)
      (a₀ : ChartSpace) (ha₀ : (old,a₀)∈P.rawSource),
    let m₀ := (a₀,(P.rawRead (old,a₀)).2)
    let cmp := P.cubicCompression b old m₀ (P.within_support (materialRawDecode old,a₀) ha₀) imm
    ∃ (onto : Surjective cmp) (τ₀ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b m₀)) cmp onto τ₀ sign plane
          (Submodule.span ℝ (range (P.cubicBeta m₀))) (originalMaterialPivot pivot) (P.cubicBeta m₀) (P.cubicMask m₀) n)
        (L : P.RawSignedProgram b old a₀ ha₀ imm F) (i : Fin (n/(17*96))) (v : Fin 96 → ℝ)
        (K : Set ((Par×ChartSpace)×CubicKernelCoordinates cmp.ker))
        (low high : ℝ) (w : P.rawSource × CubicKernelCoordinates cmp.ker),
        κ≤low ∧ high≤jets ∧ IsCompact K ∧ K⊆L.region ∧ L.gaussianCoreReadings g i v K low ∧
        L.gaussianJetBounds (completeOutputOrder «D».beforePulse (n-1))
          (fun a => originalGaussianBasis (f:=f) imm (μ a).1.1) (fun a => originalGaussianTangent b (μ a).1.1)
          order K high ∧ (w.1.val,w.2)∈K ∧ P.movingStressMarkMap b old a₀ ha₀ imm w=Y₀ ∧
        L.originalTimeBracket (w.1.val,w.2) w.1.property i ∧
        ∃ hp : (parameter,w.1.val.2)∈P.rawSource,∀ l : Fin 2,
          let z₁ := ((parameter,w.1.val.2),w.2)
          let e := P.gaussianNormalRead parameter w.1.val.2 hp names (basis (μ w.1.val.2).1.1)
            (L.u i z₁) (L.right i z₁ l)
          paidAt j b c center s y hy e (total*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valPrice)) := by
  obtain ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,i,v,K,low,high,w,
      lower,upper,compact,sub,core,jetBounds,within,hit,read⟩ :=
    FiniteGaussianReaderRooms.reached_pair («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (b:=b) (σ:=σ) (strength:=strength)
      (weight:=weight) (u:=u) (height:=height) (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi)
      (door:=door) (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes)
      (rp:=rp) (up:=up) (gap:=gap) (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      g imm old sign order r κ jets total hr menu j c center s y hy price valPrice framePrice
      hprice hval hframe full Y₀ unit rawEq physical
  have allHeld (k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4)) :
      Surjective (Hold k) := ((geom.choose_spec.2.2.1 k).1).1.1
  have bracket := L.material_time_of_gaussian_core i core sub (positive.le.trans lower)
    (w.1.val,w.2) within w.1.property href (materialPulseInterval 4).2.1 spray
    hf hflag hsite hinner hsol allHeld
  exact ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,i,v,K,low,high,w,lower,upper,
    compact,sub,core,jetBounds,within,hit,bracket,read⟩

section WinningTable

variable {μ : ChartSpace → UnitMark}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord₄ materialRad baseField μ}
  {old : Par} {a₀ : ChartSpace} {ha₀ : (old,a₀)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
local notation:max "atMark" p:arg a:arg => (a,(P.rawRead (p,a)).2)
local notation:max "atCmp" p:arg a:arg h:arg => P.cubicCompression b p (atMark p a)
  (P.within_support (materialRawDecode p,a) h) imm
local notation "cmp₀" => atCmp old a₀ ha₀
local notation "forms₀" => materialCubicHeld (P.cubicOperator b (atMark old a₀))
local notation "reg₀" => Submodule.span ℝ (range (P.cubicBeta (atMark old a₀)))
variable {onto₀ : Surjective cmp₀} {stress₀ : (cmp₀).ker} {sign : ℝ}
  {plane : Submodule ℝ Cov} {pivot : Fin (finrank ℝ Cov)}
  {F : RegularSignedGroupFamily forms₀ cmp₀ onto₀ stress₀ sign plane reg₀ (originalMaterialPivot pivot)
    (P.cubicBeta (atMark old a₀)) (P.cubicMask (atMark old a₀)) n}

/-- Entrywise transfer for the actual four contractions. Each estimate uses
the original core's contracted Gaussian matrix, the installed spatial jet,
and the price of the two specific original tensors in this chart. -/
theorem MaterialKernelPatch.RawSignedProgram.reached_contraction_error
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (a : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (group : Fin (n/(17*96)))
    (mem : ((parameter,a),ξ)∈L.region) (hp : (parameter,a)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ a)))) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (center : Model) (s : TerminalMetricBudget.Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target) (cap : ℝ)
    (loc : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      sprayMark ord₄ (μ a)=(x,angles₀ s x,pulse₁ x))
    (reads : ∀ l : Fin 2,let w := ((parameter,a),ξ)
      let e := P.gaussianNormalRead parameter a hp names (basis (μ a).1.1) (L.u group w) (L.right group w l)
      paidAt j b c center s y hy e cap)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (posMetric : ∀ Q : Fibre,Q≠0 → 0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    ∃ source : (μ a).1.1∈(extChartAt IM c).source,
    let mark := μ a
    let w := ((parameter,a),ξ)
    let hs := P.within_support (materialRawDecode parameter,a) hp
    let cot := P.cotangentReindex (atMark parameter a) hs
    let change := cot.trans (originalChartCotangentEquiv source)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
      materialRad baseField mark names (basis mark.1.1) parameter
    let shape := chartNamedShape j source packet.toLinearMap
    let Y := fun l => P.gaussianLeftTensor b old a₀ ha₀ imm parameter a hp (L.left group w l)
    let T := originalChartTensorEquiv j source
    let original := L.gaussianMatrices b P (completeOutputOrder «D».beforePulse (n-1))
      (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1)
      (fun x => originalGaussianTangent b (μ x).1.1) w group
    let table := fun l => fullShapeJetTableFor j metric coords (shape,ActualJet j c center s y)
      (change (L.u group w)) (change (L.right group w l)) (fun k => T (Y k))
    ∀ (ν σ : Fin 2) (i k : Fin 96),
      let v := (chart_tangent_equiv source).choose (originalStressTangent mark.1.1 (Y i) (cot (L.right group w ν)))
      ‖((table ν).1.transpose*(table σ).2) i k-((original.1 ν).transpose*original.2 σ) i k‖
        ≤ cap*‖v‖*‖T (Y k)‖ := by
  have eq : (μ a).1.1=(extChartAt IM c).symm (center+(s:ℝ) • y) :=
    congrArg (fun k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) => k.1) loc
  have source : (μ a).1.1∈(extChartAt IM c).source := by rw [eq]; exact (extChartAt IM c).map_target hy
  refine ⟨source,?_⟩
  intro mark w hs cot change packet shape Y T original table ν row i k v
  let e := P.gaussianNormalRead parameter a hp names (basis mark.1.1) (L.u group w) (L.right group w row)
  let tangent := originalStressTangent mark.1.1 (Y i) (cot (L.right group w ν))
  have left := L.terminal_contraction_apply w mem hp group ν row i k (materialPulseInterval 4).2.1 spray
    gonto names (basis mark.1.1) j metric posMetric coords source (ActualJet j c center s y)
  have right := L.product_fast_read w mem hp group ν row i k (materialPulseInterval 4).2.1 spray hf
    gonto names (basis mark.1.1)
  have measured := ElectedPricedJetReadAt.original_tensor_direction («D»:=«D») (raw:=raw) (z:=z)
    (seed:=seed) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀) (hu:=hu)
    (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes)
    (rp:=rp) (up:=up) (gap:=gap) (names:=names) (S:=S) (basis:=basis) (Radii:=Radii)
    (baseField:=baseField) (spray:=spray) (parameter:=parameter) (ord:=ord)
    (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) (b:=b) j c center s y hy e cap
    (reads row) mark loc source (Y k) tangent
  change ‖((table ν).1.transpose*(table row).2) i k-((original.1 ν).transpose*original.2 row) i k‖≤_
  rw [show ((table ν).1.transpose*(table row).2) i k=_ from left,
    show ((original.1 ν).transpose*original.2 row) i k=_ from right]
  exact measured

/-- The complete structured-target distance for the actual terminal model.
The scalar geometry factor retains all 96 tensors and both true tangents. -/
theorem MaterialKernelPatch.RawSignedProgram.reached_structured_distance
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (a : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (group : Fin (n/(17*96)))
    (mem : ((parameter,a),ξ)∈L.region) (hp : (parameter,a)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ a)))) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (center : Model) (s : TerminalMetricBudget.Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target) (cap : ℝ) (capNonneg : 0≤cap)
    (loc : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      sprayMark ord₄ (μ a)=(x,angles₀ s x,pulse₁ x))
    (reads : ∀ l : Fin 2,let w := ((parameter,a),ξ)
      let e := P.gaussianNormalRead parameter a hp names (basis (μ a).1.1) (L.u group w) (L.right group w l)
      paidAt j b c center s y hy e cap)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (posMetric : ∀ Q : Fibre,Q≠0 → 0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    ∃ source : (μ a).1.1∈(extChartAt IM c).source,
    let mark := μ a
    let w := ((parameter,a),ξ)
    let hs := P.within_support (materialRawDecode parameter,a) hp
    let cot := P.cotangentReindex (atMark parameter a) hs
    let change := cot.trans (originalChartCotangentEquiv source)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
      materialRad baseField mark names (basis mark.1.1) parameter
    let shape := chartNamedShape j source packet.toLinearMap
    let Y := fun l => P.gaussianLeftTensor b old a₀ ha₀ imm parameter a hp (L.left group w l)
    let T := originalChartTensorEquiv j source
    let original := L.gaussianMatrices b P (completeOutputOrder «D».beforePulse (n-1))
      (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1)
      (fun x => originalGaussianTangent b (μ x).1.1) w group
    let table := fun l => fullShapeJetTableFor j metric coords (shape,ActualJet j c center s y)
      (change (L.u group w)) (change (L.right group w l)) (fun k => T (Y k))
    let cost := (∑ ν : Fin 2,∑ i : Fin 96,‖(chart_tangent_equiv source).choose
      (originalStressTangent mark.1.1 (Y i) (cot (L.right group w ν)))‖) *
      (∑ k : Fin 96,‖T (Y k)‖)
    dist (L.terminalGroupTarget w hp group names (basis mark.1.1) j metric coords source (ActualJet j c center s y))
      (P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1) (fun x => originalGaussianTangent b (μ x).1.1)
        L.u L.right L.left w group) ≤ ‖cubicStructuredReading‖*(cap*cost) := by
  obtain ⟨source,entry⟩ := MaterialKernelPatch.RawSignedProgram.reached_contraction_error (L:=L)
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=σ) (strength:=strength)
    (weight:=weight) (u:=u) (height:=height) (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi) (door:=door)
    (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
    (names:=names) (S:=S) (basis:=basis) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    a ξ group mem hp gonto hf j c center s y hy cap loc reads metric posMetric coords
  refine ⟨source,?_⟩
  intro mark w hs cot change packet shape Y T original table cost
  let U (ν : Fin 2) (i : Fin 96) := ‖(chart_tangent_equiv source).choose
    (originalStressTangent mark.1.1 (Y i) (cot (L.right group w ν)))‖
  let A (k : Fin 96) := ‖T (Y k)‖
  have hu (ν i) : U ν i≤∑ r,∑ t,U r t :=
    (Finset.single_le_sum (f:=U ν) (fun k _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f:=fun r => ∑ t,U r t)
        (fun r _ => Finset.sum_nonneg fun t _ => norm_nonneg _) (Finset.mem_univ ν))
  have hA (k) : A k≤∑ t,A t := Finset.single_le_sum (f:=A)
    (fun t _ => norm_nonneg _) (Finset.mem_univ k)
  have hc : 0≤cost := mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have originalAt : P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1) (fun x => originalGaussianTangent b (μ x).1.1)
        L.u L.right L.left w group=pairStructuredReading original := by
    simp only [original,MaterialKernelPatch.RawSignedProgram.gaussianMatrices,
      MaterialKernelPatch.continuedGaussianTarget,dif_pos hp]
  rw [originalAt]
  change dist (pairStructuredReading (fun ν => (table ν).1,fun σ => (table σ).2))
    (pairStructuredReading original)≤_
  apply pairStructuredReading_dist_of_contraction_bound _ _ original.1 original.2 _ (mul_nonneg capNonneg hc)
  intro ν row i k
  have per : U ν i*A k≤cost := mul_le_mul (hu ν i) (hA k) (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  exact (entry ν row i k).trans
    ((le_of_eq (mul_assoc cap (U ν i) (A k))).trans (mul_le_mul_of_nonneg_left per capNonneg))

end WinningTable

/-- The tolerance uses the original chart geometry before choosing polar widths. -/
def originalStructuredTolerance (κ geometry : ℝ) : ℝ :=
  κ / (2*(1+‖cubicStructuredReading‖*geometry))

theorem originalStructuredTolerance_pos {κ geometry : ℝ} (hk : 0<κ) (hg : 0≤geometry) :
    0<originalStructuredTolerance κ geometry := by
  unfold originalStructuredTolerance
  positivity

private theorem structured_fee_lt_half {κ geometry fee : ℝ} (hg : 0≤geometry) (hf : 0≤fee)
    (small : fee<originalStructuredTolerance κ geometry) :
    ‖cubicStructuredReading‖*(fee*geometry)<κ/2 := by
  have den : 0<2*(1+‖cubicStructuredReading‖*geometry) := by positivity
  have strict := (lt_div_iff₀ den).mp small
  nlinarith only [strict,hf]

section FiniteReachedTarget

variable {J : Type*} [Fintype J]

/-- The nominated original signed room and the complete reached jet in a
preferred material chart, including their quantitative separation from failure. -/
def InstalledReachedGaussian
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par) (sign : ℝ) (order : ℕ)
    (κ jets : ℝ) (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (c : M) (center : Model) (s : TerminalMetricBudget.Scale) (y : Model) (Y₀ : MovingMark) : Prop :=
    ∃ (μ : ChartSpace → UnitMark)
      (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord₄ materialRad baseField μ)
      (a₀ : ChartSpace) (ha₀ : (old,a₀)∈P.rawSource),
    let m₀ := (a₀,(P.rawRead (old,a₀)).2)
    let cmp := P.cubicCompression b old m₀ (P.within_support (materialRawDecode old,a₀) ha₀) imm
    ∃ (onto : Surjective cmp) (τ₀ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b m₀)) cmp onto τ₀ sign plane
          (Submodule.span ℝ (range (P.cubicBeta m₀))) (originalMaterialPivot pivot) (P.cubicBeta m₀) (P.cubicMask m₀) n)
        (L : P.RawSignedProgram b old a₀ ha₀ imm F) (i : Fin (n/(17*96))) (v : Fin 96 → ℝ)
        (K : Set ((Par×ChartSpace)×CubicKernelCoordinates cmp.ker))
        (low high : ℝ) (a : ChartSpace) (ξ : CubicKernelCoordinates cmp.ker) (hp : (parameter,a)∈P.rawSource)
        (src : (μ a).1.1∈(extChartAt IM c).source),
        let w := ((parameter,a),ξ)
        let original := P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
          (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1) (fun x => originalGaussianTangent b (μ x).1.1)
          L.u L.right L.left w i
        let terminal := L.terminalGroupTarget w hp i names (basis (μ a).1.1)
          tensor metric coords src (ActualJet tensor c center s y)
        let transport := P.varyingStressEquiv b old a₀ ha₀ parameter a hp imm
        let native := P.nativeStressAtMark b parameter a hp imm
        let originalStress := (native (transport ((cubicKernelCoordinatesEquiv cmp.ker).symm ξ))).val
        let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
          materialRad baseField (μ a) names (basis (μ a).1.1) parameter
        κ≤low ∧ high≤jets ∧ IsCompact K ∧ K⊆L.region ∧ w∈K ∧
          L.gaussianCoreReadings g i v K low ∧
          L.gaussianJetBounds (completeOutputOrder «D».beforePulse (n-1))
            (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1) (fun x => originalGaussianTangent b (μ x).1.1)
            order K high ∧
          P.movingStressMarkMap b old a₀ ha₀ imm (⟨(parameter,a),hp⟩,ξ)=Y₀ ∧
          dist terminal original<κ/2 ∧
          InstalledCubicSuccess tensor metric coords (chartNamedShape tensor src packet.toLinearMap)
            (ActualJet tensor c center s y) (originalChartTensorEquiv tensor src originalStress) sign

/-- The original room containing the reached stress pays for both readings,
its chart contraction, the structured distance, and the installed certificate. -/
theorem FiniteGaussianChartRooms.installed_reached_target
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par) (sign : ℝ) (order : ℕ)
    (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0<κ) (htotal : 0≤total) (hgeo : 0≤geometry)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g tensor chart cores inside
      ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (posMetric : ∀ Q : Fibre,Q≠0 → 0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (i : J) (center : Model) (s : TerminalMetricBudget.Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM (chart i)).target) (price valPrice framePrice : ℝ)
    (hprice : 0≤price) (hval : 0≤valPrice) (hframe : 0≤framePrice)
    (full : fullAt tensor b (chart i) center s y hy price valPrice framePrice)
    (paid : total*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valPrice)<
      originalStructuredTolerance κ geometry)
    (Y₀ : MovingMark) (unit : Y₀∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g materialRad baseField)
    (rawEq : Y₀.val.1=parameter) (inCore : Y₀.val.2.1.proj∈cores i)
    (physical : let x := (extChartAt IM (chart i)).symm (center+(s:ℝ) • y)
      (Y₀.val.2.1.proj,Y₀.val.2.2)=(x,angles₀ s x,pulse₁ x)) :
    InstalledReachedGaussian (b:=b) («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) g imm old sign order κ jets tensor metric coords
      (chart i) center s y Y₀ := by
  classical
  obtain ⟨count,O,funded,cover⟩ := menu
  have «near» : Y₀.val.1∈Metric.closedBall parameter r := by
    rw [rawEq,Metric.mem_closedBall,dist_self]
    exact hr
  obtain ⟨k,hkRoom⟩ := cover Y₀ unit «near»
  obtain ⟨_,low,high,cost,lower,upper,cost_le,room⟩ := funded k
  obtain ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,group,v,K,compact,sub,core,
    jetBounds,read,charts,hit⟩ := room
  obtain ⟨⟨⟨⟨p',a⟩,hp⟩,ξ⟩,member,elected⟩ := hit Y₀ hkRoom
  have indexEq : p'=parameter := (congrArg (fun z : MovingMark => z.val.1) elected).trans rawEq
  subst p'
  let w := ((parameter,a),ξ)
  have place : sprayMark ord₄ (μ a)=(Y₀.val.2.1.proj,Y₀.val.2.2) :=
    congrArg (fun z : MovingMark => (z.val.2.1.proj,z.val.2.2)) elected
  have image : (μ a).1.1∈cores i := (congrArg Prod.fst place).symm ▸ inCore
  have priceAt : L.originalReaderBoundAt w group total := by
    obtain ⟨source,all⟩ := read w member
    refine ⟨source,?_⟩
    intro l t z names frame e J equal
    have each := all l names frame
    refine ⟨each.1.trans cost_le,?_⟩
    intro R hR
    have fee := each.2 R hR
    exact ⟨fee.1,fee.2.trans cost_le⟩
  let fee := total*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valPrice)
  have hf₀ : 0≤fee := mul_nonneg htotal (add_nonneg (mul_nonneg hprice (add_nonneg s.property.le
    (div_nonneg s.property.le rp.property.le))) (mul_nonneg (mul_nonneg s.property.le hframe) hval))
  have ontoHeld : Surjective (Hold (sprayMark ord₄ (μ a))) := ((geom.choose_spec.2.2.1 _).1).1.1
  obtain ⟨_,rows⟩ := MaterialKernelPatch.RawSignedProgram.priced_reached_rows (prog:=L) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    tensor (chart i) center s y hy price valPrice framePrice total hprice hval hframe full a ξ group
    priceAt (place.trans physical)
  obtain ⟨src,distance⟩ := MaterialKernelPatch.RawSignedProgram.reached_structured_distance (L:=L)
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=σ) (strength:=strength)
    (weight:=weight) (u:=u) (height:=height) (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi) (door:=door)
    (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
    (names:=names) (S:=S) (basis:=basis) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    a ξ group (sub member) hp ontoHeld hf tensor (chart i) center s y hy fee hf₀
    (place.trans physical) rows metric posMetric coords
  have geometryAt := charts i w member image hp
  have estimate := distance.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left geometryAt hf₀) (norm_nonneg _))
  have half := estimate.trans_lt (structured_fee_lt_half hgeo hf₀ paid)
  have reserve : κ/2≤low := (by linarith only [hk] : κ/2≤κ).trans lower
  have installed := L.installed_at_core_of_jet_distance (g:=g) (materialPulseInterval 4).2.1 spray
    group v K low core sub w member hp ontoHeld names (basis (μ a).1.1) tensor metric coords src
    (ActualJet tensor (chart i) center s y) (half.le.trans reserve)
  exact ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,group,v,K,low,high,a,ξ,hp,src,
    lower,upper,compact,sub,member,core,jetBounds,elected,half,installed⟩

end FiniteReachedTarget

section InstalledPolarRooms

local notation "H₀" => (n-2)*(n-1)/2
variable (materialHeight : M → CriticalEmbedding.E H₀)
  (heightSmooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E H₀) ∞ materialHeight)
  (h₇ : 7≤n) {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
  {collar : PrefixChartCollars atlas «D».beforePulse}
  (rooms : FundedPolarChartCover atlas collar (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds σ ε strength weight weak fields
    u materialHeight h₀ h₇ hu heightSmooth hi door rooms names)
local notation "materialHeight₀" => inventoryHeight «D» materialHeight
local notation "smoothHeight₀" => inventoryHeight_smooth «D» heightSmooth
local notation "polarGraph" => Reference.referenceGraph u materialHeight₀ h₀
local notation "polarCols" => actualGraphColumns data₁ f u materialHeight₀ h₀ hi door weak mem₄
local notation "polarStates" => realize (n:=n) data₁ polarCols polarGraph radii slopes rp up
variable (polarGap : ∀ k≤«D».beforePulse, ProjectionDoor (n:=n) (polarStates k).F (polarStates (k+1)).F)

local notation "polarValid" => actualGraphColumns_valid data₁ f u materialHeight₀ h₀ hu smoothHeight₀ hi door weak mem₄ bound₄ unit₄
local notation "polarPulse" => incomingPulseMark data₁ polarCols polarGraph (polarStates «D».beforePulse) polarValid
  (realize_carries data₁ polarCols polarGraph radii slopes rp up polarValid polarGap «D».beforePulse) rp

/-- For each material point one polar chart serves both signs. The two
nominated Gaussian groups may belong to different rooms. The allowed
ratio uses only the original cutoff atlas and menu prices. -/
theorem OriginalPolarSeeds.installed_signed_targets
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (posMetric : ∀ Q : Fibre,Q≠0 → 0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (old : Par) (order : ℕ) (r κ jets total geometry : ℝ)
    (hr : 0≤r) (hk : 0<κ) (htotal : 0≤total) (hgeo : 0≤geometry) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let cores := originalCutoffBody atlas chart
    let inside := fun i => originalCutoffBody_source atlas chart i (valid i)
    let η := originalStructuredTolerance κ geometry
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii)
      (baseField:=baseField) (spray:=spray) (parameter:=parameter) atlas chart tensor b bound₄
      smoothWeight hf hd hflag hsite solved valid total η htotal (originalStructuredTolerance_pos hk hgeo)
    (∀ sign : ℝ,sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g tensor chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry) →
    0<early.choose ∧ ∃ last>0,∀ (s : TerminalMetricBudget.Scale),(s:ℝ)/(rp:ℝ)<early.choose → (s:ℝ)<last →
      ∀ x : M,∃ a∈rooms.centers,∀ center : «ι»→Model,∃ y : Model,
        let i := rooms.chart a
        let point := center i+(s:ℝ) • y
        point=atlas.chart i x ∧ (extChartAt IM (chart i)).symm point=x ∧
        ∀ Y₀ : MovingMark,Y₀∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
          (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g materialRad baseField →
          Y₀.val.1=parameter → (Y₀.val.2.1.proj,Y₀.val.2.2)=(x,angles₀ s x,polarPulse x) →
          ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            InstalledReachedGaussian (b:=b) («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
              g imm old sign order κ jets tensor metric coords (chart i) (center i) s y Y₀ := by
  intro valid cores inside η early menus
  have hwidth := OriginalPolarSeeds.original_terminal_width
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=materialHeight) (h₀:=h₀) (h₇:=h₇)
    (hu:=hu) (heightSmooth:=heightSmooth) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) tensor b href imm hf hd hflag hsite solved smoothWeight
    chart charts total η htotal (originalStructuredTolerance_pos hk hgeo)
  obtain ⟨hratio,last,hlast,small⟩ := hwidth
  refine ⟨hratio,last,hlast,?_⟩
  intro s ratio narrow x
  obtain ⟨a,ha,pay⟩ := funded_polar_material_full_jet («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=materialHeight) (h₀:=h₀) (h₇:=h₇)
    (hu:=hu) (heightSmooth:=heightSmooth) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (polarGap:=polarGap)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    tensor href hf solved hs rangeσ marked b g imm rad geom rot hd hflag hsite smoothWeight chart charts x
  refine ⟨a,ha,?_⟩
  intro center
  obtain ⟨y,hy,value,src,ball,full⟩ := pay center s
  refine ⟨y,value,src,?_⟩
  intro Y₀ unit index physical sign hsign
  let i := rooms.chart a
  let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
    materialRad baseField spray parameter (chart i) tensor smoothWeight hf hd hflag hsite solved (cores i)
    (originalCutoffBody_compact atlas chart i (valid i)) (inside i)
  have rates_pos : 0<rates.1 ∧ 0<rates.2 :=
    fundedObservationPrices_positive b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
      materialRad baseField spray parameter (chart i) tensor smoothWeight hf hd hflag hsite solved (cores i)
      (originalCutoffBody_compact atlas chart i (valid i)) (inside i)
  have within := rooms.supported a (atlas.chart i x)
    (Metric.closedBall_subset_closedBall
      (by linarith only [rooms.positive a] : rooms.radius a/8≤rooms.radius a)
      (Metric.ball_subset_closedBall ball))
  have point : x∈cores i := by
    refine ⟨atlas.chart i x,subset_tsupport _ (within.2.1.trans_ne one_ne_zero),?_⟩
    rw [←value]
    exact src
  have base : Y₀.val.2.1.proj∈cores i := (congrArg Prod.fst physical).symm ▸ point
  have reached : (Y₀.val.2.1.proj,Y₀.val.2.2)=
      ((extChartAt IM (chart i)).symm (center i+(s:ℝ) • y),
        angles₀ s ((extChartAt IM (chart i)).symm (center i+(s:ℝ) • y)),
        polarPulse ((extChartAt IM (chart i)).symm (center i+(s:ℝ) • y))) := by
    simpa only [src] using physical
  exact FiniteGaussianChartRooms.installed_reached_target (b:=b) («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    g imm old sign order r κ jets total geometry hr hk htotal hgeo tensor chart cores inside
    (menus sign hsign) hf geom metric posMetric coords i (center i) s y hy rates.1 rates.2
    (seeds.framePrice href imm chart charts a) rates_pos.1.le rates_pos.2.le
    (seeds.framePrice_pos href imm chart charts a).le full (small s rp ratio narrow a ha)
    Y₀ unit index base reached

end InstalledPolarRooms

section OriginalNominalPacket

open Installation.FiniteInstallationFamily

local notation "Vel" => (Fin (n/20)→ℝ)
local notation "Host₀" => HeldChartMark Model (n/20)
local notation "Paid₀" => EuclideanSpace ℝ (Fin («D».beforePulse+1))
local notation "Obs₀" => (Paid₀×Amb)
local notation "RowCoord" => StressCoordinateModel n
local notation "Val₀" => ((RowCoord →L[ℝ] Paid₀)×(RowCoord →L[ℝ] Amb))
local notation "Φ" => masterSlowMap (fundedTorusAxis n) raw

variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
local notation "chart₀" => extChartAt IM c
local notation "free₀" => freeMaterialPacket b «D» raw z m ρ sf θ d ds ε δ C code
  weight bounded materialRad baseField spray parameter c
local notation "join₀" => joinPacketOperators (P₀:=Paid₀) (W₀:=Amb)
  (chartMaterialStressFrame j b c).symm.toContinuousLinearMap
local notation "Ω₀" => (chart₀).target ×ˢ (univ : Set (Vel×ℝ))

/-- The entire nominal value uses no terminal history, correction scale or
choice of output coordinates in the material normal fiber. -/
def nominalPacketShape (p : Host₀) : Fibre →L[ℝ] Obs₀ := join₀ (free₀ p)

/-- The unscaled angular derivative at the very same mark, acting on all
material tangents and all stress coordinates. -/
def nominalPacketDerivative (p : Host₀) : Model →L[ℝ] Fibre →L[ℝ] Obs₀ :=
  let insert := (ContinuousLinearMap.inr ℝ Model (Vel×ℝ)).comp (ContinuousLinearMap.inl ℝ Vel ℝ)
  let speed := fderiv ℝ (Φ ∘ (chart₀).symm) p.1
  (join₀).comp ((fderiv ℝ free₀ p).comp (insert.comp speed))

local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation "packetDerivative₀" => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j

theorem nominalPacket_smooth
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    ContDiffOn ℝ ∞ C₀ Ω₀ ∧ ContDiffOn ℝ ∞ packetDerivative₀ Ω₀ := by
  have ss := freeMaterialPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight bounded materialRad
    baseField spray parameter c smooth hf hd hsf hds solved
  have oo : IsOpen Ω₀ := (isOpen_extChartAt_target (I:=IM) c).prod isOpen_univ
  have ds₀ : ContDiffOn ℝ ∞ (fderiv ℝ free₀) Ω₀ := ss.fderiv_of_isOpen oo (by simp)
  have phi : ContDiffOn ℝ ∞ (Φ ∘ (chart₀).symm) (chart₀).target :=
    ((masterSlowMap_smooth (fundedTorusAxis n) raw hf).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have pull : MapsTo (Prod.fst : Host₀→Model) Ω₀ (chart₀).target := fun _ hz => hz.1
  have dphi : ContDiffOn ℝ ∞ (fun p : Host₀ => fderiv ℝ (Φ ∘ (chart₀).symm) p.1) Ω₀ :=
    (phi.fderiv_of_isOpen (isOpen_extChartAt_target (I:=IM) c) (by simp)).comp contDiff_fst.contDiffOn pull
  constructor
  · exact (join₀).contDiff.comp_contDiffOn ss
  · exact contDiffOn_const.clm_comp (ds₀.clm_comp (contDiffOn_const.clm_comp dphi))

/-- The whole ambient full shape and the unscaled angular derivative have one
finite-order price on a compact material chart and both closed phase intervals.
The price is chosen before any output frame or transfer history. -/
theorem nominalPacket_compact_jets (order : ℕ)
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ price>0,∀ i (x : M),x∈K i → ∀ a∈Metric.closedBall (0:Vel) Real.pi,
      ∀ t∈Icc (-Real.pi) Real.pi,∀ k≤order,
      let w : Host₀ := ((extChartAt IM (chart i)) x,a,t)
      ‖iteratedFDeriv ℝ k (A i) w‖≤price ∧ ‖iteratedFDeriv ℝ k (P i) w‖≤price := by
  intro A P
  let box := Metric.closedBall (0:Vel) Real.pi ×ˢ Icc (-Real.pi) Real.pi
  let B (i : J) : Set Host₀ := ((extChartAt IM (chart i)) '' K i) ×ˢ box
  let U (i : J) : Set Host₀ := (extChartAt IM (chart i)).target ×ˢ univ
  have comp (i : J) : IsCompact (B i) :=
    ((compact i).image_of_continuousOn ((continuousOn_extChartAt (I:=IM) (chart i)).mono (inside i))).prod
      ((isCompact_closedBall _ _).prod isCompact_Icc)
  have opened (i : J) : IsOpen (U i) :=
    (isOpen_extChartAt_target (I:=IM) (chart i)).prod isOpen_univ
  have sub (i : J) : B i⊆U i := by
    rintro w ⟨⟨x,hx,same⟩,_⟩
    refine ⟨?_,mem_univ _⟩
    rw [←same]
    exact (extChartAt IM (chart i)).map_source (inside i hx)
  have reg (i : J) : ContDiffOn ℝ ∞ (A i) (U i) ∧ ContDiffOn ℝ ∞ (P i) (U i) :=
    nominalPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j smooth hf hd hsf hds solved
  obtain ⟨p,hp,hA⟩ := compactChartFiniteOrders order A B U comp opened sub
    (fun i => (reg i).1.of_le (by simp))
  obtain ⟨q,hq,hP⟩ := compactChartFiniteOrders order P B U comp opened sub
    (fun i => (reg i).2.of_le (by simp))
  refine ⟨max p q,hp.trans_le (le_max_left _ _),?_⟩
  intro i x hx a ha t ht k hk w
  have mem : w∈B i := ⟨⟨x,hx,rfl⟩,ha,ht⟩
  exact ⟨(hA i k hk w mem).trans (le_max_left _ _),(hP i k hk w mem).trans (le_max_right _ _)⟩

/-- The complete observation is a Euclidean concatenation of the paid
coordinates and the projected weak coordinates. The input product uses
the maximum norm, so the bound is independent of the ordering and dimensions. -/
theorem completeObservationMap_norm_le_sqrt_two {N m h r : ℕ}
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) :
    ‖completeObservationMap names W b‖ ≤ Real.sqrt 2 := by
  classical
  refine (completeObservationMap names W b).opNorm_le_bound (Real.sqrt_nonneg 2) ?_
  intro z
  let y := completeObservationMap names W b z
  let u := b.symm (W.orthogonalProjectionOnto z.2)
  let paid := (EuclideanSpace.equiv (Fin (m+1)) ℝ).toLinearEquiv.toLinearMap.comp
    (LinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  let weak₀ := W.orthogonalProjectionOnto.toLinearMap.comp
    (LinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  have read (i : Fin h) : y i = packetStratumRows names b paid weak₀ z i := rfl
  have pay (i : Fin m) : y (names.symm (.inl i)) = z.1 i.castSucc := by
    simp only [read,packetStratumRows,LinearMap.pi_apply,names.apply_symm_apply,
      LinearMap.comp_apply,LinearMap.proj_apply] <;> rfl
  have last (j : Unit) : y (names.symm (.inr (.inl j))) = z.1 (Fin.last m) := by
    simp only [read,packetStratumRows,LinearMap.pi_apply,names.apply_symm_apply,
      LinearMap.comp_apply,LinearMap.proj_apply] <;> rfl
  have weak (i : Fin r) : y (names.symm (.inr (.inr i))) = u i := by
    simp only [read,packetStratumRows,LinearMap.pi_apply,names.apply_symm_apply]
    have H := b.inner_map_map ((EuclideanSpace.basisFun (Fin r) ℝ) i) (b.symm (weak₀ z))
    rw [b.apply_symm_apply,EuclideanSpace.basisFun_inner] at H
    exact H
  have split : ‖y‖^2 = ‖z.1‖^2 + ‖u‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq y, ← names.symm.sum_comp (fun i => (y i)^2),
      Fintype.sum_sum_type,Fintype.sum_sum_type,
      EuclideanSpace.real_norm_sq_eq z.1,Fin.sum_univ_castSucc (fun i : Fin (m+1) => (z.1 i)^2),
      EuclideanSpace.real_norm_sq_eq u]
    simp only [Fintype.sum_unique,pay,last,weak,add_assoc]
  have hu : ‖u‖ ≤ ‖z‖ := by
    calc
      _ = ‖W.orthogonalProjectionOnto z.2‖ := b.symm.norm_map _
      _ ≤ ‖z.2‖ := W.norm_orthogonalProjectionOnto_apply_le _
      _ ≤ ‖z‖ := norm_snd_le z
  change ‖y‖ ≤ Real.sqrt 2 * ‖z‖
  apply (sq_le_sq₀ (norm_nonneg y) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z))).mp
  rw [split,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2)
    (pow_le_pow_left₀ (norm_nonneg _) hu 2)

/-- The same jets read in any orthonormal normal coordinates and in any actual
row ordering. The output map is frozen at the tested point. -/
theorem nominalPacket_frozen_output_jets (order : ℕ)
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ price>0,∀ i (x : M),x∈K i → ∀ a∈Metric.closedBall (0:Vel) Real.pi,
      ∀ t∈Icc (-Real.pi) Real.pi,∀ k≤order,
      let w : Host₀ := ((extChartAt IM (chart i)) x,a,t)
      ∀ {h : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
        (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x) (dirs : Fin k→Host₀)
        (u : Model) (Q : Fibre),
      let carrier := completeObservationMap names (Nrm x) frame
      let cost := price*(∏ l,‖dirs l‖)
      ‖carrier (((iteratedFDeriv ℝ k (A i) w) dirs) Q)‖≤cost*‖Q‖ ∧
        ‖carrier ((((iteratedFDeriv ℝ k (P i) w) dirs) u) Q)‖≤cost*‖u‖*‖Q‖ := by
  intro A P
  obtain ⟨p,hp,all⟩ := nominalPacket_compact_jets b «D» raw z m ρ sf θ d ds ε δ C code weight
    Radii baseField spray parameter bounded j order chart K compact inside smooth hf hd hsf hds solved
  let cap := Real.sqrt 2
  have pos : 0<cap := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  refine ⟨cap*p,mul_pos pos hp,?_⟩
  intro i x hx a ha t ht k hk w h names frame dirs u Q carrier cost
  have price := all i x hx a ha t ht k hk
  let factor := ∏ l,‖dirs l‖
  have nn : 0≤factor := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have row : ‖carrier‖≤cap := completeObservationMap_norm_le_sqrt_two names (Nrm x) frame
  let Aval := (iteratedFDeriv ℝ k (A i) w) dirs
  let Pval := (iteratedFDeriv ℝ k (P i) w) dirs
  have hA : ‖Aval‖≤p*factor := ((iteratedFDeriv ℝ k (A i) w).le_opNorm dirs).trans
    (mul_le_mul_of_nonneg_right price.1 nn)
  have hP : ‖Pval‖≤p*factor := ((iteratedFDeriv ℝ k (P i) w).le_opNorm dirs).trans
    (mul_le_mul_of_nonneg_right price.2 nn)
  have measure (v : Obs₀) {bound : ℝ} (good : ‖v‖≤bound) : ‖carrier v‖≤cap*bound :=
    (carrier.le_opNorm v).trans (mul_le_mul row good (norm_nonneg _) pos.le)
  have vA := (Aval.le_opNorm Q).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg Q))
  have vP := (Pval.le_opNorm u).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg u))
  have vPQ := ((Pval u).le_opNorm Q).trans (mul_le_mul_of_nonneg_right vP (norm_nonneg Q))
  constructor
  · calc
      _ ≤ cap*((p*factor)*‖Q‖) := measure (Aval Q) vA
      _ = cost*‖Q‖ := by dsimp only [cost,factor]; ring
  · calc
      _ ≤ cap*((p*factor*‖u‖)*‖Q‖) := measure (Pval u Q) vPQ
      _ = cost*‖u‖*‖Q‖ := by dsimp only [cost,factor]; ring

local notation:max "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)
local notation "time₀" t => (fun x : M => freePacketTime weight bounded (x,t))
local notation "decode₀" => materialRawDecode (n:=n) parameter
local notation:max "cols₀" t:arg x:arg => (fun l => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray decode₀ (time₀ t) l x)
local notation "held₀" => nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε
local notation "res₀" => rotatedChartResidual «D» raw z m ρ sf θ d ds ε δ C code ord₄ materialRad baseField spray decode₀

/-- The nominal value evaluates the elected held and Fourier operators
on the same original tensor at a free angle and pulse phase. -/
theorem nominalPacketShape_original (x : M) (hx : x∈(chart₀).source)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (a : Vel) (t : ℝ) (Q : Fibre) :
    let T := (originalChartTensorEquiv j hx).symm Q
    let φ := fun i => (a i : Real.Angle)
    let G := Hold (x,φ,pulseMark x t)
    let R := originalFourierResidual «D» raw z sf ds x (fun l => ((cols₀ t x) l).toLinearMap) φ
    C₀ (chart₀ x,a,t) Q=((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ).symm (G T),(R T).val) := by
  intro T φ G R
  let y := (chartMaterialStressFrame j b c).symm Q
  have co : T=originalStressFrame b c x hx y := chartMaterialStressFrame_inverse j b hx Q
  have original : free₀ (chart₀ x,a,t) =
      (held₀ (chart₀ x,a,(pulseMark x t).val),res₀ (time₀ t) b c (chart₀ x,a,0)) := by
    apply Prod.ext
    · change held₀ (chart₀ x,a,(pulseMark ((chart₀).symm (chart₀ x)) t).val)=_
      rw [(chart₀).left_inv hx]
    · apply Finset.sum_congr rfl
      intro l _
      rfl
  change join₀ (free₀ (chart₀ x,a,t)) Q=_
  rw [original,co]
  apply Prod.ext
  · ext i
    exact nativeIntegerHeldChart_original b c «D» raw z m ρ θ d ds δ C code ε hf solved x hx a (pulseMark x t) y i
  · exact rotatedChartResidual_original «D» raw z m ρ sf θ d ds ε δ C code ord₄ materialRad baseField spray decode₀
      (time₀ t) b c hf x hx a 0 y

/-- The full nominal derivative reads the exact angular speed covector
at every free mark. Its equality holds for every physical output row. -/
theorem nominalPacketDerivative_original (x : M) (hx : x∈(chart₀).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (a : Vel) (t : ℝ) {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h→ℝ) (Q : Fibre) (v : Model) :
    let at₀ := (chart₀ x,a,t)
    let φ := fun i => (a i : Real.Angle)
    let T := (originalChartTensorEquiv j hx).symm Q
    let tangent := (chart_tangent_equiv hx).choose.symm v
    chartOutputCovector e (completeObservationMap names (Nrm x) frame (packetDerivative₀ at₀ v Q)) =
      physicalFastCovector «D» raw z sf d ds δ C code x T φ (cols₀ t x) names frame e tangent := by
  intro at₀ φ T tangent
  let ω := fderiv ℝ (Φ ∘ (chart₀).symm) (chart₀ x) v
  let arc := fun h : ℝ => a+h • ω
  let ins := fun a' : Vel => (chart₀ x,a',t)
  let reader := (chartOutputCovector e).comp (completeObservationMap names (Nrm x) frame)
  let evaluate : Val₀ →L[ℝ] ℝ := reader.comp ((ContinuousLinearMap.apply ℝ Obs₀ Q).comp join₀)
  have ss := freeMaterialPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight bounded materialRad
    baseField spray parameter c smooth hf hd hsf hds solved
  have inΩ : at₀∈Ω₀ := ⟨(chart₀).map_source hx,mem_univ _⟩
  have oo : IsOpen Ω₀ := (isOpen_extChartAt_target (I:=IM) c).prod isOpen_univ
  have base := (ss.contDiffAt (oo.mem_nhds inΩ)).differentiableAt (by simp)
  have vins := (hasFDerivAt_const (𝕜:=ℝ) a (chart₀ x)).prodMk
    ((hasFDerivAt_id (𝕜:=ℝ) a).prodMk (hasFDerivAt_const (𝕜:=ℝ) a t))
  have derivative := evaluate.hasFDerivAt.comp a (base.hasFDerivAt.comp a vins)
  have ds₀ : HasDerivAt arc ω 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const ω).const_add a
  have zero : arc 0=a := by simp [arc]
  have derAt : HasDerivAt (fun h : ℝ => evaluate (free₀ (ins (arc h))))
      (chartOutputCovector e (completeObservationMap names (Nrm x) frame (packetDerivative₀ at₀ v Q))) 0 := by
    let J := (ContinuousLinearMap.inr ℝ Model (Vel×ℝ)).comp (ContinuousLinearMap.inl ℝ Vel ℝ)
    have vd : HasFDerivAt (fun y : Vel => evaluate (free₀ (ins y)))
        (evaluate.comp ((fderiv ℝ free₀ at₀).comp J)) (arc 0) := by
      rw [zero]
      exact derivative
    exact vd.comp_hasDerivAt 0 ds₀
  apply derAt.unique
  have true₀ := physicalFastCovector_hasDerivAt «D» raw z m ρ sf θ d ds ε δ C code hf ord₄
    x (pulseMark x t) tangent φ T (cols₀ t x) names frame e
  apply true₀.congr_of_eventuallyEq
  filter_upwards with h
  have angle : (fun i => (((arc h) i:ℝ):Real.Angle))=torusLine φ ω h :=
    funext fun i => Real.Angle.coe_add _ _
  have read := nominalPacketShape_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j x hx hf solved (arc h) t Q
  change chartOutputCovector e (completeObservationMap names (Nrm x) frame (C₀ (chart₀ x,arc h,t) Q))=_
  rw [read,angle,completeObservationMap_on_packet,chartOutputCovector_apply,
    show ω=mvfderiv IM Φ x tangent from masterSpeed_in_chart «D» raw hf c x hx v]
  rfl

section Core

variable {μ : ChartSpace → UnitMark}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord₄ materialRad baseField μ}
  {old : Par} {a₀ : ChartSpace} {ha₀ : (old,a₀)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
local notation:max "site₀" p:arg u:arg => (u,(P.rawRead (p,u)).2)
local notation "cmp₀" => P.cubicCompression b old (site₀ old a₀)
  (P.within_support (materialRawDecode old,a₀) ha₀) imm
variable {onto₀ : Surjective cmp₀} {stress₀ : (cmp₀).ker} {sign : ℝ}
  {plane : Submodule ℝ Cov} {pivot : Fin (finrank ℝ Cov)}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (site₀ old a₀))) cmp₀ onto₀ stress₀ sign
    plane (Submodule.span ℝ (range (P.cubicBeta (site₀ old a₀)))) (originalMaterialPivot pivot)
    (P.cubicBeta (site₀ old a₀)) (P.cubicMask (site₀ old a₀)) n}
local notation:max "w₀" a:arg ξ:arg => ((parameter,a),ξ)
local notation "width₄" => (materialPulseInterval 4).2.1
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

/-- The signed point on the nominal full jet is purchased on the original
Gaussian core. All four contraction matrices are literally the elected
ones; neither a slow-jet error nor a cell-guard hypothesis enters here. -/
theorem MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (packetDerivative₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    L.terminalGroupTarget (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledWeakCubicSuccess labels j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign ∧
      (fr.comp (C₀ z₀)) (originalChartTensorEquiv j hx σ₀)=0 := by
  intro mark x z₀ fr des σ₀
  let w := w₀ u ξ
  let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
    materialRad baseField mark labels basis parameter
  let shape := chartNamedShape j hx packet.toLinearMap
  let hs := P.within_support (materialRawDecode parameter,u) hp
  let cot := P.cotangentReindex (site₀ parameter u) hs
  let move := cot.trans (originalChartCotangentEquiv hx)
  let Y := fun i => P.gaussianLeftTensor b old a₀ ha₀ imm parameter u hp (L.left group w i)
  let T := originalChartTensorEquiv j hx
  let table := fun row => fullShapeJetTableFor j metric coords (shape,des) (move (L.u group w))
    (move (L.right group w row)) (fun i => T (Y i))
  let original := L.gaussianMatrices b P (completeOutputOrder «D».beforePulse (n-1))
    (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1) w group
  have cols : cols₀ t x=materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter := by
    funext l
    rw [materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width₄ materialRad baseField spray]
    rw [pulse] <;> rfl
  have named : fr.comp (C₀ z₀)=shape := by
    apply ContinuousLinearMap.ext
    intro Q
    change completeObservationMap labels (Nrm x) basis (C₀ z₀ Q)=_
    rw [nominalPacketShape_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray
      parameter bounded c j x hx hf solved a t Q,angular,←pulse,cols,completeObservationMap_on_packet]
    rfl
  have matchEntry (ν row : Fin 2) (i k : Fin 96) :
      ((table ν).1.transpose*(table row).2) i k=((original.1 ν).transpose*original.2 row) i k := by
    let e := P.gaussianNormalRead parameter u hp labels basis (L.u group w) (L.right group w row)
    let tangent := originalStressTangent x (Y i) (cot (L.right group w ν))
    let chartV := (chart_tangent_equiv hx).choose tangent
    have left := L.terminal_contraction_apply w (sub hw) hp group ν row i k width₄ spray gonto
      labels basis j metric positive coords hx des
    have right := L.product_fast_read w (sub hw) hp group ν row i k width₄ spray hf gonto labels basis
    have equal := nominalPacketDerivative_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j x hx smooth hf hd hsf hds solved a t labels basis e (T (Y k)) chartV
    change chartOutputCovector e (fr (packetDerivative₀ z₀ chartV (T (Y k))))=physicalFastCovector «D» raw z sf d ds δ C code x
      (T.symm (T (Y k))) (fun i => (a i:Real.Angle)) (cols₀ t x) labels basis e
      ((chart_tangent_equiv hx).choose.symm chartV) at equal
    rw [LinearEquiv.symm_apply_apply,angular,cols] at equal
    have vv : (chart_tangent_equiv hx).choose.symm chartV=tangent :=
      (chart_tangent_equiv hx).choose.symm_apply_apply tangent
    rw [vv] at equal
    exact left.trans (equal.trans right.symm)
  have sameOriginal : P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
      (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
      L.u L.right L.left w group=pairStructuredReading original := by
    simp only [original,MaterialKernelPatch.RawSignedProgram.gaussianMatrices,
      MaterialKernelPatch.continuedGaussianTarget,dif_pos hp]
  have same : L.terminalGroupTarget w hp group labels basis j metric coords hx des=pairStructuredReading original := by
    change pairStructuredReading (fun i => (table i).1,fun i => (table i).2)=_
    rw [pairStructuredReading_prod,pairStructuredReading_prod]
    apply congrArg cubicStructuredReading
    funext ν row
    exact Matrix.ext (matchEntry ν row)
  have eqTarget := same.trans sameOriginal.symm
  refine ⟨eqTarget,?_,?_⟩
  · rw [named]
    have stored := L.installed_rows_at_core_of_jet_distance (g:=g) width₄ spray group v K low core sub w hw hp gonto
      labels basis j metric coords hx des (by rw [eqTarget,dist_self]; exact hlow)
    have weak := L.high_named_weak_independent w (sub hw) hp group width₄ spray gonto labels basis j metric positive hx
    exact ⟨move (L.u group w),fun i => move (L.right group w i),fun i => T (Y i),stored,weak⟩
  · let moved := P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ)
    let N := P.nativeStressAtMark b parameter u hp imm
    obtain ⟨_,_,_,_,_,_,onto,_,_⟩ := core w hw
    obtain ⟨_,lift,carriedTensor,_⟩ := P.gaussian_full_shape_pencil b width₄ spray parameter u hp imm onto gonto labels basis j hx
    have rep : (N moved).val=P.heldTensor b (site₀ parameter u) hs moved.val :=
      (P.heldTensor_eq_native_at_mark b (parameter,u) hp imm moved).symm
    have eqv : (lift moved).val=originalChartTensorEquiv j hx σ₀ :=
      (carriedTensor moved).trans (congrArg (originalChartTensorEquiv j hx) rep.symm)
    rw [named,←eqv]
    exact (lift moved).property

theorem MaterialKernelPatch.RawSignedProgram.nominal_core_installed_and_kernel
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (packetDerivative₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    L.terminalGroupTarget (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledCubicSuccess j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign ∧
      (fr.comp (C₀ z₀)) (originalChartTensorEquiv j hx σ₀)=0 := by
  have ans := MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
    b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j L
    g group v K low core hlow sub u ξ hw hp gonto hx a t angular pulse smooth hf hd hsf hds solved
    labels basis metric positive coords
  exact ⟨ans.1,ans.2.1.forget,ans.2.2⟩

theorem MaterialKernelPatch.RawSignedProgram.nominal_core_installed
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (packetDerivative₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    L.terminalGroupTarget (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledCubicSuccess j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign := by
  let h := MaterialKernelPatch.RawSignedProgram.nominal_core_installed_and_kernel
    b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j L
    g group v K low core hlow sub u ξ hw hp gonto hx a t angular pulse smooth hf hd hsf hds solved
    labels basis metric positive coords
  exact ⟨h.1,h.2.1⟩

end Core

section NominalUnitShell

local notation "TS₀" => TotalSpace (SymmetricSquare Model) (fun x : M => Old x)
local notation "Tr₀" => trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
local notation "Unit₀" g:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
  (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g materialRad baseField

/-- The chart coordinate of the actual tensor in the stress total space.
The chosen center determines the same primitive chart for all its fibers. -/
def nominalStressCoordinate (s : TS₀) : Fibre :=
  chartMaterialStressFrame j b c (NativeStress.coordinateEquiv b ((Tr₀ s).2))

theorem nominalStressCoordinate_at {x : M} (hx : x∈(chart₀).source) (Q : Old x) :
    nominalStressCoordinate b c j (TotalSpace.mk' (SymmetricSquare Model) x Q)=originalChartTensorEquiv j hx Q := by
  let e := NativeStress.coordinateEquiv b
  let T := (Tr₀).continuousLinearEquivAt ℝ x (spectral_stress_base hx)
  change chartMaterialStressFrame j b c (e (T Q))=_
  rw [←chartMaterialStressFrame_original j b hx]
  apply congrArg (originalChartTensorEquiv j hx)
  change T.symm (e.symm (e (T Q)))=Q
  rw [e.symm_apply_apply,T.symm_apply_apply]

theorem nominalStressCoordinate_continuousOn :
    ContinuousOn (nominalStressCoordinate b c j) (Tr₀).source :=
  (chartMaterialStressFrame j b c).toContinuousLinearEquiv.continuous.comp_continuousOn
    ((NativeStress.coordinateEquiv b).continuous.comp_continuousOn (Tr₀).continuousOn.snd)

/-- All marked unit tensors at the purchased rotation are compact. Both
signs use this identical shell. -/
theorem nominal_fixed_unit_shell_compact
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter) :
    IsCompact (Unit₀ g ∩ (fun y : MovingMark => y.val.1) ⁻¹' {parameter}) := by
  obtain ⟨r,hr,compact⟩ := movingUnitStressMarks_compact_near b «D» raw z m ρ sf θ d ds ε δ C code
    g ord₄ materialRad baseField imm parameter regular
  have cl : IsClosed ((fun y : MovingMark => y.val.1) ⁻¹' {parameter}) :=
    isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
  have eq : (Unit₀ g ∩ (fun y : MovingMark => y.val.1) ⁻¹' Metric.closedBall parameter r) ∩
      (fun y : MovingMark => y.val.1) ⁻¹' {parameter} =
      Unit₀ g ∩ (fun y : MovingMark => y.val.1) ⁻¹' {parameter} := by
    ext y
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨h,k⟩
      have kp : y.val.1=parameter := k
      exact ⟨⟨h,by rw [kp]; exact Metric.mem_closedBall_self hr.le⟩,k⟩
  rw [←eq]
  exact compact.inter_right cl

private theorem nominal_pulse_continuous (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) :
    Continuous (fun y : M×ℝ => pulseMark y.1 y.2) := by
  let lo := materialPulseLower 4
  let hi := materialPulseUpper 4
  let norm := freePacketTime weight bounded
  have cn : Continuous norm := (freePacketTime_smooth weight bounded smooth).continuous
  apply Continuous.subtype_mk
  have eq (z : M×ℝ) : ((pulseMark z.1 z.2):ℝ)=lo+(hi-lo)*(norm z:ℝ) := by
    change _=lo+(hi-lo)*((((pulseMark z.1 z.2):ℝ)-lo)/(hi-lo))
    field_simp [sub_ne_zero.mpr (materialPulseInterval 4).2.1.ne'] <;> ring
  have same : (fun z : M×ℝ => ((pulseMark z.1 z.2):ℝ)) = fun z => lo+(hi-lo)*(norm z:ℝ) := funext eq
  rw [same]
  exact continuous_const.add (continuous_const.mul (continuous_subtype_val.comp cn))

/-- A point records the actual chart coordinate, bounded representatives
of its original torus and pulse phases, and the original unit tensor. -/
def nominalUnitChartCore
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (materialCore : Set M) :
    Set (Host₀×Fibre) :=
  {z₁ | ∃ y : MovingMark, y∈Unit₀ g ∧ y.val.1=parameter ∧ y.val.2.1.proj∈materialCore ∧
    ∃ (a : Vel) (t : ℝ), a∈Metric.closedBall 0 Real.pi ∧ t∈Icc (-Real.pi) Real.pi ∧
      (fun i => (a i:Real.Angle))=y.val.2.2.1 ∧ pulseMark y.val.2.1.proj t=y.val.2.2.2 ∧
      ((chart₀ y.val.2.1.proj,a,t),nominalStressCoordinate b c j y.val.2.1)=z₁}

local notation:max "chartShell" g:arg core:arg => nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code
  weight Radii baseField parameter bounded c j (g) (core)

/-- The charted shell is the continuous image of the closed incidence
conditions on the compact physical unit shell and the two closed phase
domains, also at the endpoints of the pulse. -/
theorem nominalUnitChartCore_compact
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (materialCore : Set M)
    (compactCore : IsCompact materialCore) (inside : materialCore⊆(chart₀).source) :
    IsCompact (chartShell g materialCore) := by
  classical
  let S := Unit₀ g ∩ (fun y : MovingMark => y.val.1) ⁻¹' {parameter}
  have cs : IsCompact S := nominal_fixed_unit_shell_compact b «D» raw z m ρ sf θ d ds ε δ C code
    Radii baseField parameter g imm regular
  let X := MovingMark×(Vel×ℝ)
  let tensor (w : X) : TS₀ := w.1.val.2.1
  let foot (w : X) : M := (tensor w).proj
  let angle (w : X) := w.1.val.2.2.1
  let pulse (w : X) := w.1.val.2.2.2
  let torus (w : X) : Angles := fun i => (w.2.1 i : Real.Angle)
  have cv : Continuous (fun w : X => w.1.val) := continuous_subtype_val.comp continuous_fst
  have ct : Continuous tensor := cv.snd.fst
  have cf : Continuous foot := (FiberBundle.continuous_proj (SymmetricSquare Model) (fun x : M => Old x)).comp ct
  have ca : Continuous torus := continuous_pi fun i => by
    change Continuous (fun w : X => ((w.2.1 i : ℝ) : Real.Angle))
    fun_prop
  have cp : Continuous (fun w : X => pulseMark (foot w) w.2.2) :=
    (nominal_pulse_continuous weight bounded smooth).comp (cf.prodMk continuous_snd.snd)
  let box : Set X := S ×ˢ (Metric.closedBall 0 Real.pi ×ˢ Icc (-Real.pi) Real.pi)
  let H := ((box ∩ foot ⁻¹' materialCore) ∩ {w | torus w=angle w}) ∩
    {w : X | pulseMark (foot w) w.2.2=pulse w}
  have cb : IsCompact box := cs.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have ch : IsCompact H := ((cb.inter_right (compactCore.isClosed.preimage cf)).inter_right
      (isClosed_eq ca cv.snd.snd.fst)).inter_right (isClosed_eq cp cv.snd.snd.snd)
  let output (w : X) : Host₀×Fibre :=
    ((chart₀ (foot w),w.2.1,w.2.2),nominalStressCoordinate b c j (tensor w))
  have image : output '' H=chartShell g materialCore := by
    ext point
    constructor
    · rintro ⟨⟨y,a,t⟩,⟨⟨⟨⟨hy,ha,ht⟩,footAt⟩,angleAt⟩,pulseAt⟩,rfl⟩
      exact ⟨y,hy.1,hy.2,footAt,a,t,ha,ht,angleAt,pulseAt,rfl⟩
    · rintro ⟨y,hy,hp,footAt,a,t,ha,ht,angleAt,pulseAt,rfl⟩
      exact ⟨(y,a,t),⟨⟨⟨⟨⟨hy,hp⟩,ha,ht⟩,footAt⟩,angleAt⟩,pulseAt⟩,rfl⟩
  have domain (w : X) (h : w∈H) : foot w∈(chart₀).source := inside h.1.1.2
  have csp : ContinuousOn (fun w => chart₀ (foot w)) H :=
    (continuousOn_extChartAt (I:=IM) c).comp cf.continuousOn domain
  have sc : ContinuousOn (fun w => nominalStressCoordinate b c j (tensor w)) H :=
    (nominalStressCoordinate_continuousOn b c j).comp ct.continuousOn
      (fun w hw => (Tr₀).mem_source.mpr (spectral_stress_base (domain w hw)))
  rw [←image]
  exact ch.image_of_continuousOn ((csp.prodMk continuous_snd.continuousOn).prodMk sc)

theorem nominalUnitChartCore_in_target
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) {materialCore : Set M}
    (inside : materialCore⊆(chart₀).source) :
    ∀ w∈chartShell g materialCore,w.1.1∈(chart₀).target := by
  rintro _ ⟨y,_,_,foot,a,t,_,_,_,_,rfl⟩
  exact (chart₀).map_source (inside foot)

/-- At every point of the compact charted shell the elected signed
Gaussian room represents the *same* original stress. The chosen sign's
left/right groups supply the installed nominal jet on the entire output.
The physical stress satisfies the kernel equation for that very shape. -/
theorem FiniteGaussianChartRooms.nominal_weak_success_on_unit_core_of_patches
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (sign : ℝ) (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : ∀ x,CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∀ w∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i),
      let x := (extChartAt IM c).symm w.1.1
      let fr := completeObservationMap labels (Nrm x) (frame x)
      let shape := fr.comp (A w.1)
      let der := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
      shape w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords shape der w.2 sign := by
  intro c A D₁ w hw
  obtain ⟨y,hy,rawEq,foot,a,t,ha,ht,angle,pulse,rfl⟩ := hw
  obtain ⟨count,O,funded,cover⟩ := menu
  have around : y.val.1∈Metric.closedBall parameter r := by
    rw [rawEq]
    exact Metric.mem_closedBall_self hr
  obtain ⟨k,inO⟩ := cover y hy around
  obtain ⟨_,low,high,cost,hlow,_,_,room⟩ := funded k
  obtain ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,group,v,K,compact,sub,core,
    jetBounds,read,prices,hit⟩ := room
  obtain ⟨⟨⟨⟨p,u⟩,hp⟩,ξ⟩,within,exactMark⟩ := hit y inO
  have pe : p=parameter := (congrArg (fun y : MovingMark => y.val.1) exactMark).trans rawEq
  subst p
  subst y
  let x := (μ u).1.1
  have hx : x∈(extChartAt IM c).source := inside i foot
  have ae : (fun k => (a k:Real.Angle))=(μ u).2 := angle
  have pt : sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ (μ u).1.2=pulseMark x t := pulse.symm
  let lift := P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv _).symm ξ)
  let σ₀ := (P.nativeStressAtMark b parameter u hp imm lift).val
  let σᵢ := (P.intrinsicStressAtMark b parameter u hp imm lift).val
  have sameTensor : σᵢ=σ₀ :=
    (P.nativeStressAtMark_eq_tensor b parameter u hp imm lift).trans
      (P.heldTensor_eq_native_at_mark b (parameter,u) hp imm lift)
  have hG := MaterialKernelPatch.held_onto_from_dimensions (b:=b) (P:=P) imm u
    (P.within_support (materialRawDecode (n:=n) parameter,u) hp)
  have ans := MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
    b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j L
    g group v K low core (hk.trans hlow) sub u ξ within hp hG hx a t ae pt smooth hf hd hsf hds solved
    labels (frame x) metric positive coords
  let z₀ : Host₀ := ((extChartAt IM c) x,a,t)
  change let x' := (extChartAt IM c).symm ((extChartAt IM c) x)
         let fr := completeObservationMap labels (Nrm x') (frame x')
         let Q := nominalStressCoordinate b c j (TotalSpace.mk' (SymmetricSquare Model) x σᵢ)
         (fr.comp (A z₀)) Q=0 ∧ InstalledWeakCubicSuccess labels j metric coords (fr.comp (A z₀))
           ((ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ z₀)) Q sign
  rw [sameTensor,(extChartAt IM c).left_inv hx,nominalStressCoordinate_at b c j hx σ₀]
  exact ⟨ans.2.2,ans.2.1⟩

theorem FiniteGaussianChartRooms.nominal_weak_success_on_unit_core
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (sign : ℝ) (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) (gonto : ∀ k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4),Surjective (Hold k))
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : ∀ x,CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∀ w∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i),
      let x := (extChartAt IM c).symm w.1.1
      let fr := completeObservationMap labels (Nrm x) (frame x)
      let shape := fr.comp (A w.1)
      let der := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
      shape w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords shape der w.2 sign := by
  exact FiniteGaussianChartRooms.nominal_weak_success_on_unit_core_of_patches
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old sign order r κ jets total geometry hr hk
    chart cores inside menu i smooth hf hd hsf hds solved labels frame metric positive coords

theorem FiniteGaussianChartRooms.nominal_success_on_unit_core
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (sign : ℝ) (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) (gonto : ∀ k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4),Surjective (Hold k))
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : ∀ x,CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∀ w∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i),
      let x := (extChartAt IM c).symm w.1.1
      let fr := completeObservationMap labels (Nrm x) (frame x)
      let shape := fr.comp (A w.1)
      let der := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
      shape w.2=0 ∧ InstalledCubicSuccess j metric coords shape der w.2 sign := by
  have strong := FiniteGaussianChartRooms.nominal_weak_success_on_unit_core_of_patches
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old sign order r κ jets total geometry hr hk
    chart cores inside menu i smooth hf hd hsf hds solved labels frame metric positive coords
  intro c A D₁ w hw
  exact ⟨(strong w hw).1,(strong w hw).2.forget⟩

/-- Total kernel section for an early field. On the entire compact
source it is the second Euclidean coordinate, hence continuous even
if the shape changes rank away from that source. -/
def nominalKernelSection {A : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (shape : A×Fibre→Fibre→L[ℝ] V) (w : A×Fibre) : (shape w).ker :=
  if h : shape w w.2=0 then ⟨w.2,h⟩ else 0

theorem nominalKernelSection_on {A : Type*} [TopologicalSpace A] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (shape : A×Fibre→Fibre→L[ℝ] V)
    (B : Set (A×Fibre)) (inside : ∀ w∈B,shape w w.2=0) :
    EqOn (fun w => ((nominalKernelSection shape w : (shape w).ker) : Fibre)) Prod.snd B ∧
      ContinuousOn (fun w => ((nominalKernelSection shape w : (shape w).ker) : Fibre)) B := by
  have eq : EqOn (fun w => ((nominalKernelSection shape w : (shape w).ker) : Fibre)) Prod.snd B := by
    intro w hw
    simp only [nominalKernelSection,dif_pos (inside w hw)]
  exact ⟨eq,continuous_snd.continuousOn.congr eq⟩

/-- Full early fields for P04's orthogonal-output sampling. Both signs
use one compact set of real chart coordinates and one nominal pair of
operators. For either sign the corresponding earlier Gaussian numerical
room supplies its own group at each original physical unit stress. -/
theorem FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields_of_menus
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    IsCompact B ∧ (∀ w∈B,w.1.1∈(extChartAt IM c).target) ∧
      ContinuousOn (fun w : Host₀×Fibre => A w.1) B ∧
      ContinuousOn (fun w : Host₀×Fibre => D₁ w.1) B ∧
      ∀ sign : ℝ,sign=1 ∨ sign= -1 → ∀ w∈B,
        let x := (extChartAt IM c).symm w.1.1
        ∀ frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x,
        let fr := completeObservationMap labels (Nrm x) frame
        let C₁ := fr.comp (A w.1)
        let D₂ := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
        C₁ w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords C₁ D₂ w.2 sign := by
  intro c B A D₁
  have compact : IsCompact B := nominalUnitChartCore_compact b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField parameter bounded c j g imm regular smooth (cores i) (compactCores i) (inside i)
  have hit : ∀ w∈B,w.1.1∈(extChartAt IM c).target :=
    nominalUnitChartCore_in_target b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField parameter bounded c j g (inside i)
  have into : MapsTo (Prod.fst : Host₀×Fibre→Host₀) B
      ((extChartAt IM c).target ×ˢ (univ : Set (Vel×ℝ))) := fun w hw => ⟨hit w hw,mem_univ _⟩
  have dif := nominalPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter
    bounded c j smooth hf hd hsf hds solved
  refine ⟨compact,hit,dif.1.continuousOn.comp continuous_fst.continuousOn into,
    dif.2.continuousOn.comp continuous_fst.continuousOn into,?_⟩
  intro sign hs w hw x frame
  classical
  have dim : ∀ z : M,Nonempty (CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm z) := by
    intro z₀
    let p := originalGaussianBasis (f:=f) imm x
    let q := originalGaussianBasis (f:=f) imm z₀
    exact ⟨(frame.trans p.symm).trans q⟩
  let frames (z₀ : M) : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm z₀ :=
    if e : z₀=x then e.symm ▸ frame else (dim z₀).some
  have frames_at : frames x=frame := by simp [frames]
  have win := FiniteGaussianChartRooms.nominal_weak_success_on_unit_core_of_patches
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old sign order
    r κ jets total geometry hr hk chart cores inside (menus sign hs) i smooth hf hd hsf hds solved
    labels frames metric positive coords w hw
  change let fr := completeObservationMap labels (Nrm x) (frames x)
         (fr.comp (A w.1)) w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords (fr.comp (A w.1))
           ((ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)) w.2 sign at win
  simpa only [frames_at] using win

theorem FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    IsCompact B ∧ (∀ w∈B,w.1.1∈(extChartAt IM c).target) ∧
      ContinuousOn (fun w : Host₀×Fibre => A w.1) B ∧
      ContinuousOn (fun w : Host₀×Fibre => D₁ w.1) B ∧
      ∀ sign : ℝ,sign=1 ∨ sign= -1 → ∀ w∈B,
        let x := (extChartAt IM c).symm w.1.1
        ∀ frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x,
        let fr := completeObservationMap labels (Nrm x) frame
        let C₁ := fr.comp (A w.1)
        let D₂ := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
        C₁ w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords C₁ D₂ w.2 sign := by
  exact FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields_of_menus
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old regular order r κ jets total geometry hr hk
    chart cores compactCores inside menus i smooth hf hd hsf hds solved labels metric positive coords

theorem FiniteGaussianChartRooms.nominal_unit_sampling_fields_of_menus
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    IsCompact B ∧ (∀ w∈B,w.1.1∈(extChartAt IM c).target) ∧
      ContinuousOn (fun w : Host₀×Fibre => A w.1) B ∧
      ContinuousOn (fun w : Host₀×Fibre => D₁ w.1) B ∧
      ∀ sign : ℝ,sign=1 ∨ sign= -1 → ∀ w∈B,
        let x := (extChartAt IM c).symm w.1.1
        ∀ frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x,
        let fr := completeObservationMap labels (Nrm x) frame
        let C₁ := fr.comp (A w.1)
        let D₂ := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
        C₁ w.2=0 ∧ InstalledCubicSuccess j metric coords C₁ D₂ w.2 sign := by
  have strong := FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields_of_menus
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old regular order r κ jets total geometry hr hk
    chart cores compactCores inside menus i smooth hf hd hsf hds solved labels metric positive coords
  intro c B A D₁
  refine ⟨strong.1,strong.2.1,strong.2.2.1,strong.2.2.2.1,?_⟩
  intro sign hs w hw x frame
  have paid := strong.2.2.2.2 sign hs w hw frame
  exact ⟨paid.1,paid.2.forget⟩

theorem FiniteGaussianChartRooms.nominal_unit_sampling_fields
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    IsCompact B ∧ (∀ w∈B,w.1.1∈(extChartAt IM c).target) ∧
      ContinuousOn (fun w : Host₀×Fibre => A w.1) B ∧
      ContinuousOn (fun w : Host₀×Fibre => D₁ w.1) B ∧
      ∀ sign : ℝ,sign=1 ∨ sign= -1 → ∀ w∈B,
        let x := (extChartAt IM c).symm w.1.1
        ∀ frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x,
        let fr := completeObservationMap labels (Nrm x) frame
        let C₁ := fr.comp (A w.1)
        let D₂ := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
        C₁ w.2=0 ∧ InstalledCubicSuccess j metric coords C₁ D₂ w.2 sign := by
  exact FiniteGaussianChartRooms.nominal_unit_sampling_fields_of_menus
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old regular order r κ jets total geometry hr hk
    chart cores compactCores inside menus i smooth hf hd hsf hds solved labels metric positive coords

section ClosedRepresentative

/-- Period reduction of a real pulse phase, including both endpoints of
the chosen closed real interval. -/
def nominalPulseRepresentative (t : ℝ) : ℝ := (t : Real.Angle).toReal

private theorem nominalPulseRepresentative_period (t : ℝ) :
    ∃ k : ℤ,t=nominalPulseRepresentative t+(k:ℝ)*(2*Real.pi) := by
  let s := nominalPulseRepresentative t
  have equal : (t:Real.Angle)=(s:Real.Angle) := (Real.Angle.coe_toReal _).symm
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp equal
  refine ⟨k,?_⟩
  change t=s+(k:ℝ)*(2*Real.pi)
  rw [mul_comm (k:ℝ)]
  linarith only [hk]

theorem nominalPulseRepresentative_mem (t : ℝ) :
    nominalPulseRepresentative t∈Icc (-Real.pi) Real.pi :=
  ⟨(Real.Angle.neg_pi_lt_toReal _).le,Real.Angle.toReal_le_pi _⟩

theorem nominalPulseRepresentative_mark (x : M) (t : ℝ) :
    pulseMark x (nominalPulseRepresentative t)=pulseMark x t := by
  let s := nominalPulseRepresentative t
  obtain ⟨k,hk⟩ := nominalPulseRepresentative_period t
  have per : Periodic (fun z : ℝ => pulseMark x z) (2*Real.pi) := by
    intro u
    apply Subtype.ext
    change Real.sqrt (pulseWeightSquare (fun i => weight i x,u+2*Real.pi))=
      Real.sqrt (pulseWeightSquare (fun i => weight i x,u))
    rw [pulseWeightSquare_periodic _ u]
  exact ((congrArg (fun z : ℝ => pulseMark x z) hk).trans (per.int_mul k s)).symm

/-- The entire free packet and its full Fréchet derivative agree at
the canonical scalar phase and the closed representative. Translation
acts identically on every spatial and angular tangent. -/
theorem freeMaterialPacket_on_closed_representative (t : ℝ) :
    ∀ (u : Model) (a : Vel),
      free₀ (u,a,nominalPulseRepresentative t)=free₀ (u,a,t) ∧
      fderiv ℝ free₀ (u,a,nominalPulseRepresentative t)=fderiv ℝ free₀ (u,a,t) := by
  let s := nominalPulseRepresentative t
  obtain ⟨k,hk⟩ := nominalPulseRepresentative_period t
  let T : ℝ := (k:ℝ)*(2*Real.pi)
  let shift : Host₀ := (0,0,T)
  have per (u : Model) (a : Vel) :=
    freeMaterialPacket_periodic b «D» raw z m ρ sf θ d ds ε δ C code weight bounded materialRad
      baseField spray parameter c u a
  have translate (y : Host₀) : free₀ (y+shift)=free₀ y := by
    rcases y with ⟨u,a,pulse⟩
    change free₀ (u+0,a+0,pulse+T)=free₀ (u,a,pulse)
    simpa only [add_zero] using (per u a).int_mul k pulse
  have fEq : (fun y : Host₀ => free₀ (y+shift))=free₀ := funext translate
  intro u a
  have move : (u,a,s)+shift=(u,a,t) := by
    change (u+0,a+0,s+T)=(u,a,t)
    simpa only [add_zero] using congrArg (fun p : ℝ => (u,a,p)) hk.symm
  constructor
  · calc
      _ = free₀ ((u,a,s)+shift) := (translate _).symm
      _ = free₀ (u,a,t) := congrArg free₀ move
  · have got := fderiv_comp_add_right (𝕜:=ℝ) (f:=free₀) (x:=(u,a,s)) shift
    rwa [fEq,move] at got

/-- Equality of the complete nominal pair used by the sampling guard.
It holds before a material output basis or a particular row is chosen. -/
theorem nominalPacket_on_closed_representative (u : Model) (a : Vel) (t : ℝ) :
    (C₀ (u,a,nominalPulseRepresentative t),packetDerivative₀ (u,a,nominalPulseRepresentative t))=
      (C₀ (u,a,t),packetDerivative₀ (u,a,t)) := by
  obtain ⟨A,D₁⟩ := freeMaterialPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c t u a
  apply Prod.ext
  · exact congrArg join₀ A
  · let insert := (ContinuousLinearMap.inr ℝ Model (Vel×ℝ)).comp (ContinuousLinearMap.inl ℝ Vel ℝ)
    let speed := fderiv ℝ (Φ ∘ (chart₀).symm) u
    exact congrArg (fun T : Host₀→L[ℝ] Val₀ => (join₀).comp (T.comp (insert.comp speed))) D₁

/-- Derivatives of every order agree after moving the pulse by its full
integer period. The argument translates the whole ambient domain, including
the spatial and angular variables. It differentiates the unwrapped packet. -/
theorem nominalPacket_pulse_jet_eq (k : ℕ) (u : Model) (a : Vel) (t : ℝ) :
    iteratedFDeriv ℝ k C₀ (u,a,nominalPulseRepresentative t)=iteratedFDeriv ℝ k C₀ (u,a,t) ∧
    iteratedFDeriv ℝ k packetDerivative₀ (u,a,nominalPulseRepresentative t)=iteratedFDeriv ℝ k packetDerivative₀ (u,a,t) := by
  let t₀ := nominalPulseRepresentative t
  obtain ⟨l,cover⟩ := nominalPulseRepresentative_period t
  let shift : Host₀ := (0,0,(l:ℝ)*(2*Real.pi))
  have free (y : Host₀) : free₀ (y+shift)=free₀ y := by
    rcases y with ⟨u₁,a₁,p₁⟩
    change free₀ (u₁+0,a₁+0,p₁+(l:ℝ)*(2*Real.pi))=free₀ (u₁,a₁,p₁)
    simpa only [add_zero] using (freeMaterialPacket_periodic b «D» raw z m ρ sf θ d ds ε δ C code
      weight bounded materialRad baseField spray parameter c u₁ a₁).int_mul l p₁
  have dFree (y : Host₀) : fderiv ℝ free₀ (y+shift)=fderiv ℝ free₀ y := by
    have hf := fderiv_comp_add_right (𝕜:=ℝ) (f:=free₀) (x:=y) shift
    rw [show (fun y : Host₀ => free₀ (y+shift))=free₀ from funext free] at hf
    exact hf.symm
  have vShift (y : Host₀) : C₀ (y+shift)=C₀ y := congrArg join₀ (free y)
  let insert := (ContinuousLinearMap.inr ℝ Model (Vel×ℝ)).comp (ContinuousLinearMap.inl ℝ Vel ℝ)
  have jShift (y : Host₀) : packetDerivative₀ (y+shift)=packetDerivative₀ y := by
    change (join₀).comp ((fderiv ℝ free₀ (y+shift)).comp (insert.comp
      (fderiv ℝ (Φ ∘ (chart₀).symm) (y.1+0))))=
      (join₀).comp ((fderiv ℝ free₀ y).comp (insert.comp (fderiv ℝ (Φ ∘ (chart₀).symm) y.1)))
    rw [add_zero,dFree]
  have move : (u,a,t₀)+shift=(u,a,t) := by
    change (u+0,a+0,t₀+(l:ℝ)*(2*Real.pi))=(u,a,t)
    simpa only [add_zero] using congrArg (fun p : ℝ => (u,a,p)) cover.symm
  have value := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=C₀) k shift (u,a,t₀)
  have derivative := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=packetDerivative₀) k shift (u,a,t₀)
  rw [show (fun y : Host₀ => C₀ (y+shift))=C₀ from funext vShift,move] at value
  rw [show (fun y : Host₀ => packetDerivative₀ (y+shift))=packetDerivative₀ from funext jShift,move] at derivative
  exact ⟨value,derivative⟩

/-- The same earlier price controls every actual unwrapped pulse phase
of a later history, even at a cut of the principal pulse representative. -/
theorem nominalPacket_unrestricted_pulse_jets (order : ℕ)
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ price>0,∀ i (x : M),x∈K i → ∀ a∈Metric.closedBall (0:Vel) Real.pi,
      ∀ t : ℝ,∀ k≤order,
      let w : Host₀ := ((extChartAt IM (chart i)) x,a,t)
      ∀ {h : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
        (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x) (dirs : Fin k→Host₀)
        (u : Model) (Q : Fibre),
      let carrier := completeObservationMap names (Nrm x) frame
      let cost := price*(∏ l,‖dirs l‖)
      ‖carrier (((iteratedFDeriv ℝ k (A i) w) dirs) Q)‖≤cost*‖Q‖ ∧
        ‖carrier ((((iteratedFDeriv ℝ k (P i) w) dirs) u) Q)‖≤cost*‖u‖*‖Q‖ := by
  intro A P
  obtain ⟨price,pos₀,all⟩ := nominalPacket_frozen_output_jets b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded j order chart K compact inside smooth hf hd hsf hds solved
  refine ⟨price,pos₀,?_⟩
  intro i x hx a ha t k hk w h names frame dirs u Q carrier cost
  let p := (extChartAt IM (chart i)) x
  let t₀ := nominalPulseRepresentative t
  have eq := nominalPacket_pulse_jet_eq b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
    spray parameter bounded (chart i) j k p a t
  change iteratedFDeriv ℝ k (A i) (p,a,t₀)=iteratedFDeriv ℝ k (A i) w ∧
    iteratedFDeriv ℝ k (P i) (p,a,t₀)=iteratedFDeriv ℝ k (P i) w at eq
  have base := all i x hx a ha t₀ (nominalPulseRepresentative_mem t) k hk names frame dirs u Q
  change ‖carrier (((iteratedFDeriv ℝ k (A i) (p,a,t₀)) dirs) Q)‖≤cost*‖Q‖ ∧
    ‖carrier ((((iteratedFDeriv ℝ k (P i) (p,a,t₀)) dirs) u) Q)‖≤cost*‖u‖*‖Q‖ at base
  rwa [eq.1,eq.2] at base

/-- A single pair of full operator bounds applies at every actual pulse phase and
in any subsequently chosen orthonormal output frame. The angle is the centered
angle of the material history for any positive terminal width. -/
theorem nominalPacket_complete_first_price
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i,IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ K₁>0,∀ (s:TerminalMetricBudget.Scale) (i:J) (x:M),x∈K i → ∀ t:ℝ,
      let w : Host₀ := ((extChartAt IM (chart i)) x,centeredMaterialAngle Φ (s:ℝ) x,t)
      ∀ {h:ℕ} (names:Fin h≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))
        (frame:CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x),
      let carrier := completeObservationMap names (Nrm x) frame
      ‖carrier.comp (A i w)‖≤K₁ ∧
      ‖((ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h)) carrier).comp (P i w)‖≤K₁ := by
  intro A P
  obtain ⟨price,pos₁,all⟩ := nominalPacket_compact_jets b «D» raw z m ρ sf θ d ds ε δ C code weight
    Radii baseField spray parameter bounded j 0 chart K compact inside smooth hf hd hsf hds solved
  let cap := Real.sqrt 2
  have pos₂ : 0<cap := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  refine ⟨cap*price,mul_pos pos₂ pos₁,?_⟩
  intro s i x hx t w h names frame carrier
  let a := centeredMaterialAngle Φ (s:ℝ) x
  have ha : a∈Metric.closedBall 0 Real.pi := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound Φ (s:ℝ) x
  let w₀ : Host₀ := ((extChartAt IM (chart i)) x,a,nominalPulseRepresentative t)
  have base : ‖A i w₀‖≤price ∧ ‖P i w₀‖≤price := by
    simpa only [norm_iteratedFDeriv_zero] using
      all i x hx a ha (nominalPulseRepresentative t) (nominalPulseRepresentative_mem t) 0 (Nat.zero_le _)
  have same : (A i w₀,P i w₀)=(A i w,P i w) :=
    nominalPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray
      parameter bounded (chart i) j ((extChartAt IM (chart i)) x) a t
  have val := congrArg Prod.fst same
  have jet := congrArg Prod.snd same
  change A i w₀=A i w at val
  change P i w₀=P i w at jet
  rw [val,jet] at base
  have fc : ‖carrier‖≤cap := completeObservationMap_norm_le_sqrt_two names (Nrm x) frame
  let post := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h)) carrier
  have pc : ‖post‖≤‖carrier‖ := post.opNorm_le_bound (norm_nonneg _) (fun T => carrier.opNorm_comp_le T)
  exact ⟨(carrier.opNorm_comp_le _).trans (mul_le_mul fc base.1 (norm_nonneg _) pos₂.le),
    (post.opNorm_comp_le _).trans (mul_le_mul (pc.trans fc) base.2 (norm_nonneg _) pos₂.le)⟩

/-- At the actual terminal angle and the unwrapped phase of the original
inner pulse, one coefficient price applies before either width and before
any output frame is chosen. The derivatives are those of the two ambient
packet fields in the material, angle and pulse variables. -/
theorem nominalPacket_historical_jets (order : ℕ)
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ price>0,∀ s rp : TerminalMetricBudget.Scale,∀ i (x : M),x∈K i → ∀ k≤order,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let w : Host₀ := ((extChartAt IM (chart i)) x,angle,t)
      ∀ {h : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
        (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x) (dirs : Fin k→Host₀)
        (u : Model) (Q : Fibre),
      let carrier := completeObservationMap names (Nrm x) frame
      let cost := price*(∏ l,‖dirs l‖)
      ‖carrier (((iteratedFDeriv ℝ k (A i) w) dirs) Q)‖≤cost*‖Q‖ ∧
        ‖carrier ((((iteratedFDeriv ℝ k (P i) w) dirs) u) Q)‖≤cost*‖u‖*‖Q‖ := by
  intro A P
  obtain ⟨price,hprice,purchase⟩ := nominalPacket_unrestricted_pulse_jets b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded j order chart K compact inside smooth hf hd hsf hds solved
  refine ⟨price,hprice,?_⟩
  intro s rp i x hx k hk angle t w h names frame dirs u Q carrier cost
  have ha : angle∈Metric.closedBall 0 Real.pi := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound Φ (s:ℝ) x
  exact purchase i x hx angle ha t k hk names frame dirs u Q

/-- The canonical phase from the admitted terminal history yields an
actual point in the previously purchased charted unit shell. The point
uses the very same material tensor as the terminal row. -/
theorem nominalUnitChartCore_contains_terminal
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source) (x : M) (hx : x∈materialCore)
    (s : TerminalMetricBudget.Scale) (Q : Old x)
    (unit : stressMetricForm g x Q Q=1)
    (kernel : Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
      (materialRawDecode parameter) (x,angles₀ s x,pulse₁ x)) :
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
    let h := (chart₀ x,a,nominalPulseRepresentative t)
    let k := (chart₀ x,a,t)
    (h,originalChartTensorEquiv j (inside hx) Q)∈chartShell g materialCore ∧
      pulseMark x (nominalPulseRepresentative t)=pulse₁ x ∧
      (C₀ h,packetDerivative₀ h)=(C₀ k,packetDerivative₀ k) := by
  intro a t h k
  let vm : TS₀ := TotalSpace.mk' (SymmetricSquare Model) x Q
  let y : MovingMark := ⟨(parameter,vm,angles₀ s x,pulse₁ x),kernel⟩
  have yunit : y∈Unit₀ g := unit
  have ua : a∈Metric.closedBall 0 Real.pi := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound Φ (s:ℝ) x
  have angle : (fun i => (a i:Real.Angle))=angles₀ s x := by
    simpa only [sub_self,smul_zero,add_zero] using centeredMaterialAngle_reduces Φ (s:ℝ) x x
  have actualPulse : pulse₁ x=pulseMark x t := by
    exact congrFun (incomingPulseMark_eq_weights data₁ graphCols graph₀ priorStageₜ graphValid
      (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
        (graphValid).weight_abs) x
  have pt : pulseMark x (nominalPulseRepresentative t)=pulse₁ x :=
    (nominalPulseRepresentative_mark weight bounded x t).trans actualPulse.symm
  refine ⟨?_,pt,nominalPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j (chart₀ x) a t⟩
  refine ⟨y,yunit,rfl,hx,a,nominalPulseRepresentative t,ua,nominalPulseRepresentative_mem t,angle,pt,?_⟩
  exact Prod.ext rfl (nominalStressCoordinate_at b c j (inside hx) Q)

end ClosedRepresentative

section UnitKernelTransport

variable {S₁ N₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]

/-- The unscaled coefficient and the residual demand on the kernel add to
the original full demand on each stress, including those outside the kernel. -/
theorem completeMeanReaders_decompose (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) (Q : S₁) :
    (completeMeanReaders metric F).1 demand (F Q) +
      (completeMeanReaders metric F).2 demand Q=demand Q := by
  change demand (metricRowRightInverse metric F (F Q))+
    demand (Q-metricRowRightInverse metric F (F Q))=demand Q
  rw [map_sub]
  abel

/-- Part of the same full demand carried by the rows, pulled back to the
whole stress space. -/
def fullRowDemand (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (F : S₁→L[ℝ] N₁)
    (demand : StrongDual ℝ S₁) : StrongDual ℝ S₁ :=
  (metricRowCoefficient metric F demand).comp F

/-- Part of that demand evaluated on the actual weighted kernel projection. -/
def fullKernelDemand (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (F : S₁→L[ℝ] N₁)
    (demand : StrongDual ℝ S₁) : StrongDual ℝ S₁ :=
  demand.comp (metricKernelProjection metric F)

theorem fullDemandParts_sum (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) :
    fullRowDemand metric F demand+fullKernelDemand metric F demand=demand := by
  ext Q
  exact completeMeanReaders_decompose metric F demand Q

/-- The full-demand decomposition and its coefficient identities hold for
the canonical operators at every row. In the singular case their total
inverse is zero; no surjectivity or positivity is needed for these identities. -/
theorem fullDemandParts_exact_canonical (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) :
    fullRowDemand metric F demand+fullKernelDemand metric F demand=demand ∧
    (∀ Q∈F.ker,fullRowDemand metric F demand Q=0 ∧ fullKernelDemand metric F demand Q=demand Q) ∧
    metricRowCoefficient metric F (fullRowDemand metric F demand)=metricRowCoefficient metric F demand ∧
    metricRowCoefficient metric F (fullKernelDemand metric F demand)=0 := by
  let R := metricRowRightInverse metric F
  have absorb (w : N₁) : R (F (R w)) = R w := by
    by_cases inv : (metricRowGram metric F).IsInvertible
    · have right : Function.RightInverse R F := fun y => inv.self_apply_inverse y
      exact congrArg R (right w)
    · have zeroR : metricRowRightInverse metric F = 0 := by
        rw [metricRowRightInverse, ContinuousLinearMap.inverse_of_not_isInvertible inv,
          ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
      simp only [R, zeroR, _root_.zero_apply]
  refine ⟨fullDemandParts_sum metric F demand,?_,?_,?_⟩
  · intro Q hQ
    have zero : F Q=0 := hQ
    constructor
    · change demand (R (F Q))=0
      rw [zero,map_zero,map_zero]
    · change demand (metricKernelProjection metric F Q)=demand Q
      rw [metricKernelProjection_of_mem metric F Q hQ]
  · ext w
    change demand (R (F (R w)))=demand (R w)
    rw [absorb w]
  · ext w
    change demand (R w-R (F (R w)))=0
    rw [absorb w,sub_self,map_zero]

/-- The original full-row interface specializes the canonical identities. -/
theorem fullDemandParts_exact (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (F : S₁→L[ℝ] N₁)
    (onto : Surjective F) (demand : StrongDual ℝ S₁) :
    fullRowDemand metric F demand+fullKernelDemand metric F demand=demand ∧
    (∀ Q∈F.ker,fullRowDemand metric F demand Q=0 ∧ fullKernelDemand metric F demand Q=demand Q) ∧
    metricRowCoefficient metric F (fullRowDemand metric F demand)=metricRowCoefficient metric F demand ∧
    metricRowCoefficient metric F (fullKernelDemand metric F demand)=0 := by
  exact fullDemandParts_exact_canonical metric F demand

/-- The same scalar weight is applied to both full demands. Only the
row part contributes to the true normal coefficient. -/
theorem fullDemandParts_weighted_canonical (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) (weight : ℝ) :
    let a := weight • fullRowDemand metric F demand
    let b := weight • fullKernelDemand metric F demand
    a+b=weight • demand ∧ (∀ Q∈F.ker,a Q=0 ∧ b Q=weight*demand Q) ∧
      metricRowCoefficient metric F a=weight • metricRowCoefficient metric F demand ∧
      metricRowCoefficient metric F b=0 := by
  intro a b
  obtain ⟨sum,split,same,zero⟩ := fullDemandParts_exact_canonical metric F demand
  have scale (T : StrongDual ℝ S₁) :
      metricRowCoefficient metric F (weight • T)=weight • metricRowCoefficient metric F T := by
    ext w
    rfl
  constructor
  · exact (smul_add weight _ _).symm.trans (congrArg (fun T : StrongDual ℝ S₁ => weight • T) sum)
  refine ⟨?_,(scale _).trans (congrArg (fun T : StrongDual ℝ N₁ => weight • T) same),?_⟩
  · intro Q h
    change weight*fullRowDemand metric F demand Q=0 ∧ weight*fullKernelDemand metric F demand Q=weight*demand Q
    exact ⟨(congrArg (fun v : ℝ => weight*v) (split Q h).1).trans (mul_zero weight),
      congrArg (fun v : ℝ => weight*v) (split Q h).2⟩
  · change metricRowCoefficient metric F (weight • fullKernelDemand metric F demand)=0
    rw [scale,zero,smul_zero]

/-- The original weighted full-row interface retains the identical decomposition. -/
theorem fullDemandParts_weighted (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (F : S₁→L[ℝ] N₁)
    (onto : Surjective F) (demand : StrongDual ℝ S₁) (weight : ℝ) :
    let a := weight • fullRowDemand metric F demand
    let b := weight • fullKernelDemand metric F demand
    a+b=weight • demand ∧ (∀ Q∈F.ker,a Q=0 ∧ b Q=weight*demand Q) ∧
      metricRowCoefficient metric F a=weight • metricRowCoefficient metric F demand ∧
      metricRowCoefficient metric F b=0 := by
  exact fullDemandParts_weighted_canonical metric F demand weight

/-- Naturality of the entire weighted right inverse and kernel projection
under actual equivalences of both stress and output. The two domain
metrics are related by their full bilinear identity. -/
theorem fullMetricRow_transport {S₂ N₂ : Type*} [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
    [FiniteDimensional ℝ S₂] [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (pos₂ : ∀ Q:S₂,Q≠0→0<metric₂ Q Q)
    (F : S₁→L[ℝ] N₁) (G : S₂→L[ℝ] N₂) (onto : Surjective F)
    (source : S₁≃L[ℝ] S₂) (output : N₁≃L[ℝ] N₂)
    (energy : ∀ v w,metric₂ (source v) (source w)=metric v w)
    (rows : ∀ v,G (source v)=output (F v)) :
    (metricRowRightInverse metric₂ G).comp output.toContinuousLinearMap=
        source.toContinuousLinearMap.comp (metricRowRightInverse metric F) ∧
      (metricKernelProjection metric₂ G).comp source.toContinuousLinearMap=
        source.toContinuousLinearMap.comp (metricKernelProjection metric F) := by
  exact metricRowOperators_transport metric metric₂ F G source output energy rows

/-- All three complete stress readings transport under the same row,
stress identification and transported original forcing. -/
theorem fullDemandParts_transport_canonical {S₂ N₂ : Type*}
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (F : S₁→L[ℝ] N₁) (G : S₂→L[ℝ] N₂)
    (source : S₁≃L[ℝ] S₂) (output : N₁≃L[ℝ] N₂)
    (energy : ∀ v w,metric₂ (source v) (source w)=metric v w)
    (rows : ∀ v,G (source v)=output (F v))
    (T : StrongDual ℝ S₁) (T₂ : StrongDual ℝ S₂) (same : ∀ v,T₂ (source v)=T v) :
    (metricRowCoefficient metric₂ G T₂).comp output.toContinuousLinearMap=metricRowCoefficient metric F T ∧
      (fullRowDemand metric₂ G T₂).comp source.toContinuousLinearMap=fullRowDemand metric F T ∧
      (fullKernelDemand metric₂ G T₂).comp source.toContinuousLinearMap=fullKernelDemand metric F T := by
  obtain ⟨inv,proj⟩ := metricRowOperators_transport metric metric₂ F G source output energy rows
  have ir (w : N₁) : metricRowRightInverse metric₂ G (output w)=source (metricRowRightInverse metric F w) :=
    DFunLike.congr_fun inv w
  have pr (v : S₁) : metricKernelProjection metric₂ G (source v)=source (metricKernelProjection metric F v) :=
    DFunLike.congr_fun proj v
  refine ⟨?_,?_,?_⟩
  · ext w
    change T₂ (metricRowRightInverse metric₂ G (output w))=T (metricRowRightInverse metric F w)
    rw [ir,same]
  · ext Q
    change T₂ (metricRowRightInverse metric₂ G (G (source Q)))=T (metricRowRightInverse metric F (F Q))
    rw [rows,ir,same]
  · ext Q
    change T₂ (metricKernelProjection metric₂ G (source Q))=T (metricKernelProjection metric F Q)
    rw [pr,same]

/-- The original full-row transport interface uses the same canonical identities. -/
theorem fullDemandParts_transport {S₂ N₂ : Type*}
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (pos₂ : ∀ Q:S₂,Q≠0→0<metric₂ Q Q)
    (F : S₁→L[ℝ] N₁) (G : S₂→L[ℝ] N₂) (onto : Surjective F)
    (source : S₁≃L[ℝ] S₂) (output : N₁≃L[ℝ] N₂)
    (energy : ∀ v w,metric₂ (source v) (source w)=metric v w)
    (rows : ∀ v,G (source v)=output (F v))
    (T : StrongDual ℝ S₁) (T₂ : StrongDual ℝ S₂) (same : ∀ v,T₂ (source v)=T v) :
    (metricRowCoefficient metric₂ G T₂).comp output.toContinuousLinearMap=metricRowCoefficient metric F T ∧
      (fullRowDemand metric₂ G T₂).comp source.toContinuousLinearMap=fullRowDemand metric F T ∧
      (fullKernelDemand metric₂ G T₂).comp source.toContinuousLinearMap=fullKernelDemand metric F T := by
  exact fullDemandParts_transport_canonical metric metric₂ F G source output energy rows T T₂ same

/-- An invertible change of output alone leaves the kernel projection
unchanged and composes out of the right inverse. -/
theorem fullMetricRow_output_change {N₂ : Type*} [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂]
    [FiniteDimensional ℝ N₂] (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (F : S₁→L[ℝ] N₁) (onto : Surjective F)
    (output : N₁≃L[ℝ] N₂) :
    let G := output.toContinuousLinearMap.comp F
    (metricRowRightInverse metric G).comp output.toContinuousLinearMap=metricRowRightInverse metric F ∧
      metricKernelProjection metric G=metricKernelProjection metric F := by
  intro G
  obtain ⟨inv,proj⟩ := metricRowOperators_transport metric metric F G
    (ContinuousLinearEquiv.refl ℝ S₁) output (fun _ _ => rfl) (fun _ => rfl)
  exact ⟨ContinuousLinearMap.ext (fun w => DFunLike.congr_fun inv w),
    ContinuousLinearMap.ext (fun Q => DFunLike.congr_fun proj Q)⟩

/-- The full differential keeps the derivative of a moving output basis.
On a kernel vector its contribution to the differentiated row vanishes.
All derivatives of the transported inverse and of the kernel projector
agree as whole operators in the same stress coordinates. -/
theorem fullMetricRow_output_change_derivative {X N₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂]
    [FiniteDimensional ℝ N₂] (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (F : X→S₁→L[ℝ] N₁) (G : X→S₁→L[ℝ] N₂) (output : X→N₁≃L[ℝ] N₂)
    (x : X) (hf : DifferentiableAt ℝ F x)
    (ho : DifferentiableAt ℝ (fun z => (output z).toContinuousLinearMap) x)
    (onto : Surjective (F x))
    (align : G=ᶠ[𝓝 x] fun z => (output z).toContinuousLinearMap.comp (F z)) :
    let L := fun z => (output z).toContinuousLinearMap
    let R := fun z => metricRowRightInverse metric (F z)
    let R₂ := fun z => metricRowRightInverse metric (G z)
    (∀ ξ Q,fderiv ℝ G x ξ Q=L x (fderiv ℝ F x ξ Q)+fderiv ℝ L x ξ (F x Q)) ∧
    (∀ ξ (Q : (F x).ker),fderiv ℝ G x ξ Q=L x (fderiv ℝ F x ξ Q)) ∧
    (∀ ξ w,fderiv ℝ R x ξ w=R₂ x (fderiv ℝ L x ξ w)+fderiv ℝ R₂ x ξ (L x w)) ∧
    ∀ k : ℕ,iteratedFDeriv ℝ k (fun z => (R₂ z).comp (L z)) x=iteratedFDeriv ℝ k R x ∧
      iteratedFDeriv ℝ k (fun z => metricKernelProjection metric (G z)) x=
        iteratedFDeriv ℝ k (fun z => metricKernelProjection metric (F z)) x := by
  intro L R R₂
  have hG := (ho.hasFDerivAt.clm_comp hf.hasFDerivAt).congr_of_eventuallyEq align
  have fullG : Surjective (G x) := by
    rw [align.self_of_nhds]
    exact (output x).surjective.comp onto
  have rg : DifferentiableAt ℝ R₂ x :=
    ((metricRowRightInverse_smooth metric positive (G x) fullG).differentiableAt (by simp)).comp x
      hG.differentiableAt
  have on : ∀ᶠ z in 𝓝 x,Surjective (F z) :=
    hf.continuousAt.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds onto)
  have same : ∀ᶠ z in 𝓝 x,(R₂ z).comp (L z)=R z ∧
      metricKernelProjection metric (G z)=metricKernelProjection metric (F z) := by
    filter_upwards [on,align] with z hz eq
    change (metricRowRightInverse metric (G z)).comp (output z).toContinuousLinearMap=metricRowRightInverse metric (F z) ∧ _
    rw [eq]
    exact fullMetricRow_output_change metric positive (F z) hz (output z)
  have ri : (fun z => (R₂ z).comp (L z))=ᶠ[𝓝 x] R := same.mono (fun _ h => h.1)
  have pi₀ : (fun z => metricKernelProjection metric (G z))=ᶠ[𝓝 x]
      fun z => metricKernelProjection metric (F z) := same.mono (fun _ h => h.2)
  have deriv (ξ : X) (Q : S₁) : fderiv ℝ G x ξ Q=L x (fderiv ℝ F x ξ Q)+fderiv ℝ L x ξ (F x Q) :=
    congrArg (fun H : X→L[ℝ] S₁→L[ℝ] N₂ => H ξ Q) hG.fderiv
  refine ⟨deriv,?_,?_,?_⟩
  · intro ξ Q
    have zero : F x Q=0 := Q.property
    simpa only [zero,map_zero,add_zero] using deriv ξ Q
  · intro ξ w
    have differential := (rg.hasFDerivAt.clm_comp ho.hasFDerivAt).congr_of_eventuallyEq ri.symm
    exact congrArg (fun H : X→L[ℝ] N₁→L[ℝ] S₁ => H ξ w) differential.fderiv
  · intro k
    exact ⟨(ri.iteratedFDeriv ℝ k).eq_of_nhds,(pi₀.iteratedFDeriv ℝ k).eq_of_nhds⟩

/-- Coordinate transport of the original invariant demands in every
spatial derivative order. A varying stress identification is inside the
differentiated functions. -/
theorem fullDemandParts_transport_jets {X S₂ N₂ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : X→S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : X→S₂≃L[ℝ] StrongDual ℝ S₂)
    (F : X→S₁→L[ℝ] N₁) (G : X→S₂→L[ℝ] N₂)
    (source : X→S₁≃L[ℝ] S₂) (output : X→N₁≃L[ℝ] N₂)
    (T : X→StrongDual ℝ S₁) (T₂ : X→StrongDual ℝ S₂) (x : X)
    (continuous : ContinuousAt F x) (onto : Surjective (F x))
    (charts : ∀ᶠ z in 𝓝 x,(∀ v:S₁,v≠0→0<metric z v v) ∧ (∀ v:S₂,v≠0→0<metric₂ z v v) ∧
      (∀ v w,metric₂ z (source z v) (source z w)=metric z v w) ∧
      (∀ v,G z (source z v)=output z (F z v)) ∧ (∀ v,T₂ z (source z v)=T z v)) :
    ∀ k : ℕ,
      iteratedFDeriv ℝ k (fun z => (metricRowCoefficient (metric₂ z) (G z) (T₂ z)).comp
        (output z).toContinuousLinearMap) x=iteratedFDeriv ℝ k (fun z => metricRowCoefficient (metric z) (F z) (T z)) x ∧
      iteratedFDeriv ℝ k (fun z => (fullRowDemand (metric₂ z) (G z) (T₂ z)).comp
        (source z).toContinuousLinearMap) x=iteratedFDeriv ℝ k (fun z => fullRowDemand (metric z) (F z) (T z)) x ∧
      iteratedFDeriv ℝ k (fun z => (fullKernelDemand (metric₂ z) (G z) (T₂ z)).comp
        (source z).toContinuousLinearMap) x=iteratedFDeriv ℝ k (fun z => fullKernelDemand (metric z) (F z) (T z)) x := by
  have all := charts.mono (fun z h => fullDemandParts_transport_canonical (metric z) (metric₂ z)
    (F z) (G z) (source z) (output z) h.2.2.1 h.2.2.2.1 (T z) (T₂ z) h.2.2.2.2)
  intro k
  constructor
  · apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    exact all.mono (fun _ h => h.1)
  constructor
  · apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    exact all.mono (fun _ h => h.2.1)
  · apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    exact all.mono (fun _ h => h.2.2)


/-- An original demand which vanishes on the full kernel has an exact,
unique transpose on the row space. This statement uses no comparison to
any other coordinate metric. -/
theorem fullRowDemand_annihilator (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ v:S₁,v≠0→0<metric v v) (F : S₁→L[ℝ] N₁) (onto : Surjective F)
    (T : StrongDual ℝ S₁) (ann : ∀ v∈F.ker,T v=0) :
    fullKernelDemand metric F T=0 ∧ fullRowDemand metric F T=T ∧
      ∀ β:StrongDual ℝ N₁, β.comp F=T ↔ β=metricRowCoefficient metric F T := by
  have zero : fullKernelDemand metric F T=0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact ann _ (metricKernelProjection_mem metric positive F onto v)
  have total := fullDemandParts_sum metric F T
  rw [zero,add_zero] at total
  refine ⟨zero,total,?_⟩
  intro β
  constructor
  · intro lift
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := onto z
    exact (DFunLike.congr_fun lift v).trans (DFunLike.congr_fun total v).symm
  · rintro rfl
    exact total

/-- The same full detected demand has the same coefficient after source
and output changes. The two metrics here are independently prescribed
positive metrics. The argument uses the full kernel of the actual row. -/
theorem annihilatingRowCoefficient_transport {S₂ N₂ : Type*}
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (pos : ∀ v:S₁,v≠0→0<metric v v) (pos₂ : ∀ v:S₂,v≠0→0<metric₂ v v)
    (F : S₁→L[ℝ] N₁) (G : S₂→L[ℝ] N₂) (onto : Surjective F)
    (E : S₁≃L[ℝ] S₂) (L : N₁≃L[ℝ] N₂) (rows : ∀ v,G (E v)=L (F v))
    (T : StrongDual ℝ S₁) (T₂ : StrongDual ℝ S₂) (same : ∀ v,T₂ (E v)=T v)
    (ann : ∀ v∈F.ker,T v=0) :
    (metricRowCoefficient metric₂ G T₂).comp L.toContinuousLinearMap=metricRowCoefficient metric F T ∧
      fullRowDemand metric F T=T ∧ fullRowDemand metric₂ G T₂=T₂ := by
  have onto₂ : Surjective G := by
    intro w
    obtain ⟨z,rfl⟩ := L.surjective w
    obtain ⟨v,rfl⟩ := onto z
    exact ⟨E v,rows v⟩
  have ann₂ (w : S₂) (null : w∈G.ker) : T₂ w=0 := by
    obtain ⟨v,rfl⟩ := E.surjective w
    have hz : G (E v)=0 := null
    have fv : F v=0 := L.injective ((rows v).symm.trans (hz.trans (map_zero L).symm))
    exact (same v).trans (ann v fv)
  obtain ⟨_,old,uniq⟩ := fullRowDemand_annihilator metric pos F onto T ann
  have new := (fullRowDemand_annihilator metric₂ pos₂ G onto₂ T₂ ann₂).2.1
  refine ⟨(uniq _).mp ?_,old,new⟩
  apply ContinuousLinearMap.ext
  intro v
  change metricRowCoefficient metric₂ G T₂ (L (F v))=T v
  rw [←rows v]
  exact (DFunLike.congr_fun new (E v)).trans (same v)

/-- Chain rule for the whole operator on overlapping material
coordinates. The change in the stress coordinate contributes even on
the kernel of the shape. -/
theorem movingShapeChart_derivative {X Z S₂ N₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [NormedAddCommGroup N₂] [NormedSpace ℝ N₂]
    (φ : Z→X) (F : X→S₁→L[ℝ] N₁) (G : Z→S₂→L[ℝ] N₂)
    (E : Z→S₁→L[ℝ] S₂) (L : Z→N₁→L[ℝ] N₂) (y : Z)
    (pd : DifferentiableAt ℝ φ y) (fd : DifferentiableAt ℝ F (φ y))
    (gd : DifferentiableAt ℝ G y) (ed : DifferentiableAt ℝ E y) (ld : DifferentiableAt ℝ L y)
    (germ : ∀ᶠ z in 𝓝 y,∀ v,G z (E z v)=L z (F (φ z) v)) :
    (∀ η v,G y (fderiv ℝ E y η v)+fderiv ℝ G y η (E y v)=
      L y (fderiv ℝ F (φ y) (fderiv ℝ φ y η) v)+fderiv ℝ L y η (F (φ y) v)) ∧
    ∀ η (v : (F (φ y)).ker),G y (fderiv ℝ E y η v)+fderiv ℝ G y η (E y v)=
      L y (fderiv ℝ F (φ y) (fderiv ℝ φ y η) v) := by
  have eqn : (fun z => (G z).comp (E z))=ᶠ[𝓝 y] fun z => (L z).comp (F (φ z)) :=
    germ.mono (fun _ h => ContinuousLinearMap.ext h)
  have left := gd.hasFDerivAt.clm_comp ed.hasFDerivAt
  have right := ld.hasFDerivAt.clm_comp (fd.hasFDerivAt.comp y pd.hasFDerivAt)
  have deriv (η : Z) (v : S₁) :=
    congrArg (fun C : Z→L[ℝ] S₁→L[ℝ] N₂ => C η v)
      (left.unique (right.congr_of_eventuallyEq eqn))
  refine ⟨deriv,?_⟩
  intro η v
  have zero : F (φ y) v=0 := v.property
  simpa only [zero,map_zero,add_zero] using
    (show G y (fderiv ℝ E y η v)+fderiv ℝ G y η (E y v)=
      L y (fderiv ℝ F (φ y) (fderiv ℝ φ y η) v)+fderiv ℝ L y η (F (φ y) v) from deriv η v)

/-- Full readings of the same kernel column in two material charts. Only
the derivative of the output gauge drops out. The change of the stress
basis is evaluated by the same physical mixed demand. -/
theorem movingAnnihilatingRead_chart {X Z S₂ N₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (pos : ∀ v:S₁,v≠0→0<metric v v) (pos₂ : ∀ v:S₂,v≠0→0<metric₂ v v)
    (φ : Z→X) (F : X→S₁→L[ℝ] N₁) (G : Z→S₂→L[ℝ] N₂)
    (E : Z→S₁≃L[ℝ] S₂) (L : Z→N₁≃L[ℝ] N₂) (y : Z)
    (pd : DifferentiableAt ℝ φ y) (fd : DifferentiableAt ℝ F (φ y))
    (gd : DifferentiableAt ℝ G y) (ed : DifferentiableAt ℝ (fun z => (E z).toContinuousLinearMap) y)
    (ld : DifferentiableAt ℝ (fun z => (L z).toContinuousLinearMap) y)
    (germ : ∀ᶠ z in 𝓝 y,∀ v,G z (E z v)=L z (F (φ z) v))
    (onto : Surjective (F (φ y))) (T : StrongDual ℝ S₁) (T₂ : StrongDual ℝ S₂)
    (same : ∀ v,T₂ (E y v)=T v) (ann : ∀ v∈(F (φ y)).ker,T v=0) :
    ∀ η (v : (F (φ y)).ker),
      metricRowCoefficient metric₂ (G y) T₂ (fderiv ℝ G y η (E y v))=
        metricRowCoefficient metric (F (φ y)) T (fderiv ℝ F (φ y) (fderiv ℝ φ y η) v)-
        T₂ (fderiv ℝ (fun z => (E z).toContinuousLinearMap) y η v) := by
  intro η v
  have differential := (movingShapeChart_derivative φ F G (fun z => (E z).toContinuousLinearMap)
    (fun z => (L z).toContinuousLinearMap) y pd fd gd ed ld germ).2 η v
  obtain ⟨co,_,new⟩ := annihilatingRowCoefficient_transport metric metric₂ pos pos₂ (F (φ y))
    (G y) onto (E y) (L y) germ.self_of_nhds T T₂ same ann
  let β := metricRowCoefficient metric₂ (G y) T₂
  let V := fderiv ℝ (fun z => (E z).toContinuousLinearMap) y η (v:S₁)
  let U := fderiv ℝ F (φ y) (fderiv ℝ φ y η) (v:S₁)
  have tt : β (G y V)=T₂ V := DFunLike.congr_fun new V
  have cc : β (L y U)=metricRowCoefficient metric (F (φ y)) T U := DFunLike.congr_fun co U
  have price : β (G y V+fderiv ℝ G y η (E y v))=β (L y U) := congrArg β differential
  rw [map_add,tt,cc] at price
  change β (fderiv ℝ G y η (E y v))=metricRowCoefficient metric (F (φ y)) T U-T₂ V
  linarith only [price]

/-- On one true material normal fiber both the entire packet row and its
frozen-angle jet change by the single isometry coming from the actual
normal bases and paid row order. The inverse and the two pieces of the
forcing therefore read the same original stress. -/
theorem completeObservation_demand_transport {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {m r h a : ℕ} (oldNames newNames : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E a)) (oldBasis newBasis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (shape : S₁→L[ℝ] (CriticalEmbedding.E (m+1)×CriticalEmbedding.E a))
    (angular : B→L[ℝ] S₁→L[ℝ] (CriticalEmbedding.E (m+1)×CriticalEmbedding.E a))
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (onto : Surjective ((completeObservationMap oldNames W oldBasis).comp shape))
    (demand : StrongDual ℝ S₁) :
    let old := completeObservationMap oldNames W oldBasis
    let current := completeObservationMap newNames W newBasis
    let F := old.comp shape
    let G := current.comp shape
    let D₀ := ((ContinuousLinearMap.compL ℝ S₁ _ _) old).comp angular
    let D₁ := ((ContinuousLinearMap.compL ℝ S₁ _ _) current).comp angular
    let L := (completeObservationOutputEquiv oldNames newNames W oldBasis newBasis).toContinuousLinearEquiv
    Surjective G ∧ (metricRowRightInverse metric G).comp L.toContinuousLinearMap=metricRowRightInverse metric F ∧
    metricKernelProjection metric G=metricKernelProjection metric F ∧
    fullRowDemand metric G demand=fullRowDemand metric F demand ∧
    fullKernelDemand metric G demand=fullKernelDemand metric F demand ∧
    ∀ v Q,metricRowCoefficient metric G demand (D₁ v Q)=metricRowCoefficient metric F demand (D₀ v Q) := by
  intro old current F G D₀ D₁ L
  obtain ⟨alignment,derivative⟩ := completeObservation_output_pair oldNames newNames W oldBasis newBasis shape angular
  have rowEq : G=L.toContinuousLinearMap.comp F := alignment.symm
  have sur : Surjective G := by
    rw [rowEq]
    exact L.surjective.comp onto
  have rows (Q : S₁) : G Q=L (F Q) := DFunLike.congr_fun rowEq Q
  obtain ⟨inverse,project⟩ := fullMetricRow_output_change metric positive F onto L
  rw [←rowEq] at inverse project
  obtain ⟨coef,mean,ker⟩ := fullDemandParts_transport_canonical metric metric F G
    (ContinuousLinearEquiv.refl ℝ S₁) L (fun _ _ => rfl) rows demand demand (fun _ => rfl)
  refine ⟨sur,inverse,project,ContinuousLinearMap.ext (fun Q => DFunLike.congr_fun mean Q),
    ContinuousLinearMap.ext (fun Q => DFunLike.congr_fun ker Q),?_⟩
  intro v Q
  have jet : L (D₀ v Q)=D₁ v Q := DFunLike.congr_fun (DFunLike.congr_fun derivative v) Q
  rw [←jet]
  exact DFunLike.congr_fun coef (D₀ v Q)

/-- The genuine split of any smooth varying demand remains smooth on the
surjective locus of its own row. -/
theorem fullDemandParts_smoothOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X}
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (onto : ∀ x∈Ω,Surjective (row x)) :
    ContDiffOn ℝ ∞ (fun x => fullRowDemand metric (row x) (demand x)) Ω ∧
      ContDiffOn ℝ ∞ (fun x => fullKernelDemand metric (row x) (demand x)) Ω := by
  have inv : ContDiffOn ℝ ∞ (fun x => metricRowRightInverse metric (row x)) Ω := by
    intro x hx
    exact (metricRowRightInverse_smooth metric positive (row x) (onto x hx)).comp_contDiffWithinAt x (sr x hx)
  have proj : ContDiffOn ℝ ∞ (fun x => metricKernelProjection metric (row x)) Ω :=
    contDiffOn_metricKernelProjection (fun _ : X => metric) row contDiffOn_const sr (fun _ _ => positive) onto
  exact ⟨(sd.clm_comp inv).clm_comp sr,sd.clm_comp proj⟩

/-- Postcomposing a smooth family of complete operators with a fixed
covector costs at most its norm in every derivative order. -/
private theorem fixedDemand_jet_le
    {A B X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (demand : StrongDual ℝ B) (family : X→A→L[ℝ] B) (x : X)
    (smooth : ContDiffAt ℝ ∞ family x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => demand.comp (family z)) x‖ ≤
      ‖demand‖*‖iteratedFDeriv ℝ k family x‖ := by
  let post := (ContinuousLinearMap.compL ℝ A B ℝ) demand
  have normPost : ‖post‖≤‖demand‖ :=
    post.opNorm_le_bound (norm_nonneg _) (fun L => demand.opNorm_comp_le L)
  change ‖iteratedFDeriv ℝ k (post ∘ family) x‖≤_
  rw [post.iteratedFDeriv_comp_left smooth (by simp : (k:ℕ∞ω)≤∞)]
  exact (post.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_right normPost (norm_nonneg _))

/-- The price also bounds the actual two fixed-demand functions at every
order, including nonzero orders. The demand may be supplied after the
price and can have arbitrary norm. -/
theorem FullMeanReaderJetPrice.fixed_demand (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (order : ℕ) (price : ℝ)
    (F : S₁→L[ℝ] N₁) (inversePrice : FullMetricRowJetPrice metric order price F)
    (readerPrice : FullMeanReaderJetPrice metric order price F) (demand : StrongDual ℝ S₁)
    (k : ℕ) (hk : k≤order) :
    ‖iteratedFDeriv ℝ k (fun C : S₁→L[ℝ] N₁ => metricRowCoefficient metric C demand) F‖≤
        price*‖demand‖ ∧
    ‖iteratedFDeriv ℝ k (fun C : S₁→L[ℝ] N₁ => demand.comp (metricKernelProjection metric C)) F‖≤
        price*‖demand‖ := by
  let U := {C : S₁→L[ℝ] N₁ | Surjective C}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have proj : ContDiffOn ℝ ∞ (metricKernelProjection metric : (S₁→L[ℝ] N₁)→S₁→L[ℝ] S₁) U :=
    contDiffOn_metricKernelProjection (fun _ : S₁→L[ℝ] N₁ => metric) id
      contDiffOn_const contDiff_id.contDiffOn (fun _ _ => positive) (fun _ h => h)
  have regular := (proj F inversePrice.1).contDiffAt (opened.mem_nhds inversePrice.1)
  rw [mul_comm price]
  exact ⟨(fixedDemand_jet_le demand (metricRowRightInverse metric) F
      (metricRowRightInverse_smooth metric positive F inversePrice.1) k).trans
      (mul_le_mul_of_nonneg_left (inversePrice.2.2.2 k hk) (norm_nonneg _)),
    (fixedDemand_jet_le demand (metricKernelProjection metric) F regular k).trans
      (mul_le_mul_of_nonneg_left (readerPrice.2.1 k hk) (norm_nonneg _))⟩

/-- The explicit spatial Leibniz sum for a later varying demand. The scale
comes from the complete row; no derivative of the demand is hidden in
the earlier constant. -/
def spatialMeanReaderFee {X A S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (row : X→A) (demand : X→StrongDual ℝ S) (x : X) (order k : ℕ) (price : ℝ) : ℝ :=
  ∑ i∈Finset.range (k+1),(k.choose i:ℝ)*
    ((i.factorial:ℝ)*price*(spatialRowJetScale row x order)^i)*‖iteratedFDeriv ℝ (k-i) demand x‖

/-- An operator and its full stress covector can both move with the spatial
coordinate. The operator-lifting map has norm at most one. -/
private theorem spatial_variable_demand_price {X A S B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (row : X→A) (op : A→B→L[ℝ] S) (demand : X→StrongDual ℝ S)
    {Ω : Set X} {U : Set A} (oΩ : IsOpen Ω) (oU : IsOpen U)
    (sr : ContDiffOn ℝ ∞ row Ω) (so : ContDiffOn ℝ ∞ op U) (sd : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (hr : row x∈U) (order k : ℕ) (hk : k≤order)
    (price : ℝ) (fees : ∀ i≤k,‖iteratedFDeriv ℝ i op (row x)‖≤price) :
    ‖iteratedFDeriv ℝ k (fun z => (demand z).comp (op (row z))) x‖≤
      spatialMeanReaderFee row demand x order k price := by
  let lift : (B→L[ℝ] S)→L[ℝ] (StrongDual ℝ S→L[ℝ] StrongDual ℝ B) :=
    (ContinuousLinearMap.compL ℝ B S ℝ).flip
  have nl : ‖lift‖≤1 := by
    rw [show ‖lift‖=‖ContinuousLinearMap.compL ℝ B S ℝ‖ from ContinuousLinearMap.opNorm_flip _]
    exact ContinuousLinearMap.norm_compL_le ℝ B S ℝ
  let V := Ω∩row ⁻¹' U
  have ov : IsOpen V := isOpen_spatial_operator_domain row oΩ oU sr.continuousOn
  have hv : x∈V := ⟨hx,hr⟩
  have sub : V⊆Ω := fun _ h => h.1
  have map : MapsTo row V U := fun _ h => h.2
  have comp := so.comp (sr.mono sub) map
  have product := lift.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    comp (sd.mono sub) ov.uniqueDiffOn hv (by simp : (k:ℕ∞ω)≤∞) nl
  rw [iteratedFDerivWithin_of_isOpen k ov hv] at product
  apply product.trans
  apply Finset.sum_le_sum
  intro i hi
  have ik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_of_isOpen i ov hv,iteratedFDerivWithin_of_isOpen (k-i) ov hv]
  have bound := spatial_operator_comp_price row op oΩ oU sr so x hx hr order i (ik.trans hk)
    price (fun t ht => fees t (ht.trans ik))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by positivity)) (norm_nonneg _)

/-- The already purchased canonical right inverse and complete readers
price all spatial derivatives on the actual Gram-invertible locus.
The original factorial and Leibniz costs are unchanged. -/
theorem FullMeanReaderJetPrice.spatial_of_prices {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X}
    (opened : IsOpen Ω) (smoothRow : ContDiffOn ℝ ∞ row Ω) (smoothDemand : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (order : ℕ) (price : ℝ)
    (inversePrice : FullMetricRowJetPrice metric order price (row x))
    (readerPrice : FullMeanReaderJetPrice metric order price (row x)) (k : ℕ) (hk : k≤order) :
    let scale := spatialRowJetScale row x order
    let fee := spatialMeanReaderFee row demand x order k price
    ‖iteratedFDeriv ℝ k (fun z => metricRowRightInverse metric (row z)) x‖≤
        (k.factorial:ℝ)*price*scale^k ∧
    ‖iteratedFDeriv ℝ k (fun z => metricKernelProjection metric (row z)) x‖≤
        (k.factorial:ℝ)*price*scale^k ∧
    ‖iteratedFDeriv ℝ k (fun z => metricRowCoefficient metric (row z) (demand z)) x‖≤fee ∧
    ‖iteratedFDeriv ℝ k (fun z => (demand z).comp (metricKernelProjection metric (row z))) x‖≤fee := by
  intro scale fee
  let A := S₁→L[ℝ] N₁
  let U := {F : A | (metricRowGram metric F).IsInvertible}
  have gs : ContDiff ℝ ∞ (metricRowGram metric (W := N₁)) :=
    contDiff_id.clm_comp ((contDiff_const (c := metric.symm.toContinuousLinearMap)).clm_comp
      (contDiff_metricRowTranspose (k := ∞)))
  have oU : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage gs.continuous
  have hr : row x∈U := inversePrice.gram_isInvertible
  let R : A→N₁→L[ℝ] S₁ := metricRowRightInverse metric
  let P : A→S₁→L[ℝ] S₁ := metricKernelProjection metric
  have rs : ContDiffOn ℝ ∞ R U := fun F hF =>
    (contDiffAt_metricRowRightInverse_of_gram (k := ∞) (x := F)
      (fun _ : A => metric) id contDiffAt_const contDiffAt_id hF).contDiffWithinAt
  have ps : ContDiffOn ℝ ∞ P U :=
    (contDiffOn_const (c := ContinuousLinearMap.id ℝ S₁)).sub
      (rs.clm_comp contDiff_id.contDiffOn)
  have rb (i : ℕ) (hi : i≤k) := inversePrice.2.2.2 i (hi.trans hk)
  have pb (i : ℕ) (hi : i≤k) := readerPrice.2.1 i (hi.trans hk)
  exact ⟨spatial_operator_comp_price row R opened oU smoothRow rs x hx hr order k hk price rb,
    spatial_operator_comp_price row P opened oU smoothRow ps x hx hr order k hk price pb,
    spatial_variable_demand_price row R demand opened oU smoothRow rs smoothDemand x hx hr order k hk price rb,
    spatial_variable_demand_price row P demand opened oU smoothRow ps smoothDemand x hx hr order k hk price pb⟩

/-- A positive metric and an onto row recover the inverse price from the
already priced complete readers before applying the spatial estimates. -/
theorem FullMeanReaderJetPrice.spatial_of_surjective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X}
    (opened : IsOpen Ω) (smoothRow : ContDiffOn ℝ ∞ row Ω) (smoothDemand : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (order : ℕ) (price : ℝ)
    (onto : Surjective (row x))
    (readerPrice : FullMeanReaderJetPrice metric order price (row x)) (k : ℕ) (hk : k≤order) :
    let scale := spatialRowJetScale row x order
    let fee := spatialMeanReaderFee row demand x order k price
    ‖iteratedFDeriv ℝ k (fun z => metricRowRightInverse metric (row z)) x‖≤
        (k.factorial:ℝ)*price*scale^k ∧
    ‖iteratedFDeriv ℝ k (fun z => metricKernelProjection metric (row z)) x‖≤
        (k.factorial:ℝ)*price*scale^k ∧
    ‖iteratedFDeriv ℝ k (fun z => metricRowCoefficient metric (row z) (demand z)) x‖≤fee ∧
    ‖iteratedFDeriv ℝ k (fun z => (demand z).comp (metricKernelProjection metric (row z))) x‖≤fee := by
  have inversePrice := FullMeanReaderJetPrice.metric_row_price
    metric positive order price (row x) onto readerPrice
  exact FullMeanReaderJetPrice.spatial_of_prices metric row demand opened
    smoothRow smoothDemand x hx order price inversePrice readerPrice k hk

/-- The original interface consumes the previously purchased inverse
and reader jets at their original common price. -/
theorem FullMeanReaderJetPrice.spatial {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X}
    (opened : IsOpen Ω) (smoothRow : ContDiffOn ℝ ∞ row Ω) (smoothDemand : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (order : ℕ) (price : ℝ)
    (inversePrice : FullMetricRowJetPrice metric order price (row x))
    (readerPrice : FullMeanReaderJetPrice metric order price (row x)) (k : ℕ) (hk : k≤order) :
    let scale := spatialRowJetScale row x order
    let fee := spatialMeanReaderFee row demand x order k price
    ‖iteratedFDeriv ℝ k (fun z => metricRowRightInverse metric (row z)) x‖≤
        (k.factorial:ℝ)*price*scale^k ∧
    ‖iteratedFDeriv ℝ k (fun z => metricKernelProjection metric (row z)) x‖≤
        (k.factorial:ℝ)*price*scale^k ∧
    ‖iteratedFDeriv ℝ k (fun z => metricRowCoefficient metric (row z) (demand z)) x‖≤fee ∧
    ‖iteratedFDeriv ℝ k (fun z => (demand z).comp (metricKernelProjection metric (row z))) x‖≤fee := by
  exact FullMeanReaderJetPrice.spatial_of_prices metric row demand opened
    smoothRow smoothDemand x hx order price inversePrice readerPrice k hk

/-- The actual normal mean coefficient carries the factor `-1/2`. -/
theorem FullMeanReaderJetPrice.spatial_normal_mean_of_prices {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (x : X) (hx : x∈Ω)
    (J : ℕ) (K : ℝ) (hR : FullMetricRowJetPrice metric J K (row x))
    (hP : FullMeanReaderJetPrice metric J K (row x)) (k : ℕ) (hk : k≤J) :
    ‖iteratedFDeriv ℝ k (fun z => (-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)) x‖≤
      (1/2:ℝ)*spatialMeanReaderFee row demand x J k K := by
  let coef := fun z => metricRowCoefficient metric (row z) (demand z)
  have bound := (FullMeanReaderJetPrice.spatial_of_prices metric row demand opened sr sd x hx J K hR hP k hk).2.2.1
  have rs := contDiffAt_metricRowRightInverse_of_gram
    (fun _ : X => metric) row contDiffAt_const
    (sr.contDiffAt (opened.mem_nhds hx)) hR.gram_isInvertible
  have sc : ContDiffAt ℝ ∞ coef x := (sd.contDiffAt (opened.mem_nhds hx)).clm_comp rs
  have d : ContDiffAt ℝ k coef x := sc.of_le (by simp)
  change ‖iteratedFDeriv ℝ k (fun z => (-1/2:ℝ) • coef z) x‖≤_
  rw [iteratedFDeriv_const_smul_apply' (a:=(-1/2:ℝ)) d,norm_smul]
  have half : ‖(-1/2:ℝ)‖=1/2 := by norm_num
  rw [half]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)

/-- The original normal-mean interface reuses the purchased prices. -/
theorem FullMeanReaderJetPrice.spatial_normal_mean {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (x : X) (hx : x∈Ω)
    (J : ℕ) (K : ℝ) (hR : FullMetricRowJetPrice metric J K (row x))
    (hP : FullMeanReaderJetPrice metric J K (row x)) (k : ℕ) (hk : k≤J) :
    ‖iteratedFDeriv ℝ k (fun z => (-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)) x‖≤
      (1/2:ℝ)*spatialMeanReaderFee row demand x J k K := by
  exact FullMeanReaderJetPrice.spatial_normal_mean_of_prices metric row demand opened
    sr sd x hx J K hR hP k hk

/-- The complete position price includes all derivatives of the normal
frame and all derivatives of the true coefficient. Riesz conversion is
an isometry and adds no factor. -/
def spatialNormalPositionFee {X A S N Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (row : X→A) (demand : X→StrongDual ℝ S) (frame : X→N→L[ℝ] Y)
    (x : X) (order k : ℕ) (price : ℝ) : ℝ :=
  ∑ i∈Finset.range (k+1),(k.choose i:ℝ)*‖iteratedFDeriv ℝ i frame x‖*
    ((1/2:ℝ)*spatialMeanReaderFee row demand x order (k-i) price)

/-- The normal position built with the earlier inverse price and the
original moving frame and forcing. Each derivative splits over these same
quantities at the same material point. -/
theorem FullMeanReaderJetPrice.spatial_normal_position {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (frame : X→N₁→L[ℝ] Y)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sf : ContDiffOn ℝ ∞ frame Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k≤J) :
    let pos := fun z => frame z ((InnerProductSpace.toDual ℝ N₁).symm
      ((-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)))
    ‖iteratedFDeriv ℝ k pos x‖≤spatialNormalPositionFee row demand frame x J k K := by
  intro pos
  let sharp : StrongDual ℝ N₁ ≃ₗᵢ[ℝ] N₁ := (InnerProductSpace.toDual ℝ N₁).symm
  let coef := fun z => (-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)
  let U := {F : S₁→L[ℝ] N₁ | Surjective F}
  let V := Ω∩row ⁻¹' U
  have oU : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have ov : IsOpen V := isOpen_spatial_operator_domain row opened oU sr.continuousOn
  have hv : x∈V := ⟨hx,hR.1⟩
  have sub : V⊆Ω := fun _ h => h.1
  have inverseSmooth : ContDiffOn ℝ ∞
      (metricRowRightInverse metric : (S₁→L[ℝ] N₁)→N₁→L[ℝ] S₁) U :=
    fun F hF => (metricRowRightInverse_smooth metric positive F hF).contDiffWithinAt
  have rs : ContDiffOn ℝ ∞ (fun z => metricRowRightInverse metric (row z)) V :=
    inverseSmooth.comp (sr.mono sub) (fun _ h => h.2)
  have cs : ContDiffOn ℝ ∞ coef V := ((sd.mono sub).clm_comp rs).const_smul _
  have vs : ContDiffOn ℝ ∞ (sharp ∘ coef) V :=
    sharp.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn cs
  have applied := norm_iteratedFDerivWithin_clm_apply (sf.mono sub) vs ov.uniqueDiffOn hv
    (by simp : (k:ℕ∞ω)≤∞)
  rw [iteratedFDerivWithin_of_isOpen k ov hv] at applied
  apply applied.trans
  apply Finset.sum_le_sum
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen i ov hv,iteratedFDerivWithin_of_isOpen (k-i) ov hv,
    sharp.norm_iteratedFDeriv_comp_left coef x (k-i)]
  have paid := FullMeanReaderJetPrice.spatial_normal_mean metric positive row demand opened sr sd
    x hx J K hR hP (k-i) ((Nat.sub_le _ _).trans hk)
  exact mul_le_mul_of_nonneg_left paid (mul_nonneg (by positivity) (norm_nonneg _))

/-- The weighted derivative sampled in a normal mean chart uses one
additional ordinary derivative of exactly that position. -/
theorem FullMeanReaderJetPrice.weighted_normal_position {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (frame : X→N₁→L[ℝ] Y)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sf : ContDiffOn ℝ ∞ frame Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (width : ℝ) (nonneg : 0≤width) (k : ℕ) (hk : k+1≤J) :
    let pos := fun z => frame z ((InnerProductSpace.toDual ℝ N₁).symm
      ((-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)))
    width^k*‖iteratedFDeriv ℝ k (fderiv ℝ pos) x‖≤
      width^k*spatialNormalPositionFee row demand frame x J (k+1) K := by
  intro pos
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (FullMeanReaderJetPrice.spatial_normal_position metric positive
    row demand frame opened sr sd sf x hx J K hR hP (k+1) hk) (pow_nonneg nonneg _)

/-- Row and kernel parts of the original varying forcing in the spatial
coordinate. Their sum is the original forcing on every stress, so the
row part has a direct bound by its kernel complement and the full input. -/
theorem FullMeanReaderJetPrice.spatial_demand_parts_of_prices {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (x : X) (hx : x∈Ω)
    (J : ℕ) (K : ℝ) (hR : FullMetricRowJetPrice metric J K (row x))
    (hP : FullMeanReaderJetPrice metric J K (row x)) (k : ℕ) (hk : k≤J) :
    let a := fun z => fullRowDemand metric (row z) (demand z)
    let b := fun z => fullKernelDemand metric (row z) (demand z)
    let fee := spatialMeanReaderFee row demand x J k K
    iteratedFDeriv ℝ k a x+iteratedFDeriv ℝ k b x=iteratedFDeriv ℝ k demand x ∧
    ‖iteratedFDeriv ℝ k a x‖≤‖iteratedFDeriv ℝ k demand x‖+fee ∧
      ‖iteratedFDeriv ℝ k b x‖≤fee := by
  intro a b fee
  have dr := sr.contDiffAt (opened.mem_nhds hx)
  have rs := contDiffAt_metricRowRightInverse_of_gram
    (fun _ : X => metric) row contDiffAt_const dr hR.gram_isInvertible
  have ps := (contDiffAt_const (c := ContinuousLinearMap.id ℝ S₁)).sub (rs.clm_comp dr)
  have eq : a=demand-b := funext fun z => eq_sub_iff_add_eq.mpr (fullDemandParts_sum metric (row z) (demand z))
  have dz : ContDiffAt ℝ k demand x := (sd.contDiffAt (opened.mem_nhds hx)).of_le (by simp)
  have bz : ContDiffAt ℝ k b x :=
    ((sd.contDiffAt (opened.mem_nhds hx)).clm_comp ps).of_le (by simp)
  have identity : iteratedFDeriv ℝ k a x=iteratedFDeriv ℝ k demand x-iteratedFDeriv ℝ k b x := by
    rw [eq,iteratedFDeriv_sub_apply dz bz]
  have bound := (FullMeanReaderJetPrice.spatial_of_prices metric row demand opened sr sd x hx J K hR hP k hk).2.2.2
  refine ⟨eq_sub_iff_add_eq.mp identity,?_,bound⟩
  rw [identity]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl bound)

/-- The original demand-part interface uses the same purchased prices. -/
theorem FullMeanReaderJetPrice.spatial_demand_parts {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (x : X) (hx : x∈Ω)
    (J : ℕ) (K : ℝ) (hR : FullMetricRowJetPrice metric J K (row x))
    (hP : FullMeanReaderJetPrice metric J K (row x)) (k : ℕ) (hk : k≤J) :
    let a := fun z => fullRowDemand metric (row z) (demand z)
    let b := fun z => fullKernelDemand metric (row z) (demand z)
    let fee := spatialMeanReaderFee row demand x J k K
    iteratedFDeriv ℝ k a x+iteratedFDeriv ℝ k b x=iteratedFDeriv ℝ k demand x ∧
    ‖iteratedFDeriv ℝ k a x‖≤‖iteratedFDeriv ℝ k demand x‖+fee ∧
      ‖iteratedFDeriv ℝ k b x‖≤fee := by
  exact FullMeanReaderJetPrice.spatial_demand_parts_of_prices metric row demand opened
    sr sd x hx J K hR hP k hk

/-- The two full demands of a spatially weighted chart are priced with
the same previously bought K. All derivatives of its actual local weight
are retained in the product rule. -/
def spatialWeightedDemandFee {X A S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (row : X→A) (demand : X→StrongDual ℝ S) (weight : X→ℝ) (x : X)
    (J k : ℕ) (K : ℝ) : ℝ :=
  ∑ i∈Finset.range (k+1),(k.choose i:ℝ)*‖iteratedFDeriv ℝ i weight x‖*
    (‖iteratedFDeriv ℝ (k-i) demand x‖+spatialMeanReaderFee row demand x J (k-i) K)

theorem FullMeanReaderJetPrice.weighted_spatial_demand_parts_of_prices
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (weight : X→ℝ)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sw : ContDiffOn ℝ ∞ weight Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k≤J) :
    let a := fun z => fullRowDemand metric (row z) (demand z)
    let b := fun z => fullKernelDemand metric (row z) (demand z)
    let fee := spatialWeightedDemandFee row demand weight x J k K
    ‖iteratedFDeriv ℝ k (fun z => weight z • a z) x‖≤fee ∧
      ‖iteratedFDeriv ℝ k (fun z => weight z • b z) x‖≤fee := by
  intro a b fee
  let U := {F : S₁→L[ℝ] N₁ | (metricRowGram metric F).IsInvertible}
  let V := Ω∩row ⁻¹' U
  have gs : ContDiff ℝ ∞ (metricRowGram metric (W := N₁)) :=
    contDiff_id.clm_comp ((contDiff_const (c := metric.symm.toContinuousLinearMap)).clm_comp
      (contDiff_metricRowTranspose (k := ∞)))
  have oU : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage gs.continuous
  have ov : IsOpen V := isOpen_spatial_operator_domain row opened oU sr.continuousOn
  have hv : x∈V := ⟨hx,hR.gram_isInvertible⟩
  have sub : V⊆Ω := fun _ h => h.1
  have rs : ContDiffOn ℝ ∞ (fun z => metricRowRightInverse metric (row z)) V := by
    intro z hz
    exact (contDiffAt_metricRowRightInverse_of_gram
      (fun _ : X => metric) row contDiffAt_const
      (sr.contDiffAt (opened.mem_nhds hz.1)) hz.2).contDiffWithinAt
  have ps := (contDiffOn_const (c := ContinuousLinearMap.id ℝ S₁)).sub (rs.clm_comp (sr.mono sub))
  have smooth : ContDiffOn ℝ ∞ a V ∧ ContDiffOn ℝ ∞ b V :=
    ⟨((sd.mono sub).clm_comp rs).clm_comp (sr.mono sub), (sd.mono sub).clm_comp ps⟩
  have both (l : ℕ) (hl : l≤k) := FullMeanReaderJetPrice.spatial_demand_parts_of_prices
    metric row demand opened sr sd x hx J K hR hP l (hl.trans hk)
  have buy (part : X→StrongDual ℝ S₁) (sp : ContDiffOn ℝ ∞ part V)
      (prior : ∀ l≤k,‖iteratedFDeriv ℝ l part x‖≤
        ‖iteratedFDeriv ℝ l demand x‖+spatialMeanReaderFee row demand x J l K) :
      ‖iteratedFDeriv ℝ k (fun z => weight z • part z) x‖≤fee := by
    have pr := norm_iteratedFDerivWithin_smul_le (sw.mono sub) sp ov.uniqueDiffOn hv
      (by simp : (k:ℕ∞ω)≤∞)
    rw [iteratedFDerivWithin_of_isOpen k ov hv] at pr
    apply pr.trans
    apply Finset.sum_le_sum
    intro i _
    rw [iteratedFDerivWithin_of_isOpen i ov hv,iteratedFDerivWithin_of_isOpen (k-i) ov hv]
    exact mul_le_mul_of_nonneg_left (prior (k-i) (Nat.sub_le _ _)) (mul_nonneg (by positivity) (norm_nonneg _))
  exact ⟨buy a smooth.1 (fun l hl => (both l hl).2.1),
    buy b smooth.2 (fun l hl => (both l hl).2.2.trans (le_add_of_nonneg_left (norm_nonneg _)))⟩

/-- The original weighted interface retains its complete forcing and weight costs. -/
theorem FullMeanReaderJetPrice.weighted_spatial_demand_parts
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (weight : X→ℝ)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sw : ContDiffOn ℝ ∞ weight Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k≤J) :
    let a := fun z => fullRowDemand metric (row z) (demand z)
    let b := fun z => fullKernelDemand metric (row z) (demand z)
    let fee := spatialWeightedDemandFee row demand weight x J k K
    ‖iteratedFDeriv ℝ k (fun z => weight z • a z) x‖≤fee ∧
      ‖iteratedFDeriv ℝ k (fun z => weight z • b z) x‖≤fee := by
  exact FullMeanReaderJetPrice.weighted_spatial_demand_parts_of_prices metric row demand weight
    opened sr sd sw x hx J K hR hP k hk

private theorem demand_binomial_sum (a b : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * a^i * b^(k-i)) = (a+b)^k := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Bound the two product rules on already rescaled fields. The outer sum retains
the order assigned to the weight and the order left for the moving row. -/
private theorem bounded_spatial_demand_fee {X A S : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] (row : X → A) (demand : X → StrongDual ℝ S)
    (weight : X → ℝ) (x : X) (J k : ℕ) (hk : k ≤ J) {K R «D» W : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hD : 0 ≤ «D») (hW : 0 ≤ W)
    (rj : ∀ l ≤ J, ‖iteratedFDeriv ℝ l row x‖ ≤ R)
    (dj : ∀ l ≤ J, ‖iteratedFDeriv ℝ l demand x‖ ≤ «D»)
    (wj : ∀ l ≤ J, ‖iteratedFDeriv ℝ l weight x‖ ≤ W) :
    let H := 1 + ((J : ℝ)+1)*R
    spatialWeightedDemandFee row demand weight x J k K ≤
      W*«D»*(2^J + K*(J.factorial:ℝ)*(2+H)^J) := by
  intro H
  have hH : 1 ≤ H := by
    dsimp [H]
    apply le_add_of_nonneg_right
    positivity
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hS : 0 ≤ spatialRowJetScale row x J :=
    zero_le_one.trans (le_max_left _ _)
  have scale : spatialRowJetScale row x J ≤ H := by
    apply max_le hH
    calc
      _ ≤ ∑ _i ∈ Finset.range (J+1), R := Finset.sum_le_sum fun i hi =>
        rj i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = ((J:ℝ)+1)*R := by simp [nsmul_eq_mul]
      _ ≤ H := le_add_of_nonneg_left zero_le_one
  have inner (l : ℕ) (hl : l ≤ J) :
      spatialMeanReaderFee row demand x J l K ≤ K*(J.factorial:ℝ)*«D»*(H+1)^l := by
    unfold spatialMeanReaderFee
    calc
      _ ≤ ∑ i ∈ Finset.range (l+1), (l.choose i:ℝ) * ((J.factorial:ℝ)*K*H^i) * «D» := by
        apply Finset.sum_le_sum
        intro i hi
        have ij := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hl
        have fac : (i.factorial:ℝ) ≤ (J.factorial:ℝ) := by exact_mod_cast Nat.factorial_le ij
        have coeff := mul_le_mul (mul_le_mul_of_nonneg_right fac hK)
          (pow_le_pow_left₀ hS scale i) (pow_nonneg hS i)
          (mul_nonneg (Nat.cast_nonneg _) hK)
        exact mul_le_mul (mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg _))
          (dj (l-i) ((Nat.sub_le l i).trans hl)) (norm_nonneg _) (by positivity)
      _ = K*(J.factorial:ℝ)*«D»*(∑ i ∈ Finset.range (l+1), (l.choose i:ℝ)*H^i*(1:ℝ)^(l-i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [one_pow]
        ring
      _ = _ := by rw [demand_binomial_sum]
  unfold spatialWeightedDemandFee
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*W*(«D»+K*(J.factorial:ℝ)*«D»*(H+1)^(k-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have ij := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hk
      have lj := (Nat.sub_le k i).trans hk
      have fee_nonneg : 0 ≤ spatialMeanReaderFee row demand x J (k-i) K := by
        unfold spatialMeanReaderFee
        exact Finset.sum_nonneg fun _ _ => by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left (wj i ij) (Nat.cast_nonneg _))
        (add_le_add (dj (k-i) lj) (inner (k-i) lj))
        (add_nonneg (norm_nonneg _) fee_nonneg) (mul_nonneg (Nat.cast_nonneg _) hW)
    _ = W*«D»*((∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*(1:ℝ)^i*(1:ℝ)^(k-i)) +
        K*(J.factorial:ℝ)*(∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*(1:ℝ)^i*(H+1)^(k-i))) := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, one_pow]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = W*«D»*((2:ℝ)^k + K*(J.factorial:ℝ)*(2+H)^k) := by
      rw [demand_binomial_sum, demand_binomial_sum, show (1:ℝ)+1=2 by norm_num,
        show 1+(H+1)=2+H by ring]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hW hD)
      apply add_le_add (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 2+H) hk)
        (mul_nonneg hK (Nat.cast_nonneg _))

/-- The two complete demands satisfy a common bound at every original observation
point. The input weight is multiplied into each demand exactly once. Dilation
preserves the row at the center and hence the previously purchased operator price. -/
theorem FullMeanReaderJetPrice.dilated_weighted_demand_parts_of_prices
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (row : X → S₁ →L[ℝ] N₁) (demand : X → StrongDual ℝ S₁) (weight : X → ℝ)
    {Ω B : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω)
    (sd : ContDiffOn ℝ ∞ demand Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {R «D» W : ℝ}
    (rj : WeightedJetBound J v B row R) (dj : WeightedJetBound J v B demand «D»)
    (wj : WeightedJetBound J v B weight W) (x : X) (hx : x∈Ω) (obs : x∈B) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k ≤ J) :
    let H := 1 + ((J:ℝ)+1)*R
    let fee := W*«D»*(2^J + K*(J.factorial:ℝ)*(2+H)^J)
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => weight z • fullRowDemand metric (row z) (demand z)) x‖ ≤ fee ∧
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => weight z • fullKernelDemand metric (row z) (demand z)) x‖ ≤ fee := by
  intro H fee
  let φ := fun t : X => x+(v:ℝ) • t
  have φsmooth : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.const_smul (v:ℝ))
  have mid : φ 0 = x := by simp [φ]
  have mem : (0:X) ∈ φ ⁻¹' Ω := by
    change φ 0 ∈ Ω
    rwa [mid]
  have r0 : FullMetricRowJetPrice metric J K ((row ∘ φ) 0) := by simpa only [comp_apply, mid] using hR
  have p0 : FullMeanReaderJetPrice metric J K ((row ∘ φ) 0) := by simpa only [comp_apply, mid] using hP
  have old := FullMeanReaderJetPrice.weighted_spatial_demand_parts_of_prices metric
    (row ∘ φ) (demand ∘ φ) (weight ∘ φ) (opened.preimage φsmooth.continuous)
    (sr.comp φsmooth.contDiffOn (fun _ h => h)) (sd.comp φsmooth.contDiffOn (fun _ h => h))
    (sw.comp φsmooth.contDiffOn (fun _ h => h)) 0 mem J K r0 p0 k hk
  have estimated := bounded_spatial_demand_fee (row ∘ φ) (demand ∘ φ) (weight ∘ φ) 0 J k hk
    ((norm_nonneg _).trans hP.1) rj.1 dj.1 wj.1 (bounded_material_dilated_jet row obs rj)
    (bounded_material_dilated_jet demand obs dj) (bounded_material_dilated_jet weight obs wj)
  have pRow := norm_material_dilated_jet
    (fun z => weight z • fullRowDemand metric (row z) (demand z)) x v k
  have pKernel := norm_material_dilated_jet
    (fun z => weight z • fullKernelDemand metric (row z) (demand z)) x v k
  exact ⟨pRow.symm.trans_le (old.1.trans estimated), pKernel.symm.trans_le (old.2.trans estimated)⟩

/-- The original dilation interface uses the same center, scale and purchased price. -/
theorem FullMeanReaderJetPrice.dilated_weighted_demand_parts
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁, Q≠0 → 0<metric Q Q)
    (row : X → S₁ →L[ℝ] N₁) (demand : X → StrongDual ℝ S₁) (weight : X → ℝ)
    {Ω B : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω)
    (sd : ContDiffOn ℝ ∞ demand Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {R «D» W : ℝ}
    (rj : WeightedJetBound J v B row R) (dj : WeightedJetBound J v B demand «D»)
    (wj : WeightedJetBound J v B weight W) (x : X) (hx : x∈Ω) (obs : x∈B) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k ≤ J) :
    let H := 1 + ((J:ℝ)+1)*R
    let fee := W*«D»*(2^J + K*(J.factorial:ℝ)*(2+H)^J)
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => weight z • fullRowDemand metric (row z) (demand z)) x‖ ≤ fee ∧
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => weight z • fullKernelDemand metric (row z) (demand z)) x‖ ≤ fee := by
  exact FullMeanReaderJetPrice.dilated_weighted_demand_parts_of_prices metric row demand weight
    opened sr sd sw v J rj dj wj x hx obs K hR hP k hk

section TerminalRadiusCancellation

open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
  CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation.FiniteStageMetricBudget (prefixRatio totalRatio)

/-- A paid displacement with slope `L * r` at radius `r` is read at the final
radius `s` with slope `L * s`. The second derivative has factor one.
Every further derivative contributes one factor `s / r`. The array is
the full ambient derivative of the maps on their common physical chart. -/
theorem normalized_native_increment_at_terminal {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (before after:X→Y) (c y:X)
    (s r:{u:ℝ // 0<u}) (L μ:ℝ) (pos:0<L) (slope:μ=L*(s:ℝ)) (k:ℕ)
    (Z:ContinuousMultilinearMap ℝ (fun _:Fin (k+2)=>X) Y)
    (old:ContDiffAt ℝ (k+2:ℕ) before (c+(s:ℝ) • y))
    (next:ContDiffAt ℝ (k+2:ℕ) after (c+(s:ℝ) • y))
    (increment : let x:=c+(s:ℝ) • y
      iteratedFDeriv ℝ (k+2) (nativePosition after x r) 0-
        iteratedFDeriv ℝ (k+2) (nativePosition before x r) 0=(L*(r:ℝ)) • Z) :
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition after c s) y-
        iteratedFDeriv ℝ (k+2) (nativePosition before c s) y)=((s:ℝ)/(r:ℝ))^k • Z := by
  let x:=c+(s:ℝ) • y
  let gap:=iteratedFDeriv ℝ (k+2) after x-iteratedFDeriv ℝ (k+2) before x
  have atRadius (f:X→Y) (reg:ContDiffAt ℝ (k+2:ℕ) f x) :
      iteratedFDeriv ℝ (k+2) (nativePosition f x r) 0=
        (r:ℝ)^(k+1) • iteratedFDeriv ℝ (k+2) f x := by
    have reg₀:ContDiffAt ℝ (k+2:ℕ) f (x+(r:ℝ) • (0:X)):=by simpa only [smul_zero,add_zero] using reg
    simpa only [smul_zero,add_zero] using iteratedFDeriv_nativePosition_succ f x r (k+1) 0 reg₀
  have fromStage : (r:ℝ)^(k+1) • gap=(L*(r:ℝ)) • Z := by
    change iteratedFDeriv ℝ (k+2) (nativePosition after x r) 0-
      iteratedFDeriv ℝ (k+2) (nativePosition before x r) 0=_ at increment
    simpa only [atRadius after next,atRadius before old,←smul_sub,gap] using increment
  rw [iteratedFDeriv_nativePosition_succ after c s (k+1) y next,
    iteratedFDeriv_nativePosition_succ before c s (k+1) y old,←smul_sub,smul_smul]
  change (μ⁻¹*(s:ℝ)^(k+1)) • gap=_
  have factor: μ⁻¹*(s:ℝ)^(k+1)=(((s:ℝ)/(r:ℝ))^k*(L*(r:ℝ))⁻¹)*(r:ℝ)^(k+1):=by
    rw [slope,div_pow,pow_succ,pow_succ]
    field_simp [pos.ne',s.property.ne',r.property.ne']
    <;> ring
  rw [factor,mul_smul,fromStage,smul_smul]
  simp only [mul_assoc,inv_mul_cancel₀ (mul_pos pos r.property).ne',mul_one]

private theorem added_profile_positive_jet {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F G Z:X→Y) (v:Y) (a:ℝ) (k:ℕ) {atX:X}
    (f:ContDiffAt ℝ (k+2:ℕ) F atX) (z:ContDiffAt ℝ (k+2:ℕ) Z atX)
    (eqn:G =ᶠ[𝓝 atX] fun t=>F t+a • Z t-v) :
    iteratedFDeriv ℝ (k+2) G atX-iteratedFDeriv ℝ (k+2) F atX=
      a • iteratedFDeriv ℝ (k+2) Z atX := by
  have sm : ContDiffAt ℝ (k+2:ℕ) (F+a • Z) atX := f.add (z.const_smul a)
  have «near» : G=ᶠ[𝓝 atX] (F+a • Z)-fun _=>v :=eqn
  rw [(«near».iteratedFDeriv ℝ (k+2)).eq_of_nhds,iteratedFDeriv_sub_apply sm contDiffAt_const,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero (k+1)),sub_zero,
    iteratedFDeriv_add_apply f (z.const_smul a),iteratedFDeriv_const_smul_apply' z]
  abel

/-- The entire ordinary update, including tangential components in the
original target, has this normalization at any later terminal radius. -/
theorem original_ordinary_increment_normalized {n₁ N m k₀:ℕ} {X:Type*} [TopologicalSpace X]
    [ChartedSpace (CriticalEmbedding.E n₁) X] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X]
    (data:Recipe X m k₀) (cols:InitialColumns X N m k₀) (h:FiniteInstallationFamily.State X N) (i:Fin m)
    (e:OpenPartialHomeomorph X (CriticalEmbedding.E n₁)) (c y:CriticalEmbedding.E n₁)
    (s r:{u:ℝ // 0<u}) (L μ:ℝ) (pos:0<L) (slope:μ=L*(s:ℝ)) (k:ℕ) :
    let x:=c+(s:ℝ) • y
    let prior:=h.F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let next:=(ordinaryStep (n:=n₁) data cols h i r (L*(r:ℝ))).F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let Z:=chartCircle data cols h i e x r
    ContDiffAt ℝ (k+2:ℕ) prior x → ContDiffAt ℝ (k+2:ℕ) next x →
    ContDiffAt ℝ (k+2:ℕ) Z 0 →
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition next c s) y-
      iteratedFDeriv ℝ (k+2) (nativePosition prior c s) y)=
        ((s:ℝ)/(r:ℝ))^k • iteratedFDeriv ℝ (k+2) Z 0 := by
  intro x prior next Z hold hnext hz
  apply normalized_native_increment_at_terminal prior next c y s r L μ pos slope k _ hold hnext
  have aff : ContDiffAt ℝ (k+2:ℕ) (fun t:CriticalEmbedding.E n₁=>x+(r:ℝ) • t) 0 :=
    contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)
  have scaled:ContDiffAt ℝ (k+2:ℕ) (nativePosition prior x r) 0 := by
    change ContDiffAt ℝ (k+2:ℕ) (fun t => (r:ℝ)⁻¹ • (prior (x+(r:ℝ) • t)-prior x)) 0
    have oldAt:ContDiffAt ℝ (k+2:ℕ) prior (x+(r:ℝ) • (0:CriticalEmbedding.E n₁)) := by
      simpa only [smul_zero,add_zero] using hold
    exact ((oldAt.comp 0 aff).sub contDiffAt_const).const_smul _
  apply added_profile_positive_jet (nativePosition prior x r) (nativePosition next x r) Z
    ((L*(r:ℝ)) • Z 0) (L*(r:ℝ)) k scaled hz
  exact Filter.Eventually.of_forall (fun t=>ordinaryStep_native data cols h i r (L*(r:ℝ)) e x t)


/-- Both terms of the original spare pulse are retained. The companion
carries a further copy of the slope at its own width. -/
theorem original_pulse_increment_normalized {n₁ N m k₀:ℕ} {X:Type*} [TopologicalSpace X]
    [ChartedSpace (CriticalEmbedding.E n₁) X] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X]
    (data:Recipe X m k₀) (cols:InitialColumns X N m k₀) (h:FiniteInstallationFamily.State X N)
    (e:OpenPartialHomeomorph X (CriticalEmbedding.E n₁))
    (he:e∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X)
    (hF:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E N) ∞ h.F)
    (imm:∀ p,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E N) h.F p))
    (smPhase:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (c y:CriticalEmbedding.E n₁) (s r:{u:ℝ // 0<u}) (L μ:ℝ)
    (pos:0<L) (slope:μ=L*(s:ℝ)) (k:ℕ) :
    let x:=c+(s:ℝ) • y
    let point:=fun t:CriticalEmbedding.E n₁ => x+(r:ℝ) • t
    let prior:=h.F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let next:=(pulseStep (n:=n₁) data cols h r (L*(r:ℝ))).F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let old:=nativePosition prior x r
    let wave:=fun z:CriticalEmbedding.E n₁×ℝ=>pulseK data cols h (e.symm (point z.1),z.2)
    let amp:=fun t=>data.pulseAmplitude (e.symm (point t))
    let phase:=nativePhase (data.pulsePhase ∘ (e.symm:CriticalEmbedding.E n₁→X)) x r
    let normal:=PulseStage.normalPosition (2*Real.pi) wave amp phase
    let tangent:=PulseMetric.tangentPosition old (2*Real.pi) wave amp phase
    x∈e.target → ContDiffAt ℝ (k+2:ℕ) next x →
    ContDiffAt ℝ (k+2:ℕ) normal 0 → ContDiffAt ℝ (k+2:ℕ) tangent 0 →
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition next c s) y-
      iteratedFDeriv ℝ (k+2) (nativePosition prior c s) y)=((s:ℝ)/(r:ℝ))^k •
      (iteratedFDeriv ℝ (k+2) normal 0+(L*(r:ℝ)) • iteratedFDeriv ℝ (k+2) tangent 0) := by
  intro x point prior next old wave amp phase normal tangent hx hnext hn ht
  let a:=L*(r:ℝ)
  let profile:=normal+a • tangent
  have sumEq:iteratedFDeriv ℝ (k+2) profile 0=
      iteratedFDeriv ℝ (k+2) normal 0+a • iteratedFDeriv ℝ (k+2) tangent 0 := by
    dsimp only [profile]
    rw [iteratedFDeriv_add_apply hn (ht.const_smul a),iteratedFDeriv_const_smul_apply' ht]
  rw [←sumEq]
  have reg:ContDiffAt ℝ (k+2:ℕ) prior x :=
    (((hF (e.symm x)).comp x (contMDiffAt_symm_of_mem_maximalAtlas he hx)).contDiffAt).of_le (by simp)
  apply normalized_native_increment_at_terminal prior next c y s r L μ pos slope k _ reg hnext
  have p0:point 0=x := by simp [point]
  have pSmooth:ContDiffAt ℝ (k+2:ℕ) point 0 :=
    contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)
  have hold:ContDiffAt ℝ (k+2:ℕ) old 0 := by
    change ContDiffAt ℝ _ (fun z => (r:ℝ)⁻¹ • (prior (point z)-prior x)) 0
    exact (((p0.symm ▸ reg).comp 0 pSmooth).sub contDiffAt_const).const_smul _
  let loc:=PulsePhysicalStage.localMap prior (2*Real.pi) (fun z=>pulseK data cols h (e.symm z.1,z.2))
    (data.pulseAmplitude ∘ (e.symm:CriticalEmbedding.E n₁→X)) (data.pulsePhase ∘ (e.symm:CriticalEmbedding.E n₁→X)) x r a
  apply added_profile_positive_jet old (nativePosition next x r) profile (loc 0) a k hold
    (hn.add (ht.const_smul a))
  have dom:∀ᶠ t in 𝓝 (0:CriticalEmbedding.E n₁),point t∈e.target :=
    pSmooth.continuousAt.tendsto (e.open_target.mem_nhds (p0.symm ▸ hx))
  filter_upwards [dom] with t hit
  change nativePosition next x r t=old t+a • (normal t+a • tangent t)-loc 0
  calc
    _=loc t-loc 0 := pulseStep_native data cols h r a e he hF imm smPhase x t hx hit
    _=_ := by
      change (old t+a • normal t+a^2 • tangent t)-loc 0=_
      rw [smul_add,smul_smul,pow_two]
      abel


/-- A smooth initial graph, after it has been chosen, imposes one upper
bound on the base width for all its charts and all orders through the
specified grade. It can be intersected with the bounds for the same
purchase. The normalized Hessian and all these derivatives cost one. -/
theorem initial_graph_normalized_jets {n₁ N:ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X] [Fintype I]
    (F:X→CriticalEmbedding.E N) (reg:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E N) ∞ F)
    (e:I→OpenPartialHomeomorph X (CriticalEmbedding.E n₁))
    (he:∀ i,e i∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X)
    (K:I→Set (CriticalEmbedding.E n₁)) (compact:∀ i,IsCompact (K i)) (inside:∀ i,K i⊆(e i).target)
    (A:ℝ) (amp:0<A) (J:ℕ) :
    ∃ baseCap>0,∀ (base s:{u:ℝ // 0<u}) (μ:ℝ), (base:ℝ)≤baseCap → (s:ℝ)≤1 →
      0<μ → (s:ℝ)*A=(base:ℝ)*μ → ∀ i k,k≤J → ∀ c y,c+(s:ℝ) • y∈K i →
      ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition (F ∘ ((e i).symm : CriticalEmbedding.E n₁→X)) c s) y‖≤1 := by
  classical
  choose C nn price using fun i=>exists_native_chart_jet_bounds F reg (e i) (he i) (K i) (compact i) (inside i)
  let H:=∑ i:I,∑ j∈Finset.range (J+1),C i (j+2)
  have hH:0≤H:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>nn i _))
  have one (i:I) (k:ℕ) (hk:k≤J):C i (k+2)≤H:=by
    have first:=Finset.single_le_sum (f:=fun j=>C i (j+2)) (fun j _=>nn i _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have second:=Finset.single_le_sum (f:=fun i:I=>∑ j∈Finset.range (J+1),C i (j+2))
      (fun i _=>Finset.sum_nonneg (fun j _=>nn i _)) (Finset.mem_univ i)
    exact first.trans second
  refine ⟨A/(1+H),div_pos amp (by linarith),?_⟩
  intro base s μ bound small pos balance i k hk c y hy
  have atOrder:=price i c s (k+1) y hy
  have hbase:(base:ℝ)*H≤A:=by
    have h: (base:ℝ)*(1+H)≤A:=(le_div_iff₀ (by linarith : 0<1+H)).mp bound
    nlinarith [base.property]
  have ratio:μ⁻¹*(s:ℝ)=(base:ℝ)/A:=by
    apply (eq_div_iff amp.ne').mpr
    rw [mul_assoc,balance,mul_comm (base:ℝ),←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
  calc
    _≤μ⁻¹*((s:ℝ)^(k+1)*C i (k+2)) :=mul_le_mul_of_nonneg_left atOrder (inv_nonneg.mpr pos.le)
    _=(μ⁻¹*(s:ℝ))*((s:ℝ)^k*C i (k+2)) :=by rw [pow_succ];ring
    _≤((base:ℝ)/A)*H :=by
      rw [ratio]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (nn i _) (pow_le_one₀ s.property.le small)).trans
        (one i k hk)) (div_nonneg base.property.le amp.le)
    _≤1 :=by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ amp).mpr
      simpa only [one_mul] using hbase


/-- Differentiating the actual comparison after removing its scalar
multiplier leaves the smoothed displacement in the original native chart.
The equality holds for the entire ambient multilinear maps. -/
theorem normalized_comparison_displacement_jet {n₁ : ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X] [Fintype I]
    (A:BufferedScalarAtlas I n₁ X) (c:I→CriticalEmbedding.E n₁) (s:{u:ℝ // 0<u})
    (m:ℕ) (b μ:ℝ) (hb:0<b) (pos:0<μ) (F W:X→CriticalEmbedding.E (criticalDim n₁))
    (hF:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ F)
    (hW:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ W)
    (demand:SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n₁)) (M:=X))
    (i:I) (y:CriticalEmbedding.E n₁) (seen:y∈A.observationSet c s i) (k:ℕ) :
    let U:=A.smoothMap c s m b W
    let e:=A.chart i
    let E₁:=A.nativeCharts c s i
    let pair:=smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W demand
    let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
    let base:=nativePosition (F ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
    let now:=nativePosition (Fbar ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) now y-iteratedFDeriv ℝ (k+2) base y)=
      iteratedFDeriv ℝ (k+2) (U ∘ (E₁.symm:CriticalEmbedding.E n₁→X)) y := by
  intro U e E₁ pair Fbar base now
  have hu:pair.1=U:=(A.smoothMap_eq_physical c s m hb W).symm
  let w:=U ∘ (E₁.symm:CriticalEmbedding.E n₁→X)
  let offset:=μ • U (e.symm (c i))
  have whole:now=fun z=>base z+μ • w z-offset :=by
    funext z
    change (s:ℝ)⁻¹ • ((F (e.symm (c i+(s:ℝ) • z))+((s:ℝ)*μ) • pair.1 (e.symm (c i+(s:ℝ) • z)))-
      (F (e.symm (c i))+((s:ℝ)*μ) • pair.1 (e.symm (c i))))=
      (s:ℝ)⁻¹ • (F (e.symm (c i+(s:ℝ) • z))-F (e.symm (c i)))+
        μ • U (e.symm (c i+(s:ℝ) • z))-μ • U (e.symm (c i))
    rw [hu]
    simp only [smul_add,smul_sub,smul_smul,←mul_assoc,inv_mul_cancel₀ s.property.ne',one_mul]
    abel
  have target:y∈E₁.target:=nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s seen
  have sw:ContDiffAt ℝ (k+2:ℕ) w y:=
    (((A.smoothMap_contMDiff c s m b hW).contMDiffAt.comp y
      (contMDiffAt_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s)
        target)).contDiffAt).of_le (by simp)
  have sr:ContDiffAt ℝ (k+2:ℕ) (nativeReferenceMap A c s F i) y:=
    (nativeReferenceMap_smooth A c s F hF i y seen).of_le (by simp)
  have center:base=fun z=>nativeReferenceMap A c s F i z-(s:ℝ)⁻¹ • F (e.symm (c i)):=by
    funext z
    exact smul_sub _ _ _
  have sb:ContDiffAt ℝ (k+2:ℕ) base y:=by
    rw [center]
    exact sr.sub contDiffAt_const
  have heq:=added_profile_positive_jet base now w offset μ k sb sw whole.eventuallyEq
  rw [heq,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]

/-- A single atlas price for the normalized curvature change of the
actual smoothed pair. All its quantities are fixed before choosing a
radius, a multiplier, a reached position, a demand or a chart center. -/
theorem exists_normalized_comparison_displacement_price {n₁:ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X] [Fintype I]
    (A:BufferedScalarAtlas I n₁ X) (m J:ℕ) :
    ∃ C>0,∀ (c:I→CriticalEmbedding.E n₁) (s:{u:ℝ // 0<u}), (s:ℝ)≤1 →
      ∀ b:ℝ,0<b → b≤1 → 2*b≤A.radius → ∀ μ:ℝ,0<μ →
      ∀ (F W:X→CriticalEmbedding.E (criticalDim n₁)),
      ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ F →
      ∀ hW:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ W,
      ∀ demand:SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n₁)) (M:=X),
      ∀ i y,y∈A.observationSet c s i → ∀ k≤J,
      let e:=A.chart i
      let pair:=smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W demand
      let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
      let base:=nativePosition (F ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
      let now:=nativePosition (Fbar ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
      b^(k-1)*‖μ⁻¹ • (iteratedFDeriv ℝ (k+2) now y-iteratedFDeriv ℝ (k+2) base y)‖ ≤
        C*‖A.lowPosition c s W hW‖ := by
  obtain ⟨C,hC,hi⟩:=exists_smoothed_displacement_first_array_gain A m (J+1)
  obtain ⟨baseBound,hC₀,lo⟩:=A.exists_lowPosition_smoothing_bound (F:=CriticalEmbedding.E (criticalDim n₁))
  refine ⟨max baseBound C,lt_of_lt_of_le hC₀ (le_max_left _ _),?_⟩
  intro c s small b hb unit room μ pos F W hF hW demand i y seen k hk e pair Fbar base now
  rw [normalized_comparison_displacement_jet A c s m b μ hb pos F W hF hW demand i y seen k]
  by_cases zero:k=0
  · subst k
    simp only [Nat.zero_sub,pow_zero,one_mul]
    have bound:=lo c s small m b hb room W hW
    exact ((A.lowPosition_norm_le_iff c s _ _ (mul_nonneg hC₀.le (norm_nonneg _))).mp bound i 2
      (by decide) y seen).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have bound:=hi c s small b hb unit room W hW (k+1) (by omega) (by omega) i y seen
    have sub:k+1-2=k-1:=by omega
    rw [sub] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

section TerminalPacketPrices

open Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.NativeCircleJets Installation.DonorGramJets CriticalEmbedding.ThirdBatch07.TerminalMixedGram CriticalEmbedding.NewBatch09

private def terminalMaterialFee (V τ P : ℝ) := min P (max V (τ*P))

private theorem terminal_material_fee_at_scale {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {s r : TerminalMetricBudget.Scale} {Ω S : Set X} {f : X → Y} {P V τ : ℝ}
    (old : JetBudget J r Ω S f P) (vals : ∀ x∈S, ‖f x‖≤V)
    (vpos : 0≤V) (unit : τ≤1) (ratio : (s:ℝ)/(r:ℝ)≤τ) :
    JetBudget J s Ω S f (terminalMaterialFee V τ P) := by
  let a:ℝ:=(s:ℝ)/(r:ℝ)
  have ha:0<a:=div_pos s.property r.property
  have a1:a≤1:=ratio.trans unit
  refine ⟨old.1,le_min old.2.1 (vpos.trans (le_max_left _ _)),?_⟩
  intro k hk x hx
  have byScale : (s:ℝ)^k*‖iteratedFDeriv ℝ k f x‖≤a^k*P:=by
    have factor:(s:ℝ)^k=a^k*(r:ℝ)^k:=by
      rw [←mul_pow]
      simp [a,r.property.ne']
    rw [factor,mul_assoc]
    exact mul_le_mul_of_nonneg_left (old.2.2 k hk x hx) (pow_nonneg ha.le _)
  refine le_min (byScale.trans (mul_le_of_le_one_left old.2.1 (pow_le_one₀ ha.le a1))) ?_
  cases k with
  | zero =>
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using (vals x hx).trans (le_max_left V (τ*P))
  | succ k =>
    have small : a^(k+1)≤τ:=by
      rw [pow_succ]
      exact (mul_le_of_le_one_left ha.le (pow_le_one₀ ha.le a1)).trans ratio
    exact byScale.trans ((mul_le_mul_of_nonneg_right small old.2.1).trans (le_max_right _ _))

private theorem terminal_three_fees {V τ a b c : ℝ} (v : 0≤V) (t : 0≤τ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    terminalMaterialFee V τ a * terminalMaterialFee V τ b * terminalMaterialFee V τ c
      ≤ V^3+τ*(a*b*c) := by
  let f:=terminalMaterialFee V τ
  have nn {x:ℝ} (hx:0≤x) : 0≤f x:=le_min hx (v.trans (le_max_left _ _))
  have old (x:ℝ) : f x≤x:=min_le_left _ _
  have cheap {x:ℝ} (h : τ*x≤V) : f x≤V:=by
    simpa only [f,terminalMaterialFee,max_eq_left h] using (min_le_right x (max V (τ*x)))
  have slow {x:ℝ} (h : V≤τ*x) : f x≤τ*x:=by
    simpa only [f,terminalMaterialFee,max_eq_right h] using (min_le_right x (max V (τ*x)))
  have paid:τ*(a*b*c)≤V^3+τ*(a*b*c):=le_add_of_nonneg_left (pow_nonneg v _)
  change f a*f b*f c≤_
  by_cases sa : τ*a≤V
  · by_cases sb : τ*b≤V
    · by_cases sc : τ*c≤V
      · have h:=mul_le_mul (mul_le_mul (cheap sa) (cheap sb) (nn hb) v) (cheap sc)
          (nn hc) (mul_nonneg v v)
        exact h.trans (by simpa [pow_succ] using (le_add_of_nonneg_right (mul_nonneg t (mul_nonneg (mul_nonneg ha hb) hc)) : V^3≤V^3+τ*(a*b*c)))
      · have h:=mul_le_mul (mul_le_mul (old a) (old b) (nn hb) ha)
          (slow (le_of_not_ge sc)) (nn hc) (mul_nonneg ha hb)
        exact h.trans (by convert paid using 1 <;> ring)
    · have h:=mul_le_mul (mul_le_mul (old a) (slow (le_of_not_ge sb)) (nn hb) ha)
        (old c) (nn hc) (mul_nonneg ha (mul_nonneg t hb))
      exact h.trans (by convert paid using 1 <;> ring)
  · have h:=mul_le_mul (mul_le_mul (slow (le_of_not_ge sa)) (old b) (nn hb) (mul_nonneg t ha))
      (old c) (nn hc) (mul_nonneg (mul_nonneg t ha) hb)
    exact h.trans (by convert paid using 1 <;> ring)

private def terminalMainPrices {Lab₁ : Type*} (pr : PacketPrices Lab₁) (s : TerminalMetricBudget.Scale) (V τ : ℝ) :
    PacketPrices Lab₁ where
  mask i := terminalMaterialFee V τ (pr.mask i)
  transport i := terminalMaterialFee V τ (pr.transport i)
  accel i := terminalMaterialFee V τ (pr.accel i)
  rMask _ := s
  rTransport _ := s
  rAccel _ := s

/-- At the actual terminal width each row either uses its three value
bounds or saves a factor of the already chosen ratio against the old
three-factor price of that same label. -/
theorem original_terminal_main_repriced {Reg Lab₁ : Type*} [Fintype Lab₁] {n₁ d N J : ℕ}
    (p : MainPacket Reg Lab₁ n₁ d N) (pr : PacketPrices Lab₁)
    (c : E n₁) (s : TerminalMetricBudget.Scale) (Ω S : Set (E n₁)) (τ V : ℝ)
    (vpos : 0≤V) (nonneg : 0≤τ) (unit : τ≤1) (old : pr.Valid p J Ω S c s τ)
    (vals : ∀ i y, y∈S → let x:=c+(s:ℝ) • y
      ‖p.mask i x‖≤V ∧ ‖p.transport i x‖≤V ∧ ‖p.accel i x‖≤V) :
    let fresh:=terminalMainPrices pr s V τ
    fresh.Valid p J Ω S c s 1 ∧ fresh.total≤(Fintype.card Lab₁:ℝ)*V^3+τ*pr.total := by
  intro fresh
  have self : (s:ℝ)/(s:ℝ)≤1 := by simp [s.property.ne']
  constructor
  · refine ⟨fun _=>⟨self,self,self⟩,?_,?_,?_⟩
    · intro i
      exact terminal_material_fee_at_scale (old.masks i) (by
        rintro _ ⟨y,hy,rfl⟩; exact (vals i y hy).1) vpos unit (old.widths i).1
    · intro i
      exact terminal_material_fee_at_scale (old.transports i) (by
        rintro _ ⟨y,hy,rfl⟩; exact (vals i y hy).2.1) vpos unit (old.widths i).2.1
    · intro i
      exact terminal_material_fee_at_scale (old.accelerations i) (by
        rintro _ ⟨y,hy,rfl⟩; exact (vals i y hy).2.2) vpos unit (old.widths i).2.2
  · change (∑ i,terminalMaterialFee V τ (pr.mask i)*terminalMaterialFee V τ (pr.transport i)*
        terminalMaterialFee V τ (pr.accel i))≤_
    calc
      _≤∑ i:Lab₁,(V^3+τ*(pr.mask i*pr.transport i*pr.accel i)):=Finset.sum_le_sum
        (fun i _=>terminal_three_fees vpos nonneg (old.masks i).2.1 (old.transports i).2.1
          (old.accelerations i).2.1)
      _=_:=by simp [PacketPrices.total,Finset.sum_add_distrib,Finset.mul_sum]

/-- The old stopping history enters only the allowable terminal ratio and
amplitude. The price of the divided *whole* displacement is chosen before
the history. It uses the original finite phase functions and the bounds
on the material values of the installed packet. -/
theorem exists_original_divided_terminal_price {Reg Lab₁ Donor Copy : Type*}
    [Fintype Lab₁] [Fintype Donor] [Fintype Copy] {n₁ d : ℕ} (J : ℕ)
    (φ : Lab₁→E n₁→ℝ) (ψ : MainPacket.Event Lab₁ d→E n₁→ℝ)
    (val₀ : MainPacket.Event Lab₁ d→ℝ) (K Ω : Set (E n₁))
    (compact : IsCompact K) (opened : IsOpen Ω) (inside : K⊆Ω)
    (smooth : ∀ i,ContDiffOn ℝ ∞ (φ i) Ω) (events : ∀ i,ContDiffOn ℝ ∞ (ψ i) Ω)
    (nonnegValue : ∀ i,0≤val₀ i) (V : ℝ) (hV : 0≤V) :
    ∃ B>0,∀ hist : HistoryPrices, ∃ ratioCap>0,∃ amplitudeCap>0,
      ∀ w : Window Reg Lab₁ Donor Copy n₁ d (criticalDim n₁),
      w.main.phase=φ → w.main.eventPhase=ψ → w.Valid J K Ω val₀ → hist.Covers w →
      w.t≤ratioCap → w.μ≤amplitudeCap →
      (∀ i y,y∈w.observations → let x:=w.point y
        ‖w.main.mask i x‖≤V ∧ ‖w.main.transport i x‖≤V ∧ ‖w.main.accel i x‖≤V) →
      JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B := by
  classical
  let C:ℝ:=(Fintype.card Lab₁:ℝ)*V^3+1
  have cpos:0≤C:=by dsimp [C];positivity
  let fixed:HistoryPrices:=⟨⟨C,cpos⟩,1,0,1,0,0⟩
  obtain ⟨B,hB,paid⟩:=Convergence.exists_terminal_divided_position_price (Reg:=Reg)
    (Donor:=Donor) (Copy:=Copy) J φ ψ val₀ K Ω compact opened inside smooth events nonnegValue fixed
  refine ⟨B,hB,?_⟩
  intro hist
  let oldM:ℝ:=hist.main
  let oldT:ℝ:=hist.tangent
  let oldD:ℝ:=hist.columnPositive
  have hm:0≤oldM:=hist.main.property
  have ht:0≤oldT:=hist.tangent.property
  have hd:0≤oldD:=hist.columnPositive.property
  refine ⟨(1+oldM+oldD)⁻¹,inv_pos.mpr (by linarith),
    (1+oldT)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro w ph pe valid costs ratio amp vals
  have bounded {x p H:ℝ} (hx:0≤x) (hp:0≤p) (hpH:p≤H) (hH:0<H) (cap:x≤H⁻¹) :
      x*p≤1:=by
    apply (mul_le_mul_of_nonneg_left hpH hx).trans
    simpa only [inv_mul_cancel₀ hH.ne'] using mul_le_mul_of_nonneg_right cap hH.le
  have mainCap:w.t*w.mainPrices.total≤1:=by
    apply (mul_le_mul_of_nonneg_left costs.1 valid.t_nonneg).trans
    exact bounded valid.t_nonneg hm (by linarith) (by linarith) ratio
  have donorCap (j:Donor):w.t*w.columnPrice j≤1:=by
    apply (mul_le_mul_of_nonneg_left (costs.2.2.2.1 j) valid.t_nonneg).trans
    exact bounded valid.t_nonneg hd (by linarith) (by linarith) ratio
  have tanCap:w.μ*w.tangentPrices.total≤1:=by
    apply (mul_le_mul_of_nonneg_left costs.2.1 valid.μ_pos.le).trans
    exact bounded valid.μ_pos.le ht (by linarith) (by linarith) amp
  obtain ⟨mainBudget,mainSum⟩:=original_terminal_main_repriced w.main w.mainPrices w.center
    w.scale Ω w.observations w.t V hV valid.t_nonneg valid.t_le valid.regularMain vals
  let tang:PacketPrices (MainPacket.Event Lab₁ d):={w.tangentPrices with
    transport:=fun i=>w.μ*w.tangentPrices.transport i}
  let aux:Window Reg Lab₁ Donor Copy n₁ d (criticalDim n₁):={w with
    mainPrices:=terminalMainPrices w.mainPrices w.scale V w.t
    tangentPrices:=tang
    lift:=fun x=>w.μ • w.lift x
    μ:=1
    t:=1
    columnPrice:=fun _=>1
    oldPrice:=0
    coeffPrice:=fun _=>0
    donorError:=fun _=>0}
  have sign:|w.μ|=w.μ:=abs_of_pos valid.μ_pos
  have materialSubset:w.point '' w.observations⊆Ω:=by
    rintro _ ⟨z,hz,rfl⟩
    exact valid.material (valid.observed hz)
  have tangBudget:tang.Valid aux.tangent J Ω w.observations w.center w.scale 1:=by
    refine ⟨fun i=>⟨((valid.regularTangent.widths i).1.trans valid.t_le),
      ((valid.regularTangent.widths i).2.1.trans valid.t_le),
      ((valid.regularTangent.widths i).2.2.trans valid.t_le)⟩,
      valid.regularTangent.masks,?_,valid.regularTangent.accelerations⟩
    intro i
    change JetBudget _ _ Ω _ (w.μ • w.lift) (w.μ*w.tangentPrices.transport i)
    simpa only [sign] using JetBudget.const_smul opened materialSubset w.μ (valid.regularTangent.transports i)
  have tangentSum:tang.total=w.μ*w.tangentPrices.total:=by
    dsimp only [tang,PacketPrices.total]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  have cover : fixed.Covers aux:=by
    refine ⟨mainSum.trans (add_le_add le_rfl mainCap),?_,le_rfl,
      fun _=>le_rfl,?_,fun _=>le_rfl⟩
    · change tang.total≤1
      rwa [tangentSum]
    · change (∑ i:Lab₁×Fin d,(0:ℝ)*w.mainError i)≤0
      simp
  have inputs : Convergence.TerminalPositionInputs aux J K Ω val₀:=by
    refine ⟨valid.openDomain,valid.observed,valid.material,valid.compactMaterial,valid.scale_le,
      zero_lt_one,le_rfl,valid.C_ge,le_rfl,mainBudget,tangBudget,valid.regularDonor,
      valid.donorUnit,fun _=>zero_le_one,?_,valid.regularAmplitude,valid.boundedAmplitude,
      valid.positiveAmplitudePrice,valid.slowAmplitude,valid.amplitudeRatio⟩
    intro j
    change positiveJets J w.observations (w.donorColumn j) (1*1)
    rw [one_mul]
    exact ⟨zero_le_one,fun k hk y hy=>((valid.slowColumn j).2 k hk y hy).trans (donorCap j)⟩
  have tangentEq:aux.tangent.position aux.center aux.scale=w.μ • w.tangent.position w.center w.scale:=by
    funext y
    change (∑ i:MainPacket.Event Lab₁ d,(1:ℝ) • ((w.μ • w.lift (w.point y))
      (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
        ((w.tangent.accel i (w.point y)).1) ((w.tangent.accel i (w.point y)).2)
        (nativePhase (w.tangent.phase i) w.center w.scale y)))) =
      w.μ • ∑ i:MainPacket.Event Lab₁ d,(1:ℝ) • w.lift (w.point y)
        (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
          ((w.tangent.accel i (w.point y)).1) ((w.tangent.accel i (w.point y)).2)
          (nativePhase (w.tangent.phase i) w.center w.scale y))
    simp only [one_smul,ContinuousLinearMap.smul_apply,Finset.smul_sum]
  have split : aux.μ⁻¹ • aux.Z=w.μ⁻¹ • w.Z:=by
    change (1:ℝ)⁻¹ • ((1:ℝ) • w.main.position w.center w.scale+
      (1/(2*w.C)) • packetPosition Finset.univ w.b w.donorColumn+
      (1:ℝ)^2 • aux.tangent.position aux.center aux.scale)=
      w.μ⁻¹ • (w.μ • w.main.position w.center w.scale+
        (w.μ/(2*w.C)) • packetPosition Finset.univ w.b w.donorColumn+
        w.μ^2 • w.tangent.position w.center w.scale)
    rw [tangentEq]
    have strong : w.μ⁻¹*(w.μ/(2*w.C))=(2*w.C)⁻¹ := by
      rw [div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ valid.μ_pos.ne',one_mul]
    have tangentSlope : w.μ⁻¹*w.μ^2=w.μ := by field_simp [valid.μ_pos.ne']
    simp only [inv_one,one_pow,one_smul,one_div,smul_add,smul_smul,
      inv_mul_cancel₀ valid.μ_pos.ne',strong,tangentSlope]
  have done:=paid aux ph pe inputs cover
  rwa [split] at done

private theorem finite_material_scalar_bound {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [Fintype I] (f:I→X→ℝ) (smooth:∀i,Continuous (f i)) :
    ∃ H≥0,∀ i x,‖f i x‖≤H := by
  classical
  choose price paid using fun i=>isCompact_univ.exists_bound_of_continuousOn (smooth i).continuousOn
  let H:=∑ i:I,max 0 (price i)
  have nn (i:I):0≤max 0 (price i):=le_max_left _ _
  refine ⟨H,Finset.sum_nonneg (fun i _=>nn i),?_⟩
  intro i x
  exact ((paid i x (mem_univ x)).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (fun k _=>nn k) (Finset.mem_univ i))

private theorem unit_energy_fourier_values {Y : Type*} [NormedAddCommGroup Y]
    (U W:Fin 2→Y)
    (energy : (1/2:ℝ)*∑ k:Fin 2,(‖U k‖^2+‖W k‖^2)/(TerminalFourierData.harmonicOrder k:ℝ)^2=1) :
    ∀ k,‖U k‖≤3 ∧ ‖W k‖≤3 := by
  have amounts:=energy
  norm_num [Fin.sum_univ_two,TerminalFourierData.harmonicOrder] at amounts
  intro k
  fin_cases k <;> constructor <;>
    nlinarith [sq_nonneg ‖U 0‖,sq_nonneg ‖U 1‖,sq_nonneg ‖W 0‖,sq_nonneg ‖W 1‖,
      norm_nonneg (U 0),norm_nonneg (U 1),norm_nonneg (W 0),norm_nonneg (W 1)]

/-- The pointwise material inputs to the complete position estimate are
paid by the original integer masks, master code and unit residual
energies. These bounds precede the held strength, the selected slice
of the pulse, and the chosen final normal splitting. -/
theorem elected_terminal_packet_value_bound
    (sfReg:∀i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (dsReg:∀i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (dReg:∀i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) :
    ∃ V>0,∀ (held:ℝ) (rat:Fin «D».beforePulse→ℝ) (pRat tRat:ℝ)
      (pulse:M→Icc (0:ℝ) 1) (B:M×ℝ→Arr)
      (fixedSpray:NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord₄
        (fun _ _=>1) B) (q₁:Parameter) (inv:Model→M)
      (Q₁:(y:Model)→Nrm (inv y) →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Fin («D».beforePulse+1)→Model→E (criticalDim n)) (x:Model),
      let H:=electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
        (fun _ _=>1) rat pRat tRat held
      let T:=SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄
        (fun _ _=>1) B fixedSpray (materialRawDecode q₁) pulse
      let cH:=terminalDebitChartData H inv
      let packet:=InstalledPacket.packet (terminalFourierChartData T inv) cH Q₁ axis
      (∀ i,‖axis i x‖=1) → ∀ i:InstalledPacket.Label cH,
        ‖packet.mask i x‖≤V ∧ ‖packet.transport i x‖≤V ∧ ‖packet.accel i x‖≤V := by
  classical
  obtain ⟨Lm,hm,mask⟩:=finite_material_scalar_bound (installedOptionalMask «D» sf ds)
    (fun i=>(installedOptionalMask_smooth «D» sf ds sfReg dsReg i).continuous)
  obtain ⟨Ld,hd,cut⟩:=finite_material_scalar_bound d (fun i=>(dReg i).continuous)
  let seedH:=electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
    (fun _ _=>1) (fun _=>1) 1 1 1
  let coef:=fun (i:Fin («D».beforePulse+1)) (l:PublicMode n)=>‖δ*seedH.code i l‖
  let Mcode:=∑ i,∑ l,coef i l
  have posCode:0≤Mcode:=Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun l _=>norm_nonneg _
  have codeAt (i) (l):coef i l≤Mcode:=by
    exact (Finset.single_le_sum (f:=coef i) (fun _ _=>norm_nonneg _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f:=fun k=>∑ j,coef k j)
        (fun k _=>Finset.sum_nonneg fun _ _=>norm_nonneg _) (Finset.mem_univ i))
  let V:=3+Lm+Ld+Mcode
  have triple:3≤V:=by dsimp [V];linarith
  have hV:0≤V:=by linarith
  have one:1≤V:=by linarith
  refine ⟨V,by linarith,?_⟩
  intro held rat pRat tRat pulse B fixedSpray q₁ inv Q₁ axis x H T cH packet unit i
  cases i with
  | inl a =>
    have p:‖(Q₁ x).toContinuousLinearMap‖≤1:=by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro u
      change ‖Q₁ x u‖≤1*‖u‖
      rw [LinearIsometry.norm_map,one_mul]
    have pr:‖packet.transport (.inl a) x‖≤1:=by
      change ‖(Q₁ x).toContinuousLinearMap.comp (Q₁ x).toContinuousLinearMap.adjoint‖≤1
      apply ((Q₁ x).toContinuousLinearMap.opNorm_comp_le _).trans
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_mul p p (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have ene:(1/2:ℝ)*∑ k:Fin 2,(‖T.cosAccel a (inv x) k‖^2+‖T.sinAccel a (inv x) k‖^2)/
          (TerminalFourierData.harmonicOrder k:ℝ)^2=1:=by
      simpa only [one_pow] using SliceCoordinates.electedSliceColumn_energy «D» raw z m ρ sf θ d ds ε δ C code
        ord₄ (fun _ _=>1) B fixedSpray (materialRawDecode q₁) pulse a (inv x)
    have four:=unit_energy_fourier_values (T.cosAccel a (inv x)) (T.sinAccel a (inv x)) ene
    refine ⟨(mask a (inv x)).trans (by dsimp [V];linarith),pr.trans one,?_⟩
    change max ‖fun k:Fin 2=>Q₁ x (T.cosAccel a (inv x) k)‖
      ‖fun k:Fin 2=>Q₁ x (T.sinAccel a (inv x) k)‖≤V
    apply max_le
    · exact (pi_norm_le_iff_of_nonneg hV).mpr fun k=>by
        rw [LinearIsometry.norm_map];exact (four k).1.trans triple
    · exact (pi_norm_le_iff_of_nonneg hV).mpr fun k=>by
        rw [LinearIsometry.norm_map];exact (four k).2.trans triple
  | inr a =>
    have pr:‖packet.transport (.inr a) x‖≤1:=by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro u
      change ‖(inner ℝ (axis a.1 x) u) • axis a.1 x‖≤1*‖u‖
      simpa only [norm_smul,unit,one_mul,mul_one] using
        (norm_inner_le_norm (axis a.1 x) u : ‖inner ℝ (axis a.1 x) u‖≤_)
    have word:‖H.masterAmplitude*H.code a.1 a.2.2.1‖≤V:=
      (codeAt a.1 a.2.2.1).trans (by dsimp [V];linarith)
    refine ⟨(cut a.2.1 (inv x)).trans (by dsimp [V];linarith),pr.trans one,?_⟩
    change max ‖fun k:Fin 2=>if k=0 then -(H.masterAmplitude*H.code a.1 a.2.2.1) • axis a.1 x
            else 0‖ ‖(0:Fin 2→E (criticalDim n))‖≤V
    refine max_le ((pi_norm_le_iff_of_nonneg hV).mpr ?_) (by simpa only [norm_zero] using hV)
    intro k
    by_cases h:k=0
    · simpa only [if_pos h,norm_smul,norm_neg,unit,mul_one] using word
    · simpa only [if_neg h,norm_zero] using hV


section OriginalChartPrices

open Endpoint Installation.TerminalMetricBudget.InstalledPacket

variable {I₁:Type*} [Fintype I₁] (atlas₁:BufferedScalarAtlas I₁ n M)
    (B₁:M×ℝ→Arr)
    (spr₁:NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord₄
      (fun _ _=>1) B₁) (q₁:Parameter)

local notation:max "WindowDebit₁" o:arg p:arg r:arg h:arg => electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code
  σ weight weak fields (fun _ _=>1) o p r h
local notation "WindowTable₁" t => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄
  (fun _ _=>1) B₁ spr₁ (materialRawDecode q₁) t
local notation "pSource₁" a => ((atlas₁.chart a).symm:Model→M)
local notation:max "chartTable₁" a:arg t:arg => terminalFourierChartData (WindowTable₁ t) (pSource₁ a)
local notation:max "chartDebit₁" a:arg o:arg p:arg r:arg h:arg => terminalDebitChartData (WindowDebit₁ o p r h) (pSource₁ a)
local notation "originDebit₁" a => chartDebit₁ a (fun _=>1) 1 1 1
local notation "originTable₁" a => chartTable₁ a (fun _ : M=>(⟨0,by simp⟩:Pulse))
local notation "currentWindow₁" a => Window (Register n)
  (InstalledPacket.Label (originDebit₁ a)) (Fin «D».beforePulse) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "currentSplit₁" => (∀ x:M,WithLp 2 (E («D».beforePulse+1)×Nrm x) →ₗᵢ[ℝ] E (criticalDim n))

private theorem common_terminal_cap {I:Type*} [Fintype I] (p:I→ℝ) (pos:∀ i,0<p i) :
    ∃ u>0,∀ i,u≤p i:=by
  classical
  have finite (F:Finset I):∃u>0,∀i∈F,u≤p i:=by
    induction F using Finset.induction_on with
    | empty=>exact ⟨1,zero_lt_one,by simp⟩
    | @insert a F ha ih=>
      obtain ⟨u,hu,small⟩:=ih
      refine ⟨min (p a) u,lt_min (pos a) hu,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | prior
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (small i prior)
  obtain ⟨u,hu,small⟩:=finite Finset.univ
  exact ⟨u,hu,fun i=>small i (Finset.mem_univ i)⟩

/-- A single full terminal-position price on the purchased chart collars is fixed
before any held history. The history then determines two positive ceilings.
The phases, amplitudes, axes and terminal splitting in every accepted window
are those of the same elected physical packet. -/
theorem elected_original_atlas_terminal_price_before_history (J:ℕ)
    (U:PrefixChartCollars atlas₁ «D».beforePulse) (charge:ℝ) (chargeNN:0≤charge)
    (rawReg:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (sfReg:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (dReg:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (dsReg:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) :
    ∃ bill>0,∀ hist:I₁→HistoryPrices,∃ ratioCap>0,∃ amplitudeCap>0,
      ∀ (a:I₁) (o:Fin «D».beforePulse→ℝ) (up rt held:ℝ) (t:M→Pulse)
        (L:currentSplit₁) (w:currentWindow₁ a),
        w.main=InstalledPacket.packet (chartTable₁ a t) (chartDebit₁ a o up rt held)
          (fun y=>terminalWeakReader (L ((pSource₁ a) y)))
          (fun i y=>terminalNamedAxis (L ((pSource₁ a) y)) i) →
        w.Valid J (tsupport (atlas₁.cutoff a)) (U.patch a) (fun _=>charge) → (hist a).Covers w →
        w.t≤ratioCap → w.μ≤amplitudeCap →
        JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) bill := by
  classical
  obtain ⟨V,positive,values⟩:=elected_terminal_packet_value_bound («D»:=«D»)
    (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C)
    (code:=code) (seed:=seed) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) sfReg dsReg dReg
  have phase (a:I₁) (i):ContDiffOn ℝ ∞ (materialPhase (originTable₁ a) (originDebit₁ a) i) (U.patch a):=
    chart_reading_smooth (seed:=seed) (spray:=spr₁) (q:=materialRawDecode q₁) rawReg a
      (baseRow (originTable₁ a) (originDebit₁ a) i) (U.patch a) (U.patch_target a)
  have event (a:I₁) (i):ContDiffOn ℝ ∞ (materialEventPhase (originTable₁ a) (originDebit₁ a) i) (U.patch a):=by
    unfold materialEventPhase
    exact chart_reading_smooth (seed:=seed) (spray:=spr₁) (q:=materialRawDecode q₁) rawReg a _ _ (U.patch_target a)
  have buy (a:I₁):=exists_original_divided_terminal_price (Reg:=Register n)
    (Donor:=Fin «D».beforePulse) (Copy:=Fin 2) J (materialPhase (originTable₁ a) (originDebit₁ a))
    (materialEventPhase (originTable₁ a) (originDebit₁ a)) (fun _=>charge) (tsupport (atlas₁.cutoff a))
    (U.patch a) (atlas₁.compactCutoff a) (U.patch_open a) (U.observes a) (phase a) (event a)
    (fun _=>chargeNN) V positive.le
  choose B hB before using buy
  let bill:=1+∑ a,B a
  refine ⟨bill,by dsimp [bill]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _=>(hB i).le)],?_⟩
  intro hist
  choose ratio hr amp ha accepted using fun a=>before a (hist a)
  obtain ⟨r,hr₀,rmin⟩:=common_terminal_cap ratio hr
  obtain ⟨s,hs,smin⟩:=common_terminal_cap amp ha
  refine ⟨r,hr₀,s,hs,?_⟩
  intro a o up rt held t L w main valid covered ratioSmall ampSmall
  have labels:=elected_packet_fixed_phases («D»:=«D») (seed:=seed) (spray:=spr₁) (q:=materialRawDecode q₁)
    (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas₁) a t o up rt held L
  have price:=accepted a w (by rw [main];exact labels.1) (by rw [main];exact labels.2) valid covered
    (ratioSmall.trans (rmin a)) (ampSmall.trans (smin a)) (by
      intro i y hy
      rw [main]
      exact values held o up rt t B₁ spr₁ q₁ (pSource₁ a) (fun v=>terminalWeakReader (L ((pSource₁ a) v)))
        (fun i v=>terminalNamedAxis (L ((pSource₁ a) v)) i) (w.point y) (fun i=>terminalNamedAxis_norm _ _) i)
  have limit:B a≤bill:=by
    have h:=Finset.single_le_sum (fun i _=>(hB i).le) (Finset.mem_univ a)
    dsimp only [bill];linarith
  exact ⟨price.1,price.2.1.trans limit,fun j hj y hy=>(price.2.2 j hj y hy).trans limit⟩

end OriginalChartPrices

end TerminalPacketPrices


section PrefixProfilePrices

open Installation.NativeAccelerationJets Installation.NativeCircleJets
  Installation.PulseStageMetricBudget Installation.DonorGramJets
  Installation.PulseCompanion Installation.PulsePrimitive Installation.PulseStage Installation.PulseMetric

private theorem restrict_prefix_weighted {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j g:ℕ} {r s:TerminalMetricBudget.Scale}
    {U S:Set X} {a b:ℝ} {F:X→Y} (grade:j≤g) (width:(s:ℝ)≤r) (inside:S⊆U)
    (fee:a≤b) (old:WeightedJetBound g r U F a) : WeightedJetBound j s S F b :=
  ⟨old.1.trans fee,fun k hk x hx=>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le width k) (norm_nonneg _)).trans
      ((old.2 k (hk.trans grade) x (inside hx)).trans fee)⟩

private theorem ratio_power_fee {s r:TerminalMetricBudget.Scale} {τ B:ℝ}
    (ratio:(s:ℝ)/(r:ℝ)≤τ) (small:τ≤1) (b:0≤B) (k:ℕ) (hk:0<k) :
    ((s:ℝ)/(r:ℝ))^k*B≤τ*B:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (div_nonneg s.property.le r.property.le)
    (pow_le_one₀ (div_nonneg s.property.le r.property.le) (ratio.trans small))).trans ratio) b

/-- At a fixed pulse phase and finite old class, buy one native profile
price for every location, width, height and slope. Both the normal and
the tangential components of the actual physical pulse are measured.
At the final window every order above the Hessian earns a factor s/r. -/
theorem exists_preterminal_pulse_increment_price {n₁ N k:ℕ} (J:ℕ) (ψ:E n₁→ℝ)
    (K Ω:Set (E n₁)) (hK:IsCompact K) (hΩ:IsOpen Ω) (sub:K⊆Ω)
    (reg:ContDiffOn ℝ ∞ ψ Ω) (upper lower R:ℝ) (low:0<lower) (money:0≤R) :
    ∃ H>0,∀ (F:E n₁→E N) (p:E n₁→E N) (weights:Fin k→E n₁→ℝ)
      (vec:Fin k→E n₁→E N) (amp:E n₁→ℝ) (P:Set (E n₁)),
      let raw:=fun z:E n₁=>((p z,(fun i=>weights i z),(fun i=>weights i z • vec i z),amp z):
        PulseProfileBudget.Raw (E N) k)
      IsOpen P → P⊆K → ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
      (∀ x∈Ω,fderiv ℝ F x∈FirstJetClass.firstJets upper lower) →
      ∀ (r₀ r s:TerminalMetricBudget.Scale) (L μ τ:ℝ),
      (r₀:ℝ)≤1 → (r:ℝ)≤r₀ → 0<L → L*(r:ℝ)≤1 → μ=L*(s:ℝ) →
      (s:ℝ)/(r:ℝ)≤τ → τ≤1 → WeightedJetBound (J+3) r₀ P (fderiv ℝ F) R →
      WeightedJetBound (J+3) r₀ P raw R →
      let κ:=pulseAcceleration p weights vec
      let next:=PulsePhysicalStage.physicalMap F (2*Real.pi) κ amp ψ r (L*(r:ℝ))
      ∀ c y,let x:=c+(s:ℝ) • y
        x∈P → ContDiffAt ℝ (J+2:ℕ) next x → ∀ j≤J,
          ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition next c s) y-
            iteratedFDeriv ℝ (j+2) (nativePosition F c s) y)‖ ≤
              (if j=0 then 1 else τ)*H := by
  obtain ⟨M₀,hM,buyMat⟩:=exists_material_lift_price (N:=N) (J+2) k ψ K Ω hK hΩ sub reg
    upper lower R low money
  obtain ⟨H,hH,buyJoint⟩:=exists_joint_prices (jD:=N) (J+2) k ψ K Ω hK hΩ sub reg M₀ hM.le
  refine ⟨2*H,by positivity,?_⟩
  intro F p weights vec amp P raw hP PK fReg rawReg class₀ r₀ r s L μ τ hr₀ hr hL la slope
    hτ τ₁ fBudget rawBudget κ next c y x hx nextReg j hj
  let pulseSlope₀:=L*(r:ℝ)
  let a:=fun u:E n₁=>x+(r:ℝ) • u
  let O:=a⁻¹' P
  have smoothA:ContDiff ℝ ∞ a:=contDiff_const.add (contDiff_id.const_smul _)
  have op:IsOpen O:=hP.preimage smoothA.continuous
  have zero:0∈O:=by simpa [O,a] using hx
  have inside:a '' O⊆P:=by rintro _ ⟨u,hu,rfl⟩;exact hu
  have toK:MapsTo a O K:=fun _ hu=>PK hu
  let mat:=fun z=>(raw z,TangentPrimitive.coefficient F (fderiv ℝ ψ) z)
  obtain ⟨matReg,matFee⟩:=buyMat F raw x r r₀ O toK hr₀ fReg rawReg class₀
    (restrict_prefix_weighted (by omega) le_rfl inside le_rfl fBudget)
    (restrict_prefix_weighted (by omega) le_rfl inside le_rfl rawBudget)
  let θ₀:=nativePhase ψ x r
  let pair:=fun u=>jointPosition («V»:=E N) (m:=k) (mat (a u),θ₀ u)
  have pairs:JetBudget (J+2) nativeScale O O pair H:=
    (buyJoint x r r₀ O O mat op Subset.rfl (toK.mono_right sub) toK hr hr₀ matReg matFee).1
  let read:(E N×E N)→L[ℝ] E N:=ContinuousLinearMap.fst ℝ _ _+pulseSlope₀ • ContinuousLinearMap.snd ℝ _ _
  have readCost:‖read‖≤2:=by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (mul_pos hL r.property).le]
    linarith [ContinuousLinearMap.norm_fst_le ℝ (E N) (E N),
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ (E N) (E N))
        (mul_pos hL r.property).le]
  have atPair:=pairs.1.contDiffAt (op.mem_nhds zero)
  have order:(j+2:ℕ∞ω)≤(J+2:ℕ):=by exact_mod_cast Nat.add_le_add_right hj 2
  let profile:=read ∘ pair
  have profReg:ContDiffAt ℝ (j+2:ℕ) profile 0:=read.contDiff.contDiffAt.comp 0 (atPair.of_le order)
  have profBound:‖iteratedFDeriv ℝ (j+2) profile 0‖≤2*H:=by
    have h:=read.norm_iteratedFDeriv_comp_left atPair order
    have hp:‖iteratedFDeriv ℝ (j+2) pair 0‖≤H:=by
      simpa only [nativeScale,one_pow,one_mul] using pairs.2.2 (j+2) (by omega) 0 zero
    exact h.trans (mul_le_mul readCost hp (norm_nonneg _) (by norm_num))
  have oldReg:ContDiffAt ℝ (j+2:ℕ) F x:=(fReg.contDiffAt (hΩ.mem_nhds (sub (PK hx)))).of_le (by simp)
  have scaled:ContDiffAt ℝ (j+2:ℕ) (nativePosition F x r) 0:=by
    change ContDiffAt ℝ _ (fun u=>(r:ℝ)⁻¹ • (F (a u)-F x)) 0
    have atZero:ContDiffAt ℝ (j+2:ℕ) F (a 0):=by simpa only [a,smul_zero,add_zero] using oldReg
    exact ((atZero.comp 0 (smoothA.contDiffAt.of_le (by simp))).sub contDiffAt_const).const_smul _
  let npos:=fun u=>amp (a u) • twicePrimitive (2*Real.pi) (fun t=>κ (a u,t)) (θ₀ u)
  let tpos:=fun u=>tangentProfile (2*Real.pi) (fun t=>κ (a u,t)) (amp (a u)) (θ₀ u) •
    TangentPrimitive.coefficient F (fderiv ℝ ψ) (a u)
  have exactPair (u:E n₁):pair u=(npos u,tpos u):=by
    dsimp only [pair,mat,raw,jointPosition]
    rw [PulseProfileBudget.fields_actual] <;> rfl
  have actual:PulsePhysicalStage.localMap F (2*Real.pi) κ amp ψ x r pulseSlope₀=
      nativePosition F x r+pulseSlope₀ • profile:=by
    funext u
    change nativePosition F x r u+pulseSlope₀ • npos u+
      pulseSlope₀^2 • (tangentProfile (2*Real.pi) (fun t=>κ (a u,t)) (amp (a u)) (θ₀ u) •
        TangentPrimitive.coefficient (nativePosition F x r) (fderiv ℝ (nativePhase ψ x r)) u)=
      nativePosition F x r u+pulseSlope₀ • read (pair u)
    rw [PulsePhysicalStage.dual_coefficient_matches,exactPair]
    change nativePosition F x r u+pulseSlope₀ • npos u+pulseSlope₀^2 • tpos u=
      nativePosition F x r u+pulseSlope₀ • (npos u+pulseSlope₀ • tpos u)
    rw [smul_add,smul_smul,pow_two,add_assoc]
  have atOwn:iteratedFDeriv ℝ (j+2) (nativePosition next x r) 0-
      iteratedFDeriv ℝ (j+2) (nativePosition F x r) 0=
      pulseSlope₀ • iteratedFDeriv ℝ (j+2) profile 0:=by
    rw [PulsePhysicalStage.native_positive_jets F (2*Real.pi) κ amp ψ x r pulseSlope₀ (j+1) 0,
      actual,iteratedFDeriv_add_apply scaled (profReg.const_smul pulseSlope₀),iteratedFDeriv_const_smul_apply' profReg]
    abel
  have same:=normalized_native_increment_at_terminal F next c y s r L μ hL slope j _
    oldReg (nextReg.of_le order) atOwn
  rw [same,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (div_nonneg s.property.le r.property.le) _)]
  by_cases first:j=0
  · simp only [if_pos first,first,pow_zero,one_mul] at profBound ⊢
    exact profBound
  · rw [if_neg first]
    exact (mul_le_mul_of_nonneg_left profBound (pow_nonneg (div_nonneg s.property.le r.property.le) _)).trans
      (ratio_power_fee hτ τ₁ (by positivity) j (Nat.pos_of_ne_zero first))

/-- The actual circle at its own width is priced once from the old scalar
and two transported columns. On the same observation its jth further
derivative costs (s/r)^j at the final width. -/
theorem exists_preterminal_circle_increment_price {n₁ N m k:ℕ} (J:ℕ) (φ:E n₁→ℝ)
    (K Ω:Set (E n₁)) (hK:IsCompact K) (hΩ:IsOpen Ω) (sub:K⊆Ω)
    (reg:ContDiffOn ℝ ∞ φ Ω) (R:ℝ) (money:0≤R) :
    ∃ H>0,∀ (data:Recipe (E n₁) m k) (cols:InitialColumns (E n₁) N m k)
      (h:FiniteInstallationFamily.State (E n₁) N) (i:Fin m) (P:Set (E n₁)),
      data.phase i=φ → IsOpen P → P⊆K → ContDiffOn ℝ ∞ h.F Ω →
      ContDiffOn ℝ ∞ (data.amplitude i) Ω → ContDiffOn ℝ ∞ (h.read (cols.measured i)) Ω →
      ContDiffOn ℝ ∞ (h.read cols.spare) Ω →
      ∀ (r₀ r s:TerminalMetricBudget.Scale) (L μ τ:ℝ),
      (r₀:ℝ)≤1 → (r:ℝ)≤r₀ → 0<L → μ=L*(s:ℝ) → (s:ℝ)/(r:ℝ)≤τ → τ≤1 →
      WeightedJetBound (J+2) r₀ P (data.amplitude i) R →
      WeightedJetBound (J+2) r₀ P (h.read (cols.measured i)) R →
      WeightedJetBound (J+2) r₀ P (h.read cols.spare) R →
      let next:=(ordinaryStep (n:=n₁) data cols h i r (L*(r:ℝ))).F
      ∀ c y,let x:=c+(s:ℝ) • y
        x∈P → ContDiffAt ℝ (J+2:ℕ) next x → ∀ j≤J,
          ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition next c s) y-
            iteratedFDeriv ℝ (j+2) (nativePosition h.F c s) y)‖ ≤
              (if j=0 then 1 else τ)*H := by
  obtain ⟨H,hH,buy⟩:=NativeCircleProfilePrice.exists_unit_circle_jets (n:=n₁) (N:=N)
    (J+2) φ hK hΩ sub reg R money
  refine ⟨H,hH,?_⟩
  intro data cols h i P phase hP PK old regAmp regFirst regSpare r₀ r s L μ τ hr₀
    hr hL slope ratio τ₁ ampFee firstFee spareFee next c y x hx hnext j hj
  let a:=fun u:E n₁=>x+(r:ℝ) • u
  let O:=a⁻¹' P
  have op:IsOpen O:=hP.preimage (continuous_const.add (continuous_id.const_smul _))
  have zero:0∈O:=by simpa [O,a] using hx
  have inside:a '' O⊆P:=by rintro _ ⟨u,hu,rfl⟩;exact hu
  let e:=OpenPartialHomeomorph.refl (E n₁)
  let Z:=chartCircle data cols h i e x r
  have cost:ContDiffOn ℝ ∞ Z O ∧ WeightedJetBound (J+2) nativeScale O Z H:=by
    rw [←phase] at buy
    exact buy x r r₀ (hr.trans hr₀) hr O op (data.amplitude i) (h.read (cols.measured i))
      (h.read cols.spare) (fun _ hu=>PK hu) regAmp regFirst regSpare
      (restrict_prefix_weighted le_rfl le_rfl inside le_rfl ampFee)
      (restrict_prefix_weighted le_rfl le_rfl inside le_rfl firstFee)
      (restrict_prefix_weighted le_rfl le_rfl inside le_rfl spareFee)
  have zAt:ContDiffAt ℝ (j+2:ℕ) Z 0:=(cost.1.contDiffAt (op.mem_nhds zero)).of_le (by simp)
  have oldAt:ContDiffAt ℝ (j+2:ℕ) h.F x:=(old.contDiffAt (hΩ.mem_nhds (sub (PK hx)))).of_le (by simp)
  have ord:(j+2:ℕ∞ω)≤(J+2:ℕ):=by exact_mod_cast Nat.add_le_add_right hj 2
  have eqn:=original_ordinary_increment_normalized data cols h i e c y s r L μ hL slope j
    oldAt (hnext.of_le ord) zAt
  have pure:‖iteratedFDeriv ℝ (j+2) Z 0‖≤H:=by
    simpa only [nativeScale,one_pow,one_mul] using cost.2.2 (j+2) (by omega) 0 zero
  change μ⁻¹ • (_-_) = ((s:ℝ)/(r:ℝ))^j • iteratedFDeriv ℝ (j+2) Z 0 at eqn
  change ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition (next ∘ (e.symm:E n₁→E n₁)) c s) y-
    iteratedFDeriv ℝ (j+2) (nativePosition (h.F ∘ (e.symm:E n₁→E n₁)) c s) y)‖≤_
  rw [eqn,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (div_nonneg s.property.le r.property.le) _)]
  by_cases zeroOrder:j=0
  · simpa only [if_pos zeroOrder,zeroOrder,pow_zero,one_mul] using pure
  · rw [if_neg zeroOrder]
    exact (mul_le_mul_of_nonneg_left pure (pow_nonneg (div_nonneg s.property.le r.property.le) _)).trans
      (ratio_power_fee ratio τ₁ hH.le j (Nat.pos_of_ne_zero zeroOrder))


private theorem prior_width_mono {m₀:ℕ} (base:TerminalMetricBudget.Scale)
    (r:Fin m₀→TerminalMetricBudget.Scale) (down:∀ i,(r i:ℝ)≤previousWidth base r i.val)
    {a k:ℕ} (ak:a≤k) (km:k≤m₀) : (previousWidth base r k:ℝ)≤previousWidth base r a := by
  induction k with
  | zero =>
    have h:a=0:=by omega
    subst a
    exact le_rfl
  | succ k ih =>
    by_cases h:a=k+1
    · subst a; exact le_rfl
    · let i:Fin m₀:=⟨k,by omega⟩
      change (previousWidth base r (i.val+1):ℝ)≤_
      rw [previousWidth_succ]
      exact (down i).trans (ih (by omega) (by omega))

private theorem native_position_jet_congr_on_chart {X Y:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g:X→Y} (c y:X) (s:TerminalMetricBudget.Scale) (j:ℕ)
    (same:f =ᶠ[𝓝 (c+(s:ℝ) • y)] g) (reg:ContDiffAt ℝ (j+2:ℕ) g (c+(s:ℝ) • y)) :
    iteratedFDeriv ℝ (j+2) (nativePosition f c s) y =
      iteratedFDeriv ℝ (j+2) (nativePosition g c s) y := by
  rw [iteratedFDeriv_nativePosition_succ f c s (j+1) y (reg.congr_of_eventuallyEq same),
    iteratedFDeriv_nativePosition_succ g c s (j+1) y reg,(same.iteratedFDeriv ℝ (j+2)).eq_of_nhds]

/-- On the originally chosen compact collars, the whole physical circle and pulse
history has a single terminal increment estimate. The price precedes every ratio,
every envelope width, and the responding horizontal map. Only the Hessian
requires the undiminished profile price. -/
theorem exists_original_preterminal_history_price_at_payment_grade {m₀ k:ℕ} {I₀:Type*} [Fintype I₀]
    {atlas:BufferedScalarAtlas I₀ n M} (U:PrefixChartCollars atlas m₀) (data:Recipe M m₀ k)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower R P:ℝ) (lowerPos:0<lower) (initialMoney:0≤R) (stageMoney:0≤P) :
    ∃ fee>0,∀ G:ℕ,J≤G → ∀ (A τ target err column:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc 0 1 → τ∈Ioc 0 1 →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ k) (F:M→E (criticalDim n))
        (base:TerminalMetricBudget.Scale) (r:Fin m₀→TerminalMetricBudget.Scale)
        (p s:TerminalMetricBudget.Scale),(base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower R err →
      FixedPrefixChartPrices U data bank F G t τ target A base r p upper lower P column err →
      ∀ {payGrade:ℕ},NativePrefixPayment U data bank F payGrade t τ target A base r p s →
      let actual:=(realize (n:=n) data bank F r (fun i=>A*prefixRatio t i.castSucc) p
        (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ l:I₀,∀ c y:E n,c+(s:ℝ) • y∈U.patch l → ∀ j≤J,
        ‖(A*totalRatio τ t)⁻¹ • (iteratedFDeriv ℝ (j+2)
          (nativePosition (actual ∘ ((atlas.chart l).symm:E n→M)) c s) y-
          iteratedFDeriv ℝ (j+2) (nativePosition (F ∘ ((atlas.chart l).symm:E n→M)) c s) y)‖≤
            (if j=0 then 1 else τ)*fee := by
  classical
  let S:=max R P
  have rs:R≤S:=le_max_left _ _
  have ps:P≤S:=le_max_right _ _
  have money:=initialMoney.trans rs
  have nested (l:I₀) {a j:ℕ} (aj:a≤j) (jm:j≤m₀) : U.domain l j⊆U.domain l a := by
    induction j with
    | zero =>
      have h:a=0:=by omega
      subst a
      exact Subset.rfl
    | succ j ih =>
      by_cases h:a=j+1
      · subst a; exact Subset.rfl
      · let i:Fin m₀:=⟨j,by omega⟩
        exact ((U.next_inside l i).trans (U.stage_inside l i)).trans (ih (by omega) (by omega))
  have inverse (l:I₀):=contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart l)
  have circ (l:I₀) (i:Fin m₀):=exists_preterminal_circle_increment_price (N:=criticalDim n)
    (m:=m₀) (k:=k) J ((data.inChart (atlas.chart l)).phase i) (U.compactStage l i)
    (U.domain l i.val) (U.stage_compact l i) (U.domain_open l _) (U.stage_inside l i)
    (((phase i).comp_contMDiffOn (inverse l)).contDiffOn.mono (U.domain_target l i.val)) S money
  choose H hH circle using circ
  have floorPos (j:ℕ):0<(ordinaryReserves upper lower j).2:=by
    induction j with
    | zero=>exact lowerPos
    | succ j ih=>exact div_pos ih (by norm_num)
  have pul (l:I₀):=exists_preterminal_pulse_increment_price (N:=criticalDim n) (k:=k) J
    (data.inChart (atlas.chart l)).pulsePhase (U.pulse l) (U.domain l m₀)
    (U.pulse_compact l) (U.domain_open l _) (U.pulse_domain l)
    ((pulsePhase.comp_contMDiffOn (inverse l)).contDiffOn.mono (U.domain_target l m₀))
    (ordinaryReserves upper lower m₀).1 (ordinaryReserves upper lower m₀).2 S (floorPos _) money
  choose Hp hHp pulse using pul
  let group:=fun l:I₀=>Hp l+∑ i,H l i
  let fee:=1+∑ l,group l
  have nn (l:I₀):0≤group l:=add_nonneg (hHp l).le (Finset.sum_nonneg (fun i _=>(hH l i).le))
  have big (l:I₀):group l≤fee:=by
    have h:=Finset.single_le_sum (fun u _=>nn u) (Finset.mem_univ l)
    dsimp only [fee];linarith
  have feePos:0<fee:=by dsimp only [fee]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun l _=>nn l)]
  refine ⟨((m₀+1:ℕ):ℝ)*fee,mul_pos (by positivity) feePos,?_⟩
  intro G grade A τ target err column t aSmall tau bank F base r p s baseSmall initial fixed payGrade win actual l c y inPatch j jJ
  let e₀:=atlas.chart l
  let d₀:=data.inChart e₀
  let bank₀:=bank.inChart e₀
  let init:=F ∘ (e₀.symm:E n→M)
  let L:=A/(base:ℝ)
  let μ:=A*totalRatio τ t
  let old:=ordinaryPrefix (n:=n) d₀ bank₀ init r (fun i=>L*(r i:ℝ))
  let last:=(pulseStep (n:=n) d₀ bank₀ (old m₀) p (L*(p:ℝ))).F
  let qjet:=(fun g:E n→E (criticalDim n)=>μ⁻¹ • iteratedFDeriv ℝ (j+2) (nativePosition g c s) y)
  let factor:=if j=0 then (1:ℝ) else τ
  let x:=c+(s:ℝ) • y
  have factorNN:0≤factor:=by dsimp only [factor];split <;> linarith [tau.1]
  have lPos:0<L:=div_pos aSmall.1 base.property
  have cancel (a:ℝ):L*((base:ℝ)*a)=A*a:=by
    dsimp only [L];rw [←mul_assoc,div_mul_cancel₀ _ base.property.ne']
  have rates:(fun i:Fin m₀=>L*(r i:ℝ))=(fun i=>A*prefixRatio t i.castSucc):=by
    funext i;rw [win.ordinary_width i,cancel]
  have pr:L*(p:ℝ)=A*prefixRatio t (Fin.last m₀):=by rw [win.pulse_width,cancel]
  have sr:μ=L*(s:ℝ):=by rw [win.terminal_width,cancel]
  have rho:(s:ℝ)/(p:ℝ)=τ:=by rw [win.terminal_to_pulse];field_simp [p.property.ne']
  have leBase (i:ℕ) (hi:i≤m₀):(previousWidth base r i:ℝ)≤base:=
    prior_width_mono base r win.ordinary_nesting (a:=0) (by omega) hi
  have inDomain (i:ℕ) (hi:i≤m₀):U.patch l⊆U.domain l i:=U.patch_subset_domain l hi
  obtain ⟨start,weights,ampReg,ampFee,_⟩:=initial l
  obtain ⟨history,cap,charts⟩:=fixed
  have chart:=(charts l).2
  rw [←rates,←pr] at chart
  have localReg:ContDiffAt ℝ (J+2:ℕ) last x :=
    (chart.post_smooth.contDiffAt ((U.patch_open l).mem_nhds inPatch)).of_le (by simp)
  have boundOrder:(j+2:ℕ∞ω)≤(J+2:ℕ):=by exact_mod_cast Nat.add_le_add_right jJ 2
  have circleStep (i:Fin m₀):‖qjet (old (i.val+1)).F-qjet (old i.val).F‖≤factor*fee := by
    have prior:=history l i.val i.isLt.le
    have next:=history l (i.val+1) (Nat.succ_le_of_lt i.isLt)
    have nextEq:(old (i.val+1)).F=(ordinaryStep (n:=n) d₀ bank₀ (old i.val) i (r i) (L*(r i:ℝ))).F:=by
      change (ordinaryPrefix (n:=n) d₀ bank₀ init r (fun t=>L*(r t:ℝ)) (i.val+1)).F=_
      rw [ordinaryPrefix,dif_pos i.isLt]
    have nextReg:ContDiffAt ℝ (J+2:ℕ) (old (i.val+1)).F x:=
      (next.smooth.contDiffAt ((U.domain_open l _).mem_nhds
        (inDomain _ (Nat.succ_le_of_lt i.isLt) inPatch))).of_le (by simp)
    rw [nextEq] at nextReg
    have branchPrev:(p:ℝ)≤r i:=by
      have b:=prior_width_mono base r win.ordinary_nesting (k:=m₀) (a:=i.val+1) (by omega) le_rfl
      rw [previousWidth_succ] at b
      exact win.pulse_nesting.trans b
    have ratio:(s:ℝ)/(r i:ℝ)≤τ:=(div_le_iff₀ (r i).property).mpr (by
      rw [win.terminal_to_pulse,mul_comm τ]
      exact mul_le_mul_of_nonneg_right branchPrev tau.1.le)
    have earlier:=nested l (a:=0) (j:=i.val) (by omega) i.isLt.le
    have g₁:J+2≤ordinaryGrade G m₀ 0:=by unfold ordinaryGrade;omega
    have g₂:J+2≤ordinaryGrade G m₀ i.val:=by unfold ordinaryGrade; omega
    have measured:=prior.materials (.inl i)
    have spare:=prior.materials (.inr (.inl ()))
    have p₁:=leBase i.val i.isLt.le
    have b:=circle l i d₀ bank₀ (old i.val) i (U.patch l) rfl (U.patch_open l)
      ((inDomain _ (Nat.succ_le_of_lt i.isLt)).trans (U.next_inside l i)) prior.smooth
      ((start.amplitude i).1.mono earlier) measured.1 spare.1
      (previousWidth base r i.val) (r i) s L μ τ (p₁.trans baseSmall) (win.ordinary_nesting i) lPos sr ratio tau.2
      (restrict_prefix_weighted g₁ p₁ (inDomain 0 (by omega)) rs (start.amplitude i).2)
      (restrict_prefix_weighted g₂ le_rfl (inDomain _ i.isLt.le) ps measured.2.1)
      (restrict_prefix_weighted g₂ le_rfl (inDomain _ i.isLt.le) ps spare.2.1)
      c y inPatch nextReg j jJ
    have hsum:H l i≤∑ k,H l k:=Finset.single_le_sum (fun k _=>(hH l k).le) (Finset.mem_univ i)
    have limit:H l i≤fee:=(show H l i≤group l by dsimp only [group];linarith [hHp l]).trans (big l)
    rw [nextEq]
    dsimp only [qjet]
    rw [←smul_sub]
    exact b.trans (mul_le_mul_of_nonneg_left limit factorNN)
  have pulseStepBound:‖qjet last-qjet (old m₀).F‖≤factor*fee := by
    have prior:=history l m₀ le_rfl
    have enter:=nested l (a:=0) (j:=m₀) (by omega) le_rfl
    have sub:=inDomain m₀ le_rfl
    let r₀:=previousWidth base r m₀
    have prev:(r₀:ℝ)≤base:=leBase m₀ le_rfl
    have oldGrade:J+3≤ordinaryGrade G m₀ m₀:=by unfold ordinaryGrade;omega
    have rawBudget:=pulse_raw_of_transported_columns (J+3) k r₀ (U.domain l m₀) (U.patch l)
      (U.domain_open l _) sub S money (old m₀).G bank₀.spare d₀.weight bank₀.weak d₀.pulseAmplitude
      (prior.materials (.inr (.inl ()))).1 (fun i=>(weights i).1.mono enter)
      (fun i=>(prior.materials (.inr (.inr i))).1) (ampReg.mono enter)
      (restrict_prefix_weighted oldGrade le_rfl sub ps (prior.materials (.inr (.inl ()))).2.1)
      (fun i=>restrict_prefix_weighted (by omega) prev (sub.trans enter) rs (weights i).2)
      (fun i=>restrict_prefix_weighted oldGrade le_rfl sub ps (prior.materials (.inr (.inr i))).2.1)
      (restrict_prefix_weighted (by omega) prev (sub.trans enter) rs ampFee)
    have eqn:last=PulsePhysicalStage.physicalMap (old m₀).F (2*Real.pi) (pulseK d₀ bank₀ (old m₀))
        d₀.pulseAmplitude d₀.pulsePhase p (L*(p:ℝ)):=pulseStep_euclidean n (criticalDim n) m₀ k _ _ _ _ _
    have lp:L*(p:ℝ)≤1:=by
      calc L*(p:ℝ)≤L*(base:ℝ):=mul_le_mul_of_nonneg_left (win.pulse_nesting.trans prev) lPos.le
           _=A:=div_mul_cancel₀ _ base.property.ne'
           _≤1:=aSmall.2
    have nextReg:=localReg
    rw [eqn] at nextReg
    have b:=pulse l (old m₀).F ((old m₀).read bank₀.spare) d₀.weight
      (fun i=>(old m₀).read (bank₀.weak i)) d₀.pulseAmplitude (U.patch l)
      (U.patch_open l) (U.patch_pulse l) prior.smooth rawBudget.2.2.1 prior.first
      r₀ p s L μ τ (prev.trans baseSmall) win.pulse_nesting lPos lp sr rho.le tau.2
      (restrict_prefix_weighted oldGrade le_rfl sub ps prior.raw) rawBudget.2.2.2 c y inPatch nextReg j jJ
    have limit:Hp l≤fee:=(show Hp l≤group l by
      dsimp only [group];linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _=>(hH l i).le)]).trans (big l)
    rw [eqn]
    dsimp only [qjet]
    rw [←smul_sub]
    exact b.trans (mul_le_mul_of_nonneg_left limit factorNN)
  have accu (d:ℕ) (dm:d≤m₀):‖qjet (old d).F-qjet init‖≤(d:ℝ)*(factor*fee):=by
    induction d with
    | zero=>simp [old,ordinaryPrefix]
    | succ d ih=>
      let i:Fin m₀:=⟨d,by omega⟩
      calc ‖qjet (old (d+1)).F-qjet init‖≤‖qjet (old (d+1)).F-qjet (old d).F‖+
                ‖qjet (old d).F-qjet init‖:= by
             simpa only [dist_eq_norm] using
                    dist_triangle (qjet (old (d+1)).F) (qjet (old d).F) (qjet init)
           _≤factor*fee+(d:ℝ)*(factor*fee):=add_le_add (circleStep i) (ih (by omega))
           _=_:=by push_cast;ring
  have «near»:actual ∘ (e₀.symm:E n→M) =ᶠ[𝓝 x] last:=by
    have reading:=chart.after.map_eq.eventuallyEq_of_mem ((U.patch_open l).mem_nhds inPatch)
    simpa only [actual,←rates,←pr] using reading
  change ‖μ⁻¹ • (_-_)‖≤factor*_
  rw [smul_sub,native_position_jet_congr_on_chart c y s j «near» (localReg.of_le boundOrder)]
  calc ‖qjet last-qjet init‖≤‖qjet last-qjet (old m₀).F‖+‖qjet (old m₀).F-qjet init‖:=by
         simpa only [dist_eq_norm] using dist_triangle (qjet last) (qjet (old m₀).F) (qjet init)
       _≤factor*fee+(m₀:ℝ)*(factor*fee):=add_le_add pulseStepBound (accu _ le_rfl)
       _=_:=by push_cast;ring

theorem exists_original_preterminal_history_price {m₀ k:ℕ} {I₀:Type*} [Fintype I₀]
    {atlas:BufferedScalarAtlas I₀ n M} (U:PrefixChartCollars atlas m₀) (data:Recipe M m₀ k)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower R P:ℝ) (lowerPos:0<lower) (initialMoney:0≤R) (stageMoney:0≤P) :
    ∃ fee>0,∀ G:ℕ,J≤G → ∀ (A τ target err column:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc 0 1 → τ∈Ioc 0 1 →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ k) (F:M→E (criticalDim n))
        (base:TerminalMetricBudget.Scale) (r:Fin m₀→TerminalMetricBudget.Scale)
        (p s:TerminalMetricBudget.Scale),(base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower R err →
      FixedPrefixChartPrices U data bank F G t τ target A base r p upper lower P column err →
      NativePrefixPayment U data bank F G t τ target A base r p s →
      let actual:=(realize (n:=n) data bank F r (fun i=>A*prefixRatio t i.castSucc) p
        (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ l:I₀,∀ c y:E n,c+(s:ℝ) • y∈U.patch l → ∀ j≤J,
        ‖(A*totalRatio τ t)⁻¹ • (iteratedFDeriv ℝ (j+2)
          (nativePosition (actual ∘ ((atlas.chart l).symm:E n→M)) c s) y-
          iteratedFDeriv ℝ (j+2) (nativePosition (F ∘ ((atlas.chart l).symm:E n→M)) c s) y)‖≤
            (if j=0 then 1 else τ)*fee := by
  obtain ⟨H,hH,priced⟩:=exists_original_preterminal_history_price_at_payment_grade U data phase pulsePhase
    J upper lower R P lowerPos initialMoney stageMoney
  refine ⟨H,hH,?_⟩
  intro G grade A τ target err column t aSmall tau bank F base r p s baseSmall initial fixed win
  exact priced G grade A τ target err column t aSmall tau bank F base r p s baseSmall initial fixed win

end PrefixProfilePrices

section OriginalTerminalCurvature

open Installation.NativeAccelerationJets Installation.TerminalMetricBudget
  Installation.NativeCircleJets Installation.DonorGramJets Convergence.Smoothing
  Installation.PolarGap Installation.FirstJetClass GlobalEmbedding.NormalPolar

private theorem divided_window_curvature {Reg Lab Donor Copy:Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {n₁ d N grade J:ℕ}
    (w:Window Reg Lab Donor Copy n₁ d N) {K Ω:Set (CriticalEmbedding.E n₁)}
    {invoice:MainPacket.Event Lab d→ℝ} (valid:w.Valid grade K Ω invoice)
    (F:CriticalEmbedding.E n₁→CriticalEmbedding.E N) (offset:CriticalEmbedding.E N)
    (same:EqOn F (fun x=>(w.old+w.Z) x-offset) w.domain)
    (bill:ℝ) (paid:JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) bill)
    (k:ℕ) (order:k+1≤J) (x:CriticalEmbedding.E n₁) (seen:x∈w.observations)
    (before:ContDiffAt ℝ (k+2:ℕ) w.old x) :
    ‖w.μ⁻¹ • (iteratedFDeriv ℝ (k+2) F x-iteratedFDeriv ℝ (k+2) w.old x)‖≤bill := by
  let delta:=w.μ⁻¹ • w.Z
  have here:=valid.openDomain.mem_nhds (valid.observed seen)
  have horder:k+2≤J+1:=by omega
  have sm:ContDiffAt ℝ (k+2:ℕ) delta x:=
    (paid.1.contDiffAt here).of_le (by exact_mod_cast horder)
  have «near»:F =ᶠ[𝓝 x] fun z=>w.old z+w.μ • delta z-offset:=by
    filter_upwards [same.eventuallyEq_of_mem here] with z eq
    simpa only [delta,Pi.add_apply,Pi.smul_apply,smul_smul,mul_inv_cancel₀ valid.μ_pos.ne',
      one_smul] using eq
  rw [added_profile_positive_jet w.old F delta offset w.μ k before sm «near»,
    smul_smul,inv_mul_cancel₀ valid.μ_pos.ne',one_smul]
  simpa only [nativeScale,one_pow,one_mul] using paid.2.2 (k+2) horder x seen

/-- The original graph, its entire prefix, and the terminal packet on the
same chart and scale. The graph is allowed to fix its base ceiling after
its amplitude is known. A single ratio ceiling pays every positive
derivative of the prefix, before the responding graph is chosen. -/
theorem original_prefix_window_before_chart_grade {m₀ degrees:ℕ} {Idx:Type*} [Fintype Idx]
    {atlas:BufferedScalarAtlas Idx n M} (U:PrefixChartCollars atlas m₀)
    (data:Recipe M m₀ degrees)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower initPrice stagePrice:ℝ) (lowerPos:0<lower) (initNN:0≤initPrice) (stageNN:0≤stagePrice) :
    ∃ H>0,∃ ratioCap>0,∀ (A τ:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc 0 1 → τ∈Ioc 0 1 →
      τ≤ratioCap → (∀ i,t i∈Ioc 0 1) →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ degrees) (F:M→E (criticalDim n)),
      ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F → ∃ baseCap>0,
      ∀ (G:ℕ),J+1≤G → ∀ (target err column:ℝ),∀ (base:TerminalMetricBudget.Scale) (width:Fin m₀→TerminalMetricBudget.Scale) (p s:TerminalMetricBudget.Scale), (base:ℝ)≤baseCap → (base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower initPrice err →
      FixedPrefixChartPrices U data bank F G t τ target A base width p upper lower stagePrice column err →
      ∀ {payGrade:ℕ},NativePrefixPayment U data bank F payGrade t τ target A base width p s →
      let μ:=A*totalRatio τ t
      let pre:=(realize (n:=n) data bank F width (fun i=>A*prefixRatio t i.castSucc)
        p (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ i:Idx,∀ center:E n,∀ (Reg Lab Donor Copy:Type*) [Fintype Lab] [Fintype Donor] [Fintype Copy],
      ∀ (w:Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n)) (K Ω:Set (E n))
        (invoice:MainPacket.Event Lab (criticalDim n)→ℝ), w.Valid G K Ω invoice →
        w.μ=μ → w.old=nativePosition (pre ∘ ((atlas.chart i).symm:E n→M)) center s →
        ∀ (out:E n→E (criticalDim n)) (offset:E (criticalDim n)),
        EqOn out (fun z=>(w.old+w.Z) z-offset) w.domain →
        ∀ B:ℝ,JetBudget (J+2) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B →
        ∀ z∈w.observations,center+(s:ℝ) • z∈U.patch i → ∀ k≤J,
          ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) out z‖≤B+1+(if k=0 then H else 1) := by
  obtain ⟨H,hH,history⟩:=exists_original_preterminal_history_price_at_payment_grade U data phase pulsePhase J
    upper lower initPrice stagePrice lowerPos initNN stageNN
  refine ⟨H,hH,(1+H)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro A τ t aSmall tSmall ratio rates bank F hF
  obtain ⟨cap,hcap,graph⟩:=initial_graph_normalized_jets F hF atlas.chart atlas.smoothChart
    U.initial U.initial_compact U.initial_target A aSmall.1 J
  refine ⟨cap,hcap,?_⟩
  intro G gJ target err column base width p s limited small ini fixed payGrade win μ pre i center Reg Lab Donor Copy _ _ _
    w K Ω invoice valid which old out offset same B bill z hz material k hk
  let coords : E n → M := (atlas.chart i).symm
  let native:=fun g:M→E (criticalDim n)=>nativePosition (g ∘ coords) center s
  let jet:=fun g:E n→E (criticalDim n)=>μ⁻¹ • iteratedFDeriv ℝ (k+2) g z
  have μpos:0<μ:=which ▸ valid.μ_pos
  have balance:(s:ℝ)*A=(base:ℝ)*μ:=by dsimp only [μ];rw [win.terminal_width];ring
  have buffered: center+(s:ℝ) • z∈U.initial i:=
    U.starts_inside i (U.patch_subset_domain i (Nat.zero_le _) material)
  have start:‖jet (native F)‖≤1:=graph base s μ limited (win.terminal_below_base.trans small)
    μpos balance i k hk center z buffered
  have move:=history G (by omega) A τ target err column t aSmall tSmall bank F base width p s
    small ini fixed win i center z material k hk
  have ratioPrice:τ*H≤1:=by
    have h:τ*(1+H)≤1:=by
      apply (le_div_iff₀ (by linarith : 0<1+H)).mp
      simpa only [one_div] using ratio
    nlinarith only [h,tSmall.1]
  have prefixJet:‖jet (native pre)-jet (native F)‖≤(if k=0 then H else 1):=by
    change ‖μ⁻¹ • _-μ⁻¹ • _‖≤_
    rw [←smul_sub]
    by_cases h:k=0
    · simpa only [if_pos h,one_mul] using move
    · rw [if_neg h]
      exact move.trans (by simpa only [if_neg h] using ratioPrice)
  have actual:ContDiffAt ℝ (k+2:ℕ) w.old z:=by
    rw [old]
    let x:=center+(s:ℝ) • z
    have targetHit:x∈(atlas.chart i).target:=U.patch_target i material
    have chart:ContDiffAt ℝ (k+2:ℕ) (pre ∘ coords) x:=
      ((((win.smooth_immersed (m₀+1)).1 (coords x)).comp x
        (contMDiffAt_symm_of_mem_maximalAtlas (atlas.smoothChart i) targetHit)).contDiffAt).of_le (by simp)
    have affine:ContDiffAt ℝ (k+2:ℕ) (fun y:E n=>center+(s:ℝ) • y) z:=
      contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)
    exact ((chart.comp z affine).sub contDiffAt_const).const_smul _
  have terminal:=divided_window_curvature (J:=J+1) w valid out offset same B bill k (by omega) z hz actual
  rw [which,old,smul_sub] at terminal
  have triangle:‖jet out‖≤‖jet out-jet (native pre)‖+
      ‖jet (native pre)-jet (native F)‖+‖jet (native F)‖:=by
    calc ‖jet out‖=‖((jet out-jet (native pre))+(jet (native pre)-jet (native F)))+jet (native F)‖:=by
           apply congrArg norm;abel
         _≤_ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have final:‖jet out-jet (native pre)‖≤B:=terminal
  exact triangle.trans (by linarith only [final,prefixJet,start])


theorem original_prefix_window_curvature {m₀ degrees:ℕ} {Idx:Type*} [Fintype Idx]
    {atlas:BufferedScalarAtlas Idx n M} (U:PrefixChartCollars atlas m₀)
    (data:Recipe M m₀ degrees)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower initPrice stagePrice:ℝ) (lowerPos:0<lower) (initNN:0≤initPrice) (stageNN:0≤stagePrice) :
    ∃ H>0,∃ ratioCap>0,∀ G:ℕ,J+1≤G →
      ∀ (A τ target err column:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc 0 1 → τ∈Ioc 0 1 →
      τ≤ratioCap → (∀ i,t i∈Ioc 0 1) →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ degrees) (F:M→E (criticalDim n)),
      ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F → ∃ baseCap>0,
      ∀ (base:TerminalMetricBudget.Scale) (width:Fin m₀→TerminalMetricBudget.Scale) (p s:TerminalMetricBudget.Scale), (base:ℝ)≤baseCap → (base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower initPrice err →
      FixedPrefixChartPrices U data bank F G t τ target A base width p upper lower stagePrice column err →
      ∀ {payGrade:ℕ},NativePrefixPayment U data bank F payGrade t τ target A base width p s →
      let μ:=A*totalRatio τ t
      let pre:=(realize (n:=n) data bank F width (fun i=>A*prefixRatio t i.castSucc)
        p (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ i:Idx,∀ center:E n,∀ (Reg Lab Donor Copy:Type*) [Fintype Lab] [Fintype Donor] [Fintype Copy],
      ∀ (w:Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n)) (K Ω:Set (E n))
        (invoice:MainPacket.Event Lab (criticalDim n)→ℝ), w.Valid G K Ω invoice →
        w.μ=μ → w.old=nativePosition (pre ∘ ((atlas.chart i).symm:E n→M)) center s →
        ∀ (out:E n→E (criticalDim n)) (offset:E (criticalDim n)),
        EqOn out (fun z=>(w.old+w.Z) z-offset) w.domain →
        ∀ B:ℝ,JetBudget (J+2) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B →
        ∀ z∈w.observations,center+(s:ℝ) • z∈U.patch i → ∀ k≤J,
          ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) out z‖≤B+1+(if k=0 then H else 1) := by
  obtain ⟨H,hH,ratio,hRatio,use⟩:=original_prefix_window_before_chart_grade U data phase pulsePhase J
    upper lower initPrice stagePrice lowerPos initNN stageNN
  refine ⟨H,hH,ratio,hRatio,?_⟩
  intro G enough A τ target err column t aSmall tau ratioSmall rates bank F hF
  obtain ⟨cap,hcap,atBase⟩:=use A τ t aSmall tau ratioSmall rates bank F hF
  exact ⟨cap,hcap,atBase G enough target err column⟩

/-- The early terminal bill and the low-position allowance fix one price for
the positive jets of the actual projected material row. The unrestricted
prefix Hessian enters only the later amplitude ceiling. Order one is
paid even at unit spatial scale. -/
theorem elected_original_frozen_positive_jet_prices_on_observations {Idx S:Type*} [Fintype Idx]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q₀:ℕ}
    (tensor:S≃ₗ[ℝ]SymmetricSquare (E n)) (atlas:BufferedScalarAtlas Idx n M)
    (m₀ J:ℕ) (a L bill low columns:ℝ) (positive:0<a)
    (billNN:0≤bill) (lowNN:0≤low) (columnsNN:0≤columns) :
    ∃ price>0,∀ H:ℝ,0≤H → ∃ maxAmplitude>0,
      ∀ (centers:Idx→E n) (s:TerminalMetricBudget.Scale) (small:(s:ℝ)≤1) (β μ:ℝ),
      0<β → β≤1 → 2*β≤atlas.radius → 0<μ → μ≤maxAmplitude →
      ∀ (F W:M→E (criticalDim n)),ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F →
      ∀ hW:ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ W,‖atlas.lowPosition centers s W hW‖≤low →
      ∀ (demand:SymmetricTensorSection (I:=IM) (M:=M)) (i:Idx)
        (Ω K:Set (E n)) (v:TerminalMetricBudget.Scale),IsOpen Ω → K⊆Ω → K⊆atlas.observationSet centers s i →
        (v:ℝ)≤1 → (J≤1 ∨ (v:ℝ)≤β) →
        let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s small
        let pair:=smoothedCorrectionPair m₀ β native.part native.chart native.cutoff W demand
        let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
        let e:=atlas.chart i
        let prior:=nativePosition (F ∘ (e.symm:E n→M)) (centers i) s
        let fn:=nativePosition (Fbar ∘ (e.symm:E n→M)) (centers i) s
        ContDiffOn ℝ ∞ fn Ω →
        (∀ x∈K,fderiv ℝ fn x∈FirstJetClass.firstJets L a) →
        (∀ z∈K,∀ k≤J,‖μ⁻¹ • iteratedFDeriv ℝ (k+2) prior z‖≤bill+1+(if k=0 then H else 1)) →
        ∀ U:E q₀→L[ℝ] E (criticalDim n),‖U‖≤columns →
          let ref:=fun z=>(firstJetNormal (fderiv ℝ fn z)).starProjection.comp U
          let row:=CriticalEmbedding.Convergence.physicalMaterialShapeRow tensor μ fn ref
            (fun _=>ContinuousLinearMap.id ℝ (E q₀))
          ∀ k,0<k → k≤J → ∀ z∈K,(v:ℝ)^k*‖iteratedFDeriv ℝ k row z‖≤price := by
  classical
  obtain ⟨C,hC,comparison⟩:=exists_normalized_comparison_displacement_price atlas m₀ J
  obtain ⟨P,hP,projection⟩:=exists_scaled_normal_projection_jets n (criticalDim n) J a L positive
  let high:=bill+2+C*low
  have hiNN:0≤high:=by dsimp only [high];positivity
  let money:=∑ i:Fin q₀,‖materialRowInsertion tensor i‖*((2:ℝ)^J*(columns*P)*max high 1)
  have moneyNN:0≤money:=Finset.sum_nonneg (fun i _=>by positivity)
  refine ⟨1+money,by linarith,?_⟩
  intro H hH
  let hess:=bill+1+H+C*low
  have hzNN:0≤hess:=by dsimp only [hess];positivity
  let B:=max hess high*(1+hess)^J
  have hB:0≤B:=mul_nonneg (hzNN.trans (le_max_left _ _)) (pow_nonneg (by linarith) _)
  refine ⟨(1+B)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro centers s small β μ bp bu buffer pos cap F W hF hW reached demand i Ω K v op inside observed
    unit fit native pair Fbar e prior fn smooth classAt source U bound ref row k hk kJ z hz
  have nativeEq:=smoothedCorrectionPair_eq_physical atlas centers s m₀ bp W demand
  have pay (l:ℕ) (ord:l≤J) (x:E n) (inK:x∈K) :
      β^(l-1)*‖μ⁻¹ • (iteratedFDeriv ℝ (l+2) fn x-iteratedFDeriv ℝ (l+2) prior x)‖≤C*low := by
    dsimp only [fn,Fbar,pair,native]
    rw [nativeEq]
    exact (comparison centers s small β bp bu buffer μ pos F W hF hW demand i x (observed inK) l ord).trans
      (mul_le_mul_of_nonneg_left reached hC.le)
  have sums (l:ℕ) (x:E n):
      ‖μ⁻¹ • iteratedFDeriv ℝ (l+2) fn x‖≤
        ‖μ⁻¹ • (iteratedFDeriv ℝ (l+2) fn x-iteratedFDeriv ℝ (l+2) prior x)‖+
        ‖μ⁻¹ • iteratedFDeriv ℝ (l+2) prior x‖ := by
    rw [smul_sub]
    calc _ = ‖(μ⁻¹ • iteratedFDeriv ℝ (l+2) fn x-μ⁻¹ • iteratedFDeriv ℝ (l+2) prior x)+
                 μ⁻¹ • iteratedFDeriv ℝ (l+2) prior x‖ := by rw [sub_add_cancel]
         _ ≤ _ := norm_add_le _ _
  have zero (x:E n) (inK:x∈K) : μ⁻¹*‖iteratedFDeriv ℝ 2 fn x‖≤hess := by
    have x₁:=pay 0 (Nat.zero_le _) x inK
    have x₂:=source x inK 0 (Nat.zero_le _)
    have x₃:=sums 0 x
    simp only [Nat.zero_sub,pow_zero,one_mul,Nat.zero_add,if_pos rfl] at x₁ x₂ x₃
    rw [←Real.norm_of_nonneg (inv_nonneg.mpr pos.le),←norm_smul]
    dsimp only [hess]
    linarith only [x₁,x₂,x₃]
  have above (l:ℕ) (lp:0<l) (ord:l≤J) (x:E n) (inK:x∈K) :
      (v:ℝ)^l*(μ⁻¹*‖iteratedFDeriv ℝ (l+2) fn x‖)≤high := by
    let w:ℝ:=(v:ℝ)^l
    have nonneg:0≤w:=pow_nonneg v.property.le _
    have leOne:w≤1:=pow_le_one₀ v.property.le unit
    have gain:w≤β^(l-1):=by
      rcases fit with lowOrder | byWidth
      · have single:l=1:=by omega
        simp only [w,single,Nat.sub_self,pow_zero,pow_one]
        exact unit
      · exact (pow_le_pow_left₀ v.property.le byWidth l).trans
          (pow_le_pow_of_le_one bp.le bu (Nat.sub_le _ _))
    have x₁: w*‖μ⁻¹ • (iteratedFDeriv ℝ (l+2) fn x-iteratedFDeriv ℝ (l+2) prior x)‖≤C*low :=
      (mul_le_mul_of_nonneg_right gain (norm_nonneg _)).trans (pay l ord x inK)
    have x₂:w*‖μ⁻¹ • iteratedFDeriv ℝ (l+2) prior x‖≤bill+2 :=
      (mul_le_of_le_one_left (norm_nonneg _) leOne).trans (by
        have h:=source x inK l ord
        rw [if_neg lp.ne'] at h
        linarith only [h])
    have x₃:=mul_le_mul_of_nonneg_left (sums l x) nonneg
    rw [mul_add] at x₃
    rw [←Real.norm_of_nonneg (inv_nonneg.mpr pos.le),←norm_smul]
    dsimp only [high]
    change w*_≤_
    linarith only [x₁,x₂,x₃]
  have smallAmplitude:μ*(1+B)≤1:=(le_div_iff₀ (by linarith : 0<1+B)).mp (by simpa only [one_div] using cap)
  have scaled:(v:ℝ)*μ*max hess high*(1+hess)^J≤1:=by
    calc _ = (v:ℝ)*(μ*B):=by dsimp only [B];ring
         _ ≤ μ*B:=mul_le_of_le_one_left (mul_nonneg pos.le hB) unit
         _ ≤ 1:=by nlinarith only [smallAmplitude,pos]
  let V := Ω ∩ (fderiv ℝ fn) ⁻¹' {A | Injective A}
  have ov : IsOpen V :=
    (smooth.fderiv_of_isOpen (m := 0) op (by simp)).continuousOn.isOpen_inter_preimage
      op ContinuousLinearMap.isOpen_injective
  have sub : V ⊆ Ω := inter_subset_left
  have insideV : K ⊆ V := fun x hx => ⟨inside hx,
    CriticalEmbedding.Installation.UniformPolar.injective_of_lower
      (fderiv ℝ fn x) a positive (classAt x hx).2⟩
  have covered:=projection v V K ov insideV fn (smooth.mono sub) (fun _ h => h.2) classAt
    μ hess high pos hzNN hiNN scaled zero above
  have paid:=frozen_material_positive_jets tensor v ov insideV fn (smooth.mono sub) μ hess high P pos hzNN hiNN
    covered zero above U columns bound k hk kJ z hz
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k row z‖≤1+money
  exact paid.trans (by change money≤1+money; linarith)

/-- The original open-domain interface reuses the price selected solely
from its observation-set first-jet bounds. No price or amplitude cap is
selected again when the immersion hypothesis is supplied. -/
theorem elected_original_frozen_positive_jet_prices {Idx S:Type*} [Fintype Idx]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q₀:ℕ}
    (tensor:S≃ₗ[ℝ]SymmetricSquare (E n)) (atlas:BufferedScalarAtlas Idx n M)
    (m₀ J:ℕ) (a L bill low columns:ℝ) (positive:0<a)
    (billNN:0≤bill) (lowNN:0≤low) (columnsNN:0≤columns) :
    ∃ price>0,∀ H:ℝ,0≤H → ∃ maxAmplitude>0,
      ∀ (centers:Idx→E n) (s:TerminalMetricBudget.Scale) (small:(s:ℝ)≤1) (β μ:ℝ),
      0<β → β≤1 → 2*β≤atlas.radius → 0<μ → μ≤maxAmplitude →
      ∀ (F W:M→E (criticalDim n)),ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F →
      ∀ hW:ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ W,‖atlas.lowPosition centers s W hW‖≤low →
      ∀ (demand:SymmetricTensorSection (I:=IM) (M:=M)) (i:Idx)
        (Ω K:Set (E n)) (v:TerminalMetricBudget.Scale),IsOpen Ω → K⊆Ω → K⊆atlas.observationSet centers s i →
        (v:ℝ)≤1 → (J≤1 ∨ (v:ℝ)≤β) →
        let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s small
        let pair:=smoothedCorrectionPair m₀ β native.part native.chart native.cutoff W demand
        let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
        let e:=atlas.chart i
        let prior:=nativePosition (F ∘ (e.symm:E n→M)) (centers i) s
        let fn:=nativePosition (Fbar ∘ (e.symm:E n→M)) (centers i) s
        ContDiffOn ℝ ∞ fn Ω → (∀ x∈Ω,Injective (fderiv ℝ fn x)) →
        (∀ x∈K,fderiv ℝ fn x∈FirstJetClass.firstJets L a) →
        (∀ z∈K,∀ k≤J,‖μ⁻¹ • iteratedFDeriv ℝ (k+2) prior z‖≤bill+1+(if k=0 then H else 1)) →
        ∀ U:E q₀→L[ℝ] E (criticalDim n),‖U‖≤columns →
          let ref:=fun z=>(firstJetNormal (fderiv ℝ fn z)).starProjection.comp U
          let row:=CriticalEmbedding.Convergence.physicalMaterialShapeRow tensor μ fn ref
            (fun _=>ContinuousLinearMap.id ℝ (E q₀))
          ∀ k,0<k → k≤J → ∀ z∈K,(v:ℝ)^k*‖iteratedFDeriv ℝ k row z‖≤price := by
  obtain ⟨price,pricePos,select⟩:=elected_original_frozen_positive_jet_prices_on_observations (q₀:=q₀)
    tensor atlas m₀ J a L bill low columns positive billNN lowNN columnsNN
  refine ⟨price,pricePos,?_⟩
  intro H hH
  obtain ⟨cap,capPos,use⟩:=select H hH
  refine ⟨cap,capPos,?_⟩
  intro centers s small β μ bp bu buffer pos smallAmplitude F W hF hW reached demand i Ω K v op inside observed
    unit fit native pair Fbar e prior fn smooth immersion classAt source
  exact use centers s small β μ bp bu buffer pos smallAmplitude F W hF hW reached demand i Ω K v
    op inside observed unit fit smooth classAt source

end OriginalTerminalCurvature

end TerminalRadiusCancellation


end UnitKernelTransport

section PhysicalEnergyTransport

private def nominalChartTensor (p : Model×Fibre) : TS₀ :=
  (Tr₀).toOpenPartialHomeomorph.symm ((chart₀).symm p.1,
    (NativeStress.coordinateEquiv b).symm ((chartMaterialStressFrame j b c).symm p.2))

private theorem nominalChartTensor_original (x : M) (hx : x∈(chart₀).source) (v : Fibre) :
    nominalChartTensor b c j (chart₀ x,v)=
      TotalSpace.mk' (SymmetricSquare Model) x ((originalChartTensorEquiv j hx).symm v) := by
  let Q := (originalChartTensorEquiv j hx).symm v
  let s : TS₀ := TotalSpace.mk' (SymmetricSquare Model) x Q
  let M₁ := chartMaterialStressFrame j b c
  let M₂ := NativeStress.coordinateEquiv b
  have src : s∈(Tr₀).source := (Tr₀).mem_source.mpr (spectral_stress_base hx)
  have second : (Tr₀ s).2=M₂.symm (M₁.symm v) := by
    apply M₂.injective
    apply M₁.injective
    change nominalStressCoordinate b c j s=M₁ (M₂ (M₂.symm (M₁.symm v)))
    rw [M₂.apply_symm_apply,M₁.apply_symm_apply]
    exact (nominalStressCoordinate_at b c j hx Q).trans ((originalChartTensorEquiv j hx).apply_symm_apply v)
  have rep : (x,M₂.symm (M₁.symm v))=Tr₀ s := Prod.ext ((Tr₀).coe_fst src).symm second.symm
  change (Tr₀).toOpenPartialHomeomorph.symm ((chart₀).symm (chart₀ x),M₂.symm (M₁.symm v))=s
  rw [(chart₀).left_inv hx,rep]
  exact (Tr₀).left_inv src

/-- The prescribed quadratic form in the numerical stress chart.
This depends on the material coordinate even for a constant numerical
tensor, and may differ from the norm on the P04 stress model. -/
def nominalChartEnergy
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (p : Model×Fibre) : ℝ :=
  let s := nominalChartTensor b c j p
  stressMetricForm g s.proj s.snd s.snd

theorem nominalChartEnergy_original
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (x : M) (hx : x∈(chart₀).source) (v : Fibre) :
    nominalChartEnergy b c j g (chart₀ x,v)=
      stressMetricForm g x ((originalChartTensorEquiv j hx).symm v) ((originalChartTensorEquiv j hx).symm v) := by
  unfold nominalChartEnergy
  rw [nominalChartTensor_original b c j x hx v]

theorem nominalChartEnergy_continuousOn
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) :
    ContinuousOn (nominalChartEnergy b c j g) ((chart₀).target ×ˢ (univ:Set Fibre)) := by
  let T := (Tr₀).toOpenPartialHomeomorph
  let F := (chartMaterialStressFrame j b c).symm.toContinuousLinearEquiv
  let E := (NativeStress.coordinateEquiv b).symm
  let X := (chart₀).target ×ˢ (univ:Set Fibre)
  let α (w : Model×Fibre) := ((chart₀).symm w.1,E (F w.2))
  have ca : ContinuousOn α X :=
    ((continuousOn_extChartAt_symm (I:=IM) c).comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      ((E.continuous.comp (F.continuous.comp continuous_snd)).continuousOn)
  have src (w : Model×Fibre) (hw : w∈X) : α w∈T.target :=
    (Tr₀).mem_target.mpr (spectral_stress_base ((chart₀).map_target hw.1))
  have ct : ContinuousOn (nominalChartTensor b c j) X := T.symm.continuousOn.comp ca src
  exact (originalStressEnergy_continuous g).comp_continuousOn ct

private theorem nominalChartEnergy_quadratic
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) {y : Model}
    (hy : y∈(chart₀).target) (v : Fibre) :
    (v≠0 → 0<nominalChartEnergy b c j g (y,v)) ∧
      ∀ r : ℝ,nominalChartEnergy b c j g (y,r • v)=r*r*nominalChartEnergy b c j g (y,v) := by
  let x := (chart₀).symm y
  have hx : x∈(chart₀).source := (chart₀).map_target hy
  have atPoint (u : Fibre) : nominalChartEnergy b c j g (y,u)=
      stressMetricForm g x ((originalChartTensorEquiv j hx).symm u) ((originalChartTensorEquiv j hx).symm u) := by
    simpa only [x,(chart₀).right_inv hy] using nominalChartEnergy_original b c j g x hx u
  rw [atPoint]
  constructor
  · intro hv
    apply stressMetricForm_pos
    exact fun hz => hv ((originalChartTensorEquiv j hx).symm.injective (hz.trans (map_zero _).symm))
  · intro r
    rw [atPoint,map_smul]
    change stressMetricCLM g x (r • _) (r • _)=r*r*stressMetricCLM g x _ _
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

/-- The full output in arbitrary orthonormal normal coordinates vanishes
exactly on the original physical stress kernel. This also identifies
kernels for stresses other than the one used to choose a sampling cell. -/
theorem nominalPacketShape_named_kernel (x : M) (hx : x∈(chart₀).source) (a : Vel) (t : ℝ)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x) (v : Fibre) :
    let φ : Angles := fun i => (a i:Real.Angle)
    let mark := (x,φ,pulseMark x t)
    (completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t)) v=0 ↔
      (originalChartTensorEquiv j hx).symm v∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
        materialRad baseField (materialRawDecode parameter) mark := by
  intro φ mark
  let Q := (originalChartTensorEquiv j hx).symm v
  let G := (Hold mark).toLinearMap
  let R := originalFourierResidual «D» raw z sf ds x (fun l => ((cols₀ t x) l).toLinearMap) φ
  let old := completePacketOperator labels frame G R
  have kg : old.ker=materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
      (materialRawDecode parameter) mark := by
    rw [completePacketOperator_ker]
    exact electedSlice_ambient_kernel «D» raw z m ρ sf θ d ds ε δ C code materialRad baseField
      (materialPulseInterval 4).2.1 spray (materialRawDecode parameter) (fun z₀ => pulseMark z₀ t) x φ
  change completeObservationMap labels (Nrm x) frame (C₀ (chart₀ x,a,t) v)=0 ↔ _
  rw [nominalPacketShape_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
    spray parameter bounded c j x hx hf solved a t v,completeObservationMap_on_packet,←kg]
  change (EuclideanSpace.equiv (Fin h) ℝ).symm (old Q)=0 ↔ old Q=0
  constructor
  · intro h₀
    exact (EuclideanSpace.equiv (Fin h) ℝ).symm.injective
      (h₀.trans ((EuclideanSpace.equiv (Fin h) ℝ).symm.map_zero).symm)
  · intro h₀
    rw [h₀,map_zero]

/-- The regular physical rotation and its patch dimensions make the whole
nominal row onto, in every actual normal frame and row ordering.
No Gaussian sampling menu or auxiliary stress metric is used. -/
theorem nominalPacketShape_surjective_of_regular
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (x : M) (hx : x∈(chart₀).source) (a : Vel) (t : ℝ)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x) :
    Surjective ((completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t))) := by
  have both (k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4)) :
      Surjective (Hold k) ∧ Surjective (materialCompression «D» raw z m ρ sf θ d ds ε δ C code
        (f:=f) materialRad baseField (materialRawDecode (n:=n) parameter) k) := by
    obtain ⟨centers,U,μ,L,_,patch,_,represented,fibers⟩ := regular
    obtain ⟨i,v,_,l,hm,src⟩ := represented k
    let P := patch i l
    let s := (v,(P.rawRead (parameter,v)).2)
    let hs := P.within_support (materialRawDecode (n:=n) parameter,v) src
    obtain ⟨onto,_⟩ := fibers i l v src
    rw [←hm]
    refine ⟨MaterialKernelPatch.held_onto_from_dimensions (b:=b) (P:=P) imm v hs,?_⟩
    intro y
    obtain ⟨Q,hQ⟩ := onto (P.normalCoord s imm y)
    refine ⟨P.heldCoord v hs ((P.formEquiv b s hs).symm Q),?_⟩
    exact (P.normalCoord s imm).injective hQ
  let φ : Angles := fun i => (a i:Real.Angle)
  let mark := (x,φ,pulseMark x t)
  let G := (Hold mark).toLinearMap
  let R := originalFourierResidual «D» raw z sf ds x (fun l => ((cols₀ t x) l).toLinearMap) φ
  have hG : Surjective G := (both mark).1
  have agree : R.domRestrict G.ker =
      (materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
        materialRad baseField (materialRawDecode (n:=n) parameter) mark).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code
      (materialPulseInterval 4).2.1 materialRad baseField spray (materialRawDecode (n:=n) parameter)
      (fun u => pulseMark u t) x φ
  have hR : Surjective (R.domRestrict G.ker) := by
    rw [agree]
    exact (both mark).2
  let named := packetStratumRows labels frame G R
  have full : Surjective named := packetStratumRows_onto labels frame G R hG hR
  have same : (completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t)) =
      chartNamedShape j hx named := by
    apply ContinuousLinearMap.ext
    intro v
    change completeObservationMap labels (Nrm x) frame (C₀ (chart₀ x,a,t) v) = _
    rw [nominalPacketShape_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded c j x hx hf solved a t v,completeObservationMap_on_packet] <;> rfl
  rw [same]
  exact chartNamedShape_onto j hx named full

/-- The earlier geometric interface uses the same regular physical patch
certificates for the full nominal row. -/
theorem nominalPacketShape_surjective
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (x : M) (hx : x∈(chart₀).source) (a : Vel) (t : ℝ)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x) :
    Surjective ((completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t))) := by
  exact nominalPacketShape_surjective_of_regular
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    imm regular x hx a t hf solved labels frame

/-- Replace the reference stress at a core point by *any* unit vector
of the same nominal kernel. The chart, rotation, angle and pulse
coordinates stay fixed under this operation. -/
theorem nominalUnitChartCore_replace_stress
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (w : Host₀×Fibre) (hw : w∈chartShell g materialCore) (v : Fibre)
    (unit : nominalChartEnergy b c j g (w.1.1,v)=1)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm ((chart₀).symm w.1.1))
    (null : (completeObservationMap labels _ frame).comp (C₀ w.1) v=0) :
    (w.1,v)∈chartShell g materialCore := by
  obtain ⟨y,_,_,inCore,a,t,ha,ht,haEq,htEq,rfl⟩ := hw
  let x := y.val.2.1.proj
  let hx := inside inCore
  let T := (originalChartTensorEquiv j hx).symm
  have frameAt (u : M) (eq : u=x) (fr : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm u)
      (hn : (completeObservationMap labels _ fr).comp (C₀ (chart₀ x,a,t)) v=0) :
      T v∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
        (materialRawDecode parameter) (x,fun i => (a i:Real.Angle),pulseMark x t) := by
    subst u
    exact (nominalPacketShape_named_kernel b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j x hx a t hf solved labels fr v).mp hn
  have kernel := frameAt _ ((chart₀).left_inv hx) frame null
  let vm : TS₀ := TotalSpace.mk' (SymmetricSquare Model) x (T v)
  let y' : MovingMark := ⟨(parameter,vm,(fun i => (a i:Real.Angle)),pulseMark x t),kernel⟩
  have one : y'∈Unit₀ g := (nominalChartEnergy_original b c j g x hx v).symm.trans unit
  refine ⟨y',one,rfl,inCore,a,t,ha,ht,rfl,rfl,?_⟩
  exact Prod.ext rfl ((nominalStressCoordinate_at b c j hx (T v)).trans ((originalChartTensorEquiv j hx).apply_symm_apply v))

/-- The full nominal shapes on this material core, including all output
isometries and all admissible row names, lie in one compact family of
surjections chosen from the finite original reference rooms. -/
theorem FiniteGaussianChartRooms.compact_nominal_complete_row_family_of_rotation
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (i : J)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ K : Set (Fibre→L[ℝ] CriticalEmbedding.E h),IsCompact K ∧ (∀ C∈K,Surjective C) ∧
      ∀ w∈B,let x := (extChartAt IM c).symm w.1.1
        ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
        ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
          (completeObservationMap late (Nrm x) frame).comp (A w.1)∈K := by
  intro c B A
  let X := Host₀×Fibre
  let Y := CriticalEmbedding.E h
  let A₀ (w : X) := A w.1
  let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray
    parameter bounded c j
  let D₂ (w : X) := D₁ w.1
  let point (w : X) := w.1.1
  let mat := (extChartAt IM c).symm ∘ point
  have compact : IsCompact B := nominalUnitChartCore_compact (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField parameter bounded c j g imm regular smooth (cores i) (compactCores i) (inside i)
  have insideChart : ∀ w∈B,w.1.1∈(extChartAt IM c).target :=
    nominalUnitChartCore_in_target (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField parameter bounded c j g (inside i)
  have into : MapsTo (Prod.fst : X→Host₀) B
      ((extChartAt IM c).target ×ˢ (univ : Set (Vel×ℝ))) := fun w hw => ⟨insideChart w hw,mem_univ _⟩
  have dif := nominalPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
    spray parameter bounded c j smooth hf hd hsf hds solved
  have cA : ContinuousOn A₀ B := dif.1.continuousOn.comp continuous_fst.continuousOn into
  have cp : ContDiff ℝ ∞ point := contDiff_fst.comp contDiff_fst
  let Room := ReferenceOutputRoom f B mat labels
  let orbit (room : Room) : Set (Fibre→L[ℝ] Y) :=
    outputOrbitShape (room.shape A₀) '' (room.core ×ˢ orthogonalOutputActions Y)
  have each (room : Room) : IsCompact (orbit room) ∧ ∀ C∈orbit room,Surjective C := by
    let O := room.core ×ˢ orthogonalOutputActions Y
    let op := outputOrbitShape (room.shape A₀)
    have co : ContinuousOn (room.shape A₀) room.core :=
      room.continuousCarrier.clm_comp (cA.mono room.subset)
    have coc : ContinuousOn op O := continuous_snd.continuousOn.clm_comp
      (co.comp continuous_fst.continuousOn (fun p hp => hp.1))
    have kc : IsCompact (op '' O) := (room.compact.prod (isCompact_orthogonalOutputActions (N:=Y))).image_of_continuousOn coc
    have ko : ∀ T∈op '' O,Surjective T := by
      rintro _ ⟨⟨w,T⟩,⟨hw,hT⟩,rfl⟩
      have onto : Surjective (room.shape A₀ w) := by
        change Surjective ((completeObservationMap labels (Nrm (room.base w))
          (room.frame (room.base w))).comp (A w.1))
        have atBase : room.base w = mat w :=
          room.same w hw w (by simpa only [dist_self] using room.positive.le)
        rw [atBase]
        have hit := insideChart w (room.subset hw)
        have hh := nominalPacketShape_surjective_of_regular
          (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
          (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii)
          (baseField:=baseField) (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
          imm regular (mat w) ((extChartAt IM c).map_target hit) w.1.2.1 w.1.2.2
          hf solved labels (room.frame (mat w))
        have back : (extChartAt IM c) (mat w) = w.1.1 := (extChartAt IM c).right_inv hit
        simpa only [back] using hh
      let iso : Y→ₗᵢ[ℝ] Y := ⟨T.toLinearMap,hT⟩
      exact ((LinearMap.injective_iff_surjective (f:=T.toLinearMap)).mp iso.injective).comp onto
    exact ⟨kc,ko⟩
  obtain ⟨I,cover⟩ := finite_actual_reference_rooms (f:=f) href imm c point cp B compact insideChart labels
  let family := ⋃ s : I,orbit s.val
  have kc : IsCompact family := isCompact_iUnion (fun s : I => (each s.val).1)
  refine ⟨family,kc,?_,?_⟩
  · intro F hF
    obtain ⟨s,inside⟩ := mem_iUnion.mp hF
    exact (each s.val).2 F inside
  · intro w hw x late frame
    obtain ⟨room,member,hit⟩ := cover w hw
    obtain ⟨T,hT,same,_⟩ := room.late_pair A₀ D₂ w hit late frame
    apply mem_iUnion.mpr
    refine ⟨⟨room,member⟩,⟨(w,T),⟨hit,hT⟩,?_⟩⟩
    exact same

theorem FiniteGaussianChartRooms.compact_nominal_complete_row_family_of_regular
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ K : Set (Fibre→L[ℝ] CriticalEmbedding.E h),IsCompact K ∧ (∀ C∈K,Surjective C) ∧
      ∀ w∈B,let x := (extChartAt IM c).symm w.1.1
        ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
        ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
          (completeObservationMap late (Nrm x) frame).comp (A w.1)∈K := by
  exact FiniteGaussianChartRooms.compact_nominal_complete_row_family_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
    chart cores compactCores inside i smooth hf hd hsf hds solved labels

/-- The previous menu-based interface uses the family already supplied
by the same regular physical rotation. -/
theorem FiniteGaussianChartRooms.compact_nominal_complete_row_family
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ K : Set (Fibre→L[ℝ] CriticalEmbedding.E h),IsCompact K ∧ (∀ C∈K,Surjective C) ∧
      ∀ w∈B,let x := (extChartAt IM c).symm w.1.1
        ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
        ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
          (completeObservationMap late (Nrm x) frame).comp (A w.1)∈K := by
  exact FiniteGaussianChartRooms.compact_nominal_complete_row_family_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
    chart cores compactCores inside i smooth hf hd hsf hds solved labels

/-- A single earlier radius controls *every* prescribed-unit stress of a nearby
full shape in any later orthonormal output frame. The returned original unit
stress belongs to the initial compact sampling source at the exact same
material, angular and pulse coordinates. -/
theorem FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery_of_rotation
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (i : J)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ θ₀>0,∀ w∈B,
      let x := (extChartAt IM c).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (A w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤θ₀ →
        Surjective F ∧ ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
          ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
            (w.1,u)∈B ∧ ‖v-u‖<tolerance := by
  intro c B A
  let X := Host₀×Fibre
  let point (w : X) := w.1.1
  let energy (p : X×Fibre) := nominalChartEnergy b c j g (point p.1,p.2)
  have compact : IsCompact B := nominalUnitChartCore_compact (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField parameter bounded c j g imm regular smooth (cores i) (compactCores i) (inside i)
  have insideChart : ∀ w∈B,w.1.1∈(extChartAt IM c).target :=
    nominalUnitChartCore_in_target (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField parameter bounded c j g (inside i)
  have cp : ContDiff ℝ ∞ point := contDiff_fst.comp contDiff_fst
  have energyC : ContinuousOn energy (B ×ˢ univ) :=
    (nominalChartEnergy_continuousOn b c j g).comp
      (((cp.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn)
      (fun p h => ⟨insideChart p.1 h.1,mem_univ _⟩)
  have en (w : X) (hw : w∈B) (v : Fibre) := nominalChartEnergy_quadratic b c j g (insideChart w hw) v
  obtain ⟨family,kFamily,full,contains⟩ := FiniteGaussianChartRooms.compact_nominal_complete_row_family_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
    chart cores compactCores inside i smooth hf hd hsf hds solved labels
  obtain ⟨δ₁,hδ,paid⟩ := compact_full_rank_and_energy_kernel_approximation
    B compact family kFamily full energy energyC
    (fun w hw v => (en w hw v).1) (fun w hw v => (en w hw v).2) tolerance htol
  refine ⟨δ₁,hδ,?_⟩
  intro w hw x late frame C₁ F close
  have member : C₁∈family := contains w hw late frame
  obtain ⟨fullNear,recovery⟩ := paid C₁ member F close
  refine ⟨fullNear,?_⟩
  have recover := recovery w hw
  intro v member unit
  obtain ⟨u,ku,eu,vu⟩ := recover v member unit
  refine ⟨u,ku,eu,?_,vu⟩
  exact nominalUnitChartCore_replace_stress b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j g (cores i) (inside i) hf solved w hw u eu late frame ku

theorem FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery_of_regular
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ θ₀>0,∀ w∈B,
      let x := (extChartAt IM c).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (A w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤θ₀ →
        Surjective F ∧ ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
          ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
            (w.1,u)∈B ∧ ‖v-u‖<tolerance := by
  exact FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
    chart cores compactCores inside i smooth hf hd hsf hds solved labels tolerance htol

/-- Compatibility with the original menu interface; rank and energy-kernel
recovery hold for every prescribed tolerance independently of the sampling menu. -/
theorem FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ θ₀>0,∀ w∈B,
      let x := (extChartAt IM c).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (A w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤θ₀ →
        Surjective F ∧ ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
          ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
            (w.1,u)∈B ∧ ‖v-u‖<tolerance := by
  exact FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
    chart cores compactCores inside i smooth hf hd hsf hds solved
    labels tolerance htol

theorem FiniteGaussianChartRooms.nominal_unit_kernel_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ θ₀>0,∀ w∈B,
      let x := (extChartAt IM c).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (A w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤θ₀ →
        ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
          ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
            (w.1,u)∈B ∧ ‖v-u‖<tolerance := by
  obtain ⟨θ₀,pos₀,all⟩ := FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
    chart cores compactCores inside i smooth hf hd hsf hds solved
    labels tolerance htol
  refine ⟨θ₀,pos₀,?_⟩
  intro w hw x late frame C₁ F close
  exact (all w hw late frame F close).2

include spray in
/-- Rank-nullity supplies the first marked unit stress at a free physical
base. It is needed only to enter the compact source. The stress used in
a subsequent recovery is selected from the actual perturbed kernel. -/
theorem nominalUnitChartCore_has_fiber_at_source
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (core : Set M) (x : M) (hx : x∈core) (hxsrc : x∈(chart₀).source) (a : Vel) (t : ℝ)
    (ha : a∈Metric.closedBall 0 Real.pi) (ht : t∈Icc (-Real.pi) Real.pi)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x)
    (dim : finrank ℝ (CriticalEmbedding.E h)<finrank ℝ Fibre) :
    ∃ v : Fibre,((chart₀ x,a,t),v)∈chartShell g core := by
  let φ : Angles := fun i => (a i:Real.Angle)
  let mark := (x,φ,pulseMark x t)
  let G := (Hold mark).toLinearMap
  let R := originalFourierResidual «D» raw z sf ds x (fun l => ((cols₀ t x) l).toLinearMap) φ
  let old := completePacketOperator labels frame G R
  have kg : old.ker=materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
      (materialRawDecode parameter) mark := by
    rw [completePacketOperator_ker]
    exact electedSlice_ambient_kernel «D» raw z m ρ sf θ d ds ε δ C code materialRad baseField
      (materialPulseInterval 4).2.1 spray (materialRawDecode parameter) (fun z₀ => pulseMark z₀ t) x φ
  let A := chartNamedShape j hxsrc old
  have nonzero : A.ker≠⊥ := by
    intro zero
    have injective : Injective A := LinearMap.ker_eq_bot.mp zero
    exact dim.not_ge (LinearMap.finrank_le_finrank_of_injective (f:=A.toLinearMap) injective)
  obtain ⟨v,hv,nz⟩ := A.ker.ne_bot_iff.mp nonzero
  let energy (q : Model×Fibre) := nominalChartEnergy b c j g q
  let u := energyUnitRadial energy (chart₀ x) v
  have quadratic := nominalChartEnergy_quadratic b c j g ((chart₀).map_source hxsrc) v
  have unit := energyUnitRadial_one energy (chart₀ x) v (quadratic.1 nz) quadratic.2
  have ku : u∈A.ker := A.ker.smul_mem _ hv
  let Q := (originalChartTensorEquiv j hxsrc).symm u
  have qk : Q∈old.ker := ((chartNamedKernelEquiv j hxsrc old).symm ⟨u,ku⟩).property
  have phys : Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      materialRad baseField (materialRawDecode parameter) mark := by
    rw [←kg]
    exact qk
  let s : TS₀ := TotalSpace.mk' (SymmetricSquare Model) x Q
  let y : MovingMark := ⟨(parameter,s,(fun i => (a i : Real.Angle)),pulseMark x t),phys⟩
  have yu : y∈Unit₀ g := (nominalChartEnergy_original b c j g x hxsrc u).symm.trans unit
  refine ⟨u,y,yu,rfl,hx,a,t,ha,ht,rfl,rfl,?_⟩
  exact Prod.ext rfl ((nominalStressCoordinate_at b c j hxsrc Q).trans
    ((originalChartTensorEquiv j hxsrc).apply_symm_apply u))

include spray in
/-- The earlier smooth interface uses the same physical-kernel anchor. -/
theorem nominalUnitChartCore_has_fiber
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (core : Set M) (inside : core⊆(chart₀).source) (x : M) (hx : x∈core) (a : Vel) (t : ℝ)
    (ha : a∈Metric.closedBall 0 Real.pi) (ht : t∈Icc (-Real.pi) Real.pi)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x)
    (dim : finrank ℝ (CriticalEmbedding.E h)<finrank ℝ Fibre) :
    ∃ v : Fibre,((chart₀ x,a,t),v)∈chartShell g core := by
  exact nominalUnitChartCore_has_fiber_at_source b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j g core x hx (inside hx) a t ha ht labels frame dim


/-- The paid radius on one numerical material chart, before a terminal
history or an output frame is chosen. -/
def NominalUnitKernelRecoveryAt
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (h : ℕ) (δ₁ tolerance : ℝ) : Prop :=
  ∀ w∈chartShell g materialCore,
      let x := (chart₀).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤δ₁ →
        ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
        ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
          (w.1,u)∈chartShell g materialCore ∧ ‖v-u‖<tolerance

/-- The output-rank allowance uses the same compact material shell and permits
every late orthonormal normal frame and ordering of the same full output. -/
def NominalFullRowRankAt
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (h : ℕ) (δ₁ : ℝ) : Prop :=
  ∀ w∈chartShell g materialCore,
    let x := (chart₀).symm w.1.1
    ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
    ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤δ₁ → Surjective F

/-- A reserve for the full right-inverse operator and its derivatives at
every shape purchased in this material chart. -/
def NominalMetricRowJetsAt
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (h : ℕ) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (order : ℕ) (δ₁ price : ℝ) : Prop :=
  ∀ w∈chartShell g materialCore,let x := (chart₀).symm w.1.1
    ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
    ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let nominal := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-nominal‖≤δ₁ →
        FullMetricRowJetPrice metric order price F

/-- Full weighted inverse and both full linear readers on the same closed neighborhood. -/
def NominalMeanReaderJetsAt
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (h : ℕ) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (order : ℕ) (δ₁ price : ℝ) : Prop :=
  ∀ w∈chartShell g materialCore,let x := (chart₀).symm w.1.1
    ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
    ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let nominal := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-nominal‖≤δ₁ →
        FullMetricRowJetPrice metric order price F ∧ FullMeanReaderJetPrice metric order price F

/-- The finite chart family, both signs and every orthonormal output basis share
one radius. Each finite jet order has its own price on that same closed tube. -/
theorem FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (early : ℝ) (earlyPos : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∀ jetOrder : ℕ,∃ price>0,∀ i : J,
      NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h metric jetOrder δ₁ price := by
  classical
  have each (i : J) := FiniteGaussianChartRooms.compact_nominal_complete_row_family_of_regular
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
    chart cores compactCores inside i geom smooth hf hd hsf hds solved labels
  choose family compact full contains using each
  let K := ⋃ i : J,family i
  have kc : IsCompact K := isCompact_iUnion compact
  have ko : ∀ A∈K,Surjective A := by
    intro A hA
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    exact full i A hi
  obtain ⟨δ₁,posδ,cap,all⟩ := compact_full_metric_and_mean_jets_all K kc ko early earlyPos
  refine ⟨δ₁,posδ,cap,?_⟩
  intro jetOrder
  obtain ⟨price,hprice,paid⟩ := all metric positive jetOrder
  refine ⟨price,hprice,?_⟩
  intro i w hw x late frame nominal F close
  exact paid nominal (mem_iUnion.mpr ⟨i,contains i w hw late frame⟩) F close

theorem FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (jetOrder : ℕ) (early : ℝ) (earlyPos : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∃ price>0,∀ i : J,
      NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h metric jetOrder δ₁ price := by
  obtain ⟨δ₁,hδ,cap,all⟩:=FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus geom smooth hf hd hsf hds solved
    labels metric positive coords early earlyPos
  exact ⟨δ₁,hδ,cap,all jetOrder⟩

theorem FiniteGaussianChartRooms.finite_nominal_metric_row_jet_window
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (jetOrder : ℕ) (early : ℝ) (earlyPos : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∃ price>0,∀ i : J,
      NominalMetricRowJetsAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h metric jetOrder δ₁ price := by
  obtain ⟨δ₁,hδ,cap,price,hp,pays⟩ := FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus geom smooth hf hd hsf hds solved
    labels metric positive coords jetOrder early earlyPos
  refine ⟨δ₁,hδ,cap,price,hp,?_⟩
  intro i w hw x late frame nominal F close
  exact (pays i w hw late frame F close).1

theorem FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery_of_rotation
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (tolerance : ℝ) (htol : 0<tolerance) :
    ∃ δ₁>0,∀ i : J,NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j g (cores i) h δ₁ ∧
      NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  classical
  have each (i : J) := FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
    chart cores compactCores inside i smooth hf hd hsf hds solved
    labels tolerance htol
  choose price posPrice applies using each
  obtain ⟨δ₁,pos₁,bound⟩ := positive_floor_on_finset price posPrice Finset.univ
  refine ⟨δ₁,pos₁,?_⟩
  intro i
  constructor
  · intro w hw x late frame C₁ F close
    exact (applies i w hw late frame F (close.trans (bound i (Finset.mem_univ i)))).1
  · intro w hw x late frame C₁ F close
    exact (applies i w hw late frame F (close.trans (bound i (Finset.mem_univ i)))).2

theorem FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery_of_regular
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (tolerance : ℝ) (htol : 0<tolerance) :
    ∃ δ₁>0,∀ i : J,NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j g (cores i) h δ₁ ∧
      NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  exact FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
    chart cores compactCores inside smooth hf hd hsf hds solved labels tolerance htol

/-- Compatibility with the original menu interface; rank and energy-kernel
recovery hold for every prescribed tolerance independently of the sampling menu. -/
theorem FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (tolerance : ℝ) (htol : 0<tolerance) :
    ∃ δ₁>0,∀ i : J,NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j g (cores i) h δ₁ ∧
      NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  exact FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
    chart cores compactCores inside smooth hf hd hsf hds solved
    labels tolerance htol

theorem FiniteGaussianChartRooms.finite_nominal_unit_kernel_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (tolerance : ℝ) (htol : 0<tolerance) :
    ∃ δ₁>0,∀ i : J,NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  obtain ⟨δ₁,hδ,all⟩ := FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
    chart cores compactCores inside smooth hf hd hsf hds solved
    labels tolerance htol
  exact ⟨δ₁,hδ,fun i => (all i).2⟩

include b j in
/-- The native row count and the actual material tangent chart determine
the full-shape rank identity. A terminal material point suffices, including
when the ambient source manifold is allowed to be empty. -/
theorem nominalNativeOutputDimension (x : M) {h : ℕ}
    (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) :
    finrank ℝ Fibre=finrank ℝ (CriticalEmbedding.E h)+finrank ℝ Model := by
  let hx := mem_extChartAt_source (I:=IM) x
  let eqv : Fibre ≃ₗ[ℝ] (Fin ((n+1).choose 2) → ℝ) :=
    (originalChartTensorEquiv j hx).symm.trans (originalStressCoordinates b hx)
  have rank : finrank ℝ Fibre=(n+1).choose 2 := eqv.finrank_eq.trans (by simp)
  have rows := Fintype.card_congr labels
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit] at rows
  have count := «D».heldCount
  have next (k : ℕ) : (k+1).choose 2=k.choose 2+k := by
    rw [show 2=1+1 by decide,Nat.choose_succ_succ]
    simp [add_comm]
  have arithmetic (k m h' : ℕ) (positive : 0<k)
      (held : m+1=(k-1).choose 2) (row : h'=m+(1+((2*k-1)-k))) :
      (k+1).choose 2=h'+k := by
    cases k with
    | zero => omega
    | succ t =>
      have s₀ := next t
      have s₁ := next (t+1)
      simp only [Nat.succ_sub_one] at held
      omega
  have nn : finrank ℝ Model=n := by simpa using b.equivFun.finrank_eq
  simpa only [nn,finrank_euclideanSpace_fin] using rank.trans (arithmetic n «D».beforePulse h pos count rows)

/-- The early uniform full-rank reserve applies at the actual material
point, closed pulse representative, and complete named output frame. -/
private theorem original_terminal_property_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M)
    {h : ℕ} (δ₁ : ℝ)
    (property : Host₀→(Fibre→L[ℝ] CriticalEmbedding.E h)→(Fibre→L[ℝ] CriticalEmbedding.E h)→Prop)
    (pays : ∀ w∈chartShell g materialCore,let x := (chart₀).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let nominal := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-nominal‖≤δ₁ → property w.1 nominal F) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : TerminalMetricBudget.Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        property pt ((completeObservationMap late (Nrm x) frame).comp (C₀ pt)) F := by
  intro x hc hx s angle t pt canonical late frame F close
  have dim := nominalNativeOutputDimension b «D» j x late
  have dn : finrank ℝ Model=n := by simpa using b.equivFun.finrank_eq
  have fewer : finrank ℝ (CriticalEmbedding.E h)<finrank ℝ Fibre := by omega
  have ha : angle∈Metric.closedBall 0 Real.pi := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound Φ (s:ℝ) x
  obtain ⟨anchor,mem⟩ := nominalUnitChartCore_has_fiber_at_source b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j g materialCore x hc hx angle
    (nominalPulseRepresentative t) ha (nominalPulseRepresentative_mem t) late frame fewer
  have same : C₀ pt=C₀ canonical := congrArg Prod.fst
    (nominalPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded c j (chart₀ x) angle t)
  have step := pays (pt,anchor) mem
  change let x' := (chart₀).symm (chart₀ x)
         ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
         ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x',
         let C₁ := (completeObservationMap late (Nrm x') frame).comp (C₀ pt)
         ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤δ₁ → property pt C₁ F at step
  rw [(chart₀).left_inv hx] at step
  apply step late frame F
  rwa [same]

/-- The earlier full rank reserve holds at the actual terminal material point. -/
theorem original_terminal_full_rank_at_of_bought
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M)
    {h : ℕ} (δ₁ : ℝ)
    (rank : NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h δ₁) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : TerminalMetricBudget.Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        Surjective F := by
  exact original_terminal_property_at (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
    (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
    (strength:=strength) (weight:=weight) (rp:=rp) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    g materialCore δ₁ (fun _ _ F => Surjective F) rank

/-- The original interface consumes the same already purchased certificate. -/
theorem original_terminal_full_rank_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (δ₁ : ℝ)
    (rank : NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h δ₁) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : TerminalMetricBudget.Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        Surjective F := by
  exact original_terminal_full_rank_at_of_bought (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
    (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
    (strength:=strength) (weight:=weight) (rp:=rp) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    g materialCore δ₁ rank

/-- Apply the earlier right-inverse price at the actual terminal material
point, for the original unwrapped pulse and any later frame. -/
theorem original_terminal_metric_row_jets_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (order : ℕ) (δ₁ price : ℝ)
    (bought : NominalMetricRowJetsAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h metric order δ₁ price) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : TerminalMetricBudget.Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        FullMetricRowJetPrice metric order price F := by
  exact original_terminal_property_at (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
    (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
    (strength:=strength) (weight:=weight) (rp:=rp) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    g materialCore δ₁ (fun _ _ F => FullMetricRowJetPrice metric order price F) bought

/-- The two actual complete readers at the original material point satisfy the
same early bound, for any subsequent full stress demand. -/
theorem original_terminal_mean_reader_jets_at_of_bought
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M)
    {h : ℕ} (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (order : ℕ) (δ₁ price : ℝ)
    (bought : NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h metric order δ₁ price) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : TerminalMetricBudget.Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        FullMetricRowJetPrice metric order price F ∧ FullMeanReaderJetPrice metric order price F := by
  exact original_terminal_property_at (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
    (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
    (strength:=strength) (weight:=weight) (rp:=rp) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    g materialCore δ₁ (fun _ _ F => FullMetricRowJetPrice metric order price F ∧ FullMeanReaderJetPrice metric order price F) bought

/-- The original interface consumes the same already purchased certificate. -/
theorem original_terminal_mean_reader_jets_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (order : ℕ) (δ₁ price : ℝ)
    (bought : NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h metric order δ₁ price) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : TerminalMetricBudget.Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        FullMetricRowJetPrice metric order price F ∧ FullMeanReaderJetPrice metric order price F := by
  exact original_terminal_mean_reader_jets_at_of_bought (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
    (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
    (strength:=strength) (weight:=weight) (rp:=rp) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    g materialCore metric order δ₁ price bought

/-- Consume the earlier compact full-row price in the actual spatial chart:
the point is the inverse chart image of the exact coordinate, and the
terminal row is compared at that same point in the later output frame. -/
theorem original_terminal_spatial_position_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (order : ℕ) (δ₁ price : ℝ)
    (bought : NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h metric order δ₁ price)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : OpenPartialHomeomorph M X) (y : X) (hy : y∈e.target) (material : e.symm y∈materialCore)
    (s : TerminalMetricBudget.Scale) (late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (output : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm (e.symm y))
    (row : X→Fibre→L[ℝ] CriticalEmbedding.E h) (demand : X→StrongDual ℝ Fibre)
    (frame : X→CriticalEmbedding.E h→L[ℝ] Y) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (sf : ContDiffOn ℝ ∞ frame Ω)
    (atPoint : y∈Ω)
    (close : let x := e.symm y
      let p := (chart₀ x,centeredMaterialAngle Φ (s:ℝ) x,(rp:ℝ)⁻¹*(data₁).pulsePhase x)
      ‖row y-(completeObservationMap late (Nrm x) output).comp (C₀ p)‖≤δ₁) :
    let coeff := fun v => (-1/2:ℝ) • metricRowCoefficient metric (row v) (demand v)
    let pos := fun v => frame v ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm (coeff v))
    e (e.symm y)=y ∧
    (∀ k≤order,‖iteratedFDeriv ℝ k coeff y‖≤(1/2:ℝ)*spatialMeanReaderFee row demand y order k price ∧
      ‖iteratedFDeriv ℝ k pos y‖≤spatialNormalPositionFee row demand frame y order k price) ∧
    ∀ width:ℝ,0≤width→∀ k,k+1≤order→width^k*‖iteratedFDeriv ℝ k (fderiv ℝ pos) y‖≤
      width^k*spatialNormalPositionFee row demand frame y order (k+1) price := by
  intro coeff pos
  obtain ⟨hR,hP⟩ := original_terminal_mean_reader_jets_at
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=_) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (strength:=strength) (weight:=weight) (rp:=rp)
    (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter) (bounded:=bounded)
    (c:=c) (j:=j) g materialCore inside hf solved metric order δ₁ price bought
    (e.symm y) material (inside material) s late output (row y) close
  refine ⟨e.right_inv hy,?_,?_⟩
  · intro k hk
    exact ⟨FullMeanReaderJetPrice.spatial_normal_mean metric positive row demand opened sr sd y atPoint
        order price hR hP k hk,FullMeanReaderJetPrice.spatial_normal_position metric positive
        row demand frame opened sr sd sf y atPoint order price hR hP k hk⟩
  · intro width hw k hk
    exact FullMeanReaderJetPrice.weighted_normal_position metric positive row demand frame opened sr sd
      sf y atPoint order price hR hP width hw k hk

/-- Recover the same full forcing in the original terminal chart while
paying its weighted row and kernel parts from the early physical window. -/
theorem original_terminal_weighted_demand_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (order : ℕ) (δ₁ price : ℝ)
    (bought : NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h metric order δ₁ price)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : OpenPartialHomeomorph M X) (y : X) (hy : y∈e.target) (material : e.symm y∈materialCore)
    (s : TerminalMetricBudget.Scale) (late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (output : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm (e.symm y))
    (row : X→Fibre→L[ℝ] CriticalEmbedding.E h) (demand : X→StrongDual ℝ Fibre)
    (patchWeight : X→ℝ) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (sw : ContDiffOn ℝ ∞ patchWeight Ω)
    (atPoint : y∈Ω)
    (close : let x := e.symm y
      let p := (chart₀ x,centeredMaterialAngle Φ (s:ℝ) x,(rp:ℝ)⁻¹*(data₁).pulsePhase x)
      ‖row y-(completeObservationMap late (Nrm x) output).comp (C₀ p)‖≤δ₁) :
    let T := demand y
    let F := row y
    let a := fun z => patchWeight z • fullRowDemand metric (row z) (demand z)
    let b := fun z => patchWeight z • fullKernelDemand metric (row z) (demand z)
    e (e.symm y)=y ∧ (a y+b y=patchWeight y • T) ∧
    (∀ Q∈F.ker,a y Q=0 ∧ b y Q=patchWeight y*T Q) ∧
    metricRowCoefficient metric F (a y)=patchWeight y • metricRowCoefficient metric F T ∧
    metricRowCoefficient metric F (b y)=0 ∧
    ∀ k≤order,let fee := spatialWeightedDemandFee row demand patchWeight y order k price
      ‖iteratedFDeriv ℝ k a y‖≤fee ∧ ‖iteratedFDeriv ℝ k b y‖≤fee := by
  intro T F rowPart kernelPart
  obtain ⟨hR,hP⟩ := original_terminal_mean_reader_jets_at
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (strength:=strength) (weight:=weight) (rp:=rp)
    (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter) (bounded:=bounded)
    (c:=c) (j:=j) g materialCore inside hf solved metric order δ₁ price bought
    (e.symm y) material (inside material) s late output (row y) close
  obtain ⟨sum,ker,same,zero⟩ := fullDemandParts_weighted_canonical metric F T (patchWeight y)
  refine ⟨e.right_inv hy,sum,ker,same,zero,?_⟩
  intro k hk
  exact FullMeanReaderJetPrice.weighted_spatial_demand_parts_of_prices metric row demand patchWeight
    opened sr sd sw y atPoint order price hR hP k hk

/-- The original material window pays the full row and kernel reader prices at this
terminal point. The three spatial jet bounds are for its actual row, unweighted
forcing, and single cutoff on the specified observation set. -/
theorem original_terminal_dilated_demand_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (order : ℕ) (δ₁ price : ℝ)
    (bought : NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h metric order δ₁ price)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : OpenPartialHomeomorph M X) (y : X) (hy : y∈e.target) (material : e.symm y∈materialCore)
    (s : TerminalMetricBudget.Scale) (late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (output : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm (e.symm y))
    (row : X→Fibre→L[ℝ] CriticalEmbedding.E h) (demand : X→StrongDual ℝ Fibre)
    (patchWeight : X→ℝ) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (sw : ContDiffOn ℝ ∞ patchWeight Ω)
    (atPoint : y∈Ω) (v : TerminalMetricBudget.Scale) {B : Set X} (obs : y∈B) {R D₀ W : ℝ}
    (rj : WeightedJetBound order v B row R) (dj : WeightedJetBound order v B demand D₀)
    (wj : WeightedJetBound order v B patchWeight W)
    (close : let x := e.symm y
      let p := (chart₀ x,centeredMaterialAngle Φ (s:ℝ) x,(rp:ℝ)⁻¹*(data₁).pulsePhase x)
      ‖row y-(completeObservationMap late (Nrm x) output).comp (C₀ p)‖≤δ₁) :
    let T := demand y
    let F := row y
    let a := fun z => patchWeight z • fullRowDemand metric (row z) (demand z)
    let b := fun z => patchWeight z • fullKernelDemand metric (row z) (demand z)
    e (e.symm y)=y ∧ (a y+b y=patchWeight y • T) ∧
    (∀ Q∈F.ker,a y Q=0 ∧ b y Q=patchWeight y*T Q) ∧
    metricRowCoefficient metric F (a y)=patchWeight y • metricRowCoefficient metric F T ∧
    metricRowCoefficient metric F (b y)=0 ∧
    ∀ k≤order,
      let H := 1+((order:ℝ)+1)*R
      let fee := W*D₀*(2^order+price*(order.factorial:ℝ)*(2+H)^order)
      (v:ℝ)^k*‖iteratedFDeriv ℝ k a y‖≤fee ∧ (v:ℝ)^k*‖iteratedFDeriv ℝ k b y‖≤fee := by
  intro T F rowPart kernelPart
  obtain ⟨hR,hP⟩ := original_terminal_mean_reader_jets_at
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (strength:=strength) (weight:=weight) (rp:=rp)
    (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter) (bounded:=bounded)
    (c:=c) (j:=j) g materialCore inside hf solved metric order δ₁ price bought
    (e.symm y) material (inside material) s late output (row y) close
  obtain ⟨sum,ker,same,zero⟩ := fullDemandParts_weighted_canonical metric F T (patchWeight y)
  refine ⟨e.right_inv hy,sum,ker,same,zero,?_⟩
  intro k hk
  exact FullMeanReaderJetPrice.dilated_weighted_demand_parts_of_prices metric row demand patchWeight
    opened sr sd sw v order rj dj wj y atPoint obs price hR hP k hk

/-- Use one *already purchased* operator radius on the actual terminal
history. Only the universal conclusion on the compact nominal shell is
passed from the earlier stage. Neither the radius nor the metric
normalization is chosen again at this width or at this output basis. -/
theorem original_terminal_kernel_recovery_at_of_bought
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    {h : ℕ} (δ₁ tolerance : ℝ)
    (recovery : NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h δ₁ tolerance) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : TerminalMetricBudget.Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        ∀ v∈F.ker,
        let V := (originalChartTensorEquiv j hx).symm v
        stressMetricForm g x V V=1 →
          ∃ Q : Old x,stressMetricForm g x Q Q=1 ∧
            Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
              (materialRawDecode parameter) (x,angles₀ s x,pulse₁ x) ∧
            (pt,originalChartTensorEquiv j hx Q)∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code
              weight Radii baseField parameter bounded c j g materialCore ∧
            ‖v-originalChartTensorEquiv j hx Q‖<tolerance := by
  intro x hc hx s angle t pt canonical late frame F close v null V unit
  let recovers (p : Host₀) (A G : Fibre→L[ℝ] CriticalEmbedding.E h) : Prop :=
    ∀ v∈G.ker,nominalChartEnergy b c j g (p.1,v)=1 →
      ∃ u∈A.ker,nominalChartEnergy b c j g (p.1,u)=1 ∧
        (p,u)∈chartShell g materialCore ∧ ‖v-u‖<tolerance
  have gain : nominalChartEnergy b c j g (chart₀ x,v)=1 :=
    (nominalChartEnergy_original b c j g x hx v).trans unit
  have step := original_terminal_property_at
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
    (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
    (strength:=strength) (weight:=weight) (rp:=rp) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j) (h:=h)
    g materialCore δ₁ recovers recovery x hc hx s late frame F close
  obtain ⟨u,_,eu,um,uv⟩ := step v null gain
  let Q := (originalChartTensorEquiv j hx).symm u
  have unitQ : stressMetricForm g x Q Q=1 := (nominalChartEnergy_original b c j g x hx u).symm.trans eu
  have ket : Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
      (materialRawDecode parameter) (x,(fun i => (angle i : Real.Angle)),pulseMark x (nominalPulseRepresentative t)) := by
    obtain ⟨y,_,hp,hy,a',t',_,_,ang,pul,eq⟩ := um
    let Z : TS₀ := y.val.2.1
    have src : Z.proj∈(chart₀).source := inside hy
    have co : nominalStressCoordinate b c j Z = originalChartTensorEquiv j src Z.snd :=
      nominalStressCoordinate_at b c j src Z.snd
    let live (W : TS₀) (at₀ : Vel×ℝ) : Prop :=
      W.snd∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
        (materialRawDecode parameter) (W.proj,(fun i => (at₀.1 i : Real.Angle)),pulseMark W.proj at₀.2)
    have transport : live (nominalChartTensor b c j (chart₀ Z.proj,nominalStressCoordinate b c j Z)) (a',t') =
        live (nominalChartTensor b c j (chart₀ x,u)) (angle,nominalPulseRepresentative t) :=
      congrArg (fun w : Host₀×Fibre => live (nominalChartTensor b c j (w.1.1,w.2)) w.1.2) eq
    rw [co,nominalChartTensor_original b c j Z.proj src,
      (originalChartTensorEquiv j src).symm_apply_apply,nominalChartTensor_original b c j x hx u] at transport
    have paid : live Z (a',t') := by
      dsimp only [live,Z]
      rw [←hp,ang,pul]
      exact y.property
    exact transport.mp paid
  have phase : (fun i => (angle i : Real.Angle))=angles₀ s x := by
    simpa only [sub_self,smul_zero,add_zero] using centeredMaterialAngle_reduces Φ (s:ℝ) x x
  have pulse : pulseMark x (nominalPulseRepresentative t)=pulse₁ x := by
    apply (nominalPulseRepresentative_mark weight bounded x t).trans
    exact (congrFun (incomingPulseMark_eq_weights data₁ graphCols graph₀ priorStageₜ graphValid
      (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
        (graphValid).weight_abs) x).symm
  change Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
    (materialRawDecode parameter) (x,(fun i => (angle i : Real.Angle)),pulseMark x (nominalPulseRepresentative t)) at ket
  rw [phase,pulse] at ket
  have back : originalChartTensorEquiv j hx Q=u := (originalChartTensorEquiv j hx).apply_symm_apply u
  exact ⟨Q,unitQ,ket,back.symm ▸ um,back.symm ▸ uv⟩

/-- The previous smooth-history interface uses the physical kernel certificate
already carried by the recovered point of the same nominal unit shell. -/
theorem original_terminal_kernel_recovery_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (δ₁ tolerance : ℝ)
    (recovery : NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h δ₁ tolerance) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s : TerminalMetricBudget.Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        ∀ v∈F.ker,
        let V := (originalChartTensorEquiv j hx).symm v
        stressMetricForm g x V V=1 →
          ∃ Q : Old x,stressMetricForm g x Q Q=1 ∧
            Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
              (materialRawDecode parameter) (x,angles₀ s x,pulse₁ x) ∧
            (pt,originalChartTensorEquiv j hx Q)∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code
              weight Radii baseField parameter bounded c j g materialCore ∧
            ‖v-originalChartTensorEquiv j hx Q‖<tolerance := by
  exact original_terminal_kernel_recovery_at_of_bought
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    (σ:=σ) (strength:=strength) (u:=u) (height:=height) (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi)
    (door:=door) (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes) (rp:=rp)
    (up:=up) (gap:=gap) g materialCore inside δ₁ tolerance recovery


/-- Every prescribed-unit stress of the complete perturbed terminal shape
is close in the chart norm to a prescribed-unit stress in the original
material kernel at the same material point, angle, and closed pulse. -/
theorem FiniteGaussianChartRooms.original_terminal_kernel_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (dim : finrank ℝ Fibre=finrank ℝ (CriticalEmbedding.E h)+finrank ℝ Model)
    (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ δ₁>0,∀ x∈cores i,∀ hx : x∈(extChartAt IM c).source,∀ s : TerminalMetricBudget.Scale,
      let angle := centeredMaterialAngle Φ (s:ℝ) x
      let t := (rp:ℝ)⁻¹*(data₁).pulsePhase x
      let pt := ((extChartAt IM c) x,angle,nominalPulseRepresentative t)
      let canonical := ((extChartAt IM c) x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (A canonical)‖≤δ₁ →
        ∀ v∈F.ker,
        let V := (originalChartTensorEquiv j hx).symm v
        stressMetricForm g x V V=1 →
          ∃ Q : Old x,stressMetricForm g x Q Q=1 ∧
            Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
              (materialRawDecode parameter) (x,angles₀ s x,pulse₁ x) ∧
            (pt,originalChartTensorEquiv j hx Q)∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code
              weight Radii baseField parameter bounded c j g (cores i) ∧
            ‖v-originalChartTensorEquiv j hx Q‖<tolerance := by
  intro c A
  obtain ⟨δ₁,hδ,all⟩ := FiniteGaussianChartRooms.nominal_unit_kernel_recovery
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus i geom smooth hf hd hsf hds solved
    labels metric positive coords tolerance htol
  refine ⟨δ₁,hδ,?_⟩
  exact original_terminal_kernel_recovery_at
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    (σ:=σ) (strength:=strength) (u:=u) (height:=height) (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi)
    (door:=door) (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes) (rp:=rp)
    (up:=up) (gap:=gap) g (cores i) (inside i) hf solved δ₁ tolerance all

end PhysicalEnergyTransport

end NominalUnitShell

end OriginalNominalPacket

end ReachedTime

section MeasuredMaterialNodes

variable {S Y : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (j : S≃ₗ[ℝ] SymmetricSquare Model) {c x : M} (hx : x∈(extChartAt IM c).source)

local notation "tangAt" => (chart_tangent_equiv hx).choose
local notation "tenAt" => originalChartTensorEquiv j hx
local notation "pullAt" a:arg => (a : StrongDual ℝ Model).comp (tangAt).toContinuousLinearMap


/-- The two finite coordinate models label the same original tensor at the
overlap point. Continuity is taken between the two finite-dimensional
models. -/
def originalStressChartChange {S₂ : Type*} [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
    [FiniteDimensional ℝ S₂] (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M}
    (hx₂ : x∈(extChartAt IM c₂).source) : S≃L[ℝ] S₂ :=
  let e := originalChartTensorEquiv j hx
  let e₂ := originalChartTensorEquiv j₂ hx₂
  let f : S≃ₗ[ℝ] S₂ := {
    toFun := fun v => e₂ (e.symm v)
    invFun := fun w => e (e₂.symm w)
    left_inv := fun v => by simp only [e₂.symm_apply_apply,e.apply_symm_apply]
    right_inv := fun w => by simp only [e.symm_apply_apply,e₂.apply_symm_apply]
    map_add' := fun v w => by simp only [map_add]
    map_smul' := fun a v => by simp only [map_smul, RingHom.id_apply] }
  f.toContinuousLinearEquiv

theorem originalStressChartChange_original {S₂ : Type*} [NormedAddCommGroup S₂]
    [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M}
    (hx₂ : x∈(extChartAt IM c₂).source) (Q : Old x) :
    originalStressChartChange j hx j₂ hx₂ (tenAt Q)=originalChartTensorEquiv j₂ hx₂ Q := by
  change originalChartTensorEquiv j₂ hx₂ ((tenAt).symm (tenAt Q))=_
  rw [(tenAt).symm_apply_apply]

/-- The full pairing of the prescribed stress metric in these particular
coordinates. Both arguments represent original tensors at this point. -/
def originalStressChartForm
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) :
    S→L[ℝ] StrongDual ℝ S := by
  let a : S→ₗ[ℝ] Old x := (tenAt).symm.toLinearMap
  let e : S→L[ℝ] Old x := a.toContinuousLinearMap
  let B : Old x→L[ℝ] StrongDual ℝ (Old x) := stressMetricCLM g x
  let pre : StrongDual ℝ (Old x)→L[ℝ] StrongDual ℝ S :=
    (ContinuousLinearMap.compL ℝ S (Old x) ℝ).flip e
  exact pre.comp (B.comp e)

theorem originalStressChartForm_apply
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (v w : S) :
    originalStressChartForm j hx g v w=stressMetricForm g x ((tenAt).symm v) ((tenAt).symm w) := rfl

private theorem originalStressChartForm_positive
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (v : S) (hv : v≠0) : 0<originalStressChartForm j hx g v v := by
  rw [originalStressChartForm_apply]
  apply stressMetricForm_pos
  intro zero
  exact hv ((tenAt).symm.injective (zero.trans (map_zero (tenAt).symm).symm))

/-- Positivity of the prescribed metric and equality of the two finite
dimensions supply the metric equivalence used by the row projection. -/
def originalPrescribedStressMetric
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) :
    S≃L[ℝ] StrongDual ℝ S := by
  let B := originalStressChartForm j hx g
  have kerB : B.toLinearMap.ker=⊥ := by
    refine le_antisymm ?_ bot_le
    intro v hv
    change v=0
    by_contra nz
    have vanish : B v=0 := hv
    have pos : 0<B v v := originalStressChartForm_positive j hx g v nz
    exact pos.ne' (congrArg (fun r : StrongDual ℝ S => r v) vanish)
  have hi : Injective B.toLinearMap := LinearMap.ker_eq_bot.mp kerB
  let dual : S ≃ₗᵢ[ℝ] StrongDual ℝ S := InnerProductSpace.toDual ℝ S
  have onto : Surjective B.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dual.toLinearEquiv.finrank_eq).mp hi
  exact (LinearEquiv.ofBijective B.toLinearMap ⟨hi,onto⟩).toContinuousLinearEquiv

theorem originalPrescribedStressMetric_apply
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (v w : S) :
    originalPrescribedStressMetric j hx g v w=stressMetricForm g x ((tenAt).symm v) ((tenAt).symm w) := rfl

/-- The full prescribed bilinear form agrees on the overlap for any two
original tensors, including mixed pairings. -/
theorem originalPrescribedStressMetric_change {S₂ : Type*} [NormedAddCommGroup S₂]
    [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M} (hx₂ : x∈(extChartAt IM c₂).source)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (v w : S) :
    originalPrescribedStressMetric j₂ hx₂ g (originalStressChartChange j hx j₂ hx₂ v)
        (originalStressChartChange j hx j₂ hx₂ w)=originalPrescribedStressMetric j hx g v w := by
  let t := originalChartTensorEquiv j₂ hx₂
  change stressMetricForm g x (t.symm (t ((tenAt).symm v))) (t.symm (t ((tenAt).symm w)))=_
  simpa only [t.symm_apply_apply] using (originalPrescribedStressMetric_apply j hx g v w).symm

/-- A supplied coordinate Riesz map represents the prescribed metric exactly
when it agrees on all mixed pairs of original tensors. -/
theorem originalPrescribedStressMetric_eq_iff
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (A : S≃L[ℝ] StrongDual ℝ S) :
    A=originalPrescribedStressMetric j hx g ↔
      ∀ Q V:Old x,A (tenAt Q) (tenAt V)=stressMetricForm g x Q V := by
  constructor
  · rintro rfl Q V
    simpa only [(tenAt).symm_apply_apply] using originalPrescribedStressMetric_apply j hx g (tenAt Q) (tenAt V)
  · intro compare
    apply DFunLike.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have h := compare ((tenAt).symm v) ((tenAt).symm w)
    simp only [(tenAt).apply_symm_apply] at h
    exact h.trans (originalPrescribedStressMetric_apply j hx g v w).symm

/-- A full original forcing uses the inverse tensor coordinate map. -/
def originalStressChartDemand (T : StrongDual ℝ (Old x)) : StrongDual ℝ S :=
  T.comp (tenAt).symm.toLinearMap.toContinuousLinearMap

theorem originalStressChartDemand_original (T : StrongDual ℝ (Old x)) (Q : Old x) :
    originalStressChartDemand j hx T (tenAt Q)=T Q := by
  change T ((tenAt).symm (tenAt Q))=T Q
  rw [(tenAt).symm_apply_apply]

/-- Reading an existing full coordinate demand on the original fiber gives
the unique original functional that returns this same coordinate demand. -/
theorem existsUnique_originalStressChartDemand (T₁ : StrongDual ℝ S) :
    ∃! T : StrongDual ℝ (Old x), originalStressChartDemand j hx T=T₁ := by
  let L := (tenAt).toLinearMap.toContinuousLinearMap
  let T := T₁.comp L
  refine ⟨T,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    change T₁ (tenAt ((tenAt).symm v))=T₁ v
    rw [(tenAt).apply_symm_apply]
  · intro A same
    apply ContinuousLinearMap.ext
    intro Q
    change A Q=T₁ (tenAt Q)
    exact (originalStressChartDemand_original j hx A Q).symm.trans
      (DFunLike.congr_fun same (tenAt Q))

/-- On an actual overlap the right inverse, kernel projector, transpose
coefficient and both summands of the forcing all use the prescribed
metric on the same original stress fiber. Rows are compared by applying
them to each original tensor once. -/
theorem originalPrescribedRow_change {S₂ Y₂ : Type*} [NormedAddCommGroup S₂]
    [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [NormedAddCommGroup Y₂]
    [InnerProductSpace ℝ Y₂] [FiniteDimensional ℝ Y₂]
    (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M} (hx₂ : x∈(extChartAt IM c₂).source)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (F : S→L[ℝ] Y) (G : S₂→L[ℝ] Y₂) (output : Y≃L[ℝ] Y₂)
    (onto : Surjective F) (rows : ∀ Q:Old x,G (originalChartTensorEquiv j₂ hx₂ Q)=output (F (tenAt Q)))
    (T : StrongDual ℝ (Old x)) :
    let source := originalStressChartChange j hx j₂ hx₂
    let m₁ := originalPrescribedStressMetric j hx g
    let m₂ := originalPrescribedStressMetric j₂ hx₂ g
    let T₁ := originalStressChartDemand j hx T
    let T₂ := originalStressChartDemand j₂ hx₂ T
    (metricRowRightInverse m₂ G).comp output.toContinuousLinearMap=
        source.toContinuousLinearMap.comp (metricRowRightInverse m₁ F) ∧
      (metricKernelProjection m₂ G).comp source.toContinuousLinearMap=
        source.toContinuousLinearMap.comp (metricKernelProjection m₁ F) ∧
      (metricRowCoefficient m₂ G T₂).comp output.toContinuousLinearMap=metricRowCoefficient m₁ F T₁ ∧
      (fullRowDemand m₂ G T₂).comp source.toContinuousLinearMap=fullRowDemand m₁ F T₁ ∧
      (fullKernelDemand m₂ G T₂).comp source.toContinuousLinearMap=fullKernelDemand m₁ F T₁ := by
  intro source m₁ m₂ T₁ T₂
  have eqRow (v:S) : G (source v)=output (F v) := by
    obtain ⟨Q,rfl⟩ := (tenAt).surjective v
    rw [show source (tenAt Q)=_ from originalStressChartChange_original j hx j₂ hx₂ Q]
    exact rows Q
  have eqT (v:S) : T₂ (source v)=T₁ v := by
    obtain ⟨Q,rfl⟩ := (tenAt).surjective v
    rw [show source (tenAt Q)=_ from originalStressChartChange_original j hx j₂ hx₂ Q]
    exact (originalStressChartDemand_original j₂ hx₂ T Q).trans (originalStressChartDemand_original j hx T Q).symm
  have energy := originalPrescribedStressMetric_change j hx j₂ hx₂ g
  obtain ⟨inv,proj⟩ := metricRowOperators_transport m₁ m₂ F G source output energy eqRow
  exact ⟨inv,proj,fullDemandParts_transport_canonical m₁ m₂ F G source output energy eqRow T₁ T₂ eqT⟩


/-- The physical polar read in the chosen independent stress and tangent
coordinates. -/
def originalMixedChartDemand (A V : StrongDual ℝ (TangentSpace IM x)) : StrongDual ℝ S :=
  mixedStressCovector j (A.comp (tangAt).symm.toContinuousLinearMap)
    (V.comp (tangAt).symm.toContinuousLinearMap)

theorem originalMixedChartDemand_original (A V : StrongDual ℝ (TangentSpace IM x)) (Q : Old x) :
    originalMixedChartDemand j hx A V (tenAt Q)=originalPolarRow x A V Q := by
  have pull (u : StrongDual ℝ (TangentSpace IM x)) :
      (u.comp (tangAt).symm.toContinuousLinearMap).comp (tangAt).toContinuousLinearMap=u := by
    apply ContinuousLinearMap.ext
    intro v
    change u ((tangAt).symm (tangAt v))=u v
    rw [(tangAt).symm_apply_apply]
  have compare := originalChartTensorEquiv_mixed j hx Q
    (A.comp (tangAt).symm.toContinuousLinearMap) (V.comp (tangAt).symm.toContinuousLinearMap)
  simp only [pull] at compare
  exact compare

theorem originalMixedChartDemand_change {S₂ : Type*} [NormedAddCommGroup S₂]
    [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model)
    {c₂ : M} (hx₂ : x∈(extChartAt IM c₂).source) (A V : StrongDual ℝ (TangentSpace IM x)) (v : S) :
    originalMixedChartDemand j₂ hx₂ A V (originalStressChartChange j hx j₂ hx₂ v)=
      originalMixedChartDemand j hx A V v := by
  obtain ⟨Q,rfl⟩ := (tenAt).surjective v
  rw [originalStressChartChange_original]
  exact (originalMixedChartDemand_original j₂ hx₂ A V Q).trans
    (originalMixedChartDemand_original j hx A V Q).symm

/-- The detected physical right contributes the same transpose on both
charts, even when each chart keeps its own fixed positive Riesz map.
For the complete derivative the stress-coordinate correction is the
original mixed polar row evaluated on the transported stress increment. -/
theorem movingOriginalMixedRead_chart {Z X S₂ Y₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [FiniteDimensional ℝ Y₂]
    (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M} (hx₂ : x∈(extChartAt IM c₂).source)
    (metric : S≃L[ℝ] StrongDual ℝ S) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (pos : ∀ v:S,v≠0→0<metric v v) (pos₂ : ∀ v:S₂,v≠0→0<metric₂ v v)
    (φ : Z→X) (F : X→S→L[ℝ] Y) (G : Z→S₂→L[ℝ] Y₂)
    (E : Z→S≃L[ℝ] S₂) (L : Z→Y≃L[ℝ] Y₂) (y : Z)
    (center : E y=originalStressChartChange j hx j₂ hx₂)
    (pd : DifferentiableAt ℝ φ y) (fd : DifferentiableAt ℝ F (φ y))
    (gd : DifferentiableAt ℝ G y) (ed : DifferentiableAt ℝ (fun z => (E z).toContinuousLinearMap) y)
    (ld : DifferentiableAt ℝ (fun z => (L z).toContinuousLinearMap) y)
    (germ : ∀ᶠ z in 𝓝 y,∀ v,G z (E z v)=L z (F (φ z) v))
    (onto : Surjective (F (φ y))) (A V : StrongDual ℝ (TangentSpace IM x))
    (right : V.comp (tangAt).symm.toContinuousLinearMap ∈
      (normedMixedStressPencil j (F (φ y)) (A.comp (tangAt).symm.toContinuousLinearMap)).ker) :
    let t₂ := originalChartTensorEquiv j₂ hx₂
    let β := metricRowCoefficient metric (F (φ y)) (originalMixedChartDemand j hx A V)
    let γ := metricRowCoefficient metric₂ (G y) (originalMixedChartDemand j₂ hx₂ A V)
    γ.comp (L y).toContinuousLinearMap=β ∧
    ∀ (Q : Old x),tenAt Q∈(F (φ y)).ker → ∀ η,
      γ (fderiv ℝ G y η (t₂ Q))=β (fderiv ℝ F (φ y) (fderiv ℝ φ y η) (tenAt Q))-
        originalPolarRow x A V (t₂.symm (fderiv ℝ (fun z => (E z).toContinuousLinearMap) y η (tenAt Q))) := by
  intro t₂ β γ
  let T := originalMixedChartDemand j hx A V
  let T₂ := originalMixedChartDemand j₂ hx₂ A V
  have ann : ∀ v∈(F (φ y)).ker,T v=0 :=
    (mem_normedMixedStressPencil_ker_iff j (F (φ y)) (A.comp (tangAt).symm.toContinuousLinearMap)
      (V.comp (tangAt).symm.toContinuousLinearMap)).mp right
  have same (v : S) : T₂ (E y v)=T v := by
    rw [center]
    exact originalMixedChartDemand_change j hx j₂ hx₂ A V v
  refine ⟨(annihilatingRowCoefficient_transport metric metric₂ pos pos₂ (F (φ y)) (G y) onto
    (E y) (L y) germ.self_of_nhds T T₂ same ann).1,?_⟩
  intro Q null η
  let Δ := fderiv ℝ (fun z => (E z).toContinuousLinearMap) y η (tenAt Q)
  have old := movingAnnihilatingRead_chart metric metric₂ pos pos₂ φ F G E L y pd fd gd ed ld
    germ onto T T₂ same ann η ⟨tenAt Q,null⟩
  have point : E y (tenAt Q)=t₂ Q :=
    (congrArg (fun e : S≃L[ℝ] S₂ => e (tenAt Q)) center).trans (originalStressChartChange_original j hx j₂ hx₂ Q)
  have corr : T₂ Δ=originalPolarRow x A V (t₂.symm Δ) := by
    simpa only [t₂.apply_symm_apply] using originalMixedChartDemand_original j₂ hx₂ A V (t₂.symm Δ)
  change γ (fderiv ℝ G y η (E y (tenAt Q)))=
    β (fderiv ℝ F (φ y) (fderiv ℝ φ y η) (tenAt Q))-T₂ Δ at old
  simpa only [point,corr] using old

/-- Unit normalization in the prescribed metric on the original stress fiber. -/
def prescribedStressDirection
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (x : M) (Q : Old x) : Old x :=
  (Real.sqrt (stressMetricForm g x Q Q))⁻¹ • Q

theorem prescribedStressDirection_kernel_unit
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (Q : Old x) (nz : Q≠0) (rowOp : S→L[ℝ] Y) (null : tenAt Q∈rowOp.ker) :
    let a := Real.sqrt (stressMetricForm g x Q Q)
    let q := prescribedStressDirection g x Q
    0<a ∧ a • q=Q ∧ tenAt q∈rowOp.ker ∧ stressMetricForm g x q q=1 := by
  intro a q
  have pos : 0<stressMetricForm g x Q Q := by
    apply stressMetricForm_pos
    exact nz
  have ha : 0<a := Real.sqrt_pos.mpr pos
  have sq : a^2=stressMetricForm g x Q Q := Real.sq_sqrt pos.le
  have scale : q=a⁻¹ • Q := rfl
  refine ⟨ha,by rw [scale,smul_smul,mul_inv_cancel₀ ha.ne',one_smul],?_,?_⟩
  · rw [scale,map_smul]
    exact rowOp.ker.smul_mem _ null
  · rw [scale]
    change stressMetricCLM g x (a⁻¹ • Q) (a⁻¹ • Q)=1
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change a⁻¹ * (a⁻¹ * stressMetricForm g x Q Q)=1
    rw [← sq]
    field_simp [ha.ne']

/-- The chosen finite-source event may be retained, including the same recovered
old stress and the two signed Haar cells, while testing a nonzero original tensor. -/
theorem on_full_original_kernel_of_unit
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (rowOp : S→L[ℝ] Y)
    (event : S→Prop)
    (onUnit : ∀ v∈rowOp.ker,stressMetricForm g x ((tenAt).symm v) ((tenAt).symm v)=1 → event v)
    (Q : Old x) (nz : Q≠0) (null : tenAt Q∈rowOp.ker) :
    let a := Real.sqrt (stressMetricForm g x Q Q)
    let v := tenAt (prescribedStressDirection g x Q)
    0<a ∧ a • v=tenAt Q ∧ event v := by
  intro a v
  obtain ⟨ha,scale,member,unit⟩ := prescribedStressDirection_kernel_unit j hx g Q nz rowOp null
  refine ⟨ha,((tenAt).map_smul a _).symm.trans (congrArg tenAt scale),onUnit v member ?_⟩
  simpa only [v,(tenAt).symm_apply_apply] using unit

/-- Pull the full derivative at this point back in both of its arguments. -/
def originalSampleJetAt (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (v : TangentSpace IM x) (Q : Old x) : Y :=
  rowJet (tangAt v) (tenAt Q)

/-- The two real tables on the original material tangent space. The second table
tests the supplied full derivative on each actual stress, at this material point. -/
def originalSampleTables (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (a v : StrongDual ℝ Model) (Q : Fin 2→Old x) :
    Matrix (Fin n) (Fin 2) ℝ × Matrix (Fin n) (Fin 2) ℝ :=
  (fun i k => e.coord i (tangAt (originalStressTangent x (Q k) (pullAt v))),
   fun i k => metricRowCoefficient metric rowOp (mixedStressCovector j a v)
     (originalSampleJetAt j hx rowJet ((tangAt).symm (e i)) (Q k)))

theorem full_table_original_sample (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (a v : StrongDual ℝ Model) (left : Fin 2→S) :
    fullShapeJetTable j metric e (rowOp,rowJet) a v left=
      originalSampleTables j hx metric e rowOp rowJet a v (fun k => (tenAt).symm (left k)) := by
  apply Prod.ext
  · funext i k
    have h := originalChartTensorEquiv_position j hx e ((tenAt).symm (left k)) v i
    simpa only [(tenAt).apply_symm_apply] using h
  · funext i k
    change _ = metricRowCoefficient metric rowOp (mixedStressCovector j a v)
      (rowJet (tangAt ((tangAt).symm (e i))) (tenAt ((tenAt).symm (left k))))
    rw [(tangAt).apply_symm_apply,(tenAt).apply_symm_apply]

/-- Transport of the actual ordinary mixed equations to intrinsic cotangents
and tensors. The signed margin scales with the norm of the input tensor in
the prescribed metric. Both real first-order tables use the same full jet. -/
theorem source_sample_original_signed_rows
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (a : StrongDual ℝ Model) (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S)
    (H : Matrix (Fin n) (Fin n) ℂ) (physical : NativePhysicalSampleAt j metric e rowOp rowJet a right left H)
    (Q : Old x) (nz : Q≠0) (sg r : ℝ)
    (signed : r<sg*mixedStressCovector j a a (tenAt (prescribedStressDirection g x Q))) :
    let angle := pullAt a
    let rights := fun k => pullAt (right k)
    let actual := fun k => (tenAt).symm (left k)
    let tables := fun k => originalSampleTables j hx metric e rowOp rowJet a (right k) actual
    r*Real.sqrt (stressMetricForm g x Q Q)<sg*originalPolarRow x angle angle Q ∧
    (∀ k (P : Old x),tenAt P∈rowOp.ker → originalPolarRow x angle (rights k) P=0) ∧
    (∀ k,tenAt (actual k)∈rowOp.ker ∧
      ∀ v : StrongDual ℝ (TangentSpace IM x),originalPolarRow x angle v (actual k)=0) ∧
    nativePhysicalPair j metric e rowOp rowJet a right left=
      (openedRightTable (fun k => (tables k).1),openedRightTable (fun k => (tables k).2)) := by
  intro angle rights actual tables
  have pos : 0<stressMetricForm g x Q Q := by
    apply stressMetricForm_pos
    exact nz
  let length := Real.sqrt (stressMetricForm g x Q Q)
  have hlen : 0<length := Real.sqrt_pos.mpr pos
  have unitRep : length • prescribedStressDirection g x Q=Q := by
    change length • (length⁻¹ • Q)=Q
    rw [smul_smul,mul_inv_cancel₀ hlen.ne',one_smul]
  refine ⟨?_,?_,?_,?_⟩
  · have eval : length*mixedStressCovector j a a (tenAt (prescribedStressDirection g x Q))=
        originalPolarRow x angle angle Q := by
      calc
        _ = mixedStressCovector j a a (tenAt (length • prescribedStressDirection g x Q)) := by
          rw [map_smul,map_smul,smul_eq_mul]
        _ = _ := by
          rw [unitRep]
          exact originalChartTensorEquiv_mixed j hx Q a a
    change r*length<sg*originalPolarRow x angle angle Q
    rw [← eval]
    calc
      _ < (sg*mixedStressCovector j a a (tenAt (prescribedStressDirection g x Q)))*length :=
        mul_lt_mul_of_pos_right signed hlen
      _ = _ := by ring
  · intro k P member
    have killed : right k∈(normedMixedStressPencil j rowOp a).ker := physical.1 k
    exact (originalChartTensorEquiv_mixed j hx P a (right k)).symm.trans
      ((mem_normedMixedStressPencil_ker_iff j rowOp a (right k)).mp killed _ member)
  · intro k
    have hleft := physical.2.1 k
    refine ⟨by simpa only [actual,(tenAt).apply_symm_apply] using hleft.1,?_⟩
    intro v
    let w := v.comp (tangAt).symm.toContinuousLinearMap
    have back : pullAt w=v := by
      ext t
      change v ((tangAt).symm (tangAt t))=v t
      rw [(tangAt).symm_apply_apply]
    have mixed := originalChartTensorEquiv_mixed j hx (actual k) a w
    rw [back] at mixed
    rw [←mixed]
    simpa only [actual,(tenAt).apply_symm_apply] using hleft.2 w
  · change (openedRightTable _,openedRightTable _)=_
    have each (k : Fin 2) : fullShapeJetTable j metric e (rowOp,rowJet) a (right k) left=tables k :=
      full_table_original_sample j hx metric e rowOp rowJet a (right k) left
    simp only [each]

/-- At an invertible row Gram, P04's metric coefficient is the unique
transpose solution for the indicated pair of original material covectors. -/
theorem original_sample_metric_row_eq_of_gram
    (metric : S≃L[ℝ] StrongDual ℝ S)
    (rowOp : S→L[ℝ] Y) (inv : (metricRowGram metric rowOp).IsInvertible) (a v : StrongDual ℝ Model)
    (null : mixedStressPencil j rowOp a v=0) (reader : StrongDual ℝ Y) :
    (∀ Q : Old x,reader (rowOp (tenAt Q))=originalPolarRow x (pullAt a) (pullAt v) Q) ↔
    reader=metricRowCoefficient metric rowOp (mixedStressCovector j a v) := by
  have compare : (reader.comp rowOp=mixedStressCovector j a v) ↔
      reader=metricRowCoefficient metric rowOp (mixedStressCovector j a v) :=
    metricRowCoefficient_comp_iff_of_gram metric rowOp inv (mixedStressCovector j a v)
      ((mem_normedMixedStressPencil_ker_iff j rowOp a v).mp null) reader
  rw [← compare]
  constructor
  · intro h
    ext s
    obtain ⟨Q,rfl⟩ := (tenAt).surjective s
    exact (h Q).trans (originalChartTensorEquiv_mixed j hx Q a v).symm
  · intro h Q
    exact (DFunLike.congr_fun h (tenAt Q)).trans (originalChartTensorEquiv_mixed j hx Q a v)


/-- The positive-metric interface supplies the same invertible Gram. -/
theorem original_sample_metric_row_eq
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S,v≠0→0<metric v v)
    (rowOp : S→L[ℝ] Y) (onto : Surjective rowOp) (a v : StrongDual ℝ Model)
    (null : mixedStressPencil j rowOp a v=0) (reader : StrongDual ℝ Y) :
    (∀ Q : Old x,reader (rowOp (tenAt Q))=originalPolarRow x (pullAt a) (pullAt v) Q) ↔
    reader=metricRowCoefficient metric rowOp (mixedStressCovector j a v) := by
  exact original_sample_metric_row_eq_of_gram j hx metric rowOp
    (metricRowGram_isInvertible metric positive rowOp onto) a v null reader


/-- Both real matrices of an ordinary node expressed on original material
tangents and stresses, followed by the very same complex change of right pair. -/
def originalOpenedPair (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (a : StrongDual ℝ Model) (right : Fin 2→StrongDual ℝ Model) (actual : Fin 2→Old x) :
    Matrix (Fin n) (Fin 2) ℂ × Matrix (Fin n) (Fin 2) ℂ :=
  let t := fun k => originalSampleTables j hx metric e rowOp rowJet a (right k) actual
  (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))

/-- A measured node on the normalized chart tensor gives the actual intrinsic
signed reading on the input tensor. The interpolation, two positive matrices,
irrational rate and opened correction all use the original sample's Hessian. -/
theorem measured_signed_node_on_original_cone
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (Q : Old x) (nz : Q≠0) (sg r : ℝ)
    (node : ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ left : Fin 2→S,
      ∃ H : Matrix (Fin n) (Fin n) ℂ,
        let tab := nativePhysicalPair j metric e rowOp rowJet a right left
        let rate := nativePhysicalRatio j metric e rowOp rowJet a right left H
        r<sg*mixedStressCovector j a a (tenAt (prescribedStressDirection g x Q)) ∧
        finrank ℝ (mixedStressPencil j rowOp a).ker=2 ∧ NativePhysicalSampleAt j metric e rowOp rowJet a right left H ∧
        (phaseImaginaryWeight H).PosDef ∧ (phaseRowGram tab.1 tab.2).PosDef ∧
        Irrational rate ∧ OpenedScalarCorrection e a H tab.1 tab.2) :
    ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ actual : Fin 2→Old x,∃ H : Matrix (Fin n) (Fin n) ℂ,
      let angle := pullAt a
      let left := fun k => tenAt (actual k)
      let tab := originalOpenedPair j hx metric e rowOp rowJet a right actual
      let rate := nativePhysicalRatio j metric e rowOp rowJet a right left H
      r*Real.sqrt (stressMetricForm g x Q Q)<sg*originalPolarRow x angle angle Q ∧
      (∀ k (P : Old x),tenAt P∈rowOp.ker → originalPolarRow x angle (pullAt (right k)) P=0) ∧
      (∀ k,tenAt (actual k)∈rowOp.ker ∧
        ∀ v : StrongDual ℝ (TangentSpace IM x),originalPolarRow x angle v (actual k)=0) ∧
      finrank ℝ (mixedStressPencil j rowOp a).ker=2 ∧ NativePhysicalSampleAt j metric e rowOp rowJet a right left H ∧
      H.transpose=H ∧ H*tab.1=tab.2 ∧ (phaseImaginaryWeight H).PosDef ∧
      (phaseRowGram tab.1 tab.2).PosDef ∧ Irrational rate ∧ OpenedScalarCorrection e a H tab.1 tab.2 := by
  obtain ⟨a,b₁,L,H,floor,rank,atNode,imag,gram,irr,correct⟩ := node
  let actual := fun k => (tenAt).symm (L k)
  have back : (fun k => tenAt (actual k))=L := funext (fun k => (tenAt).apply_symm_apply (L k))
  obtain ⟨intrinsic,rightKernel,leftKernel,tabEq⟩ :=
    source_sample_original_signed_rows j hx g metric e rowOp rowJet a b₁ L H atNode Q nz sg r floor
  change nativePhysicalPair j metric e rowOp rowJet a b₁ L=originalOpenedPair j hx metric e rowOp rowJet a b₁ actual at tabEq
  refine ⟨a,b₁,actual,H,?_⟩
  dsimp only
  rw [back,←tabEq]
  exact ⟨intrinsic,rightKernel,leftKernel,rank,atNode,atNode.2.2.1,atNode.2.2.2.1,imag,gram,irr,correct⟩


section PhysicalNamedOutput
variable {h : ℕ}
local notation "OutAt" => CriticalEmbedding.E h

/-- Coordinates of the full metric transpose solution in the actual ordered
Euclidean row space. -/
def namedMixedStressRow (metric : S≃L[ℝ] StrongDual ℝ S) (C₁ : S→L[ℝ] OutAt)
    (a v : StrongDual ℝ Model) : Fin h→ℝ :=
  fun i => metricRowCoefficient metric C₁ (mixedStressCovector j a v)
    ((EuclideanSpace.basisFun (Fin h) ℝ) i)

theorem chartOutputCovector_coordinates (e : Fin h→ℝ) (i : Fin h) :
    chartOutputCovector e ((EuclideanSpace.basisFun (Fin h) ℝ) i)=e i := by
  simp [chartOutputCovector_apply,EuclideanSpace.basisFun_apply,PiLp.single_apply]

theorem namedMixedStressRow_covector (metric : S≃L[ℝ] StrongDual ℝ S) (C₁ : S→L[ℝ] OutAt)
    (a v : StrongDual ℝ Model) :
    chartOutputCovector (namedMixedStressRow j metric C₁ a v)=metricRowCoefficient metric C₁ (mixedStressCovector j a v) := by
  let basis := EuclideanSpace.basisFun (Fin h) ℝ
  apply ContinuousLinearMap.ext
  intro y
  have lin : (chartOutputCovector (namedMixedStressRow j metric C₁ a v)).toLinearMap=
      (metricRowCoefficient metric C₁ (mixedStressCovector j a v)).toLinearMap :=
    basis.toBasis.ext (fun i => chartOutputCovector_coordinates _ i)
  exact DFunLike.congr_fun lin y

/-- The all-tensor equation characterizes the entire tuple of named rows.
It is obtained from the two kernel tests and the actual invertible Gram, without
supplying a separate physical transpose solution. -/
theorem named_full_transpose_iff_of_gram
    (metric : S≃L[ℝ] StrongDual ℝ S)
    (C₁ : S→L[ℝ] OutAt) (inv : (metricRowGram metric C₁).IsInvertible) (a v : StrongDual ℝ Model)
    (null : mixedStressPencil j C₁ a v=0) (e : Fin h→ℝ) :
    (∀ Q : Old x,∑ i,e i*(C₁ (tenAt Q)) i=originalPolarRow x (pullAt a) (pullAt v) Q) ↔
      e=namedMixedStressRow j metric C₁ a v := by
  have row := original_sample_metric_row_eq_of_gram j hx metric C₁ inv a v null (chartOutputCovector e)
  simp only [chartOutputCovector_apply] at row
  rw [row]
  constructor
  · intro eq
    funext i
    have same := DFunLike.congr_fun eq ((EuclideanSpace.basisFun (Fin h) ℝ) i)
    simpa only [chartOutputCovector_coordinates,namedMixedStressRow] using same
  · rintro rfl
    exact namedMixedStressRow_covector j metric C₁ a v

/-- The original full-row interface uses the Gram furnished by positivity. -/
theorem named_full_transpose_iff
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S,s≠0 → 0<metric s s)
    (C₁ : S→L[ℝ] OutAt) (onto : Surjective C₁) (a v : StrongDual ℝ Model)
    (null : mixedStressPencil j C₁ a v=0) (e : Fin h→ℝ) :
    (∀ Q : Old x,∑ i,e i*(C₁ (tenAt Q)) i=originalPolarRow x (pullAt a) (pullAt v) Q) ↔
      e=namedMixedStressRow j metric C₁ a v := by
  exact named_full_transpose_iff_of_gram j hx metric C₁
    (metricRowGram_isInvertible metric positive C₁ onto) a v null e

/-- Real position and named velocity coefficients for every left tensor,
before either high-group or two-column complex assembly. -/
def namedOriginalJetTable {J : Type*} (coords : Basis (Fin n) ℝ Model)
    (rowJet : Model→L[ℝ] S→L[ℝ] OutAt) (v : StrongDual ℝ Model) (Q : J→Old x) (e : Fin h→ℝ) :
    Matrix (Fin n) J ℝ × Matrix (Fin n) J ℝ :=
  (fun i k => coords.coord i (tangAt (originalStressTangent x (Q k) (pullAt v))),
   fun i k => ∑ l,e l*(originalSampleJetAt j hx rowJet ((tangAt).symm (coords i)) (Q k)) l)

theorem fullShapeJetTableFor_named {J : Type*} (metric : S≃L[ℝ] StrongDual ℝ S)
    (coords : Basis (Fin n) ℝ Model) (C₁ : S→L[ℝ] OutAt) (D₁ : Model→L[ℝ] S→L[ℝ] OutAt)
    (a v : StrongDual ℝ Model) (Q : J→Old x) :
    fullShapeJetTableFor j metric coords (C₁,D₁) a v (fun i => tenAt (Q i)) =
      namedOriginalJetTable j hx coords D₁ v Q (namedMixedStressRow j metric C₁ a v) := by
  apply Prod.ext
  · funext i k
    exact originalChartTensorEquiv_position j hx coords (Q k) v i
  · funext i k
    let e := namedMixedStressRow j metric C₁ a v
    change metricRowCoefficient metric C₁ (mixedStressCovector j a v) (D₁ (coords i) (tenAt (Q k))) =
      ∑ l,e l*(D₁ (tangAt ((tangAt).symm (coords i))) (tenAt (Q k))) l
    rw [(tangAt).apply_symm_apply,←namedMixedStressRow_covector j metric C₁ a v,chartOutputCovector_apply]

/-- Both ordinary rows are bought from the current full shape, on every
original stress. The interpolation equation and the derivative table use the
same sampled node and the same full output, including off-kernel readings. -/
theorem actual_sample_named_transpose_of_physical
    (metric : S≃L[ℝ] StrongDual ℝ S)
    (coords : Basis (Fin n) ℝ Model) (C₁ : S→L[ℝ] OutAt)
    (D₁ : Model→L[ℝ] S→L[ℝ] OutAt) (a : StrongDual ℝ Model)
    (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S) (H : Matrix (Fin n) (Fin n) ℂ)
    (sample : NativePhysicalSampleAt j metric coords C₁ D₁ a right left H) :
    let actual := fun k => (tenAt).symm (left k)
    let e := fun k => namedMixedStressRow j metric C₁ a (right k)
    let t := fun k => namedOriginalJetTable j hx coords D₁ (right k) actual (e k)
    let pair := (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))
    (∀ k (P : Old x),∑ i,e k i*(C₁ (tenAt P)) i=
        originalPolarRow x (pullAt a) (pullAt (right k)) P) ∧
    (∀ k (f : Fin h→ℝ),(∀ P : Old x,∑ i,f i*(C₁ (tenAt P)) i=
        originalPolarRow x (pullAt a) (pullAt (right k)) P) → f=e k) ∧
    nativePhysicalPair j metric coords C₁ D₁ a right left=pair ∧
    H*pair.1=pair.2 := by
  intro actual e t pair
  have iffRow (k : Fin 2) := named_full_transpose_iff_of_gram j hx metric C₁ sample.gram_isInvertible a (right k) (sample.1 k)
  have sameLeft : (fun k => tenAt (actual k))=left := funext (fun k => (tenAt).apply_symm_apply (left k))
  have table (k : Fin 2) : fullShapeJetTable j metric coords (C₁,D₁) a (right k) left=t k := by
    have eq := fullShapeJetTableFor_named j hx metric coords C₁ D₁ a (right k) actual
    rw [sameLeft] at eq
    exact eq
  have pairEq : nativePhysicalPair j metric coords C₁ D₁ a right left=pair := by
    change (openedRightTable _,openedRightTable _)=_
    simp only [table,pair]
  refine ⟨fun k => (iffRow k (e k)).mpr rfl,fun k f => (iffRow k f).mp,pairEq,?_⟩
  rw [←pairEq]
  exact sample.2.2.2.1

/-- The earlier sample interface follows from its actual invertible Gram. -/
theorem actual_sample_named_transpose_of_sample
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S,s≠0 → 0<metric s s)
    (coords : Basis (Fin n) ℝ Model) (C₁ : S→L[ℝ] OutAt)
    (D₁ : Model→L[ℝ] S→L[ℝ] OutAt) (a : StrongDual ℝ Model)
    (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S) (H : Matrix (Fin n) (Fin n) ℂ)
    (sample : NativePhysicalSampleAt j metric coords C₁ D₁ a right left H) :
    let actual := fun k => (tenAt).symm (left k)
    let e := fun k => namedMixedStressRow j metric C₁ a (right k)
    let t := fun k => namedOriginalJetTable j hx coords D₁ (right k) actual (e k)
    let pair := (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))
    (∀ k (P : Old x),∑ i,e k i*(C₁ (tenAt P)) i=
        originalPolarRow x (pullAt a) (pullAt (right k)) P) ∧
    (∀ k (f : Fin h→ℝ),(∀ P : Old x,∑ i,f i*(C₁ (tenAt P)) i=
        originalPolarRow x (pullAt a) (pullAt (right k)) P) → f=e k) ∧
    nativePhysicalPair j metric coords C₁ D₁ a right left=pair ∧
    H*pair.1=pair.2 := by
  exact actual_sample_named_transpose_of_physical j hx metric coords C₁ D₁ a right left H sample

/-- Compatibility entry: the actual physical sample already supplies the row rank. -/
theorem actual_sample_named_transpose
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S,s≠0 → 0<metric s s)
    (coords : Basis (Fin n) ℝ Model) (C₁ : S→L[ℝ] OutAt) (onto : Surjective C₁)
    (D₁ : Model→L[ℝ] S→L[ℝ] OutAt) (a : StrongDual ℝ Model)
    (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S) (H : Matrix (Fin n) (Fin n) ℂ)
    (sample : NativePhysicalSampleAt j metric coords C₁ D₁ a right left H) :
    let actual := fun k => (tenAt).symm (left k)
    let e := fun k => namedMixedStressRow j metric C₁ a (right k)
    let t := fun k => namedOriginalJetTable j hx coords D₁ (right k) actual (e k)
    let pair := (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))
    (∀ k (P : Old x),∑ i,e k i*(C₁ (tenAt P)) i=
        originalPolarRow x (pullAt a) (pullAt (right k)) P) ∧
    (∀ k (f : Fin h→ℝ),(∀ P : Old x,∑ i,f i*(C₁ (tenAt P)) i=
        originalPolarRow x (pullAt a) (pullAt (right k)) P) → f=e k) ∧
    nativePhysicalPair j metric coords C₁ D₁ a right left=pair ∧
    H*pair.1=pair.2 := by
  exact actual_sample_named_transpose_of_sample j hx metric positive coords C₁ D₁ a right left H sample

/-- The two full-transpose equations and all 96 original material tensors
of one installed structured target. The actual target, charged Gram rank,
surjective normal block and three independent reading forms stay on the
input high group. -/
theorem installed_high_named_transpose
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S,s≠0 → 0<metric s s)
    (coords : Basis (Fin n) ℝ Model) (C₁ : S→L[ℝ] OutAt) (D₁ : Model→L[ℝ] S→L[ℝ] OutAt)
    (stress : Old x) (sg : ℝ) (success : InstalledCubicSuccess j metric coords C₁ D₁ (tenAt stress) sg) :
    ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ actual : Fin 96→Old x,
      let left := fun k => tenAt (actual k)
      let e := fun k => namedMixedStressRow j metric C₁ a (right k)
      let t := fun k => namedOriginalJetTable j hx coords D₁ (right k) actual (e k)
      let X₁ := columnsOfRealImag (t 0).1 (t 1).1
      let F₁ := columnsOfRealImag (t 0).2 (t 1).2
      let rawTables := fun k => fullShapeJetTableFor j metric coords (C₁,D₁) a (right k) left
      (∀ k (P : Old x),∑ i,e k i*(C₁ (tenAt P)) i=originalPolarRow x (pullAt a) (pullAt (right k)) P) ∧
      (∀ k (r₁ : Fin h→ℝ),(∀ P : Old x,∑ i,r₁ i*(C₁ (tenAt P)) i=
        originalPolarRow x (pullAt a) (pullAt (right k)) P) → r₁=e k) ∧
      (∀ k,rawTables k=t k) ∧
      pairStructuredReading (fun k => (rawTables k).1,fun k => (rawTables k).2)=
        cubicStructuredReading (fun ν σ => (t ν).1.transpose*(t σ).2) ∧
      0<sg*originalPolarRow x (pullAt a) (pullAt a) stress ∧ finrank ℝ (mixedStressPencil j C₁ a).ker=96 ∧
      Surjective C₁ ∧ (∀ k,mixedStressPencil j C₁ a (right k)=0) ∧
      (∀ k,left k∈C₁.ker ∧ ∀ v,mixedStressCovector j a v (left k)=0) ∧
      LinearIndependent ℝ right ∧ LinearIndependent ℝ actual ∧
      Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₁ a)).comp (mixedStressRieszPencil j C₁)) ∧
      9≤((phaseRowGram X₁ F₁).map Complex.re).rank ∧
      ∃ v : Fin 96→ℝ, LinearIndependent ℝ (fun k => physicalReadingForms X₁ F₁ k v) := by
  obtain ⟨a,right,source,full,rank,sign,rightNull,leftNull,rightInd,leftInd,normal,gram,read⟩ := success
  let actual := fun k => (tenAt).symm (source k)
  let e := fun k => namedMixedStressRow j metric C₁ a (right k)
  let t := fun k => namedOriginalJetTable j hx coords D₁ (right k) actual (e k)
  have left : (fun k => tenAt (actual k))=source := funext (fun k => (tenAt).apply_symm_apply (source k))
  have eq (k : Fin 2) : fullShapeJetTableFor j metric coords (C₁,D₁) a (right k) source=t k := by
    have h₁ := fullShapeJetTableFor_named j hx metric coords C₁ D₁ a (right k) actual
    rwa [left] at h₁
  have name (k : Fin 2) := named_full_transpose_iff j hx metric positive C₁ full a (right k) (rightNull k)
  have actualInd : LinearIndependent ℝ actual :=
    leftInd.map' (tenAt).symm.toLinearMap (LinearMap.ker_eq_bot.mpr (tenAt).symm.injective)
  refine ⟨a,right,actual,?_⟩
  intro left' e' t' X₁ F₁ rawTables
  have tt (k : Fin 2) : rawTables k=t' k := by
    change fullShapeJetTableFor j metric coords (C₁,D₁) a (right k) (fun i => tenAt (actual i))=t k
    rw [left]
    exact eq k
  refine ⟨fun k => (name k (e k)).mpr rfl,fun k f => (name k f).mp,tt,?_,?_,rank,full,
    rightNull,?_,rightInd,actualInd,normal,?_,?_⟩
  · rw [pairStructuredReading_prod]
    simp only [tt]
  · rwa [←originalChartTensorEquiv_mixed j hx stress a a]
  · intro k
    change tenAt ((tenAt).symm (source k))∈C₁.ker ∧
      ∀ v,mixedStressCovector j a v (tenAt ((tenAt).symm (source k)))=0
    simpa only [(tenAt).apply_symm_apply] using leftNull k
  · simpa only [X₁,F₁,eq] using gram
  · simpa only [X₁,F₁,eq] using read

/-- Every output covector is determined by its coefficients in the actual
named orthonormal basis. -/
theorem named_output_from_basis (r : StrongDual ℝ OutAt) :
    chartOutputCovector (fun i => r ((EuclideanSpace.basisFun (Fin h) ℝ) i))=r := by
  let basis := EuclideanSpace.basisFun (Fin h) ℝ
  have eq : (chartOutputCovector (fun i => r (basis i))).toLinearMap=r.toLinearMap :=
    basis.toBasis.ext (fun i => chartOutputCovector_coordinates _ i)
  exact ContinuousLinearMap.ext (fun y => DFunLike.congr_fun eq y)

/-- Named coordinates of the actual mean coefficient. The factor comes from
the real normal strain; forcing is any covector on the complete stress space. -/
def namedMeanRow (metric : S≃L[ℝ] StrongDual ℝ S) (row : S→L[ℝ] OutAt) (forcing : StrongDual ℝ S) :
    Fin h→ℝ :=
  fun i => ((-1/2 : ℝ) • metricRowCoefficient metric row forcing) ((EuclideanSpace.basisFun (Fin h) ℝ) i)

theorem original_named_mean_decomposition
    (metric : S≃L[ℝ] StrongDual ℝ S) (row : S→L[ℝ] OutAt) (forcing : StrongDual ℝ S) (A : Old x) :
    let Q := tenAt A
    let e := namedMeanRow metric row forcing
    forcing Q= -2*(∑ i,e i*(row Q) i)+forcing (metricKernelProjection metric row Q) := by
  intro Q e
  have rep := DFunLike.congr_fun (named_output_from_basis ((-1/2 : ℝ) • metricRowCoefficient metric row forcing))
    (row Q)
  change chartOutputCovector e (row Q)=((-1/2 : ℝ) • metricRowCoefficient metric row forcing) (row Q) at rep
  rw [chartOutputCovector_apply] at rep
  rw [rep]
  change forcing Q= -2*((-1/2 : ℝ)*forcing (metricRowRightInverse metric row (row Q)))+
    forcing (Q-metricRowRightInverse metric row (row Q))
  rw [map_sub]
  ring

/-- The full spatial jet of a calibrated kernel frame can be tested without
choosing a continuation of any of its vectors. Differentiating the weighted
kernel projection of the given chart supplies that continuation. -/
theorem original_named_projection_differential_of_gram
    (Ω : Set Model) (opened : IsOpen Ω) (met : Model→S≃L[ℝ] StrongDual ℝ S)
    (row : Model→S→L[ℝ] OutAt) (smoothMet : ContDiffOn ℝ 1 (fun z => (met z).toContinuousLinearMap) Ω)
    (smoothRow : ContDiffOn ℝ 1 row Ω)
    {y : Model} (inside : y∈Ω) (inv : (metricRowGram (met y) (row y)).IsInvertible)
    (a v : StrongDual ℝ Model) (u : Model) (Q : S) (null : Q∈(row y).ker) :
    let proj := fun z => metricKernelProjection (met z) (row z)
    let read := namedMixedStressRow j (met y) (row y) a v
    (-originalPolarRow x (pullAt a) (pullAt v) ((tenAt).symm (fderiv ℝ proj y u Q)))=
      ∑ l,read l*(fderiv ℝ row y u Q) l := by
  intro proj read
  have derivative := fderiv_metricKernelProjection_apply_of_mem_of_gram met row
    (smoothMet.contDiffAt (opened.mem_nhds inside)) (smoothRow.contDiffAt (opened.mem_nhds inside))
    inv u Q null
  have polar := originalChartTensorEquiv_mixed j hx ((tenAt).symm (fderiv ℝ proj y u Q)) a v
  rw [(tenAt).apply_symm_apply] at polar
  calc
    _ = -mixedStressCovector j a v (fderiv ℝ proj y u Q) := congrArg (fun w : ℝ => -w) polar.symm
    _ = metricRowCoefficient (met y) (row y) (mixedStressCovector j a v) (fderiv ℝ row y u Q) := by
      rw [show fderiv ℝ proj y u Q= -metricRowRightInverse (met y) (row y) (fderiv ℝ row y u Q)
        from derivative,map_neg,neg_neg]
      rfl
    _ = _ := by
      rw [←namedMixedStressRow_covector j (met y) (row y) a v,chartOutputCovector_apply]

/-- The full-domain interface implies the required pointwise Gram condition. -/
theorem original_named_projection_differential
    (Ω : Set Model) (opened : IsOpen Ω) (met : Model→S≃L[ℝ] StrongDual ℝ S)
    (row : Model→S→L[ℝ] OutAt) (smoothMet : ContDiffOn ℝ 1 (fun z => (met z).toContinuousLinearMap) Ω)
    (smoothRow : ContDiffOn ℝ 1 row Ω) (positive : ∀ z∈Ω,∀ Q:S,Q≠0 → 0<met z Q Q)
    (onto : ∀ z∈Ω,Surjective (row z)) {y : Model} (inside : y∈Ω)
    (a v : StrongDual ℝ Model) (u : Model) (Q : S) (null : Q∈(row y).ker) :
    let proj := fun z => metricKernelProjection (met z) (row z)
    let read := namedMixedStressRow j (met y) (row y) a v
    (-originalPolarRow x (pullAt a) (pullAt v) ((tenAt).symm (fderiv ℝ proj y u Q)))=
      ∑ l,read l*(fderiv ℝ row y u Q) l := by
  exact original_named_projection_differential_of_gram j hx Ω opened met row smoothMet smoothRow
    inside (metricRowGram_isInvertible (met y) (positive y inside) (row y) (onto y inside)) a v u Q null

/-- Read the same sampled node in a smooth normal mean chart. Its forcing
keeps its kernel component on every stress. Both mixed readers annihilate
that component, and the derivative of the true weighted kernel projection
gives every entry of the opened velocity table at this material point. -/
theorem original_normal_mean_sample_readings_from_physical
    (Ω : Set Model) (opened : IsOpen Ω) (met : Model→S≃L[ℝ] StrongDual ℝ S)
    (row : Model→S→L[ℝ] OutAt) (smoothMet : ContDiffOn ℝ 1 (fun z => (met z).toContinuousLinearMap) Ω)
    (smoothRow : ContDiffOn ℝ 1 row Ω)
    {y : Model} (inside : y∈Ω) (forcing : StrongDual ℝ S)
    (coords : Basis (Fin n) ℝ Model) (a : StrongDual ℝ Model)
    (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S) (H : Matrix (Fin n) (Fin n) ℂ)
    (physical : NativePhysicalSampleAt j (met y) coords (row y) (fderiv ℝ row y) a right left H) :
    let proj := fun z => metricKernelProjection (met z) (row z)
    let means := namedMeanRow (met y) (row y) forcing
    let actual := fun k => (tenAt).symm (left k)
    let e := fun k => namedMixedStressRow j (met y) (row y) a (right k)
    let t := fun k => namedOriginalJetTable j hx coords (fderiv ℝ row y) (right k) actual (e k)
    let pair := (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))
    (∀ A : Old x,let Q := tenAt A
      forcing Q= -2*(∑ i,means i*(row y Q) i)+forcing (proj y Q)) ∧
    (∀ k (A : Old x),originalPolarRow x (pullAt a) (pullAt (right k)) ((tenAt).symm (proj y (tenAt A)))=0) ∧
    (∀ k (f₁ : Fin h→ℝ),
      (∀ A : Old x,∑ i,f₁ i*(row y (tenAt A)) i=originalPolarRow x (pullAt a) (pullAt (right k)) A) ↔
        f₁=e k) ∧
    (∀ k i l,(t k).2 i l= -originalPolarRow x (pullAt a) (pullAt (right k))
      ((tenAt).symm (fderiv ℝ proj y (coords i) (left l)))) ∧
    nativePhysicalPair j (met y) coords (row y) (fderiv ℝ row y) a right left=pair ∧ H*pair.1=pair.2 := by
  intro proj means actual e t pair
  have inv : (metricRowGram (met y) (row y)).IsInvertible := physical.gram_isInvertible
  obtain ⟨_,_,pairEq,hess⟩ := actual_sample_named_transpose_of_physical j hx (met y)
    coords (row y) (fderiv ℝ row y) a right left H physical
  refine ⟨original_named_mean_decomposition j hx (met y) (row y) forcing,?_,?_,?_,pairEq,hess⟩
  · intro k A
    let Q := proj y (tenAt A)
    have null : Q∈(row y).ker :=
      metricKernelProjection_mem_of_gram (met y) (row y) inv (tenAt A)
    have killed := (mem_normedMixedStressPencil_ker_iff j (row y) a (right k)).mp (physical.1 k) Q null
    have polar := originalChartTensorEquiv_mixed j hx ((tenAt).symm Q) a (right k)
    rw [(tenAt).apply_symm_apply] at polar
    exact polar.symm.trans killed
  · intro k f₁
    exact named_full_transpose_iff_of_gram j hx (met y) (row y) inv
      a (right k) (physical.1 k) f₁
  · intro k i l
    change (∑ z,(e k z)*(fderiv ℝ row y (tangAt ((tangAt).symm (coords i))) (tenAt ((tenAt).symm (left l)))) z)=_
    rw [(tangAt).apply_symm_apply,(tenAt).apply_symm_apply]
    exact (original_named_projection_differential_of_gram j hx Ω opened met row smoothMet smoothRow
      inside inv a (right k) (coords i) (left l) (physical.2.1 l).1).symm


/-- The earlier physical interface needs no independent positivity proof. -/
theorem original_normal_mean_sample_readings_of_physical
    (Ω : Set Model) (opened : IsOpen Ω) (met : Model→S≃L[ℝ] StrongDual ℝ S)
    (row : Model→S→L[ℝ] OutAt) (smoothMet : ContDiffOn ℝ 1 (fun z => (met z).toContinuousLinearMap) Ω)
    (smoothRow : ContDiffOn ℝ 1 row Ω) (positive : ∀ z∈Ω,∀ Q:S,Q≠0 → 0<met z Q Q)
    {y : Model} (inside : y∈Ω) (forcing : StrongDual ℝ S)
    (coords : Basis (Fin n) ℝ Model) (a : StrongDual ℝ Model)
    (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S) (H : Matrix (Fin n) (Fin n) ℂ)
    (physical : NativePhysicalSampleAt j (met y) coords (row y) (fderiv ℝ row y) a right left H) :
    let proj := fun z => metricKernelProjection (met z) (row z)
    let means := namedMeanRow (met y) (row y) forcing
    let actual := fun k => (tenAt).symm (left k)
    let e := fun k => namedMixedStressRow j (met y) (row y) a (right k)
    let t := fun k => namedOriginalJetTable j hx coords (fderiv ℝ row y) (right k) actual (e k)
    let pair := (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))
    (∀ A : Old x,let Q := tenAt A
      forcing Q= -2*(∑ i,means i*(row y Q) i)+forcing (proj y Q)) ∧
    (∀ k (A : Old x),originalPolarRow x (pullAt a) (pullAt (right k)) ((tenAt).symm (proj y (tenAt A)))=0) ∧
    (∀ k (f₁ : Fin h→ℝ),
      (∀ A : Old x,∑ i,f₁ i*(row y (tenAt A)) i=originalPolarRow x (pullAt a) (pullAt (right k)) A) ↔
        f₁=e k) ∧
    (∀ k i l,(t k).2 i l= -originalPolarRow x (pullAt a) (pullAt (right k))
      ((tenAt).symm (fderiv ℝ proj y (coords i) (left l)))) ∧
    nativePhysicalPair j (met y) coords (row y) (fderiv ℝ row y) a right left=pair ∧ H*pair.1=pair.2 := by
  exact original_normal_mean_sample_readings_from_physical j hx Ω opened met row smoothMet smoothRow
    inside forcing coords a right left H physical


/-- Compatibility entry for charts carrying a full-domain row-rank certificate. -/
theorem original_normal_mean_sample_readings
    (Ω : Set Model) (opened : IsOpen Ω) (met : Model→S≃L[ℝ] StrongDual ℝ S)
    (row : Model→S→L[ℝ] OutAt) (smoothMet : ContDiffOn ℝ 1 (fun z => (met z).toContinuousLinearMap) Ω)
    (smoothRow : ContDiffOn ℝ 1 row Ω) (positive : ∀ z∈Ω,∀ Q:S,Q≠0 → 0<met z Q Q)
    (onto : ∀ z∈Ω,Surjective (row z)) {y : Model} (inside : y∈Ω) (forcing : StrongDual ℝ S)
    (coords : Basis (Fin n) ℝ Model) (a : StrongDual ℝ Model)
    (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S) (H : Matrix (Fin n) (Fin n) ℂ)
    (physical : NativePhysicalSampleAt j (met y) coords (row y) (fderiv ℝ row y) a right left H) :
    let proj := fun z => metricKernelProjection (met z) (row z)
    let means := namedMeanRow (met y) (row y) forcing
    let actual := fun k => (tenAt).symm (left k)
    let e := fun k => namedMixedStressRow j (met y) (row y) a (right k)
    let t := fun k => namedOriginalJetTable j hx coords (fderiv ℝ row y) (right k) actual (e k)
    let pair := (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))
    (∀ A : Old x,let Q := tenAt A
      forcing Q= -2*(∑ i,means i*(row y Q) i)+forcing (proj y Q)) ∧
    (∀ k (A : Old x),originalPolarRow x (pullAt a) (pullAt (right k)) ((tenAt).symm (proj y (tenAt A)))=0) ∧
    (∀ k (f₁ : Fin h→ℝ),
      (∀ A : Old x,∑ i,f₁ i*(row y (tenAt A)) i=originalPolarRow x (pullAt a) (pullAt (right k)) A) ↔
        f₁=e k) ∧
    (∀ k i l,(t k).2 i l= -originalPolarRow x (pullAt a) (pullAt (right k))
      ((tenAt).symm (fderiv ℝ proj y (coords i) (left l)))) ∧
    nativePhysicalPair j (met y) coords (row y) (fderiv ℝ row y) a right left=pair ∧ H*pair.1=pair.2 := by
  exact original_normal_mean_sample_readings_of_physical j hx Ω opened met row smoothMet smoothRow
    positive inside forcing coords a right left H physical


end PhysicalNamedOutput
end MeasuredMaterialNodes

section ElectedNamedTranspose

open CriticalEmbedding.ThirdBatch06
local notation:max "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a)
  ((P).within_support (materialRawDecode p,a) ha) imm
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation "TC" μ => (fun x => originalGaussianTangent b (μ x).1.1)
attribute [local instance] formAddGroup

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
  {μ : ChartSpace → UnitMark} {P : Patch ord radius B μ} {q : Parameter} {a : ChartSpace} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {onto : Surjective (Cmp P q a ha imm)}
  {τ : (Cmp P q a ha imm).ker} {plane : Submodule ℝ Cov} {pivot : Fin (finrank ℝ Cov)} {sign : ℝ}
  {F : RegularSignedGroupFamily (Forms P (S P q a)) (Cmp P q a ha imm) onto τ sign plane (Register P (S P q a))
    (originalMaterialPivot pivot) (P.cubicBeta (S P q a)) (P.cubicMask (S P q a)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)
local notation "Groups" => Fin (n/(17*96))
local notation "Mark" w:arg => sprayMark ord (μ (w).1.2)
local notation "At" w:arg => S P (w).1.1 (w).1.2
local notation "CmpAt" w:arg hx:arg => Cmp P (w).1.1 (w).1.2 hx imm
local notation:max "Target" L:arg => P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) (L).u (L).right (L).left


variable {b}
  {g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _)}



/-- For an actual elected room, the coordinates obtained by solving the full
transpose agree, row by row, with the original Gaussian reader. The four
contractions of the terminal target use these two named readers on all 96
original left tensors and this same complete derivative. -/
theorem MaterialKernelPatch.RawSignedProgram.terminal_group_named_transpose
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (within : w∈L.region)
    (hp : w.1∈P.rawSource) (group : Groups)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (gonto : Surjective (Hold (Mark w))) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r)) (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (j : H≃ₗ[ℝ] SymmetricSquare Model) (metric : H≃L[ℝ] StrongDual ℝ H)
    (positive : ∀ Q : H,Q≠0 → 0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model→L[ℝ] H→L[ℝ] CriticalEmbedding.E h) :
    let p := w.1.1
    let x := w.1.2
    let mark := μ x
    let cot := P.cotangentReindex (At w) (P.within_support (materialRawDecode p,x) hp)
    let change := cot.trans (originalChartCotangentEquiv chart)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord) radius B mark names frame p
    let shape := chartNamedShape j chart packet.toLinearMap
    let Q := fun i => P.gaussianLeftTensor b q a ha imm p x hp (L.left group w i)
    let angle := L.u group w
    let rights := L.right group w
    let e := fun k => P.gaussianNormalRead p x hp names frame angle (rights k)
    let t := fun k => namedOriginalJetTable j chart coords jet (change (rights k)) Q (e k)
    (∀ k,namedMixedStressRow j metric shape (change angle) (change (rights k))=e k) ∧
    (∀ k (f₁ : Fin h→ℝ),
      (∀ A : Old mark.1.1,∑ l,f₁ l*(packet A) l=originalPolarRow mark.1.1 (cot angle) (cot (rights k)) A) ↔
        f₁=e k) ∧
    L.terminalGroupTarget w hp group names frame j metric coords chart jet=
      cubicStructuredReading (fun ν σ => (t ν).1.transpose*(t σ).2) := by
  intro p x mark cot change packet shape Q angle rights e t
  obtain ⟨_,_,_,_,_,onto',members,_⟩ := L.physical w within
  have reads (k : Fin 2) :=
    P.gaussian_full_shape_tables b width spray p x hp imm onto' gonto names frame j metric positive chart
      angle (rights k) (members group k) Q coords jet
  have names_eq (k : Fin 2) :
      namedMixedStressRow j metric shape (change angle) (change (rights k))=e k := by
    funext l
    change metricRowCoefficient metric shape (mixedStressCovector j (change angle) (change (rights k)))
      ((EuclideanSpace.basisFun (Fin h) ℝ) l)=e k l
    rw [(reads k).2.1,chartOutputCovector_coordinates]
  have ontoShape : Surjective shape :=
    (P.gaussian_full_shape_pencil b width spray p x hp imm onto' gonto names frame j chart).1
  let E := (chart_tangent_equiv chart).choose
  have back (u : Cov) : (change u).comp E.toContinuousLinearMap=cot u := by
    ext v
    change cot u (E.symm (E v))=cot u v
    rw [E.symm_apply_apply]
  have on_original (A : Old mark.1.1) (i : Fin h) :
      shape (originalChartTensorEquiv j chart A) i=packet A i :=
    chartNamedShape_apply j chart packet.toLinearMap A i
  let left := fun i => originalChartTensorEquiv j chart (Q i)
  let tab := fun k => fullShapeJetTableFor j metric coords (shape,jet) (change angle) (change (rights k)) left
  have table (k : Fin 2) : tab k=t k := by
    have same := fullShapeJetTableFor_named j chart metric coords shape jet (change angle) (change (rights k)) Q
    rw [names_eq k] at same
    exact same
  refine ⟨names_eq,?_,?_⟩
  · intro k f₁
    have whole := named_full_transpose_iff j chart metric positive shape ontoShape (change angle)
      (change (rights k)) (reads k).1 f₁
    simpa only [back,on_original,names_eq] using whole
  · change pairStructuredReading (fun k => (tab k).1,fun k => (tab k).2)=_
    rw [pairStructuredReading_prod]
    simp only [table]

end ElectedNamedTranspose


#print axioms FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
#print axioms original_terminal_full_rank_at
#print axioms on_full_original_kernel_of_unit
#print axioms source_sample_original_signed_rows
#print axioms measured_signed_node_on_original_cone
#print axioms original_sample_metric_row_eq_of_gram
#print axioms original_sample_metric_row_eq
#print axioms MaterialKernelPatch.original_moving_ordinary_center_values
#print axioms MaterialKernelPatch.signed_material_time_of_reserve
#print axioms MaterialKernelPatch.RawSignedProgram.winning_original_material_time
#print axioms OriginalGaussianUnitAt.material_time
#print axioms MaterialKernelPatch.RawSignedProgram.terminal_contraction_apply
#print axioms MaterialKernelPatch.RawSignedProgram.compact_terminal_geometry
#print axioms MaterialKernelPatch.RawSignedProgram.product_fast_read
#print axioms MaterialKernelPatch.RawSignedProgram.material_time_of_gaussian_core
#print axioms FiniteGaussianReaderRooms.reached_material_time
#print axioms FiniteGaussianReaderRooms.with_chart_geometry
#print axioms finite_signed_chart_geometry
#print axioms BufferedGaussianProgram.with_preferred_chart_prices
#print axioms MaterialKernelPatch.RawSignedProgram.reached_contraction_error
#print axioms MaterialKernelPatch.RawSignedProgram.reached_structured_distance
#print axioms FiniteGaussianChartRooms.installed_reached_target
#print axioms OriginalPolarSeeds.installed_signed_targets
#print axioms nominalPacket_smooth
#print axioms nominalPacket_compact_jets
#print axioms completeObservationMap_norm_le_sqrt_two
#print axioms nominalPacket_frozen_output_jets
#print axioms nominalPacket_pulse_jet_eq
#print axioms nominalPacket_unrestricted_pulse_jets
#print axioms nominalPacket_complete_first_price
#print axioms nominalPacket_historical_jets
#print axioms nominalPacketDerivative_original
#print axioms MaterialKernelPatch.RawSignedProgram.nominal_core_installed
#print axioms MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
#print axioms FiniteGaussianChartRooms.nominal_weak_success_on_unit_core_of_patches
#print axioms FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields_of_menus
#print axioms FiniteGaussianChartRooms.nominal_unit_sampling_fields_of_menus
#print axioms FiniteGaussianChartRooms.nominal_weak_success_on_unit_core
#print axioms nominalUnitChartCore_compact
#print axioms FiniteGaussianChartRooms.nominal_unit_sampling_fields
#print axioms nominalPacket_on_closed_representative
#print axioms named_full_transpose_iff_of_gram
#print axioms named_full_transpose_iff
#print axioms original_named_mean_decomposition
#print axioms original_named_projection_differential_of_gram
#print axioms original_named_projection_differential
#print axioms original_normal_mean_sample_readings_from_physical
#print axioms original_normal_mean_sample_readings_of_physical
#print axioms original_normal_mean_sample_readings
#print axioms actual_sample_named_transpose_of_physical
#print axioms actual_sample_named_transpose_of_sample
#print axioms actual_sample_named_transpose
#print axioms installed_high_named_transpose
#print axioms MaterialKernelPatch.RawSignedProgram.terminal_group_named_transpose
#print axioms nominalUnitChartCore_contains_terminal
#print axioms completeMeanReaders_decompose
#print axioms fullDemandParts_exact_canonical
#print axioms fullDemandParts_exact
#print axioms fullMetricRow_transport
#print axioms fullMetricRow_output_change
#print axioms fullMetricRow_output_change_derivative
#print axioms fullDemandParts_transport_canonical
#print axioms fullDemandParts_transport
#print axioms fullDemandParts_transport_jets
#print axioms completeObservation_demand_transport
#print axioms fullDemandParts_weighted_canonical
#print axioms fullDemandParts_weighted
#print axioms exists_weighted_frozen_projection_price
#print axioms weighted_affine_output_row
#print axioms weighted_calibrated_row_of_measured_jet
#print axioms FullMeanReaderJetPrice.dilated_weighted_demand_parts_of_prices
#print axioms FullMeanReaderJetPrice.dilated_weighted_demand_parts
#print axioms original_terminal_dilated_demand_at
#print axioms original_terminal_weighted_demand_at
#print axioms FullMeanReaderJetPrice.spatial_demand_parts_of_prices
#print axioms FullMeanReaderJetPrice.spatial_demand_parts
#print axioms FullMeanReaderJetPrice.weighted_spatial_demand_parts_of_prices
#print axioms FullMeanReaderJetPrice.weighted_spatial_demand_parts
#print axioms FullMeanReaderJetPrice.fixed_demand
#print axioms FullMeanReaderJetPrice.spatial_of_prices
#print axioms FullMeanReaderJetPrice.spatial_of_surjective
#print axioms FullMeanReaderJetPrice.spatial
#print axioms FullMeanReaderJetPrice.spatial_normal_mean_of_prices
#print axioms FullMeanReaderJetPrice.spatial_normal_mean
#print axioms FullMeanReaderJetPrice.spatial_normal_position
#print axioms FullMeanReaderJetPrice.weighted_normal_position
#print axioms FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window
#print axioms FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all
#print axioms nominalUnitChartCore_has_fiber_at_source
#print axioms original_terminal_full_rank_at_of_bought
#print axioms original_terminal_mean_reader_jets_at_of_bought
#print axioms original_terminal_mean_reader_jets_at
#print axioms original_terminal_spatial_position_at
#print axioms nominalPacketShape_surjective_of_regular
#print axioms nominalPacketShape_surjective
#print axioms FiniteGaussianChartRooms.compact_nominal_complete_row_family_of_rotation
#print axioms FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery_of_rotation
#print axioms FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery_of_rotation
#print axioms FiniteGaussianChartRooms.compact_nominal_complete_row_family_of_regular
#print axioms FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery_of_regular
#print axioms FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery_of_regular
#print axioms FiniteGaussianChartRooms.compact_nominal_complete_row_family
#print axioms FiniteGaussianChartRooms.finite_nominal_metric_row_jet_window
#print axioms original_terminal_metric_row_jets_at
#print axioms nominalUnitChartCore_replace_stress
#print axioms nominalNativeOutputDimension
#print axioms FiniteGaussianChartRooms.finite_nominal_unit_kernel_recovery
#print axioms original_terminal_kernel_recovery_at_of_bought
#print axioms original_terminal_kernel_recovery_at
#print axioms FiniteGaussianChartRooms.original_terminal_kernel_recovery

#print axioms elected_terminal_packet_value_bound
#print axioms elected_original_atlas_terminal_price_before_history
#print axioms original_terminal_main_repriced
#print axioms exists_original_divided_terminal_price
#print axioms original_prefix_window_before_chart_grade
#print axioms original_prefix_window_curvature
#print axioms elected_original_frozen_positive_jet_prices_on_observations
#print axioms elected_original_frozen_positive_jet_prices
#print axioms exists_original_preterminal_history_price
#print axioms exists_preterminal_pulse_increment_price
#print axioms exists_preterminal_circle_increment_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
