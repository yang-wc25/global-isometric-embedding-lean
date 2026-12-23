import CriticalEmbedding.Coefficients.NativeMaterialEnergyTransport
import CriticalEmbedding.Coefficients.NativeMaterialSpectralTime
import CriticalEmbedding.Coefficients.NativeOrdinaryReadCoordinates

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSectionVars false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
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
  SpectralRoomShared.relClosed SpectralRoomShared.sqNorm SpectralRoomShared.compactAngle
  SpectralRoomShared.oldNorm SpectralRoomShared.oldSpace SpectralRoomShared.oldFinite
  NewBatch05.realAngleChartedSpace SpectralRoomShared.sprayTorusChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

local notation "Nrm" => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Icc (0:ℝ) 1
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × Torus (n/20)
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "ChartSpace" => (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (CriticalEmbedding.E n →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

section PatchRoom
attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex MaterialKernelPatch.openedReadTables
  originalOpeningRiesz cubicKernelCoordinatesEquiv materialRawDecode
  originalPolarRow originalSquare Stress.referenceNormalSprayStressQuadratic
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

attribute [local instance] SpectralRoomShared.formAddGroup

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
  refine Exists.elim moving fun θ hθ => ?_
  have f₀ : θ (c,0) = 0 := hθ.1.self_of_nhds
  refine Exists.elim hθ.2.self_of_nhds fun h hx => ?_
  have h1 : piv.read (ξ + (θ (c,0) : Cov)) = 1 := hx.2.2.1
  have h2 : 0 < sign * originalSquare (I := IM) (μ c.2).1.1
      ((MarkCot c h) (ξ + (θ (c,0) : Cov)))
      ((MarkTensor c h imm) (P.varyingStressEquiv b c.1 c.2 hc c.1 c.2 h imm
        ((Enc c hc imm).symm ((Enc c hc imm) σ)))).val := hx.2.2.2.2
  rw [f₀, Submodule.coe_zero, add_zero] at h1 h2
  rw [LinearEquiv.symm_apply_apply, P.varyingStressEquiv_self] at h2
  exact ⟨h1, h2⟩

/-- Preserve the strict signed inequality for the actual stress represented
by arbitrary nearby coordinates in its own moving kernel. -/
theorem MaterialKernelPatch.ordinary_signed_square_near
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    {V : Type*} [TopologicalSpace V] (proj : V → ChartParam) (ξ : V → Cov) (σ : V → Sig c hc imm)
    (x : V) (hproj : proj x=c) (sproj : ContinuousAt proj x) (sξ : ContinuousAt ξ x) (sσ : ContinuousAt σ x)
    (sign : ℝ) (positive : 0<sign*originalSquare (I := IM) (μ c.2).1.1 ((MarkCot c hc) (ξ x))
      ((MarkTensor c hc imm) ((Enc c hc imm).symm (σ x))).val) :
    ∀ᶠ y : V in 𝓝 x,∃ h : proj y∈P.rawSource,
      let Q := P.varyingStressEquiv b c.1 c.2 hc (proj y).1 (proj y).2 h imm ((Enc c hc imm).symm (σ y))
      0<sign*originalSquare (I := IM) (μ (proj y).2).1.1 ((MarkCot (proj y) h) (ξ y))
        ((MarkTensor (proj y) h imm) Q).val := by
  obtain ⟨A,sA,_,read,_⟩ := P.fixed_value_direction_field b width spray c.1 c.2 hc imm hf hflag hsite
  let score (y : V) := sign*coefficientPair (MarkCmp c hc imm).ker (A (proj y) (ξ y) (ξ y)) (σ y)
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
  have inside : proj x∈P.rawSource := by rwa [hproj]
  have atX : 0<score x := by
    change 0<sign*coefficientPair (MarkCmp c hc imm).ker (A (proj x) (ξ x) (ξ x)) (σ x)
    rw [hproj]
    exact (spec c hc _ _).mpr (by simpa only [P.varyingStressEquiv_self] using positive)
  have op := (sA.continuousOn.continuousAt (P.raw_submersion.1.mem_nhds inside)).comp sproj
  have sc : ContinuousAt score x :=
    continuousAt_const.mul (((coefficientPair (MarkCmp c hc imm).ker).continuousAt.comp
      ((op.clm_apply sξ).clm_apply sξ)).clm_apply sσ)
  filter_upwards [sproj.eventually (P.raw_submersion.1.mem_nhds inside),sc.eventually (Ioi_mem_nhds atX)] with y hp pos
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
      (∀ᶠ s : ℝ in 𝓝 t,u (c,s)=ξ (opening,s) ∧ v (c,s)=r₀ (opening,s) ∧ l (c,s)=l₀ (opening,s) ∧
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
    (onto : ∀ᶠ p : ChartParam in 𝓝 c,∃ hp : p∈P.rawSource,Surjective (MarkCmp p hp imm))
    (reserve : let base (t : AngularTime) := P.openedReadTables b c.1 c.2 hc imm names (normal c.2) basis (ξ t) (r₀ t) (l₀ t)
      OriginalOpeningReserve (fun t => (base t).1) (fun t => (base t).2) β (fun t =>
        seedWhere t ∧ finrank ℝ (rightAt (MarkForms c) (MarkCmp c hc imm) (ξ t))=2 ∧
        P.originalMovingOrdinaryAt b c hc imm pivot (ξ t) σ sign ∧ P.originalMovingRows b c hc imm t ξ r₀ l₀) α) :
    P.OriginalSignedMaterialTime b c hc imm σ sign pivot basis names normal ξ r₀ l₀ β α seedWhere := by
  classical
  obtain ⟨p,L,t,R,slope,gap,low,upper,price,q,s₀,H₀,hp,pα,hL,lt,tr,Rα,hslope,_,_,_,_,_,_,hit,_,_,_,hOn,_⟩ := reserve
  let old (w : AngularTime) := P.openedReadTables b c.1 c.2 hc imm names (normal c.2) basis (ξ w) (r₀ w) (l₀ w)
  have center := hOn t ⟨lt.le,tr.le⟩
  let model := basis.map (chart_tangent_equiv (P.material_source c.2 (P.within_support _ hc))).choose.toLinearEquiv
  have hgerm := P.ordinary_moving_read_germ_with_frames b c hc imm (p,t) ξ r₀ l₀
    center.1.2.2.2 onto basis names normal href width spray hf hflag hsite hinner hsol gonto
  refine Exists.elim hgerm fun ua hua => Exists.elim hua fun va hva =>
    Exists.elim hva fun la hla => Exists.elim hla fun ta hta => ?_
  have fixed := hta.1
  have physical := hta.2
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
  have hSlice : Filter.Tendsto (fun s : ℝ => (p,s)) (𝓝 t) (𝓝 (p,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have atRef : ∀ᶠ s : ℝ in 𝓝 t,u (c,s)=ξ (p,s) ∧ v (c,s)=r₀ (p,s) ∧ l (c,s)=l₀ (p,s) ∧
        table (c,s)=old (p,s) :=
    hSlice.eventually fixed
  have contMap : ContinuousAt map' (base,t) := smap.continuous.continuousAt
  have atPoint := contMap.tendsto.eventually physical
  have joint : ∀ᶠ y : domain×ℝ in 𝓝 (base,t),ContDiffAt ℝ ∞ X y ∧ ContDiffAt ℝ ∞ F y := by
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
    (continuousAt_snd (p := (base,t))).tendsto.eventually (Icc_mem_nhds lt tr)
  have eligible : ∀ᶠ w : domain×ℝ in 𝓝 (base,t),good w := by
    filter_upwards [atPoint,signed,readPositive,inTime] with w hw hs hproj htime
    obtain ⟨hx,hrow,dim,hr,left,_⟩ := hw
    obtain ⟨_,hpos⟩ := hs
    exact ⟨hx,hrow,hproj,hpos,dim.trans (hOn w.2 htime).1.2.1,hr,left⟩
  let saved (s : ℝ) := rightChartColumns (physicalRightColumns (old (p,s)).1 β) (s₀ (p,s))
  let savedV (s : ℝ) := rightChartColumns (physicalRightColumns (old (p,s)).2 β) (s₀ (p,s))
  let seedZ (s : ℝ) := sqrtWeightedColumns (phaseImaginaryWeight (H₀ (p,s))) (saved s)
  let f₀ (s : ℝ) := spectralRatio (gramCross (seedZ s)) (gramDet (seedZ s))
  have timeMem : ∀ᶠ s : ℝ in 𝓝 t,s∈Icc L R := Icc_mem_nhds lt tr
  have trace (s : ℝ) (h : table (c,s)=old (p,s)) :
      rightChartColumns (X (base,s)) (s₀ (p,s))=saved s ∧
      rightChartColumns (F (base,s)) (s₀ (p,s))=savedV s := by
    change rightChartColumns (physicalRightColumns (table (c,s)).1 β) _=saved s ∧
      rightChartColumns (physicalRightColumns (table (c,s)).2 β) _=savedV s
    rw [h]; exact ⟨rfl,rfl⟩
  obtain ⟨root,H,_,room⟩ := original_phase_material_time_price X F (fun s => s₀ (p,s)) (fun s => H₀ (p,s)) base t
    good eligible joint (by
      filter_upwards [timeMem] with s hs
      exact ((hOn s hs).2.2.2.1.comp s (contDiffAt_const.prodMk contDiffAt_id)))
    center.2.2.2.2.1 (by
      filter_upwards [atRef,timeMem] with s hh hs
      have eq := trace s hh.2.2.2
      dsimp only
      rw [eq.1,eq.2]
      obtain ⟨_,_,_,_,_,_,_,compat,_,_,_,_,_,gpos,gEq,_⟩ := hOn s hs
      exact ⟨compat,gpos,gEq⟩) q lt tr hslope f₀ (fun s hs => (hOn s hs).2.1.le) hit (by
      filter_upwards [atRef] with s hh
      simpa only [f₀,seedZ,(trace s hh.2.2.2).1])
  exact ⟨p,L,t,R,q,u,v,l,table,root,H,hp,pα,hL,lt,tr,Rα,center.1.1,atRef,room⟩

section ElectedGroup

attribute [local instance 2500] ordinaryPhysicalCotangentNorm
  ordinaryPhysicalCotangentSpace ordinaryPhysicalCotangentFinite

variable {q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2)))
    (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
local notation "C₀" => AtCompression q a ha imm
local notation "Z" => (ChartParam×CubicKernelCoordinates (C₀).ker)
local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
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
      ∃ (ψ : AngularTime → ↥Tang) (r : AngularTime → Fin 2 → Cov) (l : AngularTime → Fin 2 → LeftSpace c hx imm)
        (d₂ : Fin 2 → ℝ), (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
        let chart := (originalAngularChart pivot u gauge).trans (MarkCot c hx).toContinuousLinearEquiv
        ∀ α : ℝ,0<α → P.OriginalSignedMaterialTime b c hx imm σ sign pivot (basis c.2) names normal
          (fun y => u+(ψ y:Cov)) r l ![Pi.single 0 (1:ℝ),d₂] α (fun y =>
            let x : pivot.read.ker := ⟨(ψ y:Cov),(ψ y).property.2⟩
            x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x) := by
  intro c u σ ordinary
  have hrow := L.original_row_reserve_of_winning_group w hw hx j width spray hflag hsite hf names normal basis schur good
  refine Exists.elim hrow fun gauge h1 => Exists.elim h1 fun U h2 =>
    Exists.elim h2.2.2 fun ψ h3 => Exists.elim h3 fun r h4 =>
      Exists.elim h4 fun l h5 => Exists.elim h5 fun d₂ h6 => ?_
  refine ⟨gauge,U,h2.1,h2.2.1,ψ,r,l,d₂,h6.1,?_⟩
  dsimp only
  intro α positive
  apply P.signed_material_time_of_reserve b c hx imm σ sign pivot (basis c.2) names normal
    (fun y => u+(ψ y:Cov)) r l ![Pi.single 0 (1:ℝ),d₂] α _ href width spray hf hflag hsite hinner hsol gonto
    (MaterialKernelPatch.RawSignedProgram.ordinary_nearby_compression (P := P) (b := b) L w hw)
  apply (h6.2 α positive).map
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
      ∃ (ψ : AngularTime → ↥Tang) (r : AngularTime → Fin 2 → Cov) (l : AngularTime → Fin 2 → LeftSpace c hx imm)
        (d₂ : Fin 2 → ℝ), (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
        let chart := (originalAngularChart pivot u gauge).trans (MarkCot c hx).toContinuousLinearEquiv
        ∀ α : ℝ,0<α → P.OriginalSignedMaterialTime b c hx imm σ sign pivot (originalGaussianTangent b (μ c.2).1.1) (completeOutputOrder «D».beforePulse (n-1))
          (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
          (fun y => u+(ψ y:Cov)) r l ![Pi.single 0 (1:ℝ),d₂] α (fun y =>
            let x : pivot.read.ker := ⟨(ψ y:Cov),(ψ y).property.2⟩
            x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x)

end ElectedGroup
end PatchRoom

section UnitMarkTime

open CriticalEmbedding.ThirdBatch06

variable {«D» raw z m ρ sf θ d ds ε δ C code}
attribute [local instance] SpectralRoomShared.formAddGroup
attribute [local instance 2500] ordinaryPhysicalCotangentNorm
  ordinaryPhysicalCotangentSpace ordinaryPhysicalCotangentFinite

local notation "sitePoint" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation "siteForms" P:arg p:arg a:arg => materialCubicHeld ((P).cubicOperator b (sitePoint P p a))
local notation "siteCmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (sitePoint P p a)
  ((P).within_support (materialRawDecode p,a) ha) imm
local notation "markedSpace" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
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
  refine Exists.elim success fun μ h1 => Exists.elim h1 fun P h2 =>
    Exists.elim h2 fun a h3 => Exists.elim h3 fun ha h4 =>
    Exists.elim h4 fun onto h5 => Exists.elim h5 fun τ h6 =>
    Exists.elim h6 fun plane h7 => Exists.elim h7 fun piv h8 =>
    Exists.elim h8.2 fun F h9 => Exists.elim h9 fun prog h10 =>
    Exists.elim h10 fun w hw => Exists.elim hw.2.2 fun j hj => ?_
  have dim := h8.1
  have mem := hw.1
  have hit := hw.2.1
  have schur := hj.1
  have rank := hj.2.2.1
  have ind := hj.2.2.2.1
  have rawAt : w.1.val.1=y.val.1 := congrArg (fun v : markedSpace radius B => v.val.1) hit
  refine ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,mem,hit,rawAt,j,?_⟩
  exact prog.winning_original_material_time (w.1.val,w.2) mem w.1.property j href width spray
    hf hflag hsite hinner hsol gonto (completeOutputOrder «D».beforePulse (n-1))
    (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
    (fun x => originalGaussianTangent b (μ x).1.1) schur ⟨rank,ind⟩

end UnitMarkTime



section BufferedCoreTime

open CriticalEmbedding.ThirdBatch06
local notation "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a)
  ((P).within_support (materialRawDecode p,a) ha) imm
local notation "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)
attribute [local instance] SpectralRoomShared.formAddGroup
attribute [local instance 2500] ordinaryPhysicalCotangentNorm
  ordinaryPhysicalCotangentSpace ordinaryPhysicalCotangentFinite

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
  {q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm).ker}
  {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))} {sign : ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2)))
    (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2))))
    (originalMaterialPivot pivot) (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)
local notation "Groups" => Fin (n/(17*96))
local notation "Mark" w:arg => sprayMark ord (μ (w).1.2)
local notation "At" w:arg => S P (w).1.1 (w).1.2
local notation "CmpAt" w:arg hx:arg => Cmp P (w).1.1 (w).1.2 hx imm
local notation "Target" L:arg => P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) (L).u (L).right (L).left


variable {b}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}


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
  have hcore := core w hw
  have ball := hcore.2.1
  have normal := hcore.2.2.1
  let pair := L.gaussianMatrices b P Names (NB imm μ) (TC μ) w j
  let X := columnsOfRealImag (pair.1 0) (pair.1 1)
  let V := columnsOfRealImag (pair.2 0) (pair.2 1)
  have target : (Target L) w j=physicalCubicTarget X V := by
    simp only [X,V,pair,MaterialKernelPatch.RawSignedProgram.gaussianMatrices,
      MaterialKernelPatch.continuedGaussianTarget,dif_pos hp,pairStructuredReading]
  have physical : physicalCubicTarget X V∈gaussianSuccessWindow v := by
    rw [←target]
    exact ball (Metric.mem_closedBall.mpr ((dist_self _).trans_le low))
  obtain ⟨rank,ind⟩ := (gaussianSuccessWindow_physical X V v).mp physical
  exact L.winning_original_material_time w (sub hw) hp j href width spray hf hflag hsite hinner
    hsol gonto Names (NB imm μ) (TC μ) normal ⟨rank,v,ind⟩

end BufferedCoreTime


section ReachedTime

open _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing SliceCoordinates NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.FiniteInstallationFamily
open Installation.TerminalMetricBudget hiding Scale
open CriticalEmbedding.ThirdBatch06
set_option warn.classDefReducibility false in
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype SpectralRoomShared.formAddGroup
attribute [local instance 2500] ordinaryPhysicalCotangentNorm
  ordinaryPhysicalCotangentSpace ordinaryPhysicalCotangentFinite
attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex MaterialKernelPatch.openedReadTables
  originalOpeningRiesz cubicKernelCoordinatesEquiv materialRawDecode
  originalPolarRow originalSquare Stress.referenceNormalSprayStressQuadratic
  MaterialKernelPatch.RawSignedProgram.originalTimeBracket
  MaterialKernelPatch.RawSignedProgram.gaussianCoreReadings
  MaterialKernelPatch.RawSignedProgram.gaussianJetBounds
  MaterialKernelPatch.movingStressMarkMap ElectedPricedJetReadAt

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "angles₀" s:arg x:arg => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x
variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "bound₄" => (fun i x => (fields.2.1 i x).2)
local notation "unit₄" => fields.2.2.2.2.1

local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin «D».beforePulse → Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let data₀ := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
  let graph₁ := Reference.referenceGraph u height h₀
  let cols₀ := actualGraphColumns data₀ f u height h₀ hi door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
  let st₀ := realize (n := n) data₀ cols₀ graph₁ radii slopes rp up
  ProjectionDoor (n := n) (st₀ j).F (st₀ (j+1)).F)
local notation "prior" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
local notation "ord₄" => (materialPulseInterval 4).2.1.le
variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "MovingMark" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) materialRad baseField
local notation "fullAt" j₀:arg b₀:arg c₀:arg pt₀:arg s₀:arg y₀:arg hy₀:arg P₀:arg A₀:arg L₀:arg => ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j₀ b₀ c₀ pt₀ s₀ y₀ hy₀ P₀ A₀ L₀
local notation "paidAt" j₀:arg b₀:arg c₀:arg pt₀:arg s₀:arg y₀:arg hy₀:arg e₀:arg k₀:arg => ElectedPricedJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j₀ b₀ c₀ pt₀ s₀ y₀ hy₀ e₀ k₀

local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ i.castSucc

local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*(data₁).pulsePhase x)
local notation "fullFrame" inv₀:arg point₀:arg => recipeTerminalFrame names data₁ fraction inv₀ point₀
  (fun y => carried (inv₀ (point₀ y))) pulseVector

local notation "time₁" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse₁ x))
local notation "electedField" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray (materialRawDecode parameter) time₁
local notation "chartFourier" π₀:arg => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray (materialRawDecode parameter) time₁ π₀
local notation "debit" => electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength
local notation "Par" => Parameter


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
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (center : Model) (s : Scale) (y : Model)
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
  have hpair :=
    FiniteGaussianReaderRooms.reached_pair («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (b:=b) (σ:=σ) (strength:=strength)
      (weight:=weight) (u:=u) (height:=height) (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi)
      (door:=door) (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes)
      (rp:=rp) (up:=up) (gap:=gap) (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      g imm old sign order r κ jets total hr menu j c center s y hy price valPrice framePrice
      hprice hval hframe full Y₀ unit rawEq physical
  refine Exists.elim hpair fun μ h1 => Exists.elim h1 fun P h2 =>
    Exists.elim h2 fun a₀ h3 => Exists.elim h3 fun ha₀ h4 =>
    Exists.elim h4 fun onto h5 => Exists.elim h5 fun τ₀ h6 =>
    Exists.elim h6 fun plane h7 => Exists.elim h7 fun pivot h8 =>
    Exists.elim h8.2 fun F h9 => Exists.elim h9 fun L h10 =>
    Exists.elim h10 fun i h11 => Exists.elim h11 fun v h12 =>
    Exists.elim h12 fun K h13 => Exists.elim h13 fun low h14 =>
    Exists.elim h14 fun high h15 => Exists.elim h15 fun w hw => ?_
  have dim := h8.1
  have lower := hw.1
  have upper := hw.2.1
  have compact := hw.2.2.1
  have sub := hw.2.2.2.1
  have core := hw.2.2.2.2.1
  have jetBounds := hw.2.2.2.2.2.1
  have within := hw.2.2.2.2.2.2.1
  have hit := hw.2.2.2.2.2.2.2.1
  have read := hw.2.2.2.2.2.2.2.2
  have allHeld (k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4)) :
      Surjective (Hold k) := ((geom.choose_spec.2.2.1 k).1).1.1
  have bracket := L.material_time_of_gaussian_core i core sub (positive.le.trans lower)
    (w.1.val,w.2) within w.1.property href (materialPulseInterval 4).2.1 spray
    hf hflag hsite hinner hsol allHeld
  exact ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,i,v,K,low,high,w,lower,upper,
    compact,sub,core,jetBounds,within,hit,bracket,read⟩


end ReachedTime


#print axioms compact_full_row_rank_radius
#print axioms FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
#print axioms original_terminal_full_rank_at
#print axioms on_full_original_kernel_of_unit
#print axioms source_sample_original_signed_rows
#print axioms measured_signed_node_on_original_cone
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
#print axioms nominalPacket_frozen_output_jets
#print axioms nominalPacket_pulse_jet_eq
#print axioms nominalPacket_unrestricted_pulse_jets
#print axioms nominalPacket_complete_first_price
#print axioms nominalPacket_historical_jets
#print axioms nominalPacketDerivative_original
#print axioms MaterialKernelPatch.RawSignedProgram.nominal_core_installed
#print axioms nominalUnitChartCore_compact
#print axioms FiniteGaussianChartRooms.nominal_unit_sampling_fields
#print axioms nominalPacket_on_closed_representative
#print axioms named_full_transpose_iff
#print axioms original_named_mean_decomposition
#print axioms original_named_projection_differential
#print axioms original_normal_mean_sample_readings
#print axioms actual_sample_named_transpose
#print axioms installed_high_named_transpose
#print axioms MaterialKernelPatch.RawSignedProgram.terminal_group_named_transpose
#print axioms nominalUnitChartCore_contains_terminal
#print axioms completeMeanReaders_decompose
#print axioms fullDemandParts_exact
#print axioms fullMetricRow_transport
#print axioms fullMetricRow_output_change
#print axioms fullMetricRow_output_change_derivative
#print axioms fullDemandParts_transport
#print axioms fullDemandParts_transport_jets
#print axioms completeObservation_demand_transport
#print axioms fullDemandParts_weighted
#print axioms exists_weighted_frozen_projection_price
#print axioms weighted_affine_output_row
#print axioms weighted_calibrated_row_of_measured_jet
#print axioms FullMeanReaderJetPrice.dilated_weighted_demand_parts
#print axioms original_terminal_dilated_demand_at
#print axioms original_terminal_weighted_demand_at
#print axioms FullMeanReaderJetPrice.spatial_demand_parts
#print axioms FullMeanReaderJetPrice.weighted_spatial_demand_parts
#print axioms FullMeanReaderJetPrice.fixed_demand
#print axioms FullMeanReaderJetPrice.spatial
#print axioms FullMeanReaderJetPrice.spatial_normal_mean
#print axioms FullMeanReaderJetPrice.spatial_normal_position
#print axioms FullMeanReaderJetPrice.weighted_normal_position
#print axioms compact_full_metric_and_mean_jets
#print axioms FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window
#print axioms original_terminal_mean_reader_jets_at
#print axioms original_terminal_spatial_position_at
#print axioms compact_full_metric_row_jets
#print axioms FiniteGaussianChartRooms.compact_nominal_complete_row_family
#print axioms FiniteGaussianChartRooms.finite_nominal_metric_row_jet_window
#print axioms original_terminal_metric_row_jets_at
#print axioms compact_kernel_sphere_approximation
#print axioms compact_energy_kernel_approximation
#print axioms nominalUnitChartCore_replace_stress
#print axioms nominalNativeOutputDimension
#print axioms FiniteGaussianChartRooms.finite_nominal_unit_kernel_recovery
#print axioms original_terminal_kernel_recovery_at
#print axioms FiniteGaussianChartRooms.original_terminal_kernel_recovery

#print axioms elected_terminal_packet_value_bound
#print axioms elected_original_atlas_terminal_price_before_history
#print axioms original_terminal_main_repriced
#print axioms exists_original_divided_terminal_price
#print axioms original_prefix_window_curvature
#print axioms elected_original_frozen_positive_jet_prices
#print axioms exists_original_preterminal_history_price
#print axioms exists_preterminal_pulse_increment_price
#print axioms exists_preterminal_circle_increment_price


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
