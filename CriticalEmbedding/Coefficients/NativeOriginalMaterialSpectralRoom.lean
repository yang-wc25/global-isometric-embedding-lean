import CriticalEmbedding.Coefficients.NativeMaterialSpectralTime
import CriticalEmbedding.Coefficients.NativeOrdinaryReadCoordinates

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

variable (b : Module.Basis (Fin n) ℝ Model) (D : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars D raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch D raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section Patch
variable {D raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr} {μ : ChartSpace → UnitMark}
variable (P : Patch ord radius B μ)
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
  obtain ⟨θ,fixed,near⟩ := moving
  have f₀ : θ (c,0)=0 := fixed.self_of_nhds
  obtain ⟨_,_,_,projective,_,positive⟩ := near.self_of_nhds
  constructor
  · simpa only [f₀,Submodule.coe_zero,add_zero] using projective
  · simpa only [f₀,Submodule.coe_zero,add_zero,LinearEquiv.symm_apply_apply,P.varyingStressEquiv_self] using positive

/-- Preserve the strict signed inequality for the actual stress represented
by arbitrary nearby coordinates in its own moving kernel. -/
theorem MaterialKernelPatch.ordinary_signed_square_near
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (width : lo<hi) (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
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
    (basis : Basis (Fin n) ℝ Model) {h r : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r))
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
    {h r : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r))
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
    {h r : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (ξ : AngularTime → Cov) (r₀ : AngularTime → Fin 2 → Cov) (l₀ : AngularTime → Fin 2 → LeftSpace c hc imm)
    (β : Fin 2 → Fin 2 → ℝ) (α : ℝ) (seedWhere : AngularTime → Prop)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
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
local notation "Z" => (ChartParam×CubicKernelCoordinates C₀.ker)
local notation "Tang" => plane⊓pivot.read.ker
variable {b P}

/-- From the already winning group on the original spray, obtain the
transverse material-stress bracket with its exact quadratic target. There
is one choice of the small positive opening and one actual Hessian on the
whole nearby family. -/
theorem MaterialKernelPatch.RawSignedProgram.winning_original_material_time
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource)
    (j : Fin (n/(17*96))) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    {h e : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin e))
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
    let σ := P.varyingStressEquiv b q a ha c.1 c.2 hx imm ((cubicKernelCoordinatesEquiv C₀.ker).symm w.2)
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

end ElectedGroup
end Patch

#print axioms MaterialKernelPatch.original_moving_ordinary_center_values
#print axioms MaterialKernelPatch.signed_material_time_of_reserve
#print axioms MaterialKernelPatch.RawSignedProgram.winning_original_material_time

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
