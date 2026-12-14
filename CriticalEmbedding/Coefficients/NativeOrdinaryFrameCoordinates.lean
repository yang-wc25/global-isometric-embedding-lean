import CriticalEmbedding.Coefficients.NativeHeldTensorAgreement
import CriticalEmbedding.Coefficients.NativeAmbientPolarFamily
import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumData
import CriticalEmbedding.Coefficients.NativeElectedKernelPencil
import CriticalEmbedding.Coefficients.NativeMovingSignedAtlas
import CriticalEmbedding.SignedPencils.P03.PhysicalMarkedStressCharts

/-! Position and fast-covector entries on the moving ordinary sheet in a
material frame extending the chosen reference basis. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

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

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section ReadCoordinates
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg sit:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) sit)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))

local notation "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

local notation "ChartParam" => (Parameter × ChartSpace)
local notation "MarkCmp" c:arg hc:arg im:arg => AtCompression c.1 c.2 hc im
local notation "MarkTensor" c:arg hc:arg im:arg => P.nativeStressAtMark b c.1 c.2 hc im
local notation "MarkCot" c:arg hc:arg =>
  P.cotangentReindex (MarkAt c.1 c.2) (P.within_support (materialRawDecode (n := n) c.1,c.2) hc)
local notation "MarkForms" c:arg => Forms b P (MarkAt c.1 c.2)
local notation "MarkRiesz" c:arg h:arg im:arg => originalOpeningRiesz (MarkForms c) (MarkCmp c h im)
local notation "LeftSpace" c:arg h:arg im:arg => CubicKernelCoordinates (Module.Dual ℝ (MarkCmp c h im).ker)

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Unordered coefficients of the square of the chosen material basis vector. -/
def ordinaryBasisSquare (basis : Basis (Fin n) ℝ Model) (i : Fin n) : Primitives :=
  (physicalCoefficientTensorEquiv b).symm (symmetricSquareProduct Model (basis i) (basis i))

/-- The two halves of the symmetric contraction sum to a single basis vector. -/
theorem ordinaryBasisSquare_read (basis : Basis (Fin n) ℝ Model) (i : Fin n) (v : Cov) :
    materialPencilRead b (ordinaryBasisSquare b basis i) v (basis.coord i).toContinuousLinearMap =
      v (basis i) := by
  let η := (basis.coord i).toContinuousLinearMap
  have cov (l : Cov) : (modelCotangentBasis b).equivFun l=physicalCovectorCoordinates b l := by
    funext j
    exact modelCotangentBasis_apply b l j
  rw [materialPencilRead_eval,cov,cov]
  change materialStress n ((physicalCoefficientTensorEquiv b).symm _)
    (physicalCovectorCoordinates b v) (physicalCovectorCoordinates b η)=_
  rw [measured_coefficients_physical_pair]
  change v (contractionKernelQuotientMap η.toLinearMap (symmetricSquareProduct Model (basis i) (basis i)))=_
  have unit : η.toLinearMap (basis i)=1 := by simp [η]
  simp only [contractionKernelQuotientMap_product,map_smul,map_add,smul_eq_mul,unit]
  ring

/-- A single model basis yields an actual basis of the tangent at each supported material mark. -/
def MaterialKernelPatch.ordinaryMaterialBasis (basis : Basis (Fin n) ℝ Model)
    (x : ChartSpace) (hx : x∈P.support) : Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1) :=
  basis.map (chart_tangent_equiv (P.material_source x hx)).choose.symm.toLinearEquiv

theorem MaterialKernelPatch.ordinaryMaterialBasis_center (x : ChartSpace) (hx : x∈P.support)
    (atPoint : Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1)) :
    let frame := (chart_tangent_equiv (P.material_source x hx)).choose
    P.ordinaryMaterialBasis (atPoint.map frame.toLinearEquiv) x hx=atPoint := by
  intro frame
  ext i
  change frame.symm (frame (atPoint i))=atPoint i
  exact frame.symm_apply_apply _

/-- The speed probe in the material speed packet is the nominated physical tangent vector. -/
theorem MaterialKernelPatch.ordinaryBasisSquare_tangent
    (basis : Basis (Fin n) ℝ Model) (x : ChartSpace) (hx : x∈P.support) (i : Fin n) :
    let frame := (chart_tangent_equiv (P.material_source x hx)).choose
    let co := originalStressCoordinates b (P.material_source x hx)
    originalStressTangent (μ x).1.1 (co.symm (ordinaryBasisSquare b basis i))
      ((basis.coord i).toContinuousLinearMap.comp frame.toContinuousLinearMap) =
      P.ordinaryMaterialBasis basis x hx i := by
  intro frame co
  apply frame.injective
  apply b.equivFun.injective
  funext j
  let v := (b.coord j).toContinuousLinearMap
  let η := (basis.coord i).toContinuousLinearMap
  have read := P.gaussianPrimitivePolar b x hx (ordinaryBasisSquare b basis i) v η
  change v (frame (originalStressTangent (μ x).1.1 (co.symm (ordinaryBasisSquare b basis i))
    (η.comp frame.toContinuousLinearMap)))=v (frame (frame.symm (basis i)))
  rw [frame.apply_symm_apply]
  exact (originalStressTangent_read (μ x).1.1 (co.symm (ordinaryBasisSquare b basis i))
    (η.comp frame.toContinuousLinearMap) (v.comp frame.toContinuousLinearMap)).trans
    (read.symm.trans (ordinaryBasisSquare_read b basis i v))

theorem MaterialKernelPatch.ordinary_position_entry
    (basis : Basis (Fin n) ℝ Model) (x : ChartSpace) (hx : x∈P.support)
    (A : Primitives) (v : Cov) (i : Fin n) :
    let frame := (chart_tangent_equiv (P.material_source x hx)).choose
    let co := originalStressCoordinates b (P.material_source x hx)
    (P.ordinaryMaterialBasis basis x hx).coord i (originalStressTangent (μ x).1.1 (co.symm A)
      (v.comp frame.toContinuousLinearMap)) =
      materialPencilRead b A (basis.coord i).toContinuousLinearMap v := by
  intro frame co
  have read := P.gaussianPrimitivePolar b x hx A (basis.coord i).toContinuousLinearMap v
  change basis.repr (frame (originalStressTangent (μ x).1.1 (co.symm A)
    (v.comp frame.toContinuousLinearMap))) i=_
  exact (originalStressTangent_read (μ x).1.1 (co.symm A) (v.comp frame.toContinuousLinearMap)
    ((basis.coord i).toContinuousLinearMap.comp frame.toContinuousLinearMap)).trans read.symm

theorem MaterialKernelPatch.ordinary_fast_entry
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (basis : Basis (Fin n) ℝ Model) (p : ChartParam) (hp : p∈P.rawSource)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1)
    (A : Primitives) (u v : Cov) (i : Fin n) :
    let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
    let co := originalStressCoordinates b (P.material_source p.2 hs)
    let k := μ p.2
    let val := P.gaussianSpeedPacket b p (ordinaryBasisSquare b basis i) A (basis.coord i).toContinuousLinearMap
    physicalFastCovector «D» raw z sf d ds δ C code k.1.1 (co.symm A) k.2
      (materialMarkColumn (f := f) ord radius B k p.1) names normal
      (P.gaussianNormalRead p.1 p.2 hp names normal u v) (P.ordinaryMaterialBasis basis p.2 hs i) =
        P.gaussianAmbientReader p hp names normal u v val := by
  intro hs co k val
  let e := P.gaussianNormalRead p.1 p.2 hp names normal u v
  have read := P.gaussianSpeedPacket_contract b hf p hs (ordinaryBasisSquare b basis i) A
    (basis.coord i).toContinuousLinearMap names normal e
  rw [← P.ordinaryBasisSquare_tangent b basis p.2 hs i]
  let W : Nrm k.1.1 := ⟨val.2,P.gaussianSpeedPacket_normal b p _ _ _⟩
  have eq : physicalWeakReader (f := f) k.1.1 names normal e val.2 =
      weakNormalCovector names normal e W := by
    change physicalWeakReader (f := f) k.1.1 names normal e (W:Amb)=_
    rw [physicalWeakReader_on_normal]
  change _=paidNormalCovector names e val.1+physicalWeakReader (f := f) k.1.1 names normal e val.2
  rw [eq]
  exact read

/-- Moving rows as measured entries. A different unregulated tangent basis at
each new point is unnecessary; a freely specified reference basis is extended
before taking derivatives. The normal coordinates may vary arbitrarily. -/
def MaterialKernelPatch.ordinaryReadCoefficients
    (basis : Basis (Fin n) ℝ Model) («π» : T → ChartParam)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (y : T) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» y).2).1.1)
    (u v : T → Cov) (A : T → Primitives) (y : T) (i : Fin n) : ℝ×ℝ :=
  let η := (basis.coord i).toContinuousLinearMap
  (materialPencilRead b (A y) η (v y),
   P.gaussianAmbientFamily «π» names normal u v y
     (P.gaussianSpeedPacket b («π» y) (ordinaryBasisSquare b basis i) (A y) η))

theorem MaterialKernelPatch.ordinaryReadCoefficients_smoothAt
    (basis : Basis (Fin n) ℝ Model) («π» : T → ChartParam)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (y : T) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» y).2).1.1)
    (u v : T → Cov) (A : T → Primitives)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (y : T) (hπ : ContDiffAt ℝ ∞ «π» y) (hu : ContDiffAt ℝ ∞ u y) (hv : ContDiffAt ℝ ∞ v y)
    (hA : ContDiffAt ℝ ∞ A y)
    (physical : ∀ᶠ s in 𝓝 y,∃ hp : «π» s∈P.rawSource,
      Surjective (MarkCmp («π» s) hp imm) ∧ v s∈rightAt (MarkForms («π» s)) (MarkCmp («π» s) hp imm) (u s))
    (i : Fin n) : ContDiffAt ℝ ∞
      (fun s => P.ordinaryReadCoefficients b basis «π» names normal u v A s i) y := by
  let η := (basis.coord i).toContinuousLinearMap
  obtain ⟨hp,_,_⟩ := physical.self_of_nhds
  have speed := P.gaussianSpeedPacket_smoothAt b spray hf hflag hsite hinner «π»
    (fun _ => ordinaryBasisSquare b basis i) A (fun _ => η) y hp hπ contDiffAt_const hA contDiffAt_const
  have voltage := P.gaussianAmbientFamily_smoothAt b «π» names normal u v href width spray imm hf hflag
    hsite hinner hsol gonto y hπ hu hv physical
  exact ((((materialPencilRead b).contDiff.contDiffAt.comp y hA).clm_apply contDiffAt_const).clm_apply hv).prodMk
    (voltage.clm_apply speed)

theorem MaterialKernelPatch.ordinaryReadCoefficients_original
    (basis : Basis (Fin n) ℝ Model) («π» : T → ChartParam)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (y : T) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» y).2).1.1)
    (u v : T → Cov) (A : T → Primitives) (y : T) (hp : «π» y∈P.rawSource)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (i : Fin n) :
    let p := «π» y
    let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
    let coords := P.ordinaryMaterialBasis basis p.2 hs
    let co := originalStressCoordinates b (P.material_source p.2 hs)
    let frame := (chart_tangent_equiv (P.material_source p.2 hs)).choose
    let k := μ p.2
    let Q := co.symm (A y)
    let col := materialMarkColumn (f := f) ord radius B k p.1
    P.ordinaryReadCoefficients b basis «π» names normal u v A y i =
      (coords.coord i (originalStressTangent k.1.1 Q ((v y).comp frame.toContinuousLinearMap)),
       physicalFastCovector «D» raw z sf d ds δ C code k.1.1 Q k.2 col names (normal y)
         (P.gaussianNormalRead p.1 p.2 hp names (normal y) (u y) (v y)) (coords i)) := by
  intro p hs coords co frame k Q col
  apply Prod.ext
  · exact (P.ordinary_position_entry b basis p.2 hs (A y) (v y) i).symm
  · simp only [MaterialKernelPatch.ordinaryReadCoefficients,MaterialKernelPatch.gaussianAmbientFamily,dif_pos hp]
    exact (P.ordinary_fast_entry b hf basis p hp names (normal y) (A y) (u y) (v y) i).symm

open SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Matrix.Norms.Elementwise

local notation "ColumnPair" => ((Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ)
local notation "Enc" c:arg h:arg im:arg => cubicKernelCoordinatesEquiv (MarkCmp c h im).ker

/-- Recode the transported left tensor in the original primitive table. -/
def MaterialKernelPatch.ordinaryLeftPrimitive
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (p : ChartParam) (l : LeftSpace c hc imm) : Primitives :=
  P.gaussianLeftPrimitive b c.1 c.2 hc imm p ((Enc c hc imm) ((MarkRiesz c hc imm).symm l))

theorem MaterialKernelPatch.ordinaryLeftPrimitive_tensor
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (p : ChartParam) (hp : p∈P.rawSource) (l : LeftSpace c hc imm) :
    let co := originalStressCoordinates b (P.material_source p.2 (P.within_support _ hp))
    co.symm (P.ordinaryLeftPrimitive b c hc imm p l) =
      ((MarkTensor p hp imm) (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm
        ((MarkRiesz c hc imm).symm l))).val := by
  intro co
  let z := (MarkRiesz c hc imm).symm l
  let enc := Enc c hc imm
  let e := P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm
  have prim := P.gaussianLeftPrimitive_original b c.1 c.2 hc imm p hp (enc z)
  have read := P.gaussianLeftTensor_eq_heldTensor b c.1 c.2 hc imm p.1 p.2 hp (enc z)
  have held := P.heldTensor_eq_native_at_mark b p hp imm (e (enc.symm (enc z)))
  have agree := congrArg (fun w => ((MarkTensor p hp imm) (e w)).val) (enc.symm_apply_apply z)
  exact (congrArg co.symm prim).trans ((co.symm_apply_apply _).trans
    (read.trans (held.trans agree)))

private theorem ordinaryColumnExt {d : ℕ}
    (a b : Fin 2 → Matrix (Fin d) (Fin 2) ℝ)
    (h : ∀ ν i k, a ν i k = b ν i k) :
    physicalPairMap a = physicalPairMap b :=
  congrArg physicalPairMap (funext fun ν => Matrix.ext fun i k => h ν i k)

private theorem ordinaryColumnAt {d : ℕ}
    (a : Fin 2 → Matrix (Fin d) (Fin 2) ℝ) (ν : Fin 2) (i : Fin d) (k : Fin 2) :
    physicalPairMap a (Pi.single ν 1) i k = a ν i k :=
  congrArg (fun X => X i k) (physicalPairMap_single a ν)

/-- Both actual tables, linearly evaluated on the same two right coefficients. -/
def MaterialKernelPatch.ordinaryMaterialTables
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (basis : Basis (Fin n) ℝ Model) («π» : T → ChartParam)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (y : T) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» y).2).1.1)
    (u : T → Cov) (v : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm) (y : T) :
    ColumnPair×ColumnPair :=
  let entry (ν k : Fin 2) (i : Fin n) := P.ordinaryReadCoefficients b basis «π» names normal u (fun t => v t ν)
    (fun t => P.ordinaryLeftPrimitive b c hc imm («π» t) (l t k)) y i
  (physicalPairMap (fun ν i k => (entry ν k i).1),physicalPairMap (fun ν i k => (entry ν k i).2))

theorem MaterialKernelPatch.ordinaryMaterialTables_original
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (basis : Basis (Fin n) ℝ Model) («π» : T → ChartParam)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (y : T) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» y).2).1.1)
    (u : T → Cov) (v : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm)
    (y : T) (hp : «π» y∈P.rawSource) (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) :
    let p := «π» y
    let e := P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm
    let left := fun k => (MarkRiesz p hp imm) (e ((MarkRiesz c hc imm).symm (l y k)))
    let coords := P.ordinaryMaterialBasis basis p.2 (P.within_support _ hp)
    P.ordinaryMaterialTables b c hc imm basis «π» names normal u v l y=
      P.openedReadTables b p.1 p.2 hp imm names (normal y) coords (u y) (v y) left := by
  intro p e left coords
  have entry (ν k : Fin 2) (i : Fin n) :=
    P.ordinaryReadCoefficients_original b basis «π» names normal u (fun t => v t ν)
      (fun t => P.ordinaryLeftPrimitive b c hc imm («π» t) (l t k)) y hp hf i
  have tensor (k : Fin 2) : (originalStressCoordinates b (P.material_source p.2 (P.within_support _ hp))).symm
        (P.ordinaryLeftPrimitive b c hc imm p (l y k))=
      (P.intrinsicStressAtMark b p.1 p.2 hp imm ((MarkRiesz p hp imm).symm (left k))).val := by
    let Q := e ((MarkRiesz c hc imm).symm (l y k))
    have na := P.heldTensor_eq_native_at_mark b p hp imm Q
    have ir := P.nativeStressAtMark_eq_tensor b p.1 p.2 hp imm Q
    have back := congrArg (fun z => (P.intrinsicStressAtMark b p.1 p.2 hp imm z).val)
      ((MarkRiesz p hp imm).symm_apply_apply Q)
    exact (P.ordinaryLeftPrimitive_tensor b c hc imm p hp (l y k)).trans
      (na.symm.trans (ir.symm.trans back.symm))
  apply Prod.ext
  · apply ordinaryColumnExt
    intro ν i k
    let frame := (chart_tangent_equiv (P.material_source p.2 (P.within_support _ hp))).choose
    exact (congrArg Prod.fst (entry ν k i)).trans (congrArg
      (fun Q => coords.coord i (originalStressTangent (μ p.2).1.1 Q ((v y ν).comp frame.toContinuousLinearMap)))
      (tensor k))
  · apply ordinaryColumnExt
    intro ν i k
    let col := materialMarkColumn (f := f) ord radius B (μ p.2) p.1
    exact (congrArg Prod.snd (entry ν k i)).trans (congrArg
      (fun Q => physicalFastCovector «D» raw z sf d ds δ C code (μ p.2).1.1 Q (μ p.2).2 col names
        (normal y) (P.gaussianNormalRead p.1 p.2 hp names (normal y) (u y) (v y ν)) (coords i))
      (tensor k))

theorem MaterialKernelPatch.ordinaryMaterialTables_smoothAt
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (basis : Basis (Fin n) ℝ Model) («π» : T → ChartParam)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (y : T) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» y).2).1.1)
    (u : T → Cov) (v : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (y : T) (hp : «π» y∈P.rawSource) (hπ : ContDiffAt ℝ ∞ «π» y) (hu : ContDiffAt ℝ ∞ u y)
    (hv : ∀ ν,ContDiffAt ℝ ∞ (fun s => v s ν) y) (hl : ∀ k,ContDiffAt ℝ ∞ (fun s => l s k) y)
    (physical : ∀ᶠ s in 𝓝 y,∃ hs : «π» s∈P.rawSource,
      Surjective (MarkCmp («π» s) hs imm) ∧ ∀ ν,v s ν∈rightAt (MarkForms («π» s)) (MarkCmp («π» s) hs imm) (u s))
    (β : Fin 2 → ℝ) (i : Fin n) (k : Fin 2) :
    let tab := P.ordinaryMaterialTables b c hc imm basis «π» names normal u v l
    ContDiffAt ℝ ∞ (fun t => ((tab t).1 β i k,(tab t).2 β i k)) y := by
  intro tab
  let A (t : T) := P.ordinaryLeftPrimitive b c hc imm («π» t) (l t k)
  let enc := (MarkRiesz c hc imm).symm.trans (Enc c hc imm)
  have sA : ContDiffAt ℝ ∞ A y := P.gaussianLeftPrimitive_smoothAt b c.1 c.2 hc imm «π»
    (fun t => enc (l t k)) y hp hπ (enc.toContinuousLinearEquiv.contDiff.contDiffAt.comp y (hl k))
  let entry (ν : Fin 2) (t : T) := P.ordinaryReadCoefficients b basis «π» names normal u
    (fun s => v s ν) A t i
  have se (ν : Fin 2) : ContDiffAt ℝ ∞ (entry ν) y := by
    apply P.ordinaryReadCoefficients_smoothAt b basis «π» names normal u (fun s => v s ν) A href width
      spray imm hf hflag hsite hinner hsol gonto y hπ hu (hv ν) sA _ i
    filter_upwards [physical] with s hs
    obtain ⟨hz,onto,hr⟩ := hs
    exact ⟨hz,onto,hr ν⟩
  have spread : β=∑ ν,β ν • Pi.single ν (1:ℝ) := by
    funext j
    classical
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,eq_comm]
  have sx : ContDiffAt ℝ ∞ (fun t => ∑ ν,β ν*(entry ν t).1) y :=
    ContDiffAt.sum fun ν _ => contDiffAt_const.mul (se ν).fst
  have sv : ContDiffAt ℝ ∞ (fun t => ∑ ν,β ν*(entry ν t).2) y :=
    ContDiffAt.sum fun ν _ => contDiffAt_const.mul (se ν).snd
  have both (t : T) : ((tab t).1 β i k,(tab t).2 β i k)=
      (∑ ν,β ν*(entry ν t).1,∑ ν,β ν*(entry ν t).2) := by
    conv_lhs => rw [spread]
    simp only [tab,MaterialKernelPatch.ordinaryMaterialTables,map_sum,map_smul,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,entry,A]
    have expansion (cols : Fin 2 → Matrix (Fin n) (Fin 2) ℝ) :
        (∑ ν,β ν * physicalPairMap cols (Pi.single ν 1) i k) = ∑ ν,β ν * cols ν i k :=
      Finset.sum_congr rfl fun ν _ => congrArg (fun x => β ν * x) (ordinaryColumnAt cols ν i k)
    let data (ν : Fin 2) (i' : Fin n) (k' : Fin 2) :=
      P.ordinaryReadCoefficients b basis «π» names normal u (fun s => v s ν)
        (fun s => P.ordinaryLeftPrimitive b c hc imm («π» s) (l s k')) t i'
    exact Prod.ext (expansion (fun ν i' k' => (data ν i' k').1))
      (expansion (fun ν i' k' => (data ν i' k').2))
  exact (sx.prodMk sv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (both t))

/-- The open signed program pays the full-compression hypothesis at every
nearby raw and material mark. Keeping its stress coordinate fixed here incurs
no extra quantifier over an independently chosen material tuple. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_nearby_compression
    {q : Parameter} {a : ChartSpace} {ha : (q,a)∈P.rawSource}
    {imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)} {onto : Surjective (AtCompression q a ha imm)}
    {τ : (AtCompression q a ha imm).ker} {sign : ℝ} {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign plane
      (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n}
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : ChartParam×CubicKernelCoordinates (AtCompression q a ha imm).ker) (hw : w∈L.region) :
    ∀ᶠ p in 𝓝 w.1,∃ hp : p∈P.rawSource,Surjective (MarkCmp p hp imm) := by
  let insert (p : ChartParam) := (p,w.2)
  have cont : Continuous insert := continuous_id.prodMk continuous_const
  have atMark : insert w.1∈L.region := hw
  filter_upwards [cont.continuousAt.tendsto.eventually (L.opened.mem_nhds atMark)] with p hp
  have witness := L.physical (insert p) hp
  exact ⟨witness.choose,witness.choose_spec.2.2.2.2.1⟩

end ReadCoordinates

#print axioms ordinaryBasisSquare_read
#print axioms MaterialKernelPatch.ordinaryBasisSquare_tangent
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_nearby_compression

#print axioms MaterialKernelPatch.ordinaryReadCoefficients_original
#print axioms MaterialKernelPatch.ordinaryMaterialTables_original
#print axioms MaterialKernelPatch.ordinaryMaterialTables_smoothAt
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
