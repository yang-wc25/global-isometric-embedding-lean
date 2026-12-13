import CriticalEmbedding.Coefficients.NativeGaussianAmbientCoefficients
import CriticalEmbedding.Coefficients.NativeGaussianCenterDerivative
import CriticalEmbedding.Coefficients.NativeOriginalMovingRows
import CriticalEmbedding.SignedPencils.P03.PhysicalMarkedStressCharts

/-! Position and fast-covector entries on the moving ordinary sheet in a
material frame extending the chosen reference basis. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

section OrdinaryTableEntries

private theorem paired_read_tables_ext {ι : Type*}
    (left right : ((Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ) ×
      ((Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ))
    (agree : ∀ (ν k : Fin 2) (i : ι),
      (left.1 (Pi.single ν 1) i k,left.2 (Pi.single ν 1) i k) =
      (right.1 (Pi.single ν 1) i k,right.2 (Pi.single ν 1) i k)) :
    left = right := by
  apply Prod.ext
  · apply (Pi.basisFun ℝ (Fin 2)).ext
    intro ν
    rw [Pi.basisFun_apply]
    ext i k : 1
    have h := congrArg Prod.fst (agree ν k i)
    exact h
  · apply (Pi.basisFun ℝ (Fin 2)).ext
    intro ν
    rw [Pi.basisFun_apply]
    ext i k : 1
    have h := congrArg Prod.snd (agree ν k i)
    exact h

private theorem paired_read_tables_smooth {ι T : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (tab : T → ((Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ) ×
      ((Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ))
    (β : Fin 2 → ℝ) (i : ι) (k : Fin 2) (y : T)
    (se : ∀ ν : Fin 2, ContDiffAt ℝ ∞ (fun t =>
      ((tab t).1 (Pi.single ν 1) i k,(tab t).2 (Pi.single ν 1) i k)) y) :
    ContDiffAt ℝ ∞ (fun t => ((tab t).1 β i k,(tab t).2 β i k)) y := by
  have spread : β = ∑ ν, β ν • Pi.single ν (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  have sx : ContDiffAt ℝ ∞ (fun t => ∑ ν, β ν * (tab t).1 (Pi.single ν 1) i k) y :=
    ContDiffAt.sum fun ν _ => contDiffAt_const.mul (se ν).fst
  have sv : ContDiffAt ℝ ∞ (fun t => ∑ ν, β ν * (tab t).2 (Pi.single ν 1) i k) y :=
    ContDiffAt.sum fun ν _ => contDiffAt_const.mul (se ν).snd
  have both (t : T) : ((tab t).1 β i k,(tab t).2 β i k) =
      (∑ ν, β ν * (tab t).1 (Pi.single ν 1) i k,
       ∑ ν, β ν * (tab t).2 (Pi.single ν 1) i k) := by
    conv_lhs => rw [spread]
    simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact (sx.prodMk sv).congr_of_eventuallyEq (Filter.Eventually.of_forall both)

private theorem open_region_fixed_second {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {region : Set (X × Y)}
    {w : X × Y} (opened : IsOpen region) (hw : w ∈ region) :
    ∀ᶠ p in 𝓝 w.1, (p,w.2) ∈ region := by
  have cont : Continuous (fun p : X => (p,w.2)) := continuous_id.prodMk continuous_const
  exact (cont.tendsto w.1).eventually (opened.mem_nhds (show (w.1,w.2) ∈ region from hw))

end OrdinaryTableEntries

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

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance ordinaryFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite ordinaryFiberNorm

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

set_option quotPrecheck false
local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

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

set_option quotPrecheck true

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
set_option quotPrecheck false
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

local notation "ChartParam" => (Parameter × ChartSpace)
local notation:max "MarkCmp" c:arg hc:arg im:arg => AtCompression (c).1 (c).2 hc im
local notation:max "MarkTensor" c:arg hc:arg im:arg => P.nativeStressAtMark b (c).1 (c).2 hc im
local notation:max "MarkCot" c:arg hc:arg =>
  P.cotangentReindex (MarkAt (c).1 (c).2) (P.within_support (materialRawDecode (n := n) (c).1,(c).2) hc)
local notation:max "MarkForms" c:arg => Forms b P (MarkAt (c).1 (c).2)
local notation:max "MarkRiesz" c:arg h:arg im:arg => originalOpeningRiesz (MarkForms c) (MarkCmp c h im)
local notation:max "LeftSpace" c:arg h:arg im:arg => CubicKernelCoordinates (Module.Dual ℝ (MarkCmp c h im).ker)

set_option quotPrecheck true

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Unordered coefficients of the square of the chosen material basis vector. -/
def ordinaryBasisSquare (basis : Basis (Fin n) ℝ Model) (i : Fin n) : Primitives :=
  (physicalCoefficientTensorEquiv b).symm (symmetricSquareProduct Model (basis i) (basis i))

/-- The two halves of the symmetric contraction sum to a single basis vector. -/
theorem ordinaryBasisSquare_read (basis : Basis (Fin n) ℝ Model) (i : Fin n) (v : Cov) :
    materialPencilRead b (ordinaryBasisSquare b basis i) v (basis.coord i).toContinuousLinearMap =
      v (basis i) := by
  let η : Cov := (basis.coord i).toContinuousLinearMap
  have cov (l : Cov) : (modelCotangentBasis b).equivFun l = physicalCovectorCoordinates b l := by
    funext j
    exact modelCotangentBasis_apply b l j
  have unit : η.toLinearMap (basis i) = 1 := by
    change basis.repr (basis i) i = 1
    simp
  rw [materialPencilRead_eval,cov v,cov η]
  unfold ordinaryBasisSquare
  rw [measured_coefficients_physical_pair b _ v η]
  change v (contractionKernelQuotientMap η.toLinearMap (symmetricSquareProduct Model (basis i) (basis i)))=_
  rw [contractionKernelQuotientMap_product,unit]
  simp only [one_smul,map_smul,map_add,smul_eq_mul]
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

private theorem MaterialKernelPatch.ordinary_tangent_read
    (x : ChartSpace) (hx : x∈P.support) (A : Primitives) (u v : Cov) :
    let frame := (chart_tangent_equiv (P.material_source x hx)).choose
    let co := originalStressCoordinates b (P.material_source x hx)
    u (frame (originalStressTangent (μ x).1.1 (co.symm A) (v.comp frame.toContinuousLinearMap))) =
      materialPencilRead b A u v := by
  intro frame co
  exact (originalStressTangent_read (μ x).1.1 (co.symm A)
    (v.comp frame.toContinuousLinearMap) (u.comp frame.toContinuousLinearMap)).trans
      (P.gaussianPrimitivePolar b x hx A u v).symm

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
  change v (frame (originalStressTangent (μ x).1.1 (co.symm (ordinaryBasisSquare b basis i))
    (η.comp frame.toContinuousLinearMap)))=v (frame (frame.symm (basis i)))
  rw [frame.apply_symm_apply]
  exact (P.ordinary_tangent_read b x hx (ordinaryBasisSquare b basis i) v η).trans
    (ordinaryBasisSquare_read b basis i v)

theorem MaterialKernelPatch.ordinary_position_entry
    (basis : Basis (Fin n) ℝ Model) (x : ChartSpace) (hx : x∈P.support)
    (A : Primitives) (v : Cov) (i : Fin n) :
    let frame := (chart_tangent_equiv (P.material_source x hx)).choose
    let co := originalStressCoordinates b (P.material_source x hx)
    (P.ordinaryMaterialBasis basis x hx).coord i (originalStressTangent (μ x).1.1 (co.symm A)
      (v.comp frame.toContinuousLinearMap)) =
      materialPencilRead b A (basis.coord i).toContinuousLinearMap v := by
  intro frame co
  exact P.ordinary_tangent_read b x hx A (basis.coord i).toContinuousLinearMap v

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
  let frame := (chart_tangent_equiv (P.material_source p.2 hs)).choose
  let η := (basis.coord i).toContinuousLinearMap
  let Q := ordinaryBasisSquare b basis i
  let tangent := P.ordinaryMaterialBasis basis p.2 hs i
  have polar (ξ : Cov) : materialPencilRead b Q ξ η = (ξ.comp frame.toContinuousLinearMap) tangent := by
    change materialPencilRead b Q ξ η = ξ (frame (frame.symm (basis i)))
    rw [frame.apply_symm_apply]
    exact ordinaryBasisSquare_read b basis i ξ
  have read := P.gaussianSpeedPacket_contract_of_read b hf p hs Q A η tangent polar names normal e
  let W : Nrm k.1.1 := ⟨val.2,P.gaussianSpeedPacket_normal b p Q A η⟩
  change _ = paidNormalCovector names e val.1 +
    weakNormalCovector names normal e ((Nrm k.1.1).orthogonalProjectionOnto (W : Amb))
  rw [(Nrm k.1.1).orthogonalProjectionOnto_mem_subspace_eq_self W]
  exact read

/-- Moving rows as measured entries. A different unregulated tangent basis at
each new point is unnecessary; a freely specified reference basis is extended
before taking derivatives. The normal coordinates may vary arbitrarily. -/
def MaterialKernelPatch.ordinaryReadCoefficients
    (basis : Basis (Fin n) ℝ Model) (π : T → ChartParam)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (y : T) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ (π y).2).1.1)
    (u v : T → Cov) (A : T → Primitives) (y : T) (i : Fin n) : ℝ×ℝ :=
  let η := (basis.coord i).toContinuousLinearMap
  (materialPencilRead b (A y) η (v y),
   P.gaussianAmbientFamily π names normal u v y
     (P.gaussianSpeedPacket b (π y) (ordinaryBasisSquare b basis i) (A y) η))

theorem MaterialKernelPatch.ordinaryReadCoefficients_smoothAt
    (basis : Basis (Fin n) ℝ Model) (π : T → ChartParam)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (y : T) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ (π y).2).1.1)
    (u v : T → Cov) (A : T → Primitives)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (y : T) (hπ : ContDiffAt ℝ ∞ π y) (hu : ContDiffAt ℝ ∞ u y) (hv : ContDiffAt ℝ ∞ v y)
    (hA : ContDiffAt ℝ ∞ A y)
    (physical : ∀ᶠ s in 𝓝 y,∃ hp : π s∈P.rawSource,
      Surjective (MarkCmp (π s) hp imm) ∧ v s∈rightAt (MarkForms (π s)) (MarkCmp (π s) hp imm) (u s))
    (i : Fin n) : ContDiffAt ℝ ∞
      (fun s => P.ordinaryReadCoefficients b basis π names normal u v A s i) y := by
  let η := (basis.coord i).toContinuousLinearMap
  obtain ⟨hp,_,_⟩ := physical.self_of_nhds
  have speed := P.gaussianSpeedPacket_smoothAt b spray hf hflag hsite hinner π
    (fun _ => ordinaryBasisSquare b basis i) A (fun _ => η) y hp hπ contDiffAt_const hA contDiffAt_const
  have voltage := P.gaussianAmbientFamily_smoothAt b π names normal u v href width spray imm hf hflag
    hsite hinner hsol gonto y hπ hu hv physical
  let read : Primitives →L[ℝ] Cov →L[ℝ] ℝ := (materialPencilRead b).flip η
  have position := (read.contDiff.contDiffAt.comp y hA).clm_apply hv
  exact position.prodMk (voltage.clm_apply speed)

theorem MaterialKernelPatch.ordinaryReadCoefficients_original
    (basis : Basis (Fin n) ℝ Model) (π : T → ChartParam)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (y : T) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ (π y).2).1.1)
    (u v : T → Cov) (A : T → Primitives) (y : T) (hp : π y∈P.rawSource)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (i : Fin n) :
    let p := π y
    let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
    let coords := P.ordinaryMaterialBasis basis p.2 hs
    let co := originalStressCoordinates b (P.material_source p.2 hs)
    let frame := (chart_tangent_equiv (P.material_source p.2 hs)).choose
    let k := μ p.2
    let Q := co.symm (A y)
    let col := materialMarkColumn (f := f) ord radius B k p.1
    P.ordinaryReadCoefficients b basis π names normal u v A y i =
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

set_option quotPrecheck false
local notation "ColumnPair" => ((Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ)
local notation:max "Enc" c:arg h:arg im:arg => cubicKernelCoordinatesEquiv (MarkCmp c h im).ker

set_option quotPrecheck true

/-- Recode the transported left tensor in the original primitive table. -/
def MaterialKernelPatch.ordinaryLeftPrimitive
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (p : ChartParam) (l : LeftSpace c hc imm) : Primitives :=
  P.gaussianLeftPrimitive b c.1 c.2 hc imm p ((Enc c hc imm) ((MarkRiesz c hc imm).symm l))

theorem MaterialKernelPatch.ordinaryLeftPrimitive_tensor
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (p : ChartParam) (hp : p∈P.rawSource) (l : LeftSpace c hc imm) :
    let co := originalStressCoordinates b (P.material_source p.2 (P.within_support (materialRawDecode (n := n) p.1,p.2) hp))
    co.symm (P.ordinaryLeftPrimitive b c hc imm p l) =
      ((MarkTensor p hp imm) (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm
        ((MarkRiesz c hc imm).symm l))).val := by
  intro co
  let Q := (MarkRiesz c hc imm).symm l
  let enc := Enc c hc imm
  let move := P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm
  let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
  have first := P.gaussianLeftPrimitive_original b c.1 c.2 hc imm p hp (enc Q)
  refine (congrArg co.symm first).trans ((co.symm_apply_apply _).trans ?_)
  refine (P.gaussianLeftTensor_eq_heldTensor b c.1 c.2 hc imm p.1 p.2 hp (enc Q)).trans ?_
  have same := congrArg (fun R : (MarkCmp c hc imm).ker =>
    P.heldTensor b (MarkAt p.1 p.2) hs (move R).val) (enc.symm_apply_apply Q)
  exact same.trans (P.ordinary_native_tensor b p.1 p.2 hp imm (move Q)).symm

/-- Both actual tables, linearly evaluated on the same two right coefficients. -/
def MaterialKernelPatch.ordinaryMaterialTables
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (basis : Basis (Fin n) ℝ Model) (π : T → ChartParam)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (y : T) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ (π y).2).1.1)
    (u : T → Cov) (v : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm) (y : T) :
    ColumnPair×ColumnPair :=
  let entry (ν k : Fin 2) (i : Fin n) := P.ordinaryReadCoefficients b basis π names normal u (fun t => v t ν)
    (fun t => P.ordinaryLeftPrimitive b c hc imm (π t) (l t k)) y i
  (physicalPairMap (fun ν i k => (entry ν k i).1),physicalPairMap (fun ν i k => (entry ν k i).2))

theorem MaterialKernelPatch.ordinaryMaterialTables_original
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (basis : Basis (Fin n) ℝ Model) (π : T → ChartParam)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (y : T) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ (π y).2).1.1)
    (u : T → Cov) (v : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm)
    (y : T) (hp : π y∈P.rawSource) (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) :
    let p := π y
    let e := P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 hp imm
    let left := fun k => (MarkRiesz p hp imm) (e ((MarkRiesz c hc imm).symm (l y k)))
    let coords := P.ordinaryMaterialBasis basis p.2 (P.within_support (materialRawDecode (n := n) p.1,p.2) hp)
    P.ordinaryMaterialTables b c hc imm basis π names normal u v l y=
      P.openedReadTables b p.1 p.2 hp imm names (normal y) coords (u y) (v y) left := by
  intro p e left coords
  have entry (ν k : Fin 2) (i : Fin n) :=
    P.ordinaryReadCoefficients_original b basis π names normal u (fun t => v t ν)
      (fun t => P.ordinaryLeftPrimitive b c hc imm (π t) (l t k)) y hp hf i
  have tensor (k : Fin 2) : (originalStressCoordinates b (P.material_source p.2 (P.within_support (materialRawDecode (n := n) p.1,p.2) hp))).symm
        (P.ordinaryLeftPrimitive b c hc imm p (l y k))=
      ((MarkTensor p hp imm) ((MarkRiesz p hp imm).symm (left k))).val := by
    rw [show (MarkRiesz p hp imm).symm (left k)=e ((MarkRiesz c hc imm).symm (l y k)) from
      (MarkRiesz p hp imm).symm_apply_apply _]
    exact P.ordinaryLeftPrimitive_tensor b c hc imm p hp (l y k)
  refine paired_read_tables_ext _ _ ?_
  intro ν k i
  let read := fun Q : VectorBundleCore.Fiber (stressBundleCore IM M) (μ p.2).1.1 =>
    (coords.coord i (originalStressTangent (μ p.2).1.1 Q ((MarkCot p hp) (v y ν))),
      physicalFastCovector «D» raw z sf d ds δ C code (μ p.2).1.1 Q (μ p.2).2
        (materialMarkColumn (f := f) ord radius B (μ p.2) p.1) names (normal y)
        (P.gaussianNormalRead p.1 p.2 hp names (normal y) (u y) (v y ν)) (coords i))
  simp only [MaterialKernelPatch.ordinaryMaterialTables,MaterialKernelPatch.openedReadTables,
    physicalPairMap_single]
  exact (entry ν k i).trans (congrArg read (tensor k))

theorem MaterialKernelPatch.ordinaryMaterialTables_smoothAt
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (basis : Basis (Fin n) ℝ Model) (π : T → ChartParam)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (y : T) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ (π y).2).1.1)
    (u : T → Cov) (v : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (y : T) (hp : π y∈P.rawSource) (hπ : ContDiffAt ℝ ∞ π y) (hu : ContDiffAt ℝ ∞ u y)
    (hv : ∀ ν,ContDiffAt ℝ ∞ (fun s => v s ν) y) (hl : ∀ k,ContDiffAt ℝ ∞ (fun s => l s k) y)
    (physical : ∀ᶠ s in 𝓝 y,∃ hs : π s∈P.rawSource,
      Surjective (MarkCmp (π s) hs imm) ∧ ∀ ν,v s ν∈rightAt (MarkForms (π s)) (MarkCmp (π s) hs imm) (u s))
    (β : Fin 2 → ℝ) (i : Fin n) (k : Fin 2) :
    let tab := P.ordinaryMaterialTables b c hc imm basis π names normal u v l
    ContDiffAt ℝ ∞ (fun t => ((tab t).1 β i k,(tab t).2 β i k)) y := by
  intro tab
  let A (t : T) := P.ordinaryLeftPrimitive b c hc imm (π t) (l t k)
  let enc := (MarkRiesz c hc imm).symm.trans (Enc c hc imm)
  have sA : ContDiffAt ℝ ∞ A y := P.gaussianLeftPrimitive_smoothAt b c.1 c.2 hc imm π
    (fun t => enc (l t k)) y hp hπ (enc.toContinuousLinearEquiv.contDiff.contDiffAt.comp y (hl k))
  let entry (ν : Fin 2) (t : T) := P.ordinaryReadCoefficients b basis π names normal u
    (fun s => v s ν) A t i
  have se (ν : Fin 2) : ContDiffAt ℝ ∞ (entry ν) y := by
    refine P.ordinaryReadCoefficients_smoothAt b basis π names normal u (fun s => v s ν) A href width
      spray imm hf hflag hsite hinner hsol gonto y hπ hu (hv ν) sA ?_ i
    filter_upwards [physical] with s hs
    obtain ⟨hz,onto,hr⟩ := hs
    exact ⟨hz,onto,hr ν⟩
  refine paired_read_tables_smooth tab β i k y ?_
  intro ν
  simpa only [tab,MaterialKernelPatch.ordinaryMaterialTables,physicalPairMap_single,entry,A] using se ν

/-- Extend the two original position and fast-covector matrices through the
entire reference time germ. The original mark can appoint its own tangent
basis. The full compression is required onto on the already elected raw patch. -/
theorem MaterialKernelPatch.ordinary_moving_read_germ_with_frames
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (time : T) (ξ : T → Cov) (r₀ : T → Fin 2 → Cov) (l₀ : T → Fin 2 → LeftSpace c hc imm)
    (moving : P.originalMovingRows b c hc imm time ξ r₀ l₀)
    (onto : ∀ᶠ p in 𝓝 c,∃ hp : p∈P.rawSource,Surjective (MarkCmp p hp imm))
    (basis : Basis (Fin n) ℝ (TangentSpace IM (μ c.2).1.1))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k)) :
    let model := basis.map (chart_tangent_equiv (P.material_source c.2 (P.within_support (materialRawDecode (n := n) c.1,c.2) hc))).choose.toLinearEquiv
    ∃ (u : ChartParam×T → Cov) (v : ChartParam×T → Fin 2 → Cov)
      (l : ChartParam×T → Fin 2 → LeftSpace c hc imm) (tab : ChartParam×T → ColumnPair×ColumnPair),
      (∀ᶠ t in 𝓝 time,u (c,t)=ξ t ∧ v (c,t)=r₀ t ∧ l (c,t)=l₀ t ∧
        tab (c,t)=P.openedReadTables b c.1 c.2 hc imm names (normal c.2) basis (ξ t) (r₀ t) (l₀ t)) ∧
      ∀ᶠ y in 𝓝 (c,time),∃ hp : y.1∈P.rawSource,
        let e := P.varyingStressEquiv b c.1 c.2 hc y.1.1 y.1.2 hp imm
        let left := fun i => (MarkRiesz y.1 hp imm) (e ((MarkRiesz c hc imm).symm (l y i)))
        let coords := P.ordinaryMaterialBasis model y.1.2 (P.within_support (materialRawDecode (n := n) y.1.1,y.1.2) hp)
        let ker := rightAt (MarkForms y.1) (MarkCmp y.1 hp imm) (u y)
        tab y=P.openedReadTables b y.1.1 y.1.2 hp imm names (normal y.1.2) coords (u y) (v y) left ∧
        finrank ℝ ker=finrank ℝ (rightAt (MarkForms c) (MarkCmp c hc imm) (ξ y.2)) ∧
        (∀ i,v y i∈ker) ∧
        (∀ i η,originalPolarRow (n := n) (M := M) (μ y.1.2).1.1 ((MarkCot y.1 hp) (u y)) η
          ((MarkTensor y.1 hp imm) (e ((MarkRiesz c hc imm).symm (l y i)))).val=0) ∧
        ContDiffAt ℝ ∞ u y ∧ (∀ ν,ContDiffAt ℝ ∞ (fun z => v z ν) y) ∧
        (∀ j,ContDiffAt ℝ ∞ (fun z => l z j) y) ∧
        ∀ β i k,ContDiffAt ℝ ∞ (fun w => ((tab w).1 β i k,(tab w).2 β i k)) y := by
  intro model
  obtain ⟨u,v,l,fixed,«near»⟩ := moving
  let tab := P.ordinaryMaterialTables b c hc imm model (Prod.fst : ChartParam×T → ChartParam)
    names (fun y => normal y.1.2) u v l
  have identity (y : ChartParam×T) (hp : y.1∈P.rawSource) :=
    P.ordinaryMaterialTables_original b c hc imm model Prod.fst names (fun y : ChartParam×T => normal y.1.2)
      u v l y hp hf
  refine ⟨u,v,l,tab,?_,?_⟩
  · filter_upwards [fixed] with t ht
    refine ⟨ht.1,ht.2.1,ht.2.2,?_⟩
    have eq := identity (c,t) hc
    refine eq.trans ?_
    simp only [model,P.ordinaryMaterialBasis_center,P.varyingStressEquiv_self,
      LinearEquiv.apply_symm_apply,ht.1,ht.2.1,ht.2.2]
  · have bought : ∀ᶠ y : (ChartParam×T) in 𝓝 (c,time),∃ h : y.1∈P.rawSource,Surjective (MarkCmp y.1 h imm) :=
      continuousAt_fst.tendsto.eventually onto
    have membership : ∀ᶠ y in 𝓝 (c,time),∃ h : y.1∈P.rawSource,Surjective (MarkCmp y.1 h imm) ∧
        ∀ i,v y i∈rightAt (MarkForms y.1) (MarkCmp y.1 h imm) (u y) := by
      filter_upwards [«near»,bought] with y props got
      obtain ⟨hp,_,_,_,_,right,_,_⟩ := props
      exact ⟨hp,got.choose_spec,right⟩
    filter_upwards [«near»,eventually_eventually_nhds.mpr membership] with y props whole
    obtain ⟨hp,su,sv,sl,dim,rv,_,lv⟩ := props
    refine ⟨hp,identity y hp,dim,rv,lv,su,sv,sl,?_⟩
    intro β i k
    exact P.ordinaryMaterialTables_smoothAt b c hc imm model Prod.fst names (fun y : ChartParam×T => normal y.1.2)
      u v l href width spray hf hflag hsite hinner hsol gonto y hp contDiffAt_fst su sv sl whole β i k

theorem MaterialKernelPatch.ordinary_moving_read_germ
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (time : T) (ξ : T → Cov) (r₀ : T → Fin 2 → Cov) (l₀ : T → Fin 2 → LeftSpace c hc imm)
    (moving : P.originalMovingRows b c hc imm time ξ r₀ l₀)
    (onto : ∀ᶠ p in 𝓝 c,∃ hp : p∈P.rawSource,Surjective (MarkCmp p hp imm))
    (basis : Basis (Fin n) ℝ (TangentSpace IM (μ c.2).1.1))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k)) :
    let model := basis.map (chart_tangent_equiv (P.material_source c.2 (P.within_support (materialRawDecode (n := n) c.1,c.2) hc))).choose.toLinearEquiv
    ∃ (u : ChartParam×T → Cov) (v : ChartParam×T → Fin 2 → Cov)
      (l : ChartParam×T → Fin 2 → LeftSpace c hc imm) (tab : ChartParam×T → ColumnPair×ColumnPair),
      (∀ᶠ t in 𝓝 time,u (c,t)=ξ t ∧ v (c,t)=r₀ t ∧ l (c,t)=l₀ t ∧
        tab (c,t)=P.openedReadTables b c.1 c.2 hc imm names (normal c.2) basis (ξ t) (r₀ t) (l₀ t)) ∧
      ∀ᶠ y in 𝓝 (c,time),∃ hp : y.1∈P.rawSource,
        let e := P.varyingStressEquiv b c.1 c.2 hc y.1.1 y.1.2 hp imm
        let left := fun i => (MarkRiesz y.1 hp imm) (e ((MarkRiesz c hc imm).symm (l y i)))
        let coords := P.ordinaryMaterialBasis model y.1.2 (P.within_support (materialRawDecode (n := n) y.1.1,y.1.2) hp)
        let ker := rightAt (MarkForms y.1) (MarkCmp y.1 hp imm) (u y)
        tab y=P.openedReadTables b y.1.1 y.1.2 hp imm names (normal y.1.2) coords (u y) (v y) left ∧
        finrank ℝ ker=finrank ℝ (rightAt (MarkForms c) (MarkCmp c hc imm) (ξ y.2)) ∧
        (∀ i,v y i∈ker) ∧
        (∀ i η,originalPolarRow (n := n) (M := M) (μ y.1.2).1.1 ((MarkCot y.1 hp) (u y)) η
          ((MarkTensor y.1 hp imm) (e ((MarkRiesz c hc imm).symm (l y i)))).val=0) ∧
        ∀ β i k,ContDiffAt ℝ ∞ (fun w => ((tab w).1 β i k,(tab w).2 β i k)) y := by
  intro model
  obtain ⟨u,v,l,tab,base,«near»⟩ := P.ordinary_moving_read_germ_with_frames b c hc imm time ξ r₀ l₀
    moving onto basis names normal href width spray hf hflag hsite hinner hsol gonto
  refine ⟨u,v,l,tab,base,?_⟩
  filter_upwards [«near»] with y h
  obtain ⟨hp,eq,dim,vr,left,_,_,_,st⟩ := h
  exact ⟨hp,eq,dim,vr,left,st⟩

/-- The open signed program pays the full-compression hypothesis at every
nearby raw and material mark. Keeping its stress coordinate fixed here incurs
no extra quantifier over an independently chosen material tuple. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_nearby_compression
    {q : Parameter} {a : ChartSpace} {ha : (q,a)∈P.rawSource}
    {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f t)} {onto : Surjective (AtCompression q a ha imm)}
    {τ : (AtCompression q a ha imm).ker} {sign : ℝ} {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    {F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label)
      (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign plane
      (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n}
    (L : P.RawSignedProgram b q a ha imm F)
    (w : ChartParam×CubicKernelCoordinates (AtCompression q a ha imm).ker) (hw : w∈L.region) :
    ∀ᶠ p in 𝓝 w.1,∃ hp : p∈P.rawSource,Surjective (MarkCmp p hp imm) := by
  filter_upwards [open_region_fixed_second L.opened hw] with p hp
  obtain ⟨read,_,_,_,_,full,_,_⟩ := L.physical (p,w.2) hp
  exact ⟨read,full⟩

end MaterialPatchProofs

#print axioms ordinaryBasisSquare_read
#print axioms MaterialKernelPatch.ordinaryBasisSquare_tangent
#print axioms MaterialKernelPatch.ordinary_moving_read_germ
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_nearby_compression
#print axioms MaterialKernelPatch.ordinaryMaterialBasis_center
#print axioms MaterialKernelPatch.ordinary_position_entry
#print axioms MaterialKernelPatch.ordinary_fast_entry
#print axioms MaterialKernelPatch.ordinaryReadCoefficients_smoothAt
#print axioms MaterialKernelPatch.ordinaryReadCoefficients_original
#print axioms MaterialKernelPatch.ordinaryLeftPrimitive_tensor
#print axioms MaterialKernelPatch.ordinaryMaterialTables_original
#print axioms MaterialKernelPatch.ordinaryMaterialTables_smoothAt
#print axioms MaterialKernelPatch.ordinary_moving_read_germ_with_frames

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
