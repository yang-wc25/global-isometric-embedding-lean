import CriticalEmbedding.Coefficients.NativeSpatialSiteRoom
import CriticalEmbedding.Coefficients.NativePlacedSpatialTables
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices
import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.Choose.Sum

/-!
# Material Patch Tensors, Placed Finite Material Tables & Reached Gaussian Partitions

Extracted cleanly from `NativeSmoothedShapeElection.lean` (zero dependence on
`NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or `OriginalTerminalTemplates`),
preserving exact namespaces and signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section MaterialPatchTensors

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open GaussianPrimary IsManifold

private def forgetScalarForm {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (b : X→L[ℝ]X→L[ℝ]ℝ) : LinearMap.BilinForm ℝ X where
  toFun v := (b v).toLinearMap
  map_add' v w := by ext u; simp
  map_smul' t v := by ext u; simp

private def covectorChartForm {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (tensor:S≃ₗ[ℝ]SymmetricSquare Model) :
    StrongDual ℝ S →L[ℝ] ChartForm Model :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c => (TensorProduct.curry
      ((c.toLinearMap.comp tensor.symm.toLinearMap).comp (symmetricSquareQuotient Model))).toContinuousBilinearMap
    map_add' := by intro c b; ext u v; rfl
    map_smul' := by intro t c; ext u v; rfl }

private theorem covectorChartForm_apply {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (tensor:S≃ₗ[ℝ]SymmetricSquare Model) (c:StrongDual ℝ S) (u v : Model) :
    covectorChartForm tensor c u v = c (tensor.symm (symmetricSquareProduct Model u v)) := rfl

/-- A symmetric chart coefficient is placed on its actual two tangent
slots. Values outside the source chart are zero. -/
def materialPatchTensor (e:OpenPartialHomeomorph M Model) (B:Model→ChartForm Model)
    (symm : ∀ z u v,B z u v=B z v u) : SymmetricTensorSection (I:=IM) (M:=M) := by
  classical
  refine ⟨fun x => if x∈e.source then forgetScalarForm (maximalTensorReconstruct e B x) else 0,?_⟩
  intro x
  constructor
  intro u v
  by_cases hx:x∈e.source
  · simp only [if_pos hx]
    exact symm (e x) (forwardChartFrame e x u) (forwardChartFrame e x v)
  · simp only [if_neg hx,LinearMap.zero_apply]

theorem materialPatchTensor_observed (e ob:OpenPartialHomeomorph M Model)
    (he:e∈maximalAtlas IM ∞ M) (ho:ob∈maximalAtlas IM ∞ M)
    (B:Model→ChartForm Model) (symm:∀ z u v,B z u v=B z v u) {y:Model} (hy:y∈ob.target)
    (hit:ob.symm y∈e.source) :
    let back := (e:M→Model) ∘ (ob.symm:Model→M)
    chartTensorField ob (materialPatchTensor e B symm).val y =
      (B (back y)).bilinearComp (fderiv ℝ back y) (fderiv ℝ back y) := by
  intro back
  have native := maximalTensorCoordinates_reconstruct he ho hy hit B
  apply Eq.trans _ native
  ext u v
  change (if ob.symm y∈e.source then forgetScalarForm (maximalTensorReconstruct e B (ob.symm y)) else 0)
    (inverseChartTangent ob y u) (inverseChartTangent ob y v)=_
  rw [if_pos hit]
  rfl

/-- Vanishing of the chart coefficient outside the closed physical support
makes zero extension smooth in every overlapping observing chart. -/
theorem materialPatchTensor_regular (e:OpenPartialHomeomorph M Model) (he:e∈maximalAtlas IM ∞ M)
    (B:Model→ChartForm Model) (symm:∀ z u v,B z u v=B z v u)
    (smooth:ContDiffOn ℝ ∞ B e.target) (K:Set M) (closed:IsClosed K) (inside:K⊆e.source)
    (off:∀ z∈e.target,e.symm z∉K→B z=0)
    (ob:OpenPartialHomeomorph M Model) (ho:ob∈maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField ob (materialPatchTensor e B symm).val) ob.target := by
  classical
  let F := chartTensorField ob (materialPatchTensor e B symm).val
  intro y hy
  change ContDiffWithinAt ℝ ∞ F ob.target y
  by_cases hit:ob.symm y∈e.source
  · let U := ob.target ∩ (ob.symm:Model→M) ⁻¹' e.source
    let back := (e:M→Model) ∘ (ob.symm:Model→M)
    have hopen : IsOpen U := ob.isOpen_inter_preimage_symm e.open_source
    have reg : ContDiffOn ℝ ∞ back U := by
      intro x hx
      exact (((contMDiffAt_of_mem_maximalAtlas he hx.2).comp x
        (contMDiffAt_symm_of_mem_maximalAtlas ho hx.1)).contDiffAt).contDiffWithinAt
    have bs : ContDiffOn ℝ ∞ (B ∘ back) U := smooth.comp reg (fun x hx=>e.map_source hx.2)
    have ds := reg.fderiv_of_isOpen hopen (m:=∞) (by simp)
    have tr := chartForm_pullback_contDiffOn bs ds
    have onU : ContDiffOn ℝ ∞ F U := tr.congr (fun x hx=>materialPatchTensor_observed e ob he ho B symm hx.1 hx.2)
    exact (onU.contDiffAt (hopen.mem_nhds ⟨hy,hit⟩)).contDiffWithinAt
  · have outside:ob.symm y∈Kᶜ := fun hk=>hit (inside hk)
    have «near»:∀ᶠ z in 𝓝 y,ob.symm z∉K :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hy)).preimage_mem_nhds
        (closed.isOpen_compl.mem_nhds outside)
    have zero:F=ᶠ[𝓝 y] (fun _=>0) := by
      filter_upwards [«near»,ob.open_target.mem_nhds hy] with z hz zt
      by_cases src:ob.symm z∈e.source
      · rw [show F z=_ from materialPatchTensor_observed e ob he ho B symm zt src]
        rw [off _ (e.map_source src) (by simpa only [e.left_inv src] using hz)]
        ext u v; rfl
      · ext u v
        change (if ob.symm z∈e.source then forgetScalarForm (maximalTensorReconstruct e B (ob.symm z)) else 0)
            (inverseChartTangent ob z u) (inverseChartTangent ob z v)=0
        simp [src]
    exact (contDiffAt_const.congr_of_eventuallyEq zero).contDiffWithinAt

end MaterialPatchTensors


section GaussianCorrectionMoments

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open GaussianPrimary MeasureTheory
open scoped ENNReal NNReal

variable {Θ L I : Type*} [Fintype L] [Fintype I]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {Kθ:Set Θ} {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {index:L}
  {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h:ℕ}
  {F:M→CriticalEmbedding.E (criticalDim n)} {σ:ℝ} {N:NormalMeanChart S h F (site.chart index) σ}
  {A:(z:N.domain)→PhysicalMeanCover N z.val z.property Kθ}
  (G:SpatialGaussianFamily (site:=site) (i:=index) A I) {t:MeanIntensityField A}

private def originalPositionMenu (a:I) (c:G.Coefficients a t) :
    GrowingPrimaryMenu (Fin (G.menu a).size) (Θ×(ℝ×Model)) n :=
  GaussianSourcePlan.angularMenu (G.menu a) c.raw c.smooth c.density c.smoothDensity
    (Kθ×ˢ({(0:ℝ)}×ˢc.compactCenters)) (G.compactAngle.prod (isCompact_singleton.prod c.compact))
    c.floor.choose c.floor.choose_spec.1 c.floor.choose_spec.2

/-- Each complementary width and center degree uses the fixed angular law,
the original scaled mark and a single copy of its signed density/Jacobian. -/
def nativePositionCoefficient (coeff:∀a,G.Coefficients a t) (direction:Option Model)
    (grade:ℕ) (z:Model) : ℝ :=
  ∑ a,∑ j:Fin (grade+1),sampledPositionMoment G.law₀ (originalPositionMenu G a (coeff a))
    direction j.val (grade-j.val) z

theorem nativePositionCoefficient_regular (coeff:∀a,G.Coefficients a t) (direction:Option Model)
    (grade:ℕ) (i:Fin n) (thick:∀a,closure N.domain⊆interior (coeff a).compactCenters) :
    ContDiffOn ℝ ∞ (nativePositionCoefficient G coeff direction grade) N.domain := by
  classical
  letI := G.law₀_finite
  apply ContDiffOn.sum (s:=Finset.univ)
  intro a _
  apply ContDiffOn.sum (s:=Finset.univ)
  intro j _
  let E₀ := coeff a
  let menu := originalPositionMenu G a E₀
  have here : ContDiffOn ℝ ∞ (sampledPositionMoment G.law₀ menu direction j.val (grade-j.val))
      (interior E₀.compactCenters) := by
    apply sampledPositionMoment_regular G.law₀ G.compactAngle menu (G.menu a).plateau i direction _ _
      (interior E₀.compactCenters) isOpen_interior
    intro θ x hx
    exact ⟨θ.property,by simp,interior_subset hx⟩
  exact here.mono (subset_closure.trans (thick a))

/-- Place real slot data in the fixed native basis, with both covariant
slots retaining their actual coefficients. -/
private def materialSlotForm (f:Fin n×Fin n→ℝ) : ChartForm Model :=
  ∑ i:Fin n,∑ j:Fin n,f (i,j) •
    (((nativeSlotBasis n).coord i).toContinuousLinearMap.smulRight ((nativeSlotBasis n).coord j).toContinuousLinearMap)

private theorem materialSlotForm_read (f:Fin n×Fin n→ℝ) (i j:Fin n) :
    materialSlotForm f (nativeSlotBasis n i) (nativeSlotBasis n j)=f (i,j) := by
  classical
  simp [materialSlotForm,ContinuousLinearMap.smulRight_apply,Module.Basis.coord_apply]

private theorem materialSlotForm_symmetric (f:Fin n×Fin n→ℝ) (symm:∀ i j,f(i,j)=f(j,i))
    (u v:Model) : materialSlotForm f u v=materialSlotForm f v u := by
  classical
  rw [materialSlotForm]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [symm j i]
  ring

private theorem materialSlotForm_smooth {O:Set Model} (f:Model→Fin n×Fin n→ℝ)
    (regular:∀ i j,ContDiffOn ℝ ∞ (fun z=>f z (i,j)) O) :
    ContDiffOn ℝ ∞ (fun z=>materialSlotForm (f z)) O := by
  classical
  apply ContDiffOn.sum (s:=Finset.univ)
  intro i _
  apply ContDiffOn.sum (s:=Finset.univ)
  intro j _
  exact (regular i j).smul contDiffOn_const

/-- The physical third- and fourth-order pieces, including every signed
center moment of the correct degree. A negative complementary degree
contributes zero. All coefficient functions come from the same mother
family and the same intensity chosen for this earlier stage. -/
def materialAmplitudeCorrectionSlots (coeff:∀a,G.Coefficients a t) (α:Model→ℝ)
    (grade:ℕ) (z:Model) (ij:Fin n×Fin n) : ℝ :=
  let u := nativeSlotBasis n ij.1
  let v := nativeSlotBasis n ij.2
  let dα := fderiv ℝ α z
  (if 3≤grade then (1/2:ℝ)*α z * (dα u * nativePositionCoefficient G coeff (some v) (grade-3) z+
    dα v * nativePositionCoefficient G coeff (some u) (grade-3) z) else 0) +
    (if 4≤grade then dα u*dα v*nativePositionCoefficient G coeff none (grade-4) z else 0)

private theorem materialAmplitudeCorrectionSlots_symmetric (coeff:∀a,G.Coefficients a t) (α:Model→ℝ)
    (grade:ℕ) (z:Model) (i j:Fin n) :
    materialAmplitudeCorrectionSlots G coeff α grade z (i,j) =
      materialAmplitudeCorrectionSlots G coeff α grade z (j,i) := by
  unfold materialAmplitudeCorrectionSlots
  dsimp only
  by_cases c:3≤grade <;> by_cases b:4≤grade <;> simp [c,b,add_comm,mul_comm]

theorem materialAmplitudeCorrection_regular (coeff:∀a,G.Coefficients a t) (α:Model→ℝ)
    (regular:ContDiff ℝ ∞ α) (grade:ℕ)
    (thick:∀a,closure N.domain⊆interior (coeff a).compactCenters) :
    ContDiffOn ℝ ∞ (fun z=>materialSlotForm (materialAmplitudeCorrectionSlots G coeff α grade z)) N.domain := by
  apply materialSlotForm_smooth
  intro i j
  let slope := fun v:Model => (fun z:Model=>fderiv ℝ α z v)
  have ds (v:Model) : ContDiffOn ℝ ∞ (slope v) N.domain :=
    ((regular.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn
  have dr (v:Option Model) (k:ℕ) := nativePositionCoefficient_regular G coeff v k i thick
  have cross := ((ds (nativeSlotBasis n i)).mul (dr (some (nativeSlotBasis n j)) (grade-3))).add
    ((ds (nativeSlotBasis n j)).mul (dr (some (nativeSlotBasis n i)) (grade-3)))
  have main := ((contDiffOn_const (c:=(1/2:ℝ))).mul regular.contDiffOn).mul cross
  have last := ((ds (nativeSlotBasis n i)).mul (ds (nativeSlotBasis n j))).mul (dr none (grade-4))
  by_cases h₃:3≤grade <;> by_cases h₄:4≤grade
  · simpa only [materialAmplitudeCorrectionSlots,if_pos h₃,if_pos h₄,slope] using main.add last
  · simpa only [materialAmplitudeCorrectionSlots,if_pos h₃,if_neg h₄,add_zero,slope] using main
  · simpa only [materialAmplitudeCorrectionSlots,if_neg h₃,if_pos h₄,zero_add,slope] using last
  · simpa only [materialAmplitudeCorrectionSlots,if_neg h₃,if_neg h₄,add_zero] using
      (contDiffOn_const (𝕜:=ℝ) (c:=(0:ℝ)) (s:=N.domain) (n:=∞))

end GaussianCorrectionMoments

section PlacedFiniteMaterialTables

open _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory Metric
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {idx : L} {x₀ : M}
  {j₀ : S₀≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {g₁ : S₀≃L[ℝ] StrongDual ℝ S₀} {H : Type*}
  {laws : H→∀ k,Measure (NativeMarkSource 96 k)} {bounds : H→∀ k,Set (NativeMarkSource 96 k)}
  {r : ℝ} (R : OriginalSpatialSiteRoom (h:=h) site idx j₀ g₁ laws bounds r x₀)

def OriginalSpatialSiteRoom.active := Metric.ball R.center R.radius

variable (part₀ : (CriticalEmbedding.E n)→ℝ) (regular : ContDiff ℝ ∞ part₀) (cc : HasCompactSupport part₀)
  (inside : tsupport part₀⊆R.active)

def OriginalSpatialSiteRoom.allocatedNormal : NormalMeanChart S₀ h site.reference (site.chart idx) site.σ :=
  normalForcingRoom R.normal R.active Metric.isOpen_ball (R.subset.trans R.packet.inDomain)
    part₀ regular cc inside

local notation "Nₚ" => R.allocatedNormal part₀ regular cc inside

def OriginalSpatialSiteRoom.allocatedCover (z : (Nₚ).domain) :
    PhysicalMeanCover Nₚ z.val z.property R.packet.commonBody :=
  R.packet.localCover (site:=site) (i:=idx) R.haar R.compact R.active Metric.isOpen_ball
    R.subset part₀ regular cc inside R.signed z

local notation "Aₚ" => R.allocatedCover part₀ regular cc inside

/-- Use the two already selected cutoffs and the same transport plan on every
label, independently of the local partition, the intensity, and the requested
Taylor order. -/
def OriginalSpatialSiteRoom.gaussian (order : ℕ) :
    SpatialGaussianFamily (site:=site) (i:=idx) Aₚ (Fin R.packet.count) :=
  R.packet.spatialFamily (site:=site) (i:=idx) R.haar R.compact R.active Metric.isOpen_ball
    R.subset part₀ regular cc inside R.signed R.ground.gate R.ground.smoothGate
    R.ground.gateSupport (fun z hz=>(R.ground.plateau z (subset_closure hz)).eq_of_nhds)
    R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut order
    (fun j=>R.ground.plan (site:=site) (i:=idx) R.source j)

/-- On the purchased material ball the plan reads the original angular
Hessian at the same sample point, at every width. The value estimate
includes both ground vectors in the actual critical target. -/
theorem OriginalSpatialSiteRoom.gaussian_mark_bounds (order:ℕ) (rate value:ℝ)
    (early:R.packet.PolynomialGaussianBounds r rate value) :
    let G:=R.gaussian part₀ regular cc inside order
    ∀ j:Fin R.packet.count,∀ θ:R.packet.commonBody,∀ z:R.active,∀d:ℝ,
      let mark:PolynomialMark (Fin 1) n (criticalDim n):=(G.menu j).mark θ (d,z.val)
      (∀ u:Model,rate*‖u‖^2≤mark.damping u u) ∧
      ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))‖≤value := by
  intro G j θ z d mark
  let P:=R.packet
  let point:Model×NativeMarkSource 96 (P.arity j):=
    (z.val,(P.original j).offset z.val+P.samplingRadius • (P.key j θ).val)
  have insideRadius:P.samplingRadius∈Set.Icc (0:ℝ) r:=
    ⟨P.radius_pos.le,R.sample_eq.le⟩
  have bounds:=early z.val (R.subset z.property) j P.samplingRadius insideRadius (P.key j θ) d
  have eqn:mark=P.sheetPolynomial j 1 point d:=by
    change P.sheetPolynomial j (R.ground.gate z.val) point d=P.sheetPolynomial j 1 point d
    rw [(R.ground.plateau z.val (subset_closure z.property)).eq_of_nhds]
  rw [eqn]
  exact bounds

def OriginalSpatialSiteRoom.polarization (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j) :=
  R.packet.spatialEnergy (site:=site) (i:=idx) R.haar R.compact R.active Metric.isOpen_ball
    R.subset part₀ regular cc inside R.signed R.ground.gate R.ground.smoothGate
    R.ground.gateSupport (fun z hz=>(R.ground.plateau z (subset_closure hz)).eq_of_nhds)
    R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut order
    (fun k=>R.ground.plan (site:=site) (i:=idx) R.source k) j

/-- The product-law source has one genuine smooth unit intensity
certificate for each actual Gaussian label, with its two original ground
positions. The same plan is used for all future intensity coefficients. -/
theorem OriginalSpatialSiteRoom.gaussian_unit_with_prices (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    ∃ E:G.Coefficients j SpatialGaussianFamily.unitIntensity,
      closure R.active⊆interior E.compactCenters ∧ E.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' R.active ∧
      E.density=(fun _=>(R.packet.density j:ℝ)) ∧ E.compactCenters⊆R.packet.window ∧
      (∀θ:R.packet.commonBody,∀z∈E.compactCenters,∀ d:ℝ,
        E.raw =ᶠ[𝓝 (θ.val,(d,z))] fun w=>repeatGroundCoefficient (G.menu j).size
          (R.packet.sheetPolynomial j 1 (w.2.2,(R.packet.original j).offset w.2.2+
            R.packet.samplingRadius • w.1 j) w.2.1)) ∧
      ∀ rate value:ℝ,R.packet.PolynomialGaussianBounds r rate value →
        ∀ θ:R.packet.commonBody,∀z∈E.compactCenters,∀d:ℝ,
          let mark:=E.raw (θ.val,(d,z))
          (∀u:Model,rate*‖u‖^2≤mark.damping u u) ∧ ∀l,
            ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))‖≤value := by
  intro G
  let P := R.packet
  let key : ((v : Fin P.count)→NativeMarkSource 96 (P.arity v)) →L[ℝ] NativeMarkSource 96 (P.arity j) :=
    ContinuousLinearMap.proj j
  have fits : closure R.active⊆P.window := by
    intro z hz
    apply R.ground.gateSupport
    apply subset_tsupport
    exact (R.ground.plateau z hz).eq_of_nhds.trans_ne one_ne_zero
  obtain ⟨E,thick,cylinder,density,support,germ,prices⟩:=
    P.unit_spatial_coefficients_with_support_prices G j j key (fun θ ht=>ht j (mem_univ j))
      R.ground.compactCenter fits subset_closure (P.density j) (fun z hz t=>by
        change (1:ℝ)*(P.density j:ℝ)=(P.density j:ℝ)
        exact one_mul _) (fun θ z hz d₀=>by
        let pt:=(z,(P.original j).offset z+P.samplingRadius • key θ.val)
        change P.sheetPolynomial j (R.ground.gate z) pt d₀=repeatGroundCoefficient 1 (P.sheetPolynomial j 1 pt d₀)
        rw [(R.ground.plateau z (subset_closure hz)).eq_of_nhds] <;> rfl)
  refine ⟨E,thick,cylinder,density,support,fun θ z hz d=>germ θ.val θ.property z hz d,?_⟩
  intro rate value early θ z hz d
  exact prices rate value (by simpa only [R.sample_eq] using early) θ.val θ.property z hz d

theorem OriginalSpatialSiteRoom.gaussian_unit_with_cylinder (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    ∃ E:G.Coefficients j SpatialGaussianFamily.unitIntensity,
      closure R.active⊆interior E.compactCenters ∧ E.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' R.active ∧
      E.density=fun _=>(R.packet.density j:ℝ) := by
  obtain ⟨E,thick,cylinder,density,_,_⟩:=R.gaussian_unit_with_prices part₀ regular cc inside order j
  exact ⟨E,thick,cylinder,density⟩

theorem OriginalSpatialSiteRoom.gaussian_unit_buffered (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    ∃ E:G.Coefficients j SpatialGaussianFamily.unitIntensity,closure R.active⊆interior E.compactCenters := by
  obtain ⟨unit,thick,_,_⟩:=R.gaussian_unit_with_cylinder part₀ regular cc inside order j
  exact ⟨unit,thick⟩

theorem OriginalSpatialSiteRoom.gaussian_unit (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    Nonempty (G.Coefficients j SpatialGaussianFamily.unitIntensity) := by
  exact ⟨(R.gaussian_unit_with_prices part₀ regular cc inside order j).choose⟩


/-- The elected graph, cutoff, and the original single physical menu give
the smooth selected-label data of the actual Gaussian family. All labels
use the same broad signed domain, including a neighborhood of the entire
compact closure of the observation room. -/
def OriginalSpatialSiteRoom.selectedGeometry (order : ℕ) (j : Fin R.packet.count) :
    (R.gaussian part₀ regular cc inside order).SelectedLabelGeometry j := by
  let P := R.packet
  let W := R.ground
  have buffered : closure R.active⊆W.signedDomain := by
    intro z hz
    exact W.gateInside (subset_tsupport W.gate ((W.plateau z hz).eq_of_nhds.trans_ne one_ne_zero))
  exact {
    dim:=n,count:=P.count,count_pos:=P.positiveCount,label:=j,
    domain:=W.signedDomain,openDomain:=W.openSignedDomain,contains:=subset_closure.trans buffered,
    columns:=P.vector,read:=nativeMeanGraphRead R.normal P.graph P.coordinates,
    mask:=fun _=>1,guard:=fun _=>1,smoothColumns:=fun k=>(P.vector_smooth k).mono W.domainInside,
    smoothRead:=(nativeMeanGraphRead_smooth R.normal P.graph P.coordinates).mono (W.domainInside.trans P.inDomain),
    smoothMask:=contDiffOn_const,smoothGuard:=contDiffOn_const,
    signed:=fun z hz v nv=>by
      obtain ⟨k,good⟩ := W.signed z hz v nv
      exact ⟨k,(P.vector_eq z (W.domainInside hz) k).symm ▸ good⟩,
    enumeration:=fun _=>Equiv.refl _,coordinates:=fun _=>ContinuousLinearEquiv.refl ℝ _,named:=fun _=>rfl,
    sameColumns:=fun z k=>(P.common_vector R.haar R.compact z.val (R.subset z.property) k).symm,
    sameRead:=fun z H₁=>nativeMeanGraphRead_same R.normal P.graph P.coordinates z.val
      (P.inDomain (R.subset z.property)) (P.inGraph (R.subset z.property)) H₁,
    sameMask:=fun _=>rfl,sameGuard:=fun _=>rfl,cutoff:=W.gate,smoothCutoff:=W.smoothGate,
    supportCutoff:=W.gateInside,plateau:=fun z hz=>(W.plateau z (subset_closure hz)).eq_of_nhds }

/-- Keep the true density, initial integral mark, and both ground
positions while solving for an arbitrary smooth future target. -/
def OriginalSpatialSiteRoom.selectedCoefficient (order grade : ℕ) (C₀ : ℝ)
    (H₁ : Model→StrongDual ℝ S₀) (smoothH : ContDiff ℝ ∞ H₁) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    G.Coefficients j (fun z => (Aₚ z).selected grade C₀ (H₁ z.val)) :=
  (R.gaussian part₀ regular cc inside order).selectedCoefficients
    (fun k=>(R.gaussian_unit_with_prices part₀ regular cc inside order k).choose)
    (R.selectedGeometry part₀ regular cc inside order) grade C₀ H₁ smoothH j

/-- The reached physical target has a smooth ambient extension equal to
its full covector reading on this whole room. The original source chart
and frame are used at every point of the support of the extension. -/
def OriginalSpatialSiteRoom.targetExtension : Model→StrongDual ℝ S₀ :=
  fun z=>R.ground.gate z • R.normal.forcing z

theorem OriginalSpatialSiteRoom.targetExtension_smooth : ContDiff ℝ ∞ R.targetExtension :=
  ground_cut_extension R.packet.window R.packet.openWindow R.normal.forcing
    (R.normal.forcingSmooth.mono R.packet.inDomain) R.ground.gate R.ground.smoothGate R.ground.gateSupport

theorem OriginalSpatialSiteRoom.targetExtension_read :
    EqOn R.targetExtension ((Nₚ).readGlobalMeanTensor site.demand) R.active := by
  intro z hz
  change R.ground.gate z • R.normal.forcing z=(Nₚ).readGlobalMeanTensor site.demand z
  rw [(R.ground.plateau z (subset_closure hz)).eq_of_nhds,one_smul,
    R.forcing (R.subset hz),(Nₚ).readGlobalMeanTensor_eq_fixedStressRead site.demand]
  change integerFeedbackStressRead j₀ _=integerFeedbackStressRead R.normal.stress _
  rw [R.tensor_eq]

/-- The actual original zero-stage intensity, with no regularity
assumption on a previously solved intensity field. -/
theorem OriginalSpatialSiteRoom.initialCoefficient (order : ℕ) (C₀ : ℝ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    let tab := G.table (R.polarization part₀ regular cc inside order)
    let base := fun z : (Nₚ).domain=>(Nₚ).readGlobalMeanTensor site.demand z.val
    Nonempty (G.Coefficients j ((constructedMeanGrade Aₚ base C₀ tab.operator 0).2)) := by
  intro G tab base
  rw [(constructedMeanGrade_initial Aₚ base C₀ tab.operator).2]
  have eq₀ : (fun z : (Nₚ).domain => (Aₚ z).selected 0 C₀ (R.targetExtension z.val)) =
      fitMeanField Aₚ 0 C₀ base := by
    funext z
    rw [R.targetExtension_read part₀ regular cc inside z.property] <;> rfl
  rw [←eq₀]
  exact ⟨R.selectedCoefficient part₀ regular cc inside order 0 C₀ R.targetExtension
    R.targetExtension_smooth j⟩

/-- These two prices come from the physical zero-moment offset and the
Gram inverse acting on every basis vector of the full covector space.
They precede all later observation widths on this particular chart. -/
theorem OriginalSpatialSiteRoom.geometry_prices (order : ℕ)
    {I₀ : Type*} [Fintype I₀] (basis : Basis I₀ ℝ (StrongDual ℝ S₀)) (J : ℕ) :
    ∃ C₀ C₁ : ℝ,0≤C₀ ∧ 0≤C₁ ∧ ∀ v : {s:ℝ // 0<s},(v:ℝ)≤1 →
      ForcingJet J v (Nₚ).domain (Nₚ).domain ((Nₚ).zeroMeanOffset Aₚ) C₀ ∧
      ForcingJet J v (Nₚ).domain (Nₚ).domain ((Nₚ).zeroMeanResponse Aₚ) C₁ :=
  (R.gaussian part₀ regular cc inside order).exists_zeroMean_geometry_prices_of_unit
    (R.polarization part₀ regular cc inside order)
    (fun k=>(R.gaussian_unit_with_prices part₀ regular cc inside order k).choose)
    (R.selectedGeometry part₀ regular cc inside order) basis J

/-- Uniform strict positivity on the compact observation closure for
every original label and all inputs with the stated norm bound. -/
theorem OriginalSpatialSiteRoom.positive_intensity (order : ℕ) :
    let G := R.gaussian part₀ regular cc inside order
    ∃ rate>0,∀ (bound C₀ : ℝ),0≤bound → rate*(1+bound)≤C₀→∀ z:(Nₚ).domain,
      ∀ j : Fin R.packet.count,∀ H₁ : StrongDual ℝ S₀,‖H₁‖≤bound →
        0<(Aₚ z).selected 0 C₀ H₁ (G.labels z j).1 (G.labels z j).2 := by
  classical
  intro G
  let geo := R.selectedGeometry part₀ regular cc inside order
  have into (j : Fin R.packet.count) : closure R.active⊆(geo j).domain := fun z hz =>
    R.ground.gateInside (subset_tsupport R.ground.gate ((R.ground.plateau z hz).eq_of_nhds.trans_ne one_ne_zero))
  choose fee positive buy using fun j =>
    (geo j).exists_native_positive_intensity (closure R.active) R.ground.compactCenter (into j)
  let total := 1+∑ j,fee j
  have nn : 0≤∑ j,fee j := Finset.sum_nonneg (fun j _=>(positive j).le)
  refine ⟨total,by dsimp [total]; linarith,?_⟩
  intro bound C₀ hb hc z j H₁ price
  have hj : fee j≤total := (Finset.single_le_sum (fun k _=>(positive k).le) (Finset.mem_univ j)).trans
    (by dsimp only [total]; linarith)
  exact buy j bound C₀ hb ((mul_le_mul_of_nonneg_right hj (by linarith)).trans hc)
    z (subset_closure z.property) rfl H₁ price

/-- The literal table of the fixed two-position Gaussian plan. -/
def OriginalSpatialSiteRoom.table (order : ℕ) : MaterialPrimaryTable Aₚ :=
  (R.gaussian part₀ regular cc inside order).table (R.polarization part₀ regular cc inside order)

theorem OriginalSpatialSiteRoom.supply :
    R.packet.SuppliesOn (site:=site) (i:=idx) R.haar R.compact R.radius R.subset R.signed := by
  intro part reg compact support order D₁ A
  let G := R.gaussian part reg compact support order
  let paid := R.polarization part reg compact support order
  exact ⟨G,paid,rfl,rfl,fun z j=>R.packet.common_column R.haar R.compact z.val (R.subset z.property) j,
    fun _ _=>⟨rfl,rfl,rfl,rfl⟩,G.table paid,rfl,G.table_native paid⟩

/-- An elected Gaussian source and all of its exact polarizations on one
allocated room. The table is always the one formed from these plans. -/
structure OriginalSpatialSiteRoom.Table (order : ℕ) where
  family : SpatialGaussianFamily (site:=site) (i:=idx) Aₚ (Fin R.packet.count)
  sameFamily : family=R.gaussian part₀ regular cc inside order
  energy : ∀ j,GaussianSourcePlan.EnergyAgreement (family.plan j) (family.measureData j)
  grade : family.order=order
  sameHaar : family.haar=R.packet.commonHaar
  sameColumn : ∀ z j,((Aₚ z).menu (family.labels z j).1).column (family.labels z j).2=
    (R.packet.menu z.val (R.subset z.property)).column j

theorem OriginalSpatialSiteRoom.has_table (order : ℕ) :
    Nonempty (R.Table part₀ regular cc inside order) := by
  exact ⟨⟨R.gaussian part₀ regular cc inside order,rfl,R.polarization part₀ regular cc inside order,rfl,rfl,
    fun z j=>R.packet.common_column R.haar R.compact z.val (R.subset z.property) j⟩⟩

/-- On a reached room the complete tensor target has a smooth covector
reading because it agrees with the normal equation on the already chosen
material neighborhood. This proof uses only that local agreement. -/
theorem OriginalSpatialSiteRoom.Table.smooth_difference {order : ℕ}
    (tab : R.Table part₀ regular cc inside order) (C₀ : ℝ) :
    ContDiffOn ℝ ∞ ((Nₚ).materialMeanDifference Aₚ (tab.family.table tab.energy) site.demand C₀ 0) (Nₚ).domain := by
  let target := (Nₚ).readGlobalMeanTensor site.demand
  let field := R.packet.selectedField C₀ target
  let Tₚ := tab.family.table tab.energy
  have original : EqOn target R.normal.forcing (Nₚ).domain := by
    intro z hz
    rw [show target z=integerFeedbackStressRead (Nₚ).stress (chartTensorField (site.chart idx) site.demand.val z)
      from congrFun ((Nₚ).readGlobalMeanTensor_eq_fixedStressRead site.demand) z]
    change integerFeedbackStressRead R.normal.stress (chartTensorField (site.chart idx) site.demand.val z)=_
    rw [R.tensor_eq]
    exact (R.forcing (R.subset hz)).symm
  have regTarget : ContDiffOn ℝ ∞ target (Nₚ).domain := (R.normal.forcingSmooth.mono
    (R.subset.trans R.packet.inDomain)).congr (fun _ hz => original hz)
  have regField := R.packet.selectedField_smooth C₀ target R.active Metric.isOpen_ball R.subset R.signed regTarget
  have named := R.packet.spatial_table_selected_field (site:=site) (i:=idx) R.haar R.compact
    R.active Metric.isOpen_ball R.subset part₀ regular cc inside R.signed Tₚ site.demand C₀
  apply (regField.sub regTarget).congr
  intro z hz
  have id₀ : (Nₚ).primaryMeanLeadingOnChart Aₚ Tₚ site.demand C₀ z-
      (Nₚ).materialMeanDifference Aₚ Tₚ site.demand C₀ 0 z=target z := by
    simpa only [NormalMeanChart.primaryMeanLeadingOnChart,dite_eq_left hz,target] using
      ((Nₚ).materialMeanDifference_coefficients Aₚ Tₚ site.demand C₀ ⟨z,hz⟩).1
  change (Nₚ).materialMeanDifference Aₚ Tₚ site.demand C₀ 0 z=field z-target z
  change _-(Nₚ).materialMeanDifference Aₚ Tₚ site.demand C₀ 0 z=target z at id₀
  rw [←show (Nₚ).primaryMeanLeadingOnChart Aₚ Tₚ site.demand C₀ z=field z from named hz,←id₀]
  abel

theorem OriginalSpatialSiteRoom.table_smooth (order : ℕ) (C₀ : ℝ) :
    ContDiffOn ℝ ∞ ((Nₚ).materialMeanDifference Aₚ (R.table part₀ regular cc inside order) site.demand C₀ 0)
      (Nₚ).domain := by
  let tab : R.Table part₀ regular cc inside order :=
    { family:=R.gaussian part₀ regular cc inside order,sameFamily:=rfl,
      energy:=R.polarization part₀ regular cc inside order,grade:=rfl,sameHaar:=rfl,
      sameColumn:=fun z j=>R.packet.common_column R.haar R.compact z.val (R.subset z.property) j }
  exact OriginalSpatialSiteRoom.Table.smooth_difference R part₀ regular cc inside tab C₀

/-- Every target in the actual triangular mean recurrence extends smoothly
on the original ambient space. Each stage's density uses the same buffered
unit polynomial; no stage changes the Gaussian plan or its material domain. -/
theorem OriginalSpatialSiteRoom.recursive_intensities (order : ℕ) (C₀ : ℝ) :
    let G := R.gaussian part₀ regular cc inside order
    let pol := R.polarization part₀ regular cc inside order
    let tab := G.table pol
    let base := fun z:(Nₚ).domain => (Nₚ).readGlobalMeanTensor site.demand z.val
    let stage := constructedMeanGrade Aₚ base C₀ tab.operator
    ∀ k:ℕ,(∃ target:Model→StrongDual ℝ S₀,ContDiff ℝ ∞ target ∧ ∀ z:(Nₚ).domain,target z.val=(stage k).1 z) ∧
      ∃ E:∀ j,G.Coefficients j (stage k).2,∀ j,closure (Nₚ).domain⊆interior (E j).compactCenters := by
  classical
  intro G pol tab base stage
  choose unit thick _cylinder _density using fun j => R.gaussian_unit_with_cylinder part₀ regular cc inside order j
  let geo := R.selectedGeometry part₀ regular cc inside order
  have solve (k:ℕ) (target:Model→StrongDual ℝ S₀) (reg:ContDiff ℝ ∞ target)
      (same:∀ z:(Nₚ).domain,target z.val=(stage k).1 z) :
      ∃ E:∀ j,G.Coefficients j (stage k).2,∀ j,closure (Nₚ).domain⊆interior (E j).compactCenters := by
    have selected (j : Fin R.packet.count) (z : (Nₚ).domain) :
        (geo j).extendedSelected k C₀ target z.val =
          (stage k).2 z (G.labels z j).1 (G.labels z j).2 := by
      rw [(geo j).extendedSelected_same k C₀ target z,same z]
      change _=(constructedMeanGrade Aₚ base C₀ tab.operator k).2 z _ _
      rw [constructedMeanGrade_intensity Aₚ base C₀ tab.operator k] <;> rfl
    let E := fun j => (unit j).of_unit (stage k).2 ((geo j).extendedSelected k C₀ target)
      ((geo j).extendedSelected_smooth k C₀ target reg) (selected j)
    exact ⟨E,fun j=>thick j⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k previous =>
    have target : ∃ ext:Model→StrongDual ℝ S₀,ContDiff ℝ ∞ ext ∧
        ∀ z:(Nₚ).domain,ext z.val=(stage k).1 z := by
      cases k with
      | zero =>
        refine ⟨R.targetExtension,R.targetExtension_smooth,?_⟩
        intro z
        exact (R.targetExtension_read part₀ regular cc inside z.property).trans
          (congrFun (constructedMeanGrade_initial Aₚ base C₀ tab.operator).1 z).symm
      | succ d₀ =>
        have each (j : Fin (d₀+1)) : ∃ ext:Model→StrongDual ℝ S₀,ContDiff ℝ ∞ ext ∧
            ∀ z:(Nₚ).domain,ext z.val=tab.operator (j.val+1) (stage ((d₀+1)-(j.val+1))).2 z := by
          have lt : (d₀+1)-(j.val+1)<d₀+1 := by omega
          obtain ⟨E,buffer⟩ := (previous _ lt).2
          exact buffered_spatial_operator G pol (stage ((d₀+1)-(j.val+1))).2 (j.val+1)
            R.ground.compactCenter E buffer
        choose ext reg read using each
        refine ⟨fun x=> -(∑ j,ext j x),(ContDiff.sum (s:=Finset.univ) (fun j _=>reg j)).neg,?_⟩
        intro z
        rw [show (stage (d₀+1)).1 z=_ from constructedMeanGrade_higher Aₚ base C₀ tab.operator d₀ z]
        exact congrArg Neg.neg (Finset.sum_congr rfl (fun j _=>read j z))
    obtain ⟨extension,smooth,reads⟩ := target
    exact ⟨⟨extension,smooth,reads⟩,solve k extension smooth reads⟩

/-- Prices for all positive degrees of this very table. The forcing and
source site remain fixed, while the observation width can be chosen later.
The price includes the original spatial and angular Haar integrals. -/
theorem OriginalSpatialSiteRoom.positive_grade_price (order : ℕ) (C₀ : ℝ) (k J : ℕ) :
    let tab := R.table part₀ regular cc inside order
    let Δ := (Nₚ).materialMeanDifference Aₚ tab site.demand C₀ (k+1)
    ContDiffOn ℝ ∞ Δ (Nₚ).domain ∧ ∃ cost ≥ 0, ∀ v:{w:ℝ//0<w},(v:ℝ)≤1 →
      WeightedJetBound J v (Nₚ).domain Δ cost := by
  intro tab Δ
  let G := R.gaussian part₀ regular cc inside order
  let pol := R.polarization part₀ regular cc inside order
  let stages := constructedMeanGrade Aₚ (fun z:(Nₚ).domain=>(Nₚ).readGlobalMeanTensor site.demand z.val)
    C₀ tab.operator
  have rows (q₁ : Fin ((k+1)+1)) (j : Fin R.packet.count) :
      G.Coefficients j (stages ((k+1)-q₁.val)).2 :=
    ((R.recursive_intensities part₀ regular cc inside order C₀ ((k+1)-q₁.val)).2.choose) j
  exact G.exists_positive_difference_price pol site.demand C₀ k rows J

/-- Passing from the original physical map to the divided map rescales
its Hessian by the same scalar as its first derivative. In particular
the two normal spaces are equal at every point of the chart. -/
private theorem mixed_chart_divided_jets :
    let e := site.chart idx
    let F := site.reference ∘ (e.symm:Model→M)
    let B := site.G ∘ (e.symm:Model→M)
    ∀ z∈e.target, firstJetNormal (fderiv ℝ B z)=firstJetNormal (fderiv ℝ F z) ∧
      ∀ u v,fderiv ℝ (fderiv ℝ B) z u v=(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z u v := by
  intro e F B
  have atlas : e∈IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart idx) (site.center idx) site.scale
  have smooth : ContDiffOn ℝ ∞ F e.target := fun y hy =>
    (((site.smooth (e.symm y)).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas atlas hy)).contDiffAt).contDiffWithinAt
  have diff := smooth.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  have first : EqOn (fderiv ℝ B) (fun y=>(site.scale:ℝ)⁻¹ • fderiv ℝ F y) e.target := by
    intro y hy
    have hd := ((smooth.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  intro z hz
  have hd := ((diff.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have second : fderiv ℝ (fderiv ℝ B) z=(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z :=
    ((first.eventuallyEq_of_mem (e.open_target.mem_nhds hz)).fderiv_eq).trans
      (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  refine ⟨?_,fun u v=>congrArg (fun L => (L : Model→L[ℝ] Model→L[ℝ] Target) u v) second⟩
  unfold firstJetNormal
  congr 1
  rw [first hz]
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(site.scale:ℝ)⁻¹ • v,map_smul _ _ _⟩
  · rintro ⟨v,rfl⟩
    refine ⟨(site.scale:ℝ) • v,?_⟩
    change (site.scale:ℝ)⁻¹ • (fderiv ℝ F z) ((site.scale:ℝ) • v)=_
    rw [map_smul,smul_smul,inv_mul_cancel₀ site.scale.property.ne',one_smul]

/-- The divided strain of any actual placed field agrees throughout the observing
chart in both normalizations. -/
theorem mixed_divided_strain_observer (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (field : QuarticMeanField n M) (obs : OpenPartialHomeomorph M Model)
    (atlas : obs∈IsManifold.maximalAtlas IM ∞ M) :
    EqOn (chartTensorField obs (linearStrain (I:=IM) site.slope site.G field.field))
      (chartTensorField obs (linearStrain (I:=IM) site.σ site.reference field.field)) obs.target := by
  let F := site.reference ∘ (obs.symm:Model→M)
  let B := site.G ∘ (obs.symm:Model→M)
  have reg : ContDiffOn ℝ ∞ F obs.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas atlas)).contDiffOn
  have regB : ContMDiff IM 𝓘(ℝ,Target) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun a:Target=>(site.scale:ℝ)⁻¹ • a) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  intro z hz
  have hd := ((reg.contDiffAt (obs.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have first : fderiv ℝ B z=(site.scale:ℝ)⁻¹ • fderiv ℝ F z :=
    (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change site.slope⁻¹ * chartBilinCoefficient obs (metricCrossTerm (I:=IM) site.G field.field) u v z=
    site.σ⁻¹ * chartBilinCoefficient obs (metricCrossTerm (I:=IM) site.reference field.field) u v z
  rw [metricCrossTerm_chart_eqOn obs atlas site.G field.field regB field.smooth u v hz,
    metricCrossTerm_chart_eqOn obs atlas site.reference field.field site.smooth field.smooth u v hz,first]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,
    MixedPhysicalSite.σ,mul_inv_rev] <;> ring

/-- The allocated equation in the normalization used by
`NormalGridMeanMaterial`. Only its two differential certificates need
transport. In particular the stress metric, row and frame are unchanged. -/
def OriginalSpatialSiteRoom.dividedEquation : NormalMeanChart S₀ h site.G (site.chart idx) site.slope where
  domain:=(Nₚ).domain
  openDomain:=(Nₚ).openDomain
  inside:=(Nₚ).inside
  support:=(Nₚ).support
  compact:=(Nₚ).compact
  buffered:=(Nₚ).buffered
  stress:=(Nₚ).stress
  metric:=(Nₚ).metric
  row:=(Nₚ).row
  frame:=(Nₚ).frame
  forcing:=(Nₚ).forcing
  metricSmooth:=(Nₚ).metricSmooth
  rowSmooth:=(Nₚ).rowSmooth
  frameSmooth:=(Nₚ).frameSmooth
  forcingSmooth:=(Nₚ).forcingSmooth
  positive:=(Nₚ).positive
  onto:=(Nₚ).onto
  vanishes:=(Nₚ).vanishes
  normal:=by
    intro z hz b
    change (Nₚ).frame z b∈firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart idx).symm:Model→M)) z)
    rw [(mixed_chart_divided_jets (site:=site) (idx:=idx) z ((Nₚ).inside hz)).1]
    exact (Nₚ).normal z hz b
  shape:=by
    intro z hz u v
    let e := site.chart idx
    let B := site.G ∘ (e.symm:Model→M)
    let F := site.reference ∘ (e.symm:Model→M)
    have jets := mixed_chart_divided_jets (site:=site) (idx:=idx) z ((Nₚ).inside hz)
    change (Nₚ).row z ((Nₚ).stress.symm (symmetricSquareProduct Model u v))=
      site.slope⁻¹ • ((Nₚ).frame z).adjoint
        ((firstJetNormal (fderiv ℝ B z)).starProjection (fderiv ℝ (fderiv ℝ B) z u v))
    rw [(Nₚ).shape z hz u v,jets.1,jets.2 u v]
    change ((site.scale:ℝ)*site.slope)⁻¹ • _=_
    simp only [map_smul,smul_smul,mul_inv_rev]

local notation "Nd" => R.dividedEquation part₀ regular cc inside

/-- Every menu uses the same angular data and unchanged Gram projection
in the divided chart. Both the chosen multipliers and their integrals
are therefore the original ones. -/
def OriginalSpatialSiteRoom.dividedCover (z : (Nd).domain) :
    PhysicalMeanCover Nd z.val z.property R.packet.commonBody where
  count:=(Aₚ z).count
  menu:=fun i=>
    { count:=((Aₚ z).menu i).count,count_pos:=((Aₚ z).menu i).count_pos,
      dim:=((Aₚ z).menu i).dim,coordinates:=((Aₚ z).menu i).coordinates,
      law:=((Aₚ z).menu i).law,mark:=((Aₚ z).menu i).mark,
      integrable:=((Aₚ z).menu i).integrable }
  signed:=(Aₚ z).signed
  mask:=(Aₚ z).mask
  guard:=(Aₚ z).guard
  partition:=(Aₚ z).partition

local notation "Ad" => R.dividedCover part₀ regular cc inside

def OriginalSpatialSiteRoom.dividedGaussian (order:ℕ) :
    SpatialGaussianFamily (site:=site) (i:=idx) Ad (Fin R.packet.count) :=
  let G := R.gaussian part₀ regular cc inside order
  { labels:=G.labels,haar:=G.haar,additiveHaar:=G.additiveHaar,compactAngle:=G.compactAngle,
    weights:=G.weights,weightsContinuous:=G.weightsContinuous,law:=G.law,jacobian:=G.jacobian,
    nonzeroJacobian:=G.nonzeroJacobian,transport:=G.transport,menu:=G.menu,
    measurableDamping:=G.measurableDamping,positiveDamping:=G.positiveDamping,centers:=G.centers,
    offsets:=G.offsets,radius:=G.radius,plan:=G.plan,shrink:=G.shrink,order:=G.order }


/-- The two frequencies are evaluated on the same mark of the same divided
Gaussian family. Both transition derivatives appear because the chart can
move between the physical lattice site and the registered reference. -/
theorem OriginalSpatialSiteRoom.divided_draw_frequency_difference
    (order:ℕ) (j:Fin R.packet.count) (θ:R.packet.commonBody)
    (v:{s:ℝ//0<s}) (J:ℕ) (first:1≤J) (rate value fee:ℝ)
    (values:R.packet.PolynomialGaussianBounds r rate value)
    (K:Set Model) (compact:IsCompact K) (conv:Convex ℝ K) (insideK:K⊆R.active)
    (paid:R.packet.JointCoefficientPrice J v K fee) (d:ℝ)
    {c z:Model} (hc:c∈K) (hz:z∈K) (C Z:Model→L[ℝ]Model) :
    let G:=R.dividedGaussian part₀ regular cc inside order
    let atSite:=((G.menu j).mark θ (d,c)).frequency
    let atRef:=((G.menu j).mark θ (d,z)).frequency
    ‖atSite.comp C-atRef.comp Z‖≤
      ((fee/(v:ℝ))*dist c z)*‖C‖+value*‖C-Z‖ := by
  intro G atSite atRef
  let P:=R.packet
  let bare:=fun x:Model=>(P.original j).frequency
    (x,(P.original j).offset x+P.samplingRadius • (P.key j θ).val)
  have eqn(x:Model)(hx:x∈K):((G.menu j).mark θ (d,x)).frequency=bare x:=by
    change R.ground.gate x • bare x=bare x
    rw [(R.ground.plateau x (subset_closure (insideK hx))).eq_of_nhds,one_smul]
  have variation:=P.fixed_sheet_frequency_variation j R.compact v J first fee K compact conv
    (insideK.trans R.subset) paid (P.key j θ) z c hz hc
  have diff:‖atSite-atRef‖≤(fee/(v:ℝ))*dist c z:=by
    dsimp only [atSite,atRef]
    rw [eqn c hc,eqn z hz,dist_eq_norm]
    exact variation
  have full:=(R.gaussian_mark_bounds part₀ regular cc inside order rate value values j θ
    ⟨z,insideK hz⟩ d).2
  have bound:‖atRef‖≤value:=(le_max_left _ _).trans full
  have algebra:atSite.comp C-atRef.comp Z=(atSite-atRef).comp C+atRef.comp (C-Z):=by
    ext x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [algebra]
  exact (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right diff (norm_nonneg _)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg _))))

#print axioms OriginalSpatialSiteRoom.divided_draw_frequency_difference

/-- Read the registered frequency at its physical lattice site and transport it to the
uncut frequency at the reference. The cutoff only needs to equal one at the site. -/
theorem OriginalSpatialSiteRoom.divided_draw_frequency_to_window
    (order:ℕ) (j:Fin R.packet.count) (θ:R.packet.commonBody)
    (v:{s:ℝ//0<s}) (J:ℕ) (first:1≤J) (rate value fee:ℝ)
    (values:R.packet.PolynomialGaussianBounds r rate value)
    (K:Set Model) (compact:IsCompact K) (conv:Convex ℝ K) (subset:K⊆R.packet.window)
    (paid:R.packet.JointCoefficientPrice J v K fee) (d:ℝ)
    {c z:Model} (active:c∈R.active) (hc:c∈K) (hz:z∈K) (C Z:Model→L[ℝ]Model) :
    let G:=R.dividedGaussian part₀ regular cc inside order
    let atSite:=((G.menu j).mark θ (d,c)).frequency
    let field:=R.packet.original j
    let atRef:=field.frequency (z,field.offset z+R.packet.samplingRadius • (R.packet.key j θ).val)
    ‖atSite.comp C-atRef.comp Z‖≤
      (fee/(v:ℝ)*dist c z)*‖C‖+value*‖C-Z‖ := by
  intro G atSite field atRef
  let bare:=fun x:Model=>field.frequency (x,field.offset x+R.packet.samplingRadius • (R.packet.key j θ).val)
  have siteEq:atSite=bare c:=by
    change R.ground.gate c • bare c=bare c
    rw [(R.ground.plateau c (subset_closure active)).eq_of_nhds,one_smul]
  have moved:=R.packet.fixed_sheet_frequency_variation j R.compact v J first fee
    K compact conv subset paid (R.packet.key j θ) z c hz hc
  have diff:‖atSite-atRef‖≤fee/(v:ℝ)*dist c z:=by
    rw [siteEq,dist_eq_norm]
    exact moved
  let point:Model×NativeMarkSource 96 (R.packet.arity j):=
    (z,field.offset z+R.packet.samplingRadius • (R.packet.key j θ).val)
  let polynomial:=R.packet.sheetPolynomial j 1 point d
  have tuple:=values z (subset hz) j R.packet.samplingRadius
    ⟨R.packet.radius_pos.le,R.sample_eq.le⟩ (R.packet.key j θ) d
  have bounded:‖polynomial.frequency‖≤value:=(le_max_left _ _).trans tuple.2
  have bound:‖atRef‖≤value:=by
    simpa only [polynomial,MaterialHaarRoom.sheetPolynomial,one_smul] using bounded
  have algebra:atSite.comp C-atRef.comp Z=(atSite-atRef).comp C+atRef.comp (C-Z):=by
    ext u
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [algebra]
  exact (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right diff (norm_nonneg _)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg _))))

#print axioms OriginalSpatialSiteRoom.divided_draw_frequency_to_window


/-- The divided-normal equation uses the same source columns as the
purchased joint Haar template. In particular a repeated numerical
column retains its own original label and product-law projection. -/
def OriginalSpatialSiteRoom.divided_template_readings {m₀:ℕ} (slots:Fin m₀≃Fin R.packet.count)
    (order:ℕ) : R.packet.FamilyReadings slots (R.dividedGaussian part₀ regular cc inside order) where
  coordinate z := (R.packet.menu z.val (R.subset z.property)).coordinates
  enumeration _ _ := slots
  label _ _ := rfl
  column z a j := ((R.packet.templateRaw_columns slots z.val (R.subset z.property) a j).1).trans
    (R.packet.common_column R.haar R.compact z.val (R.subset z.property) (slots j)).symm
  read z a := (R.packet.templateRaw_columns slots z.val (R.subset z.property) a a).2.2.1
  mask _ _ := rfl
  guard _ _ := rfl

theorem OriginalSpatialSiteRoom.dividedEnergy (order:ℕ) (j:Fin R.packet.count) :
    let G := R.dividedGaussian part₀ regular cc inside order
    GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j) :=
  let pol := R.polarization part₀ regular cc inside order j
  ⟨pol.active,pol.leading⟩

/-- Buy the radial source before choosing any Gaussian plan. On every
later allocated table its first frequency and its damping and chirp are
read at the same original sheet point and the same radial coordinate. -/
theorem OriginalSpatialSiteRoom.purchaseRadialFirstBall {y : Model}
    (N : NormalMeanChart S₀ h site.reference (site.chart idx) site.σ)
    (P : MaterialHaarRoom laws bounds N y)
    (back : (site.chart idx).symm y=x₀) (stress : N.stress=j₀) (metric : N.metric=fun _=>g₁)
    (sample : P.samplingRadius=r) (agree : EqOn N.forcing
      ((integerFeedbackStressRead j₀) ∘ chartTensorField (site.chart idx) site.demand.val) P.window)
    (haar : ∀j k,(laws j k).IsAddHaarMeasure) (compact : ∀j k,IsCompact (bounds j k))
    (t : ℝ) (ht : 0<t) (window : P.window=Metric.ball y t)
    (source : Metric.closedBall y (t/2)⊆CenteredGaussianMenu.sourceInterior site idx)
    (signed : ∀z,∀hz:z∈P.window,(P.menu z hz).Signed) (keepWindow : Bool := false) :
    ∃ R : OriginalSpatialSiteRoom (h:=h) site idx j₀ g₁
        (nativeRadialLaws laws) (nativeRadialBodies bounds) r x₀,
      ∃ labels : Fin P.count ≃ Fin R.packet.count,
        R.center=y ∧ R.normal=N ∧ R.radius=t/4 ∧ R.active=Metric.ball y (t/4) ∧
        R.ground.cut=(⟨1,2,one_pos,by norm_num⟩:ContDiffBump (0:Model)) ∧
        P.RadialGaussianReadings R.packet labels ∧ R.packet.window=P.window ∧
        (∀j,R.packet.arity (labels j)=P.arity j+1 ∧ R.packet.sheet (labels j)=P.sheet j) ∧
        (∀ m (slots : Fin m≃Fin P.count),
          EqOn (R.packet.templateRaw (slots.trans labels)) (P.templateRaw slots) P.window) ∧
        (∀ m (slots : Fin m≃Fin P.count) J v scalar price keep,
          P.PhysicalMeanPrice slots site idx J v scalar price keep →
          R.packet.PhysicalMeanPrice (slots.trans labels) site idx J v scalar price keep) ∧
        ∀ j,∃ read : nativeRadialBody (bounds (P.sheet j) (P.arity j)) ≃ᵐ
              nativeRadialBodies bounds (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
          MeasurePreserving read
            (compactMaterialHaar (nativeRadialBody (bounds (P.sheet j) (P.arity j)))
              (nativeRadialLaw (laws (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
          MeasurePreserving ((nativeRadialAngularKey _) ∘ read.symm)
            (R.packet.sheetLaw (labels j)) (P.sheetLaw j) ∧
          MaterialEstimateWithRows keepWindow
            (∀z∈P.window,∀θ,R.packet.fieldRatio (labels j) z θ=
              P.fieldRatio j z (nativeRadialAngularKey _ (read.symm θ)))
            (R.packet.basis=P.basis ∧ ∀z∈P.window,∀θ,
              let draw:=read.symm θ
              let key:=nativeRadialAngularKey _ draw
              let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
              let fresh:=R.packet.original (labels j)
              let old:=P.original j
              fresh.frequency (z,fresh.offset z+R.packet.samplingRadius • θ.val)=
                α • old.frequency (z,old.offset z+P.samplingRadius • key.val)) ∧
          ∀ part reg cc inside order (z : R.active) (θ : R.packet.commonBody) (d : ℝ),
            let mark := ((R.dividedGaussian part reg cc inside order).menu (labels j)).mark θ (d,z.val)
            let draw := read.symm (R.packet.key (labels j) θ)
            let key := nativeRadialAngularKey _ draw
            let old := P.original j
            let p := (z.val,old.offset z.val+P.samplingRadius • key.val)
            let α := 1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
            let coords := EuclideanSpace.equiv (Fin n) ℝ
            mark.frequency=α • old.frequency p ∧
            mark.damping=markHessianForm (α • old.angular.hessian p) coords Complex.imCLM ∧
            mark.chirp=markHessianForm (α • old.angular.hessian p) coords Complex.reCLM := by
  classical
  letI (j : H) (k : ℕ) : (laws j k).IsAddHaarMeasure := haar j k
  obtain ⟨P',labels,parameters,win,radii,originalBasis,_,_,layout,columns,raw,prices,field⟩ := P.radial_purchase_with_parameters haar compact
  have newHaar (j : H) : ∀ k,(nativeRadialLaws laws j k).IsAddHaarMeasure
    | 0 => haar j 0
    | k+1 => nativeRadialLaw_haar (laws j k)
  have newCompact (j : H) : ∀ k,IsCompact (nativeRadialBodies bounds j k)
    | 0 => compact j 0
    | k+1 => nativeRadialBody_compact (compact j k)
  have signed' (z : Model) (hz : z∈P'.window) : (P'.menu z hz).Signed := by
    have old : z∈P.window := win ▸ hz
    intro u hu
    obtain ⟨j,hj⟩ := signed z old u hu
    exact ⟨labels j,by rwa [←P'.vector_eq z hz,(columns z old j).2,P.vector_eq z old]⟩
  let R := OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=idx) N P' back stress metric
    (radii.trans sample) (win.symm ▸ agree) (fun j=>newHaar _ _) (fun j=>newCompact _ _)
    t ht (win.trans window) source signed'
  refine ⟨R,labels,rfl,rfl,rfl,rfl,rfl,parameters,win,layout,raw,fun m slots=>prices m slots L site idx,?_⟩
  intro j
  obtain ⟨read,pres,atDraw⟩ := field j
  refine ⟨read,pres,?_,?_,?_⟩
  · let K:=bounds (P.sheet j) (P.arity j)
    let μ₀:=laws (P.sheet j) (P.arity j)
    have back : MeasurePreserving read.symm (R.packet.sheetLaw (labels j))
        (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ₀)) := by
      refine ⟨read.symm.measurable,?_⟩
      rw [←pres.map_eq,Measure.map_map read.symm.measurable read.measurable,
        show (read.symm : _→_) ∘ read=id from funext read.symm_apply_apply,Measure.map_id]
    have angular : MeasurePreserving (nativeRadialAngularKey K)
        (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ₀)) (P.sheetLaw j) :=
      ⟨(nativeRadialAngularKey_continuous _).measurable,nativeRadialLaw_angular μ₀ K (compact _ _)⟩
    exact angular.comp back
  · apply MaterialEstimateWithRows.of_pair
    · intro z hz θ
      have same:=(atDraw z hz (read.symm θ)).2.2.2
      simpa only [read.apply_symm_apply] using same
    · refine ⟨originalBasis,?_⟩
      intro z hz θ
      have same:=(atDraw z hz (read.symm θ)).1
      simpa only [read.apply_symm_apply] using same
  intro part reg cc inside order z θ d mark draw key old p α coords
  have hz : z.val∈P.window := win ▸ R.subset z.property
  have h := atDraw z.val hz draw
  dsimp only at h
  rw [show read draw=R.packet.key (labels j) θ from read.apply_symm_apply _] at h
  let fresh := P'.original (labels j)
  let pt := (z.val,fresh.offset z.val+P'.samplingRadius • (R.packet.key (labels j) θ).val)
  have gate := (R.ground.plateau z.val (subset_closure z.property)).eq_of_nhds
  change R.ground.gate z.val • fresh.frequency pt=_ ∧
    R.ground.gate z.val • markHessianForm (fresh.angular.hessian pt) coords Complex.imCLM=_ ∧
    R.ground.gate z.val • markHessianForm (fresh.angular.hessian pt) coords Complex.reCLM=_
  rw [gate,one_smul,one_smul,one_smul]
  exact ⟨h.1,congrArg (fun A=>markHessianForm A coords Complex.imCLM) h.2.1,
    congrArg (fun A=>markHessianForm A coords Complex.reCLM) h.2.1⟩

/-- The original radial key fixes the material angle at the frozen site and the
common reference. The physical Gaussian frequency is the first slot of the same
mark that supplies the damping and the chirp. -/
theorem OriginalSpatialSiteRoom.purchaseRadialFirstBall_at_reference {y : Model}
    (N : NormalMeanChart S₀ h site.reference (site.chart idx) site.σ)
    (P : MaterialHaarRoom laws bounds N y)
    (back : (site.chart idx).symm y=x₀) (stress : N.stress=j₀) (metric : N.metric=fun _=>g₁)
    (sample : P.samplingRadius=r) (agree : EqOn N.forcing
      ((integerFeedbackStressRead j₀) ∘ chartTensorField (site.chart idx) site.demand.val) P.window)
    (haar : ∀j k,(laws j k).IsAddHaarMeasure) (compact : ∀j k,IsCompact (bounds j k))
    (t : ℝ) (ht : 0<t) (window : P.window=Metric.ball y t)
    (source : Metric.closedBall y (t/2)⊆CenteredGaussianMenu.sourceInterior site idx)
    (signed : ∀z,∀hz:z∈P.window,(P.menu z hz).Signed) (keepWindow : Bool := false) :
    ∃ R : OriginalSpatialSiteRoom (h:=h) site idx j₀ g₁
        (nativeRadialLaws laws) (nativeRadialBodies bounds) r x₀,
      ∃ labels : Fin P.count ≃ Fin R.packet.count,
        R.center=y ∧ R.normal=N ∧ R.radius=t/4 ∧ R.active=Metric.ball y (t/4) ∧
        R.ground.cut=(⟨1,2,one_pos,by norm_num⟩:ContDiffBump (0:Model)) ∧
        P.RadialGaussianReadings R.packet labels ∧ R.packet.window=P.window ∧
        (∀j,R.packet.arity (labels j)=P.arity j+1 ∧ R.packet.sheet (labels j)=P.sheet j) ∧
        (∀ m (slots : Fin m≃Fin P.count),
          EqOn (R.packet.templateRaw (slots.trans labels)) (P.templateRaw slots) P.window) ∧
        (∀ m (slots : Fin m≃Fin P.count) J v scalar price keep,
          P.PhysicalMeanPrice slots site idx J v scalar price keep →
          R.packet.PhysicalMeanPrice (slots.trans labels) site idx J v scalar price keep) ∧
        ∀ j,∃ read : nativeRadialBody (bounds (P.sheet j) (P.arity j)) ≃ᵐ
              nativeRadialBodies bounds (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
          MeasurePreserving read
            (compactMaterialHaar (nativeRadialBody (bounds (P.sheet j) (P.arity j)))
              (nativeRadialLaw (laws (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
          MeasurePreserving ((nativeRadialAngularKey _) ∘ read.symm)
            (R.packet.sheetLaw (labels j)) (P.sheetLaw j) ∧
          MaterialEstimateWithRows keepWindow
            (∀z∈P.window,∀θ,R.packet.fieldRatio (labels j) z θ=
              P.fieldRatio j z (nativeRadialAngularKey _ (read.symm θ)))
            (R.packet.basis=P.basis ∧ ∀z∈P.window,∀θ,
              let draw:=read.symm θ
              let key:=nativeRadialAngularKey _ draw
              let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
              let fresh:=R.packet.original (labels j)
              let old:=P.original j
              fresh.frequency (z,fresh.offset z+R.packet.samplingRadius • θ.val)=
                α • old.frequency (z,old.offset z+P.samplingRadius • key.val)) ∧
          ∀ part reg cc inside order (z : R.active) (θ : R.packet.commonBody) (d : ℝ),
            let mark := ((R.dividedGaussian part reg cc inside order).menu (labels j)).mark θ (d,z.val)
            let draw := read.symm (R.packet.key (labels j) θ)
            let key := nativeRadialAngularKey _ draw
            let old := P.original j
            let p := (z.val,old.offset z.val+P.samplingRadius • key.val)
            let α := 1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
            let coords := EuclideanSpace.equiv (Fin n) ℝ
            mark.frequency=α • old.frequency p ∧
            mark.damping=markHessianForm (α • old.angular.hessian p) coords Complex.imCLM ∧
            mark.chirp=markHessianForm (α • old.angular.hessian p) coords Complex.reCLM ∧
            α∈Icc (1:ℝ) (1+P.samplingRadius) ∧
            ∀(K:Set Model),IsCompact K → Convex ℝ K → K⊆P.window →
            ∀(v:{s:ℝ//0<s}) (J:ℕ),1≤J → ∀fee:ℝ,P.JointCoefficientPrice J v K fee →
            ∀zref∈K,z.val∈K → ∀transition:Model→L[ℝ]Model,
              let target := α • old.frequency (zref,old.offset zref+P.samplingRadius • key.val)
              ‖mark.frequency.comp transition-target.comp transition‖≤
                (1+P.samplingRadius)*((fee/(v:ℝ))*dist z.val zref)*‖transition‖ := by
  obtain ⟨R,labels,center,normal,rad,active,cut,readings,sameWindow,layout,table,mean,fields⟩ :=
    OriginalSpatialSiteRoom.purchaseRadialFirstBall N P back stress metric sample agree haar compact t ht
      window source signed (keepWindow:=keepWindow)
  refine ⟨R,labels,center,normal,rad,active,cut,readings,sameWindow,layout,table,mean,?_⟩
  intro j
  obtain ⟨read,measure,angular,ratio,evaluates⟩:=fields j
  refine ⟨read,measure,angular,ratio,?_⟩
  intro part reg cc inside order z θ d mark draw key old pt α coords
  have original:=evaluates part reg cc inside order z θ d
  have interval : (nativeRadialSourceSplit (P.arity j) draw.val).2∈nativeRadialInterval :=
    draw.property.2
  have range : α∈Icc (1:ℝ) (1+P.samplingRadius):=by
    have nonnegative:0≤(nativeRadialSourceSplit (P.arity j) draw.val).2+1/2:=by linarith [interval.1]
    have small:(nativeRadialSourceSplit (P.arity j) draw.val).2+1/2≤1:=by linarith [interval.2]
    exact ⟨le_add_of_nonneg_right (mul_nonneg P.radius_pos.le nonnegative),
      add_le_add_left (mul_le_of_le_one_right P.radius_pos.le small) 1⟩
  refine ⟨original.1,original.2.1,original.2.2,range,?_⟩
  intro K kc kv inWindow v J first fee paid zref href atSite transition target
  let bare:=fun a:Model=>old.frequency (a,old.offset a+P.samplingRadius • key.val)
  have moved:=P.fixed_sheet_frequency_variation j (fun l=>compact _ _) v J first fee K kc kv
    inWindow paid key zref z.val href atSite
  have eqn : mark.frequency.comp transition-target.comp transition=
      (α • (bare z.val-bare zref)).comp transition:=by
    change mark.frequency.comp transition-(α • bare zref).comp transition=_
    rw [show mark.frequency=α • bare z.val from original.1,smul_sub]
    rfl
  rw [eqn]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le range.1),dist_eq_norm]
  exact mul_le_mul range.2 moved (norm_nonneg _) (zero_le_one.trans (range.1.trans range.2))

open GlobalEmbedding.Offline _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.NewBatch09 in
/-- Evaluate the prepaid mean primitive on the exact divided table and
polarization of this source room. -/
theorem OriginalSpatialSiteRoom.divided_material_price {m₀:ℕ} (slots:Fin m₀≃Fin R.packet.count)
    (order J:ℕ) (v:{t:ℝ // 0<t}) (scalar price:ℝ)
    (paid:R.packet.PhysicalMeanPrice slots site idx J v scalar price) :
    let G:=R.dividedGaussian part₀ regular cc inside order
    let pol:=R.dividedEnergy part₀ regular cc inside order
    ForcingJet J v (Nd).domain ((Nd).domain∩site.obs idx)
      ((Nd).materialMeanDifference Ad (G.table pol) site.demand scalar 0) price ∧
    (∀ z:(Nd).domain,z.val∈site.obs idx→∀ j:Fin R.packet.count,
      (Ad z).guard (G.labels z j).1=1→0<(Ad z).selected 0 scalar
        ((Nd).readGlobalMeanTensor site.demand z.val) (G.labels z j).1 (G.labels z j).2) ∧
    price≤price*site.δ^(-1:ℝ) := by
  intro G pol
  exact paid h Nd rfl R.subset _ R.packet.commonBody Ad G pol
    (R.divided_template_readings part₀ regular cc inside slots order)

open GlobalEmbedding.Offline _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.NewBatch09 in
theorem OriginalSpatialSiteRoom.divided_material_price_with_floor {m₀:ℕ} (slots:Fin m₀≃Fin R.packet.count)
    (order J:ℕ) (v:{t:ℝ // 0<t}) (scalar price:ℝ)
    (paid:R.packet.PhysicalMeanPrice slots site idx J v scalar price (keepFloor:=true)) :
    let G:=R.dividedGaussian part₀ regular cc inside order
    let pol:=R.dividedEnergy part₀ regular cc inside order
    ForcingJet J v (Nd).domain ((Nd).domain∩site.obs idx)
      ((Nd).materialMeanDifference Ad (G.table pol) site.demand scalar 0) price ∧
    (∀ z:(Nd).domain,z.val∈site.obs idx→∀ j:Fin R.packet.count,
      (Ad z).guard (G.labels z j).1=1→1≤(Ad z).selected 0 scalar
        ((Nd).readGlobalMeanTensor site.demand z.val) (G.labels z j).1 (G.labels z j).2) ∧
    price≤price*site.δ^(-1:ℝ) := by
  intro G pol
  exact paid h Nd rfl R.subset _ R.packet.commonBody Ad G pol
    (R.divided_template_readings part₀ regular cc inside slots order)

/-- For every intensity and every degree the transformed table reads
the very same operator. This identifies the full triangular recurrence
and the selected stress difference in the normalization used for the
mixed-site block. -/
theorem OriginalSpatialSiteRoom.divided_table_reads (order:ℕ) (C₀:ℝ) :
    let G := R.dividedGaussian part₀ regular cc inside order
    let pol := R.dividedEnergy part₀ regular cc inside order
    let T := G.table pol
    let old := R.table part₀ regular cc inside order
    (∀ z:(Nd).domain,∀ k B,(Ad z).selected k C₀ B=(Aₚ z).selected k C₀ B) ∧
    (∀ k (t:MeanIntensityField Ad),T.operator k t=old.operator k t) ∧
    ∀ k,(Nd).materialMeanDifference Ad T site.demand C₀ k =
      (Nₚ).materialMeanDifference Aₚ old site.demand C₀ k := by
  intro G pol T old
  refine ⟨fun _ _ _=>rfl,fun _ _=>rfl,?_⟩
  intro k
  rfl

/-- The same jointly smooth polynomial mark, signed density, and compact
center buffer certify the coefficient of the divided family. -/
def OriginalSpatialSiteRoom.dividedCoefficient (order:ℕ) (j:Fin R.packet.count)
    (t:MeanIntensityField Aₚ) (E₁:(R.gaussian part₀ regular cc inside order).Coefficients j t) :
    (R.dividedGaussian part₀ regular cc inside order).Coefficients j t where
  buffer:=E₁.buffer
  openBuffer:=E₁.openBuffer
  centers:=E₁.centers
  inside:=E₁.inside
  placed:=E₁.placed
  raw:=E₁.raw
  smooth:=E₁.smooth
  marks:=E₁.marks
  density:=E₁.density
  smoothDensity:=E₁.smoothDensity
  certified:=E₁.certified
  compactCenters:=E₁.compactCenters
  compact:=E₁.compact
  contains:=E₁.contains
  definite:=E₁.definite

theorem OriginalSpatialSiteRoom.divided_stage_coefficients (order:ℕ) (C₀:ℝ) :
    let G := R.dividedGaussian part₀ regular cc inside order
    let pol := R.dividedEnergy part₀ regular cc inside order
    let T := G.table pol
    let target := fun z:(Nd).domain=>(Nd).readGlobalMeanTensor site.demand z.val
    ∀ k,∃ E₁:∀ j,G.Coefficients j (constructedMeanGrade Ad target C₀ T.operator k).2,
      ∀ j,closure (Nd).domain⊆interior (E₁ j).compactCenters := by
  intro G pol T target k
  obtain ⟨E,thick⟩ := (R.recursive_intensities part₀ regular cc inside order C₀ k).2
  exact ⟨fun j=>R.dividedCoefficient part₀ regular cc inside order j _ (E j),thick⟩

/-- In the chart used by the mixed-site estimates, the exact selected
grade-zero density is strictly positive simultaneously on all labels
once the physical target bound has been inserted in the amplitude. -/
theorem OriginalSpatialSiteRoom.divided_positive_price (order:ℕ) :
    let G := R.dividedGaussian part₀ regular cc inside order
    ∃ rate>0,∀ bound C₀:ℝ,0≤bound → rate*(1+bound)≤C₀→∀ z:(Nd).domain,
      ∀ j:Fin R.packet.count,∀ H₁:StrongDual ℝ S₀,‖H₁‖≤bound →
        0<(Ad z).selected 0 C₀ H₁ (G.labels z j).1 (G.labels z j).2 :=
  R.positive_intensity part₀ regular cc inside order

end PlacedFiniteMaterialTables


section GlobalReachedGaussianTables

open _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence Convergence.Smoothing
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)}
  {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)

local notation "chartOf" x:arg => site.chart (owner x)
local notation "activeOf" x:arg => (R x).active
local notation "coreOf" x:arg => (R x).center

/-- The finite set of original material points and the one physical
partition used in every later Gaussian table. The Euclidean weights are
the zero extensions from these same charts. -/
structure ReachedGaussianPartition where
  labels : Finset M
  width : M→ℝ
  gap : ℝ
  positiveGap : 0<gap
  buffer : ∀ x,0<width x ∧ Metric.closedBall (coreOf x) (width x)⊆activeOf x ∩ (chartOf x).target
  gap_le : ∀ x∈labels,gap≤width x/2
  covers : ∀ p:M,∃ x∈labels,p∈(chartOf x).source ∩ (chartOf x) ⁻¹' Metric.ball (coreOf x) (width x/2)
  part : SmoothPartitionOfUnity ↥labels IM M (univ:Set M)
  subordinate : part.IsSubordinate (fun i => (chartOf i.val).source ∩
    (chartOf i.val) ⁻¹' Metric.ball (coreOf i.val) (width i.val/2))
  sum : ∀ p:M,∑ i,part i p=1
  charts : ∀ i:↥labels,let f₀ := materialChartPart (chartOf i.val) (part i)
    ContDiff ℝ ∞ f₀ ∧ HasCompactSupport f₀ ∧ tsupport f₀⊆activeOf i.val ∧
    EqOn f₀ ((part i:M→ℝ) ∘ ((chartOf i.val).symm:Model→M)) (chartOf i.val).target ∧
    (∀ z,f₀ z∈Icc (0:ℝ) 1) ∧
    (∀ z∈(chartOf i.val).target,∀ k:ℕ,iteratedFDeriv ℝ k f₀ z=
      iteratedFDeriv ℝ k ((part i:M→ℝ) ∘ ((chartOf i.val).symm:Model→M)) z) ∧
    ∀ k:ℕ,tsupport (iteratedFDeriv ℝ k f₀)⊆activeOf i.val
  prices : ∀ J:ℕ,∃ b>0,∀ i:↥labels,∀ k≤J,∀ z:Model,
    ‖iteratedFDeriv ℝ k (materialChartPart (chartOf i.val) (part i)) z‖≤b

  amplitudeBase : SmoothPartitionOfUnity ↥labels IM M (univ:Set M)
  squares : part=materialSquarePartition amplitudeBase

private theorem original_mixed_chart_maximal (i : L) :
    site.chart i∈IsManifold.maximalAtlas IM ∞ M :=
  nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale

/-- Select the finite physical cover using half of each purchased source
radius. Compactness selects labels and does not decrease their radii. -/
theorem exists_reached_gaussian_partition_with_width :
    ∃F₀:ReachedGaussianPartition R,F₀.width=(fun x=>(R x).radius/2) := by
  classical
  let width:=fun x:M=>(R x).radius/2
  have buffer (x:M):0<width x ∧ Metric.closedBall (coreOf x) (width x)⊆activeOf x ∩ (chartOf x).target:=by
    have hr:0<(R x).radius:=(R x).positive
    refine ⟨half_pos hr,?_⟩
    intro z hz
    have h:z∈activeOf x:=Metric.closedBall_subset_ball (half_lt_self hr) hz
    exact ⟨h,(R x).normal.inside ((R x).packet.inDomain ((R x).subset h))⟩
  let B:=fun x:M=>(chartOf x).source∩(chartOf x) ⁻¹' Metric.ball (coreOf x) (width x/2)
  have bo (x:M):IsOpen (B x):=(chartOf x).continuousOn.isOpen_inter_preimage (chartOf x).open_source Metric.isOpen_ball
  have all:(univ:Set M)⊆⋃x,B x:=by
    intro x _
    have target:(coreOf x)∈(chartOf x).target:=(R x).normal.inside (R x).inside
    refine mem_iUnion.mpr ⟨x,?_,?_⟩
    · simpa only [(R x).material] using (chartOf x).map_target target
    · have same:(chartOf x) x=coreOf x:=
        (congrArg (fun z:M=>(chartOf x) z) (R x).material.symm).trans ((chartOf x).right_inv target)
      change (chartOf x) x∈Metric.ball (coreOf x) (width x/2)
      rw [same]
      exact Metric.mem_ball_self (half_pos (buffer x).1)
  obtain ⟨I,chosen⟩:=isCompact_univ.elim_finite_subcover B bo all
  have cover (z:M):∃x∈I,z∈B x:=mem_iUnion₂.mp (chosen (mem_univ z))
  let rad:=insert 1 (I.image (fun x=>width x/2))
  have present:rad.Nonempty:=⟨1,Finset.mem_insert_self _ _⟩
  let gap:=rad.min' present
  have pos:0<gap:=by
    have hg:=rad.min'_mem present
    rcases Finset.mem_insert.mp hg with h|h
    · change 0<rad.min' present
      rw [h] <;> exact one_pos
    · obtain ⟨x,_,eq⟩:=Finset.mem_image.mp h
      change 0<rad.min' present
      rw [←eq]
      exact half_pos (buffer x).1
  have floor (x) (hx:x∈I):gap≤width x/2:=
    rad.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  have coverI:(univ:Set M)⊆⋃i:↥I,B i.val:=by
    intro z _
    obtain ⟨x,hx,hit⟩:=cover z
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hit⟩
  obtain ⟨p,sub⟩:=SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ
    (fun i:↥I=>B i.val) (fun i=>bo i.val) coverI
  let q := materialSquarePartition p
  have subq : q.IsSubordinate (fun i:↥I => (chartOf i.val).source ∩
      (chartOf i.val) ⁻¹' Metric.ball (coreOf i.val) (width i.val/2)) :=
    materialSquarePartition_subordinate p sub
  have collar (i:↥I) : Metric.closedBall (coreOf i.val) (width i.val)⊆
      (chartOf i.val).target ∩ activeOf i.val :=
    fun _ hz => ⟨((buffer i.val).2 hz).2,((buffer i.val).2 hz).1⟩
  obtain ⟨each,_,price⟩ := finite_euclidean_material_partition q (fun i:↥I=>chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) (fun i=>coreOf i.val)
    (fun i=>width i.val) (fun i=>activeOf i.val) (fun i=>subq i) collar
  refine ⟨⟨I,width,gap,pos,buffer,floor,cover,q,subq,?_,?_,price,p,rfl⟩,rfl⟩
  · intro x
    exact materialSquareAmplitude_sum_sq p x
  · intro i
    obtain ⟨reg,compact,_,support,range,jets,interiorSupport⟩ := each i
    exact ⟨reg,compact,support,materialChartPart_on_target (chartOf i.val) (q i),range,jets,interiorSupport⟩


/-- This number depends on the original finite chart index and dimension.
The reached centers, root width and global Gaussian tables come later. -/
def physicalMaterialOverlap (M₀:Type*) [TopologicalSpace M₀] [ChartedSpace Model M₀]
    [T2Space M₀] [IsManifold IM ∞ M₀] [BoundarylessManifold IM M₀] [CompactSpace M₀]
    (L₀:Type*) [Fintype L₀] : ℕ :=
  (exists_quantitative_material_partition (n:=n) (M:=M₀) (L₀:=L₀)).choose

/-- Certificates for the bumps actually used by the partition of a
reached Gaussian family, in the same chart and at the same center. -/
def ReachedGaussianPartition.PhysicalBumps (E₀:ReachedGaussianPartition R) (w:ℝ) : Prop :=
  ∃ hw:0<w,w≤1 ∧
    let scale:{s:ℝ//0<s}:=⟨w,hw⟩
    let bump:=fun i:↥E₀.labels=>materialPhysicalBump (chartOf i.val) (coreOf i.val) scale
    (∀i:↥E₀.labels,Metric.closedBall (coreOf i.val) (4*w)⊆activeOf i.val∩(chartOf i.val).target) ∧
    (∀p:M,∃i:↥E₀.labels,bump i p=1) ∧
    (∀p:M,(Finset.univ.filter (fun i:↥E₀.labels=>p∈tsupport (bump i))).card≤
      physicalMaterialOverlap (n:=n) M L) ∧
    (∀i:↥E₀.labels,tsupport (E₀.amplitudeBase i:M→ℝ)=tsupport (bump i)) ∧
    ∀i p,materialSquareAmplitude E₀.amplitudeBase i p=bump i p*(Real.sqrt (∑ j,(bump j p)^2))⁻¹

/-- Choose the labels before the Gaussian plans are built. Their amplitudes
are the normalized fixed-profile bumps of the original common flight scale. -/
theorem exists_reached_gaussian_partition_on_flight (w:ℝ) (hw:0<w) (small:w≤1)
    (room:∀x:M,(R x).radius=32*w) :
    ∃E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
      E₀.PhysicalBumps R w := by
  classical
  let scale:{s:ℝ//0<s}:=⟨w,hw⟩
  let width:=fun x:M=>(R x).radius/2
  have centerTarget (x:M):coreOf x∈(chartOf x).target:=(R x).normal.inside (R x).inside
  have full (x:M):0<width x ∧ Metric.closedBall (coreOf x) (width x)⊆activeOf x∩(chartOf x).target:=by
    have positive:0<(R x).radius:=(R x).positive
    refine ⟨half_pos positive,?_⟩
    intro z hz
    have here:z∈activeOf x:=Metric.closedBall_subset_ball (half_lt_self positive) hz
    exact ⟨here,(R x).normal.inside ((R x).packet.inDomain ((R x).subset here))⟩
  have buf (x:M):Metric.closedBall (coreOf x) (4*w)⊆activeOf x∩(chartOf x).target:=by
    apply (Metric.closedBall_subset_closedBall ?_).trans (full x).2
    dsimp [width]
    rw [room x]
    linarith
  obtain ⟨I,p,cover,sub,support,overlap,chart,actual⟩ :=
    (exists_quantitative_material_partition (n:=n) (M:=M) (L₀:=L)).choose_spec
      site.chart (fun l=>original_mixed_chart_maximal (site:=site) l)
      owner (fun x=>coreOf x) centerTarget (fun x=>(R x).material) scale
      (fun x=>(buf x).trans inter_subset_right)
  have eight (x:M):width x/2=8*w:=by dsimp [width]; rw [room x]; ring
  have covered (x:M):∃y∈I,x∈(chartOf y).source∩(chartOf y) ⁻¹' Metric.ball (coreOf y) (width y/2):=by
    obtain ⟨y,hy,src,«near»⟩:=cover x
    refine ⟨y,hy,src,?_⟩
    change dist ((chartOf y) x) (coreOf y)<width y/2
    rw [eight]
    change dist ((chartOf y) x) (coreOf y)<2*w at «near»
    linarith only [«near»,hw]
  have subp:p.IsSubordinate (fun i:↥I=>(chartOf i.val).source∩
      (chartOf i.val) ⁻¹' Metric.ball (coreOf i.val) (width i.val/2)):=by
    simpa only [eight] using sub
  let q:=materialSquarePartition p
  have subq:=materialSquarePartition_subordinate p subp
  have collar (i:↥I):Metric.closedBall (coreOf i.val) (width i.val)⊆(chartOf i.val).target∩activeOf i.val:=
    fun _ hz=>⟨((full i.val).2 hz).2,((full i.val).2 hz).1⟩
  obtain ⟨each,_,prices⟩:=finite_euclidean_material_partition q (fun i:↥I=>chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val))
    (fun i=>coreOf i.val) (fun i=>width i.val) (fun i=>activeOf i.val) (fun i=>subq i) collar
  let E₀:ReachedGaussianPartition R:=
    ⟨I,width,8*w,by positivity,full,(fun x _=>(eight x).ge),covered,q,subq,
      materialSquareAmplitude_sum_sq p,(fun i=>by
        obtain ⟨reg,cc,_,subt,range,jets,supported⟩:=each i
        exact ⟨reg,cc,subt,materialChartPart_on_target (chartOf i.val) (q i),range,jets,supported⟩),
      prices,p,rfl⟩
  refine ⟨E₀,rfl,hw,small,fun i=>buf i.val,?_,overlap,support,actual⟩
  intro x
  obtain ⟨y,hy,src,«near»⟩:=cover x
  exact ⟨⟨y,hy⟩,materialPhysicalBump_one _ _ scale src «near».le⟩

theorem exists_reached_gaussian_partition : Nonempty (ReachedGaussianPartition R) :=
  ⟨(exists_reached_gaussian_partition_with_width R).choose⟩

variable (E₀ : ReachedGaussianPartition R)

/-- This is the physical oscillatory amplitude. On every chart its square
is precisely the mask consumed by the two-position Gaussian table. -/
def ReachedGaussianPartition.amplitude (i : ↥E₀.labels) : M→ℝ :=
  materialSquareAmplitude E₀.amplitudeBase i


/-- The transition and amplitude constants are fixed by the original
unscaled atlas, compact material windows, and requested order. -/
def materialNativeAmplitudePrice {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) (J:ℕ) : ℝ :=
  let transitions:=compact_material_native_transition_price base.chart base.smoothChart geometry.window
    (fun j=>(geometry.closed j).isCompact) geometry.inside J
  (quantitative_material_amplitude_observer_prices (n:=n) (M:=M) J
    (physicalMaterialOverlap (n:=n) M L₀) transitions.choose transitions.choose_spec.1).choose

/-- An observer pays only the actual overlap: its material point and
the active bump both lie in the corresponding original compact chart
windows. The fee is independent of scale and of the chosen centers. -/
theorem ReachedGaussianPartition.physical_amplitude_observer (w:ℝ)
    (bumps:E₀.PhysicalBumps R w) (scaleSmall:(site.scale:ℝ)≤1) (J:ℕ) (o:L)
    (Z:Set Model) (observed:Z⊆CenteredGaussianMenu.sourceInterior site o) :
    ∃pos:0<w,∀i:↥E₀.labels,WeightedJetBound J (⟨w,pos⟩:{s:ℝ//0<s}) Z
      ((E₀.amplitude R i) ∘ ((site.chart o).symm:Model→M))
      (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ J) := by
  obtain ⟨hw,small,inner,covered,overlap,_,amplitude⟩:=bumps
  let scale:{s:ℝ//0<s}:=⟨w,hw⟩
  let shape:=fun i:↥E₀.labels=>materialPhysicalBump (chartOf i.val) (coreOf i.val) scale
  let trans:=compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l=>(site.closed l).isCompact) site.inside J
  let A:=trans.choose
  have one:1≤A:=trans.choose_spec.1
  let cost:=quantitative_material_amplitude_observer_prices (n:=n) (M:=M) J
    (physicalMaterialOverlap (n:=n) M L) A one
  refine ⟨hw,?_⟩
  apply cost.choose_spec.2 (fun i:↥E₀.labels=>chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) (fun i=>coreOf i.val)
    scale small (fun i=>(inner i).trans inter_subset_right) covered overlap E₀.amplitudeBase amplitude
    (site.chart o) (original_mixed_chart_maximal (site:=site) o) Z
    (fun z hz=>(interior_subset (observed hz)).1)
  intro i z hz live k positive enough
  let x:=(site.chart o).symm z
  have atObserver:z∈(site.chart o).target ∧ x∈site.window o:=interior_subset (observed hz)
  have inOwner:=materialPhysicalBump_support_read (chartOf i.val) (coreOf i.val) scale
    ((inner i).trans inter_subset_right) live
  have active:(chartOf i.val) x∈activeOf i.val:=(inner i (Metric.mem_closedBall.mpr inOwner.2)).1
  have gain:(chartOf i.val) x∈CenteredGaussianMenu.sourceInterior site (owner i.val):=
    (R i.val).source (subset_closure active)
  have member:(chartOf i.val).symm ((chartOf i.val) x)∈site.window (owner i.val):=(interior_subset gain).2
  rw [(chartOf i.val).left_inv inOwner.1] at member
  exact trans.choose_spec.2 (owner i.val) o (site.center (owner i.val)) (site.center o) site.scale
    scaleSmall k positive enough z atObserver.1 ⟨member,atObserver.2⟩

theorem ReachedGaussianPartition.amplitude_data :
    (∀ i,(ContMDiff IM 𝓘(ℝ,ℝ) ∞ (E₀.amplitude R i)) ∧
      (∀ x,(E₀.amplitude R i x)∈Icc (0:ℝ) 1) ∧
      tsupport (E₀.amplitude R i)=tsupport (E₀.part i : M→ℝ) ∧
      ∀ x,E₀.part i x=(E₀.amplitude R i x)^2) ∧
    (∀ x:M,∑ i,(E₀.amplitude R i x)^2=1) ∧
    let a := fun i : ↥E₀.labels => materialChartPart (chartOf i.val) (E₀.amplitude R i)
    (∀ i,ContDiff ℝ ∞ (a i) ∧ HasCompactSupport (a i) ∧ tsupport (a i)⊆activeOf i.val ∧
      materialChartPart (chartOf i.val) (E₀.part i)=(fun z=>(a i z)^2)) ∧
      ∀ J:ℕ,∃ C>0,∀ i,∀ k≤J,∀ z:Model,‖iteratedFDeriv ℝ k (a i) z‖≤C := by
  classical
  let p := E₀.amplitudeBase
  have same (i:↥E₀.labels) : tsupport (E₀.part i : M→ℝ)=tsupport (p i : M→ℝ) := by
    rw [E₀.squares]
    exact materialSquarePartition_tsupport p i
  have ownerSupport (i:↥E₀.labels) : tsupport (p i : M→ℝ)⊆(chartOf i.val).source := by
    rw [←same i]
    exact (E₀.subordinate i).trans inter_subset_left
  obtain ⟨each,_,price⟩ := materialSquarePartition_chart p (fun i:↥E₀.labels=>chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) ownerSupport
  refine ⟨?_,materialSquareAmplitude_sum_sq p,?_,price⟩
  · intro i
    refine ⟨materialSquareAmplitude_contMDiff p i,
      fun x=>⟨materialSquareAmplitude_nonneg p i x,materialSquareAmplitude_le_one p i x⟩,
      (materialSquareAmplitude_tsupport p i).trans (same i).symm,?_⟩
    intro x
    exact congrArg (fun q : SmoothPartitionOfUnity ↥E₀.labels IM M (univ:Set M) => q i x) E₀.squares
  · intro i
    obtain ⟨reg,cc,image,square⟩ := each i
    refine ⟨reg,cc,?_,?_⟩
    · rw [image,←same i]
      rintro _ ⟨x,hx,rfl⟩
      have half := (E₀.subordinate i hx).2
      have full := Metric.mem_closedBall.mpr
        ((Metric.mem_ball.mp half).le.trans (half_le_self (E₀.buffer i.val).1.le))
      exact ((E₀.buffer i.val).2 full).1
    · rw [E₀.squares]
      exact square

abbrev ReachedGaussianPartition.equation (i : ↥E₀.labels) :=
  (R i.val).allocatedNormal (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1

abbrev ReachedGaussianPartition.cover (i : ↥E₀.labels) :=
  (R i.val).allocatedCover (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1

abbrev ReachedGaussianPartition.gaussian (order : ℕ) (i : ↥E₀.labels) :=
  (R i.val).gaussian (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order

abbrev ReachedGaussianPartition.energy (order : ℕ) (i : ↥E₀.labels) :=
  (R i.val).polarization (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order

abbrev ReachedGaussianPartition.table (order : ℕ) (i : ↥E₀.labels) :=
  (E₀.gaussian R order i).table (E₀.energy R order i)

/-- For each later order the exact physical Gaussian tables, with their
native mother positions, are used both for the finite mean and its placed
correction. One choice of all local fields realizes the target in every
observer and for every observer derivative. -/
theorem ReachedGaussianPartition.place_tables (order : ℕ) (intensity : ℝ) :
    let eqn := E₀.equation R
    let cov := E₀.cover R
    let tab := E₀.table R order
    let Δ := fun i => (eqn i).materialMeanDifference (cov i) (tab i) site.demand intensity 0
    let lead := fun i => (eqn i).primaryMeanLeadingOnChart (cov i) (tab i) site.demand intensity
    let K := fun i : ↥E₀.labels => Metric.closedBall (coreOf i.val) (E₀.width i.val)
    (∀ J:ℕ,∃ B≥0,∀ i,∀ k≤J,∀ z∈K i,‖iteratedFDeriv ℝ k (Δ i) z‖≤B) ∧
    ∃ fields : ↥E₀.labels→QuarticMeanField n M,(∀ i,tsupport (fields i).field⊆tsupport (E₀.part i)) ∧
      ∀ (j : S≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back := fun i : ↥E₀.labels => ((chartOf i.val):M→Model) ∘ (obs.symm:Model→M)
        let loss := fun z => integerFeedbackStressRead j (chartTensorField obs site.demand.val z) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ fields).field) z)
        let paid := fun z => ∑ i,(E₀.part i (obs.symm z)) • ((lead i (back i z)).comp
          (meanObserverStressMap j (eqn i).stress (fderiv ℝ (back i) z)))
        EqOn loss paid obs.target ∧ ∀ k:ℕ,EqOn (iteratedFDerivWithin ℝ k loss obs.target)
          (iteratedFDerivWithin ℝ k paid obs.target) obs.target := by
  classical
  intro eqn cov tab Δ lead K
  have inside (i : ↥E₀.labels) : K i⊆(eqn i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  have compact (i : ↥E₀.labels) : IsCompact (K i) := isCompact_closedBall _ _
  have smooth (i : ↥E₀.labels) : ContDiffOn ℝ ∞ (Δ i) (eqn i).domain :=
    (R i.val).table_smooth (materialChartPart (chartOf i.val) (E₀.part i))
      (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order intensity
  have buffers (i : ↥E₀.labels) : tsupport (E₀.part i)⊆(chartOf i.val).source ∩ (chartOf i.val) ⁻¹' K i := by
    intro p hp
    obtain ⟨src,half⟩ := E₀.subordinate i hp
    exact ⟨src,Metric.mem_closedBall.mpr ((Metric.mem_ball.mp half).le.trans
      (half_le_self (E₀.buffer i.val).1.le))⟩
  constructor
  · intro J
    obtain ⟨B,positive,buy⟩ := exists_compact_coefficient_jet_price K compact Δ
      (fun i z hz=>(smooth i).contDiffAt ((eqn i).openDomain.mem_nhds (inside i hz))) 0 J
    exact ⟨B,positive,fun i k hk z hz=>by simpa only [Nat.add_zero] using buy i k hk z hz⟩
  · have scale : site.σ≠0 := mul_ne_zero site.scale.property.ne' site.slope_ne
    obtain ⟨fields,support,_,read⟩ := finite_placed_material_table_zero site.reference site.σ site.smooth
      scale site.demand intensity (fun i:↥E₀.labels=>chartOf i.val)
      (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) eqn
      (fun i:↥E₀.labels=>(R i.val).packet.commonBody) cov tab smooth E₀.part K compact inside buffers
    exact ⟨fields,support,read⟩


/-- For each positive grade a single finite normal displacement cancels
the true diagonal of the table in every observing chart. Its weights are
the squares of the already chosen physical amplitudes. The estimates are
bought after the local site is known and hold for every smaller width. -/
theorem ReachedGaussianPartition.place_positive_tables (order : ℕ) (intensity : ℝ) :
    let N := E₀.equation R
    let A := E₀.cover R
    let tab := E₀.table R order
    let delta := fun k i => (N i).materialMeanDifference (A i) (tab i) site.demand intensity (k+1)
    let rows := fun k i => materialPositiveTableRow (N i) (A i) (tab i) site.demand intensity k
    (∀ K J:ℕ,∃ B≥0,∃ cost:Fin (K+1)→↥E₀.labels→ℝ,
      ∀ k i,0≤cost k i ∧ cost k i≤B ∧
        ∀ v:{w:ℝ//0<w},(v:ℝ)≤1→WeightedJetBound J v (N i).domain (delta k.val i) (cost k i)) ∧
    ∃ fields : ℕ→↥E₀.labels→QuarticMeanField n M,
      (∀ k i,tsupport (fields k i).field⊆tsupport (E₀.amplitude R i)) ∧
      ∀ (k:ℕ) (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back := fun i : ↥E₀.labels => ((chartOf i.val):M→Model) ∘ (obs.symm:Model→M)
        let complete := fun y => integerFeedbackStressRead j (chartTensorField obs
          (linearStrain (I:=IM) site.σ site.reference (finiteNormalMean Finset.univ (fields k)).field) y) +
          ∑ i,(E₀.amplitude R i (obs.symm y))^2 • ((rows k i (back i y)).comp
            (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y)))
        EqOn complete 0 obs.target ∧ ∀ l:ℕ,EqOn (iteratedFDerivWithin ℝ l complete obs.target)
          (iteratedFDerivWithin ℝ l (0:Model→StrongDual ℝ S) obs.target) obs.target := by
  classical
  intro N A tab delta rows
  have buy (J k:ℕ) (i:↥E₀.labels) :
      ContDiffOn ℝ ∞ (delta k i) (N i).domain ∧ ∃ cost≥0,∀ v:{w:ℝ//0<w},(v:ℝ)≤1→
        WeightedJetBound J v (N i).domain (delta k i) cost :=
    (R i.val).positive_grade_price (materialChartPart (chartOf i.val) (E₀.part i))
      (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order intensity k J
  constructor
  · intro K J
    choose cost nonneg price using fun (k:Fin (K+1)) (i:↥E₀.labels) => (buy J k.val i).2
    let B := ∑ k,∑ i,cost k i
    have line (k:Fin (K+1)) : 0≤∑ i,cost k i := Finset.sum_nonneg (fun i _=>nonneg k i)
    refine ⟨B,Finset.sum_nonneg (fun k _ => line k),cost,?_⟩
    intro k i
    exact ⟨nonneg k i,(Finset.single_le_sum (fun u _=>nonneg k u) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun u _=>line u) (Finset.mem_univ k)),price k i⟩
  · let K (i:↥E₀.labels) := Metric.closedBall (coreOf i.val) (E₀.width i.val)
    have inside (i:↥E₀.labels) : K i⊆(N i).domain := (E₀.buffer i.val).2.trans inter_subset_left
    have cover (i:↥E₀.labels) : tsupport (E₀.part i)⊆(chartOf i.val).source ∩ (chartOf i.val) ⁻¹' K i := by
      intro x hx
      obtain ⟨src,half⟩ := E₀.subordinate i hx
      exact ⟨src,Metric.mem_closedBall.mpr ((Metric.mem_ball.mp half).le.trans
        (half_le_self (E₀.buffer i.val).1.le))⟩
    have scale : site.σ≠0 := mul_ne_zero site.scale.property.ne' site.slope_ne
    choose F support germ observed using fun (k:ℕ) (i:↥E₀.labels) =>
      placed_material_table_succ (N i) (A i) (tab i) site.demand intensity k (buy 0 k i).1
        (K i) (isCompact_closedBall _ _) (inside i) (E₀.part i) (E₀.part i).contMDiff
        (original_mixed_chart_maximal (site:=site) (owner i.val)) (cover i) site.smooth scale
    have amplitude := (E₀.amplitude_data R).1
    refine ⟨F,fun k i=>(support k i).trans (amplitude i).2.2.1.ge,?_⟩
    intro k j obs atlas back complete
    have identity : EqOn complete 0 obs.target := by
      intro y hy
      let linear := fun i : ↥E₀.labels => integerFeedbackStressRead j (chartTensorField obs
        (linearStrain (I:=IM) site.σ site.reference (F k i).field) y)
      let diagonal := fun i : ↥E₀.labels => (E₀.amplitude R i (obs.symm y))^2 •
        (rows k i (back i y)).comp (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y))
      have each (i:↥E₀.labels) : linear i+diagonal i=0 := by
        have read := (observed k i j obs atlas).1 hy
        change linear i+E₀.part i (obs.symm y) • _=0 at read
        rw [(amplitude i).2.2.2] at read
        exact read
      change integerFeedbackStressRead j (chartTensorField obs
        (linearStrain (I:=IM) site.σ site.reference (finiteNormalMean Finset.univ (F k)).field) y)+∑ i,diagonal i=0
      rw [finite_placed_tensor_read site.reference site.σ (F k) j obs y]
      change (∑ i,linear i)+(∑ i,diagonal i)=0
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_eq_zero (fun i _=>each i)
    exact ⟨identity,fun l=>identity.iteratedFDerivWithin (𝕜:=ℝ) l⟩

/-- The closed ball is an actual compact support certificate for the
divided equation. It contains the smaller ball supporting the squared
material amplitude, and it lies inside the original normal domain. -/
def ReachedGaussianPartition.collarEquation (i : ↥E₀.labels) :
    NormalMeanChart S h site.G (chartOf i.val) site.slope := by
  let D₀ := (R i.val).dividedEquation (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let K := Metric.closedBall (coreOf i.val) (E₀.width i.val)
  have source : tsupport (E₀.part i : M→ℝ)⊆(chartOf i.val).source :=
    (E₀.subordinate i).trans inter_subset_left
  have support : D₀.support⊆K := by
    change tsupport (materialChartPart (chartOf i.val) (E₀.part i))⊆K
    rw [materialChartPart_tsupport (chartOf i.val) (E₀.part i) source]
    rintro _ ⟨p,hp,rfl⟩
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (E₀.subordinate i hp).2).le.trans
      (half_le_self (E₀.buffer i.val).1.le))
  exact { D₀ with
    support := K, compact := isCompact_closedBall _ _,
    buffered := (E₀.buffer i.val).2.trans inter_subset_left,
    vanishes := fun z hz off => D₀.vanishes z hz (fun h => off (support h))
  }

/-- One mesh size serves all the original buffered atlas charts on this
reached site. Every occupied grid cell, including its whole closed
material support, is sent by the actual chart transition into a single
purchased normal room. -/
theorem ReachedGaussianPartition.occupied_material_cells :
    ∃ η>0,∀ (o:L→Model) (b:{w:ℝ//0<w}),2*materialGridRadius n b≤η→
      ∀ (i:L) (index:Fin n→ℤ),
        let e := site.chart i
        let B := physicalGridSourceBody site.atlas site.center site.scale o b i index
        B.Nonempty → ∃ j:↥E₀.labels,
          let own := chartOf j.val
          let D₀ := E₀.collarEquation R j
          let back := (own:M→Model) ∘ (e.symm:Model→M)
          B⊆e.target ∩ (e.symm:Model→M) ⁻¹' own.source ∧
          MapsTo back B (Metric.ball (coreOf j.val) (E₀.width j.val/2)) ∧
          MapsTo back B D₀.support ∧ MapsTo back B D₀.domain := by
  classical
  let W (j:↥E₀.labels) := (chartOf j.val).source ∩
    (chartOf j.val) ⁻¹' Metric.ball (coreOf j.val) (E₀.width j.val/2)
  have openW (j:↥E₀.labels) : IsOpen (W j) :=
    (chartOf j.val).continuousOn.isOpen_inter_preimage (chartOf j.val).open_source Metric.isOpen_ball
  let U (i:L) (j:↥E₀.labels) := (site.chart i).target ∩ ((site.chart i).symm:Model→M) ⁻¹' W j
  have openU (i:L) (j:↥E₀.labels) : IsOpen (U i j) :=
    (site.chart i).isOpen_inter_preimage_symm (openW j)
  let K (i:L) := (site.chart i) '' tsupport (site.atlas.part i)
  have compact (i:L) : IsCompact (K i) :=
    (isClosed_tsupport (site.atlas.part i)).isCompact.image_of_continuousOn
      ((site.chart i).continuousOn.mono (site.atlas.subordinate i))
  have cover (i:L) : K i⊆⋃ j:↥E₀.labels,U i j := by
    rintro _ ⟨p,hp,rfl⟩
    let e := site.chart i
    have src : p∈e.source := site.atlas.subordinate i hp
    obtain ⟨j,member,active⟩ := E₀.covers p
    apply mem_iUnion.mpr
    refine ⟨⟨j,member⟩,e.map_source src,?_⟩
    change e.symm (e p)∈W ⟨j,member⟩
    rw [e.left_inv src]
    exact active
  choose δ pos room using fun i:L=>lebesgue_number_lemma_of_metric (compact i) (openU i) (cover i)
  have «near» : ∀ᶠ η in 𝓝[>] (0:ℝ),∀ i:L,η<δ i :=
    eventually_all.mpr (fun i=>(eventually_lt_nhds (pos i)).filter_mono nhdsWithin_le_nhds)
  have positive : ∀ᶠ η in 𝓝[>] (0:ℝ),0<η := self_mem_nhdsWithin
  obtain ⟨η,etaPos,small⟩ := (positive.and «near»).exists
  refine ⟨η,etaPos,?_⟩
  intro o b price i index e B occupied
  obtain ⟨anchor,hit⟩ := occupied
  have body : B⊆K i := Set.image_mono (physicalGridMask_tsupport site.atlas site.center site.scale o b i index)
  obtain ⟨j,chosen⟩ := room i anchor (body hit)
  let center := nativeGridCenter (o i) b index
  have ball : B⊆Metric.ball center (materialGridRadius n b) := physicalGridSourceBody_ball site o b i index
  have backCenter : dist center anchor<materialGridRadius n b := by
    rw [dist_comm]
    exact Metric.mem_ball.mp (ball hit)
  have all (z:Model) (hz:z∈B) : z∈U i j := by
    apply chosen
    apply Metric.mem_ball.mpr
    calc
      dist z anchor ≤ dist z center+dist center anchor := dist_triangle _ _ _
      _ < materialGridRadius n b+materialGridRadius n b := add_lt_add (Metric.mem_ball.mp (ball hz)) backCenter
      _ = 2*materialGridRadius n b := (two_mul _).symm
      _ ≤ η := price
      _ < δ i := small i
  refine ⟨j,fun z hz=>⟨(all z hz).1,(all z hz).2.1⟩,fun z hz=>(all z hz).2.2,?_,?_⟩
  · intro z hz
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (all z hz).2.2).le.trans
      (half_le_self (E₀.buffer j.val).1.le))
  · intro z hz
    have closed := Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (all z hz).2.2).le.trans
      (half_le_self (E₀.buffer j.val).1.le))
    exact ((E₀.buffer j.val).2 closed).1


/-- One shared tensor is fitted in every physical room. Higher stages have no
positive broad offset. The placed field and the actual zero-width Gaussian
operator pay the target in every overlap using the one squared partition. -/
def ReachedGaussianPartition.PlacedMaterialGerms (order grade : ℕ) (C : ℝ)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (P : ↥E₀.labels → QuarticMeanField n M) : Prop :=
  ∀ (i : ↥E₀.labels) (z : Model), z ∈ (E₀.equation R i).domain →
    let e := chartOf i.val
    let N := E₀.equation R i
    let broad := if grade = 0 then C else 0
    let delta := N.materialMeanDifference (E₀.cover R i) (E₀.table R order i) T broad 0
    (P i).field ∘ (e.symm : Model → M) =ᶠ[𝓝 z] fun v : Model =>
      N.frame v ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
        ((-1/2 : ℝ) • metricRowCoefficient (N.metric v) (N.row v)
          (-((E₀.part i (e.symm v)) • delta v))))

theorem ReachedGaussianPartition.place_common_tensor_with_germs (order grade : ℕ) (C₀ : ℝ)
    (T₀ : SymmetricTensorSection (I:=IM) (M:=M))
    (regular : ∀ i:↥E₀.labels,ContDiffOn ℝ ∞ (chartTensorField (chartOf i.val) T₀.val)
      (E₀.equation R i).domain) :
    let N := E₀.equation R
    let A := E₀.cover R
    let table := E₀.table R order
    let selected := fun i:↥E₀.labels => fitMeanField (A i) grade C₀
      (fun z:(N i).domain => (N i).readGlobalMeanTensor T₀ z.val)
    let leading := fun (i:↥E₀.labels) (z:Model) =>
      if hz:z∈(N i).domain then (table i).operator 0 (selected i) ⟨z,hz⟩ else 0
    ∃ P:↥E₀.labels→QuarticMeanField n M,(∀ i,tsupport (P i).field⊆tsupport (E₀.amplitude R i)) ∧
      E₀.PlacedMaterialGerms R order grade C₀ T₀ P ∧
      ∀ (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back := fun i:↥E₀.labels => (chartOf i.val:M→Model) ∘ (obs.symm:Model→M)
        let left := fun y => integerFeedbackStressRead j (chartTensorField obs T₀.val y) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ P).field) y)
        let right := fun y => ∑ i,(E₀.amplitude R i (obs.symm y))^2 •
          ((leading i (back i y)).comp (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y)))
        EqOn left right obs.target ∧ ∀ k:ℕ,EqOn (iteratedFDerivWithin ℝ k left obs.target)
          (iteratedFDerivWithin ℝ k right obs.target) obs.target := by
  classical
  intro N A table selected leading
  let broad := if grade=0 then C₀ else 0
  have equalSelection (i:↥E₀.labels) : selected i =
      fitMeanField (A i) 0 broad (fun z:(N i).domain=>(N i).readGlobalMeanTensor T₀ z.val) := by
    funext z v j
    change (A i z).selected grade C₀ _ v j = (A i z).selected 0 broad _ v j
    by_cases eq:grade=0 <;> simp [PhysicalMeanCover.selected,broad,eq]
  have stage (i:↥E₀.labels) :
      (N i).primaryMeanLeadingOnChart (A i) (table i) T₀ broad = leading i := by
    funext y
    by_cases hy:y∈(N i).domain
    · rw [NormalMeanChart.primaryMeanLeadingOnChart,dite_eq_left hy]
      dsimp only [leading]
      rw [dite_eq_left hy,(constructedMeanGrade_initial (A i)
        (fun z:(N i).domain=>(N i).readGlobalMeanTensor T₀ z.val) broad (table i).operator).2,
        equalSelection i]
    · simp only [NormalMeanChart.primaryMeanLeadingOnChart,leading,dif_neg hy]
  have smooth (i:↥E₀.labels) :
      ContDiffOn ℝ ∞ ((N i).materialMeanDifference (A i) (table i) T₀ broad 0) (N i).domain := by
    let p := materialChartPart (chartOf i.val) (E₀.part i)
    let R₁ := R i.val
    have named := R₁.packet.spatial_table_selected_field (site:=site) (i:=owner i.val)
      R₁.haar R₁.compact R₁.active Metric.isOpen_ball R₁.subset p (E₀.charts i).1
      (E₀.charts i).2.1 (E₀.charts i).2.2.1 R₁.signed (table i) T₀ broad
    exact (R₁.packet.selected_table_zero_price (N i) (A i) (table i) T₀ broad
      R₁.subset R₁.signed (regular i) named).2.1
  let K := fun i:↥E₀.labels => Metric.closedBall (coreOf i.val) (E₀.width i.val)
  have inside (i:↥E₀.labels) : K i⊆(N i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  have buffers (i:↥E₀.labels) : tsupport (E₀.part i)⊆(chartOf i.val).source ∩ (chartOf i.val) ⁻¹' K i := by
    intro x hx
    obtain ⟨src,dist⟩ := E₀.subordinate i hx
    exact ⟨src,Metric.mem_closedBall.mpr ((Metric.mem_ball.mp dist).le.trans
      (half_le_self (E₀.buffer i.val).1.le))⟩
  have scale : site.σ≠0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  obtain ⟨P,support,germs,read⟩ := finite_placed_material_table_zero site.reference site.σ site.smooth scale
    T₀ broad (fun i:↥E₀.labels => chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) N
    (fun i:↥E₀.labels=>(R i.val).packet.commonBody) A table smooth E₀.part K
    (fun i=>isCompact_closedBall _ _) inside buffers
  have amp := (E₀.amplitude_data R).1
  refine ⟨P,fun i=>by simpa only [(amp i).2.2.1] using support i,?_,?_⟩
  · intro i z hz
    exact germs i z hz
  · intro j obs atlas back left right
    have actual := (read j obs atlas).1
    have equal : EqOn left right obs.target := by
      intro y hy
      apply (actual hy).trans
      apply Finset.sum_congr rfl
      intro i _
      rw [(amp i).2.2.2,stage i]
    exact ⟨equal,fun k=>equal.iteratedFDerivWithin (𝕜:=ℝ) k⟩

theorem ReachedGaussianPartition.place_common_tensor (order grade : ℕ) (C₀ : ℝ)
    (T₀ : SymmetricTensorSection (I:=IM) (M:=M))
    (regular : ∀ i:↥E₀.labels,ContDiffOn ℝ ∞ (chartTensorField (chartOf i.val) T₀.val)
      (E₀.equation R i).domain) :
    let N := E₀.equation R
    let A := E₀.cover R
    let table := E₀.table R order
    let selected := fun i:↥E₀.labels => fitMeanField (A i) grade C₀
      (fun z:(N i).domain => (N i).readGlobalMeanTensor T₀ z.val)
    let leading := fun (i:↥E₀.labels) (z:Model) =>
      if hz:z∈(N i).domain then (table i).operator 0 (selected i) ⟨z,hz⟩ else 0
    ∃ P:↥E₀.labels→QuarticMeanField n M,(∀ i,tsupport (P i).field⊆tsupport (E₀.amplitude R i)) ∧
      ∀ (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back := fun i:↥E₀.labels => (chartOf i.val:M→Model) ∘ (obs.symm:Model→M)
        let left := fun y => integerFeedbackStressRead j (chartTensorField obs T₀.val y) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ P).field) y)
        let right := fun y => ∑ i,(E₀.amplitude R i (obs.symm y))^2 •
          ((leading i (back i y)).comp (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y)))
        EqOn left right obs.target ∧ ∀ k:ℕ,EqOn (iteratedFDerivWithin ℝ k left obs.target)
          (iteratedFDerivWithin ℝ k right obs.target) obs.target := by
  classical
  intro N A table selected leading
  obtain ⟨P,support,_,paid⟩ :=
    E₀.place_common_tensor_with_germs R order grade C₀ T₀ regular
  exact ⟨P,support,paid⟩


/-- A shared material target, together with actual smooth coordinate
representatives of its readings on the already selected rooms. -/
structure ReachedGaussianTarget where
  tensorField : SymmetricTensorSection (I:=IM) (M:=M)
  chartRead : ↥E₀.labels → Model → StrongDual ℝ S
  smooth : ∀ i,ContDiff ℝ ∞ (chartRead i)
  same : ∀ i,EqOn (chartRead i) ((E₀.equation R i).readGlobalMeanTensor tensorField) (activeOf i.val)

/-- Start with the given prescribed tensor of the physical site. -/
def ReachedGaussianPartition.initialTarget : ReachedGaussianTarget R E₀ where
  tensorField := site.demand
  chartRead i := (R i.val).targetExtension
  smooth i := (R i.val).targetExtension_smooth
  same i := (R i.val).targetExtension_read (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1

/-- Read the same newly formed global tensor back into every old chart
through its own buffer. Each buffer equals one on that entire room. -/
def ReachedGaussianPartition.readTarget (T:SymmetricTensorSection (I:=IM) (M:=M))
    (reg:∀ (e:OpenPartialHomeomorph M Model),e∈IsManifold.maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField e T.val) e.target) : ReachedGaussianTarget R E₀ where
  tensorField := T
  chartRead i z := (R i.val).ground.gate z • (E₀.equation R i).readGlobalMeanTensor T z
  smooth i := by
    let R₁ := R i.val
    let N := E₀.equation R i
    have valid : R₁.packet.window⊆(chartOf i.val).target := R₁.packet.inDomain.trans R₁.normal.inside
    have read : ContDiffOn ℝ ∞ (N.readGlobalMeanTensor T) R₁.packet.window := by
      rw [N.readGlobalMeanTensor_eq_fixedStressRead]
      exact (integerFeedbackStressRead N.stress).contDiff.comp_contDiffOn
        ((reg _ (original_mixed_chart_maximal (site:=site) (owner i.val))).mono valid)
    exact ground_cut_extension R₁.packet.window R₁.packet.openWindow _ read
      R₁.ground.gate R₁.ground.smoothGate R₁.ground.gateSupport
  same i z hz := by
    rw [((R i.val).ground.plateau z (subset_closure hz)).eq_of_nhds,one_smul]

variable (H₁:ReachedGaussianTarget R E₀)

private theorem ReachedGaussianTarget.chart_regular (i:↥E₀.labels) :
    ContDiffOn ℝ ∞ (chartTensorField (chartOf i.val) H₁.tensorField.val) (E₀.equation R i).domain := by
  let N := E₀.equation R i
  have smooth := ((covectorChartForm N.stress).contDiff.comp (H₁.smooth i)).contDiffOn
  apply smooth.congr
  intro z hz
  ext u v
  change quarticPacketComponent (chartOf i.val) u v H₁.tensorField.val z=
    covectorChartForm N.stress (H₁.chartRead i z) u v
  rw [covectorChartForm_apply,H₁.same i hz,N.readGlobalMeanTensor_slot]

def ReachedGaussianTarget.intensities (k:ℕ) (C:ℝ) (i:↥E₀.labels) :
    MeanIntensityField (E₀.cover R i) :=
  fitMeanField (E₀.cover R i) k C (fun z=>(E₀.equation R i).readGlobalMeanTensor H₁.tensorField z.val)

def ReachedGaussianTarget.coefficient (order k:ℕ) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    (E₀.gaussian R order i).Coefficients a (H₁.intensities R E₀ k C i) := by
  let R₁ := R i.val
  let part := materialChartPart (chartOf i.val) (E₀.part i)
  let geo := R₁.selectedGeometry part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a
  let unit := (R₁.gaussian_unit_with_prices part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose
  apply unit.of_unit (H₁.intensities R E₀ k C i) (geo.extendedSelected k C (H₁.chartRead i))
    (geo.extendedSelected_smooth k C (H₁.chartRead i) (H₁.smooth i))
  intro z
  rw [geo.extendedSelected_same k C (H₁.chartRead i) z,H₁.same i z.property]
  rfl

theorem ReachedGaussianTarget.thick (order k:ℕ) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    closure (E₀.equation R i).domain⊆interior (H₁.coefficient R E₀ order k C i a).compactCenters :=
  ((R i.val).gaussian_unit_with_prices (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose_spec.1

private def ReachedGaussianTarget.nativeExtension (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) :
    Model→StrongDual ℝ S :=
  (buffered_spatial_operator (E₀.gaussian R order i) (E₀.energy R order i)
    (H₁.intensities R E₀ k C i) grade (R i.val).ground.compactCenter
    (H₁.coefficient R E₀ order k C i) (H₁.thick R E₀ order k C i)).choose

private theorem ReachedGaussianTarget.nativeExtension_read (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) :
    ContDiff ℝ ∞ (H₁.nativeExtension R E₀ order k grade C i) ∧
      ∀ z:(E₀.equation R i).domain,H₁.nativeExtension R E₀ order k grade C i z.val =
        (E₀.table R order i).operator grade (H₁.intensities R E₀ k C i) z :=
  (buffered_spatial_operator (E₀.gaussian R order i) (E₀.energy R order i)
    (H₁.intensities R E₀ k C i) grade (R i.val).ground.compactCenter
    (H₁.coefficient R E₀ order k C i) (H₁.thick R E₀ order k C i)).choose_spec

private def ReachedGaussianTarget.localPrimary (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) (z:Model) :
    ChartForm Model :=
  let α := materialChartPart (chartOf i.val) (E₀.amplitude R i)
  α z ^ 2 • covectorChartForm (E₀.equation R i).stress (H₁.nativeExtension R E₀ order k grade C i z) +
    materialSlotForm (materialAmplitudeCorrectionSlots (E₀.gaussian R order i)
      (H₁.coefficient R E₀ order k C i) α grade z)

private theorem ReachedGaussianTarget.localPrimary_symmetric (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels)
    (z u v:Model) :
    H₁.localPrimary R E₀ order k grade C i z u v=H₁.localPrimary R E₀ order k grade C i z v u := by
  dsimp only [ReachedGaussianTarget.localPrimary]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,covectorChartForm_apply]
  rw [symmetricSquareProduct_comm Model u v,materialSlotForm_symmetric _
    (materialAmplitudeCorrectionSlots_symmetric _ _ _ grade z) u v]

private theorem amplitudeCorrection_zero {Θ L' I : Type*} [Fintype L'] [Fintype I]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ:Set Θ} {site':MixedPhysicalSite (ℕ⊕ℕ) L' n M} {index:L'} {σ':ℝ}
    {F':M→CriticalEmbedding.E (criticalDim n)} {N':NormalMeanChart S h F' (site'.chart index) σ'}
    {A':(z:N'.domain)→PhysicalMeanCover N' z.val z.property Kθ}
    (G:SpatialGaussianFamily (site:=site') (i:=index) A' I) {t:MeanIntensityField A'}
    (c:∀a,G.Coefficients a t) (α:Model→ℝ) (grade:ℕ) (z:Model) (vanish:α=ᶠ[𝓝 z] 0) :
    materialSlotForm (materialAmplitudeCorrectionSlots G c α grade z)=0 := by
  have der : fderiv ℝ α z=0 := by rw [vanish.fderiv_eq (𝕜:=ℝ)]; simp
  have zero (i j:Fin n) : materialAmplitudeCorrectionSlots G c α grade z (i,j)=0 := by
    simp [materialAmplitudeCorrectionSlots,der,vanish.eq_of_nhds]
  simp [materialSlotForm,zero]

private theorem ReachedGaussianTarget.localPrimary_regular (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) :
    ContDiff ℝ ∞ (H₁.localPrimary R E₀ order k grade C i) := by
  let α := materialChartPart (chartOf i.val) (E₀.amplitude R i)
  let G := E₀.gaussian R order i
  let c := H₁.coefficient R E₀ order k C i
  have a := (E₀.amplitude_data R).2.2.1 i
  have reg := (H₁.nativeExtension_read R E₀ order k grade C i).1
  have core := (((a.1.pow 2).smul ((covectorChartForm (E₀.equation R i).stress).contDiff.comp reg)).contDiffOn).add
    (materialAmplitudeCorrection_regular G c α a.1 grade (H₁.thick R E₀ order k C i))
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x∈tsupport α
  · exact core.contDiffAt ((E₀.equation R i).openDomain.mem_nhds (a.2.2.1 hx))
  · have openOff := (isClosed_tsupport α).isOpen_compl.mem_nhds hx
    have dead : H₁.localPrimary R E₀ order k grade C i =ᶠ[𝓝 x] 0 := by
      filter_upwards [openOff] with y hy
      have gone : α=ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
      change α y^2 • _ + materialSlotForm (materialAmplitudeCorrectionSlots G c α grade y)=0
      rw [amplitudeCorrection_zero G c α grade y gone,gone.eq_of_nhds]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq dead

private theorem ReachedGaussianTarget.localPrimary_off (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels)
    (z:Model) (hz:z∈(chartOf i.val).target) (off:(chartOf i.val).symm z∉tsupport (E₀.amplitude R i)) :
    H₁.localPrimary R E₀ order k grade C i z=0 := by
  let e := chartOf i.val
  let α := materialChartPart e (E₀.amplitude R i)
  have src : tsupport (E₀.amplitude R i)⊆e.source := by
    rw [((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have non : z∉tsupport α := by
    rw [show tsupport α=e '' tsupport (E₀.amplitude R i) from materialChartPart_tsupport e _ src]
    rintro ⟨x,hx,eq⟩
    have same : e.symm z=x := eq ▸ e.left_inv (src hx)
    exact off (same.symm ▸ hx)
  have gone : α=ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp non
  dsimp only [ReachedGaussianTarget.localPrimary]
  rw [amplitudeCorrection_zero _ _ α grade z gone]
  change α z^2 • _ + 0=0
  rw [gone.eq_of_nhds]
  simp


def materialTensorSum {I : Type*} [Fintype I] (c:ℝ)
    (fields:I→SymmetricTensorSection (I:=IM) (M:=M)) : SymmetricTensorSection (I:=IM) (M:=M) := by
  classical
  refine ⟨fun x => c • ∑ i,(fields i).val x,?_⟩
  intro x
  constructor
  intro u v
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  exact congrArg (c*·) (Finset.sum_congr rfl (fun i _=>(fields i).property x |>.eq u v))

private theorem materialTensorSum_chart {I : Type*} [Fintype I] (c:ℝ)
    (fields:I→SymmetricTensorSection (I:=IM) (M:=M)) (ob:OpenPartialHomeomorph M Model) (y:Model) :
    chartTensorField ob (materialTensorSum c fields).val y = c • ∑ i,chartTensorField ob (fields i).val y := by
  classical
  ext u v
  change (c • ∑ i,(fields i).val (ob.symm y)) (inverseChartTangent ob y u) (inverseChartTangent ob y v) = _
  simp only [LinearMap.smul_apply, LinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,smul_eq_mul]
  all_goals rfl

private theorem materialTensorSum_regular {I : Type*} [Fintype I] (c:ℝ)
    (fields:I→SymmetricTensorSection (I:=IM) (M:=M)) (ob:OpenPartialHomeomorph M Model)
    (smooth:∀ i,ContDiffOn ℝ ∞ (chartTensorField ob (fields i).val) ob.target) :
    ContDiffOn ℝ ∞ (chartTensorField ob (materialTensorSum c fields).val) ob.target := by
  exact ((ContDiffOn.sum (s:=Finset.univ) (fun i _=>smooth i)).const_smul c).congr
    (fun y _=>materialTensorSum_chart c fields ob y)

/-- The complete coefficient, from a prior intensity, is placed with both
of its actual cotangent slots in the owner's chart. -/
def ReachedGaussianTarget.contribution (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) :
    SymmetricTensorSection (I:=IM) (M:=M) :=
  materialPatchTensor (chartOf i.val) (H₁.localPrimary R E₀ order k grade C i)
    (H₁.localPrimary_symmetric R E₀ order k grade C i)

private theorem ReachedGaussianTarget.contribution_regular (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels)
    (obs:OpenPartialHomeomorph M Model) (atlas:obs∈IsManifold.maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField obs (H₁.contribution R E₀ order k grade C i).val) obs.target := by
  apply materialPatchTensor_regular (chartOf i.val) (original_mixed_chart_maximal (site:=site) _) _ _
    (H₁.localPrimary_regular R E₀ order k grade C i).contDiffOn (tsupport (E₀.amplitude R i))
    (isClosed_tsupport _) _ (H₁.localPrimary_off R E₀ order k grade C i) obs atlas
  rw [((E₀.amplitude_data R).1 i).2.2.1]
  exact (E₀.subordinate i).trans inter_subset_left

/-- Both native matrix slots see the original Gaussian table coefficient
and the amplitude moment with its third- and fourth-order shifts. -/
theorem ReachedGaussianTarget.contribution_slot (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels)
    (z:(E₀.equation R i).domain) (a b:Fin n) :
    let e := chartOf i.val
    let u := nativeSlotBasis n a
    let v := nativeSlotBasis n b
    let α := materialChartPart e (E₀.amplitude R i)
    let h₀ := (E₀.table R order i).operator grade (H₁.intensities R E₀ k C i) z
    chartTensorField e (H₁.contribution R E₀ order k grade C i).val z.val u v =
      α z.val^2 * h₀ ((E₀.equation R i).stress.symm (symmetricSquareProduct Model u v)) +
      materialAmplitudeCorrectionSlots (E₀.gaussian R order i)
        (H₁.coefficient R E₀ order k C i) α grade z.val (a,b) := by
  intro e u v α h₀
  have target : z.val∈e.target := (E₀.equation R i).inside z.property
  have e_reg : e∈IsManifold.maximalAtlas IM ∞ M := original_mixed_chart_maximal (site:=site) _
  have chart := materialPatchTensor_observed e e e_reg e_reg
    (H₁.localPrimary R E₀ order k grade C i) (H₁.localPrimary_symmetric R E₀ order k grade C i)
    target (e.map_target target)
  have germ : (e:M→Model) ∘ (e.symm:Model→M) =ᶠ[𝓝 z.val] id :=
    eventuallyEq_of_mem (e.open_target.mem_nhds target) (fun y hy=>e.right_inv hy)
  change chartTensorField e (materialPatchTensor e _ _).val z.val u v=_
  rw [chart,germ.fderiv_eq (𝕜:=ℝ),fderiv_id,e.right_inv target]
  change (α z.val)^2 * covectorChartForm (E₀.equation R i).stress
    (H₁.nativeExtension R E₀ order k grade C i z.val) u v + materialSlotForm _ u v=_
  rw [covectorChartForm_apply,(H₁.nativeExtension_read R E₀ order k grade C i).2 z,materialSlotForm_read]

def ReachedGaussianTarget.totalCoefficient (order k grade:ℕ) (C:ℝ) :
    SymmetricTensorSection (I:=IM) (M:=M) :=
  materialTensorSum 1 (H₁.contribution R E₀ order k grade C)

private theorem ReachedGaussianTarget.total_regular (order k grade:ℕ) (C:ℝ)
    (ob:OpenPartialHomeomorph M Model) (atlas:ob∈IsManifold.maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField ob (H₁.totalCoefficient R E₀ order k grade C).val) ob.target :=
  materialTensorSum_regular 1 _ ob (fun i=>H₁.contribution_regular R E₀ order k grade C i ob atlas)

private def materialResidualStep (order:ℕ) (C:ℝ) (k:ℕ)
    (previous:(m:ℕ) → m<k→ReachedGaussianTarget R E₀) : ReachedGaussianTarget R E₀ :=
  if hk:k=0 then E₀.initialTarget R else
    let lower := fun j:Fin k=>k-(j.val+1)
    let prev := fun j:Fin k=>previous (lower j) (by dsimp only [lower]; have := j.isLt; omega)
    let terms := fun j:Fin k=>(prev j).totalCoefficient R E₀ order (lower j) (j.val+1) C
    E₀.readTarget R (materialTensorSum (-1) terms) (fun e atlas=>
      materialTensorSum_regular (-1) terms e (fun j=>(prev j).total_regular R E₀ order (lower j) (j.val+1) C e atlas))

/-- The single global triangular recursion. Every earlier stage contributes
a full intrinsic tensor first. All current rooms read the negative of this
one sum, including its mixed and square-amplitude derivatives. -/
def ReachedGaussianPartition.sharedTargets (order:ℕ) (C:ℝ) (k:ℕ) : ReachedGaussianTarget R E₀ :=
  Nat.strongRecOn k (materialResidualStep R E₀ order C)

theorem ReachedGaussianPartition.sharedTargets_zero (order:ℕ) (C:ℝ) :
    (E₀.sharedTargets R order C 0).tensorField = site.demand := by
  rw [ReachedGaussianPartition.sharedTargets,Nat.strongRecOn_eq]
  simp only [materialResidualStep,dite_eq_left rfl,ReachedGaussianPartition.initialTarget]

theorem ReachedGaussianPartition.sharedTargets_succ (order k:ℕ) (C:ℝ) :
    let stages := E₀.sharedTargets R order C
    (stages (k+1)).tensorField = materialTensorSum (-1) (fun j:Fin (k+1) =>
      let lower := (k+1)-(j.val+1)
      (stages lower).totalCoefficient R E₀ order lower (j.val+1) C) := by
  intro stages
  change (Nat.strongRecOn (k+1) (materialResidualStep R E₀ order C)).tensorField=_
  rw [Nat.strongRecOn_eq]
  simp only [materialResidualStep,Nat.succ_ne_zero,dif_neg,ReachedGaussianPartition.readTarget] <;> rfl

/-- At every global stage one actual, compactly supported normal field
per old room pays the new tensor, and the power-series density on that
room is exactly the one sent to its later spatial moments. -/
theorem ReachedGaussianPartition.sharedTargets_placed_with_germs (order k:ℕ) (C:ℝ) :
    let stage := E₀.sharedTargets R order C k
    let lead := fun (i:↥E₀.labels) (z:Model) => if hz:z∈(E₀.equation R i).domain then
      (E₀.table R order i).operator 0 (stage.intensities R E₀ k C i) ⟨z,hz⟩ else 0
    ∃ fields:↥E₀.labels→QuarticMeanField n M,
      (∀ i,tsupport (fields i).field⊆tsupport (E₀.amplitude R i)) ∧
      E₀.PlacedMaterialGerms R order k C stage.tensorField fields ∧
      ∀ (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back:=fun i:↥E₀.labels=>(chartOf i.val:M→Model) ∘ (obs.symm:Model→M)
        let lhs:=fun y=>integerFeedbackStressRead j (chartTensorField obs stage.tensorField.val y) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ fields).field) y)
        let rhs:=fun y=>∑ i,(E₀.amplitude R i (obs.symm y))^2 •
          ((lead i (back i y)).comp (meanObserverStressMap j (E₀.equation R i).stress (fderiv ℝ (back i) y)))
        EqOn lhs rhs obs.target ∧ ∀ m:ℕ,EqOn (iteratedFDerivWithin ℝ m lhs obs.target)
          (iteratedFDerivWithin ℝ m rhs obs.target) obs.target := by
  intro stage lead
  exact E₀.place_common_tensor_with_germs R order k C stage.tensorField (stage.chart_regular R E₀)

theorem ReachedGaussianPartition.sharedTargets_placed (order k:ℕ) (C:ℝ) :
    let stage := E₀.sharedTargets R order C k
    let lead := fun (i:↥E₀.labels) (z:Model) => if hz:z∈(E₀.equation R i).domain then
      (E₀.table R order i).operator 0 (stage.intensities R E₀ k C i) ⟨z,hz⟩ else 0
    ∃ fields:↥E₀.labels→QuarticMeanField n M,
      (∀ i,tsupport (fields i).field⊆tsupport (E₀.amplitude R i)) ∧
      ∀ (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back:=fun i:↥E₀.labels=>(chartOf i.val:M→Model) ∘ (obs.symm:Model→M)
        let lhs:=fun y=>integerFeedbackStressRead j (chartTensorField obs stage.tensorField.val y) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ fields).field) y)
        let rhs:=fun y=>∑ i,(E₀.amplitude R i (obs.symm y))^2 •
          ((lead i (back i y)).comp (meanObserverStressMap j (E₀.equation R i).stress (fderiv ℝ (back i) y)))
        EqOn lhs rhs obs.target ∧ ∀ m:ℕ,EqOn (iteratedFDerivWithin ℝ m lhs obs.target)
          (iteratedFDerivWithin ℝ m rhs obs.target) obs.target := by
  intro stage lead
  obtain ⟨F,support,_,paid⟩ := E₀.sharedTargets_placed_with_germs R order k C
  exact ⟨F,support,paid⟩


private theorem compact_positive_density (K:Set Model) (compactK:IsCompact K)
    (v:ℕ→Model→ℝ) (reg:∀ k,ContDiff ℝ ∞ (v k))
    (lead:∀x∈K,0<v 0 x) (upper:ℝ) (positive:0<upper) (N:ℕ) :
    ∃ cap>0,cap≤1 ∧ cap≤upper ∧ ∀ d∈Icc (0:ℝ) cap,∀ x∈K,0<∑ k:Fin (N+1),d^k.val*v k.val x := by
  classical
  by_cases present : K.Nonempty
  · obtain ⟨x,hx,lo⟩ := compactK.exists_isMinOn present (reg 0).continuous.continuousOn
    let floor := v 0 x
    have hp : 0<floor := lead x hx
    let tail := fun p:Model=>∑ k:Fin N,|v (k.val+1) p|
    have smoothTail : Continuous tail := continuous_finset_sum _ fun k _=>(reg (k.val+1)).continuous.abs
    obtain ⟨U,hU⟩ := compactK.bddAbove_image smoothTail.continuousOn
    let gain := 1+max U 0
    have gainPos : 0<gain := by dsimp [gain]; positivity
    let cap := min (min 1 upper) (floor/(2*gain))
    have first : 0<min 1 upper := lt_min zero_lt_one positive
    have positiveCap : 0<cap := lt_min first (div_pos hp (by positivity))
    have one : cap≤1 := (min_le_left _ _).trans (min_le_left _ _)
    refine ⟨cap,positiveCap,one,(min_le_left _ _).trans (min_le_right _ _),?_⟩
    intro d hd y hy
    have oneD := hd.2.trans one
    have paid : d*(2*gain)≤floor :=
      (le_div_iff₀ (by positivity : 0<2*gain)).mp (hd.2.trans (min_le_right _ _))
    have each (k:Fin N) :
        -(d * |v (k.val+1) y|)≤d^(k.val+1)*v (k.val+1) y := by
      have power : d^k.val ≤ 1 := pow_le_one₀ hd.1 oneD
      have bounded : |d^k.val * v (k.val+1) y| ≤ |v (k.val+1) y| := by
        rw [abs_mul,abs_of_nonneg (pow_nonneg hd.1 _)]
        exact (mul_le_mul_of_nonneg_right power (abs_nonneg _)).trans_eq (one_mul _)
      have low := (abs_le.mp bounded).1
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left low hd.1]
    have sumLow : -(d*tail y) ≤ ∑ k:Fin N,d^(k.val+1)*v (k.val+1) y := by
      calc
        -(d*tail y)=∑ k:Fin N,-(d*|v (k.val+1) y|) := by
          dsimp only [tail]
          rw [Finset.mul_sum,Finset.sum_neg_distrib]
        _ ≤ _ := Finset.sum_le_sum (fun k _=>each k)
    have tailBound : tail y≤gain := (hU ⟨y,hy,rfl⟩).trans ((le_max_left _ _).trans (by dsimp [gain]; linarith))
    have leadBound : floor≤v 0 y := lo hy
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
    nlinarith only [sumLow,paid,leadBound,hp,mul_le_mul_of_nonneg_left tailBound hd.1]
  · exact ⟨min 1 upper,lt_min zero_lt_one positive,
      min_le_left _ _,min_le_right _ _,fun _ _ x hx=>False.elim (present ⟨x,hx⟩)⟩


def ReachedGaussianTarget.densityRead (order k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) : Model→ℝ :=
  ((R i.val).selectedGeometry (materialChartPart (chartOf i.val) (E₀.part i)) (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).extendedSelected k C (H₁.chartRead i)

theorem ReachedGaussianTarget.densityRead_spec (order k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) :
    let G := E₀.gaussian R order i
    ContDiff ℝ ∞ (H₁.densityRead R E₀ order k C i a) ∧ ∀z:(E₀.equation R i).domain,
      H₁.densityRead R E₀ order k C i a z.val=(H₁.intensities R E₀ k C i z)
        ((G.labels z a).1) ((G.labels z a).2) := by
  intro G
  let geo := (R i.val).selectedGeometry (materialChartPart (chartOf i.val) (E₀.part i)) (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a
  refine ⟨geo.extendedSelected_smooth k C _ (H₁.smooth i),?_⟩
  intro z
  change geo.extendedSelected k C (H₁.chartRead i) z.val=_
  rw [geo.extendedSelected_same k C _ z,H₁.same i z.property]
  rfl

/-- Positivity of the zeroth density for the already fixed scalar C
buys a positive width for its full finite intensity history. -/
theorem ReachedGaussianPartition.sharedTargets_positive_of_initial (order : ℕ) (C : ℝ) :
    let N := E₀.equation R
    let G := E₀.gaussian R order
    let K := fun i : ↥E₀.labels => Metric.closedBall (coreOf i.val) (E₀.width i.val)
    let stages := E₀.sharedTargets R order C
    (∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : (N i).domain), z.val ∈ K i →
      0 < (stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∀ p : ℕ,
      let density := fun (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : (N i).domain) (d : ℝ) =>
        ∑ k : Fin (p+1), d^k.val * (stages k.val).intensities R E₀ k.val C i z
          ((G i).labels z a).1 ((G i).labels z a).2
      ∃ η > 0, η ≤ 1 ∧ (∀ i a, η ≤ ((G i).plan a).cap) ∧
        ∀ d ∈ Icc (0 : ℝ) η, ∀ i a (z : (N i).domain), z.val ∈ K i → 0 < density i a z d := by
  classical
  intro N G K stages initial p density
  let v := fun (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (k : ℕ) =>
    (stages k).densityRead R E₀ order k C i a
  have spec (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (k : ℕ) :=
    (stages k).densityRead_spec R E₀ order k C i a
  have lead (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) : ∀ y ∈ K i, 0 < v i a 0 y := by
    intro y hy
    let z : (N i).domain := ⟨y, ((E₀.buffer i.val).2 hy).1⟩
    exact (initial i a z hy).trans_eq ((spec i a 0).2 z).symm
  choose cap hcap one plan good using fun (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) =>
    compact_positive_density (K i) (isCompact_closedBall _ _) (v i a) (fun k => (spec i a k).1)
      (lead i a) ((G i).plan a).cap ((G i).plan a).positive p
  have all : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i : ↥E₀.labels, ∀ a : Fin (R i.val).packet.count, δ < cap i a :=
    eventually_all.mpr (fun i => eventually_all.mpr fun a =>
      (eventually_lt_nhds (hcap i a)).filter_mono nhdsWithin_le_nhds)
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,lo⟩ := (pos.and all).exists
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, min_le_left _ _,
    fun i a => (min_le_right _ _).trans ((lo i a).le.trans (plan i a)), ?_⟩
  intro d hd i a z hz
  have below : d ≤ cap i a := hd.2.trans ((min_le_right _ _).trans (lo i a).le)
  apply (good i a d ⟨hd.1,below⟩ z.val hz).trans_eq
  exact Finset.sum_congr rfl fun k _ => congrArg (fun b : ℝ => d^k.val*b) ((spec i a k.val).2 z)

/-- All labels and all rooms use one positive width cap for the density
of the shared tensor recurrence. The broad constant is paid from the
zeroth target and is fixed before the truncation degree. -/
theorem ReachedGaussianPartition.sharedTargets_positive (order:ℕ) :
    let N := E₀.equation R
    let G := E₀.gaussian R order
    let K := fun i:↥E₀.labels=>Metric.closedBall (coreOf i.val) (E₀.width i.val)
    ∃ minimum>0,∀ C:ℝ,minimum≤C→∀ p:ℕ,
      let stages := E₀.sharedTargets R order C
      let density := fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:(N i).domain) (d:ℝ) =>
        ∑ k:Fin (p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i z
          ((G i).labels z a).1 ((G i).labels z a).2
      ∃ η>0,η≤1 ∧ (∀ i a,η≤((G i).plan a).cap) ∧
        ∀ d∈Icc (0:ℝ) η,∀ i a (z:(N i).domain),z.val∈K i→0<density i a z d := by
  classical
  intro N G K
  have body (i:↥E₀.labels) : K i⊆(N i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  choose rate positive buy using fun i:↥E₀.labels=> (R i.val).positive_intensity
    (materialChartPart (chartOf i.val) (E₀.part i)) (E₀.charts i).1 (E₀.charts i).2.1
    (E₀.charts i).2.2.1 order
  have bounded (i:↥E₀.labels) : ∃ B≥0,∀ z∈K i,‖(R i.val).targetExtension z‖≤B := by
    obtain ⟨c,bd⟩ := (isCompact_closedBall (coreOf i.val) (E₀.width i.val)).bddAbove_image
      (R i.val).targetExtension_smooth.continuous.norm.continuousOn
    exact ⟨max c 0,le_max_right _ _,fun z hz=>(bd ⟨z,hz,rfl⟩).trans (le_max_left _ _)⟩
  choose B nonnegative limit using bounded
  let need := fun i:↥E₀.labels=>rate i*(1+B i)
  have plus (i:↥E₀.labels) : 0<need i := mul_pos (positive i) (by linarith [nonnegative i])
  let minimum := 1+∑ i,need i
  have zero : 0≤∑ i,need i := Finset.sum_nonneg (fun i _=>(plus i).le)
  have compare (i:↥E₀.labels) : need i≤minimum :=
    (Finset.single_le_sum (fun j _=>(plus j).le) (Finset.mem_univ i)).trans (by dsimp [minimum]; linarith)
  refine ⟨minimum,by dsimp [minimum]; linarith,?_⟩
  intro C enough
  refine E₀.sharedTargets_positive_of_initial R order C ?_
  intro i a point hx
  change 0 < ((E₀.cover R i) point).selected 0 C
    ((N i).readGlobalMeanTensor ((E₀.sharedTargets R order C 0).tensorField) point.val)
      ((G i).labels point a).1 ((G i).labels point a).2
  rw [E₀.sharedTargets_zero R order C, ← (R i.val).targetExtension_read
    (materialChartPart (chartOf i.val) (E₀.part i)) (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 point.property]
  exact buy i (B i) C (nonnegative i) ((compare i).trans enough) point a _ (limit i point.val hx)

/-- Reweight the actual masked two-position mother at an occupied center.
The positive square root is constant in the observation variable; every
material derivative of the physical amplitude remains in the kernel. -/
theorem ReachedGaussianPartition.sharedTargets_primaries (order:ℕ) :
    let G := E₀.gaussian R order
    let N := E₀.equation R
    ∃ minimum>0,∀ C:ℝ,minimum≤C→∀ p:ℕ,∃ η>0,∀ d∈Ioc (0:ℝ) η,
      ∀ (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (point:(N i).domain),
        point.val∈Metric.closedBall (coreOf i.val) (E₀.width i.val) →
        let stages := E₀.sharedTargets R order C
        let density := ∑ k:Fin (p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i point
          ((G i).labels point a).1 ((G i).labels point a).2
        let P := (G i).plan a
        let V := P.family d point.val
        let α := E₀.amplitude R i
        let pair := (materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1).reweight (fun _=>density)
        0<density ∧
        ∀ θ y u v,let e:=chartOf i.val
          let z:=point.val+d • y
          let m:=((G i).menu a).mark θ (d,point.val)
          let c:=m.chartAmplitude ((G i).menu a).cutoff ((G i).menu a).coordinate
            ((G i).menu a).grade ((G i).menu a).multi true
          z∈e.target →
            pair.realPosition θ (e.symm z)=Real.sqrt density • (α (e.symm z) • V.realPosition θ (e.symm z)) ∧
            pair.imagPosition θ (e.symm z)=Real.sqrt density • (α (e.symm z) • V.imagPosition θ (e.symm z)) ∧
            pair.chartMean e θ z u v = density * spatialAmplitudeKernel m.frequency
              (c false ((G i).radius a d)) (c true ((G i).radius a d)) d y (α (e.symm z))
              (fderiv ℝ (α ∘ (e.symm:Model→M)) z) u v := by
  intro G N
  obtain ⟨minimum,hmin,buy⟩:=E₀.sharedTargets_positive R order
  refine ⟨minimum,hmin,?_⟩
  intro C hc p
  obtain ⟨η,hη,_,plans,good⟩:=buy C hc p
  refine ⟨η,hη,?_⟩
  intro d hd i a point hx stages density P V α pair
  have positive : 0<density:=good d ⟨hd.1.le,hd.2⟩ i a point hx
  refine ⟨positive,?_⟩
  intro θ y u v e z m c hit
  refine ⟨rfl,rfl,?_⟩
  let masked:=materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1
  have weight:=masked.chartMean_reweight (fun _=>density) (fun _=>positive.le) e θ z
  change pair.chartMean e θ z u v=density*_
  rw [weight]
  change density*masked.chartMean e θ z u v=_
  exact congrArg (density*·) (materialAmplitudePrimary_gaussian P α ((E₀.amplitude_data R).1 i).1
    ⟨hd.1,hd.2.trans (plans i a)⟩ (P.tube.centers (subset_closure point.property)) θ y u v hit)

end GlobalReachedGaussianTables
#print axioms ReachedGaussianPartition
#print axioms ReachedGaussianTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
