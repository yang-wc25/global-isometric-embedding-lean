import CriticalEmbedding.Coefficients.NativeSpatialSiteRoom
import CriticalEmbedding.Coefficients.NativePlacedSpatialTables
import CriticalEmbedding.Installation.PolarGap
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices
import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-!
# Material Patch Tensors, Placed Finite Material Tables & Reached Gaussian Partitions

Extracted cleanly from `NativeSmoothedShapeElection.lean` (zero dependence on
`NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or `OriginalTerminalTemplates`),
preserving exact namespaces and signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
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

def forgetScalarForm {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (b : X→L[ℝ]X→L[ℝ]ℝ) : LinearMap.BilinForm ℝ X where
  toFun v := (b v).toLinearMap
  map_add' v w := by ext u; simp
  map_smul' t v := by ext u; simp

def covectorChartForm {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (tensor:S≃ₗ[ℝ]SymmetricSquare Model) :
    StrongDual ℝ S →L[ℝ] ChartForm Model :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c => (TensorProduct.curry
      ((c.toLinearMap.comp tensor.symm.toLinearMap).comp (symmetricSquareQuotient Model))).toContinuousBilinearMap
    map_add' := by intro c b; ext u v; rfl
    map_smul' := by intro t c; ext u v; rfl }

theorem covectorChartForm_apply {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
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
        change ContinuousLinearMap.bilinearComp (B (e (ob.symm z))) _ _ = 0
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

def originalPositionMenu (a:I) (c:G.Coefficients a t) :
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
def materialSlotForm (f:Fin n×Fin n→ℝ) : ChartForm Model :=
  ∑ i:Fin n,∑ j:Fin n,f (i,j) •
    (((nativeSlotBasis n).coord i).toContinuousLinearMap.smulRight ((nativeSlotBasis n).coord j).toContinuousLinearMap)

theorem materialSlotForm_read (f:Fin n×Fin n→ℝ) (i j:Fin n) :
    materialSlotForm f (nativeSlotBasis n i) (nativeSlotBasis n j)=f (i,j) := by
  classical
  simp [materialSlotForm,ContinuousLinearMap.smulRight_apply,Module.Basis.coord_apply,
    Finsupp.single_apply,mul_ite,ite_mul]

theorem materialSlotForm_symmetric (f:Fin n×Fin n→ℝ) (symm:∀ i j,f (i,j)=f (j,i))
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

theorem materialSlotForm_smooth {O:Set Model} (f:Model→Fin n×Fin n→ℝ)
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

theorem materialAmplitudeCorrectionSlots_symmetric (coeff:∀a,G.Coefficients a t) (α:Model→ℝ)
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
  exact prices rate value (by
    change R.packet.PolynomialGaussianBounds R.packet.samplingRadius rate value
    rw [R.sample_eq]
    exact early) θ.val θ.property z hz d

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
    have hz' : z ∈ (Nₚ).domain := hz
    rw [NormalMeanChart.primaryMeanLeadingOnChart,dite_eq_left hz']
    exact ((Nₚ).materialMeanDifference_coefficients Aₚ Tₚ site.demand C₀ ⟨z,hz'⟩).1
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
  refine ⟨?_, fun u v => by
    rw [second, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply]⟩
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
    rw [map_smul,smul_smul,inv_mul_cancel₀ site.scale.property.ne',one_smul]; rfl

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
    metricCrossTerm_chart_eqOn obs atlas site.reference field.field site.smooth field.smooth u v hz]
  dsimp only
  rw [first]
  simp only [_root_.smul_apply,real_inner_smul_left,real_inner_smul_right,
    MixedPhysicalSite.σ,_root_.mul_inv_rev] <;> ring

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
    have hproj : ∀ (K₁ K₂ : Submodule ℝ Target) [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection],
        K₁ = K₂ → ∀ w : Target, K₁.starProjection w = K₂.starProjection w := by
      rintro K _ _ _ rfl w; rfl
    change (Nₚ).row z ((Nₚ).stress.symm (symmetricSquareProduct Model u v))=
      site.slope⁻¹ • ((Nₚ).frame z).adjoint
        ((firstJetNormal (fderiv ℝ B z)).starProjection (fderiv ℝ (fderiv ℝ B) z u v))
    rw [(Nₚ).shape z hz u v,hproj _ _ jets.1,jets.2 u v]
    change ((site.scale:ℝ)*site.slope)⁻¹ • _=_
    simp only [map_smul,smul_smul,_root_.mul_inv_rev]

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
    SpatialGaussianFamily (site:=site) (i:=idx) Ad (Fin R.packet.count) where
  labels := (R.gaussian part₀ regular cc inside order).labels
  haar := (R.gaussian part₀ regular cc inside order).haar
  additiveHaar := (R.gaussian part₀ regular cc inside order).additiveHaar
  compactAngle := (R.gaussian part₀ regular cc inside order).compactAngle
  weights := (R.gaussian part₀ regular cc inside order).weights
  weightsContinuous := (R.gaussian part₀ regular cc inside order).weightsContinuous
  law := (R.gaussian part₀ regular cc inside order).law
  jacobian := (R.gaussian part₀ regular cc inside order).jacobian
  nonzeroJacobian := (R.gaussian part₀ regular cc inside order).nonzeroJacobian
  transport := (R.gaussian part₀ regular cc inside order).transport
  menu := (R.gaussian part₀ regular cc inside order).menu
  measurableDamping := (R.gaussian part₀ regular cc inside order).measurableDamping
  positiveDamping := (R.gaussian part₀ regular cc inside order).positiveDamping
  centers := (R.gaussian part₀ regular cc inside order).centers
  offsets := (R.gaussian part₀ regular cc inside order).offsets
  radius := (R.gaussian part₀ regular cc inside order).radius
  plan := (R.gaussian part₀ regular cc inside order).plan
  shrink := (R.gaussian part₀ regular cc inside order).shrink
  order := (R.gaussian part₀ regular cc inside order).order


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
    exact ⟨labels j,by rw [←P'.vector_eq z hz (labels j),(columns z old j).2,P.vector_eq z old j]; exact hj⟩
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
      change Measure.map (⇑read.symm) (P'.sheetLaw (labels j)) = _
      rw [←pres.map_eq,Measure.map_map read.symm.measurable read.measurable,
        show (read.symm : _→_) ∘ read=id from funext read.symm_apply_apply,Measure.map_id]
    have angular : MeasurePreserving (nativeRadialAngularKey K)
        (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ₀)) (P.sheetLaw j) :=
      ⟨(nativeRadialAngularKey_continuous _).measurable,nativeRadialLaw_angular μ₀ K (compact _ _)⟩
    exact angular.comp back
  · apply MaterialEstimateWithRows.of_pair
    · dsimp only [R,OriginalSpatialSiteRoom.ofFirstBall]
      intro z hz θ
      have same:=(atDraw z hz (read.symm θ)).2.2.2
      simpa only [MaterialHaarRoom.fieldRatio,read.apply_symm_apply] using same
    · dsimp only [R,OriginalSpatialSiteRoom.ofFirstBall]
      refine ⟨originalBasis,?_⟩
      intro z hz θ
      have same:=(atDraw z hz (read.symm θ)).1
      simpa only [read.apply_symm_apply] using same
  intro part reg cc inside order z θ d mark draw key old p α coords
  have hz : z.val∈P.window := win ▸ R.subset z.property
  have h := atDraw z.val hz draw
  dsimp only at h
  rw [show read draw=R.packet.key (labels j) θ from read.apply_symm_apply _] at h
  let fresh := R.packet.original (labels j)
  let pt := (z.val,fresh.offset z.val+R.packet.samplingRadius • (R.packet.key (labels j) θ).val)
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
      add_le_add le_rfl (mul_le_of_le_one_right P.radius_pos.le small)⟩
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

private theorem OriginalSpatialSiteRoom.divided_selected_eq (order:ℕ) (C₀:ℝ) :
    ∀ z:(Nd).domain,∀ k B,(Ad z).selected k C₀ B=(Aₚ z).selected k C₀ B := by
  intro z k B
  rfl

private theorem OriginalSpatialSiteRoom.divided_ofNativeSlots_eq :
    (Nd).ofNativeSlots = (Nₚ).ofNativeSlots := by
  have hmap : (Nd).nativeSlotMap = (Nₚ).nativeSlotMap := LinearMap.ext fun _ => rfl
  exact congrArg (fun f : StrongDual ℝ S₀ →ₗ[ℝ] (Fin n × Fin n → ℝ) =>
    f.leftInverse.toContinuousLinearMap) hmap

private theorem OriginalSpatialSiteRoom.divided_operator_eq (order:ℕ) :
    let G := R.dividedGaussian part₀ regular cc inside order
    let pol := R.dividedEnergy part₀ regular cc inside order
    let T := G.table pol
    let old := R.table part₀ regular cc inside order
    ∀ k (t:MeanIntensityField Ad),T.operator k t=old.operator k t := by
  intro G pol T old k t
  let G₀ := R.gaussian part₀ regular cc inside order
  have hOfSlots := R.divided_ofNativeSlots_eq part₀ regular cc inside
  have mk_eq : ∀ {n₁ n₂ : Model} {i₁ i₂ : MeanIntensityField Ad → Model → ℝ}
      {j₁ j₂ : Model → ℝ} {m₁ m₂ : Measure Model} {a₁ a₂ : Model → Measure R.packet.commonBody}
      {k₁ k₂ : ℕ → Model → Model → R.packet.commonBody → StrongDual ℝ S₀}
      {o₁ o₂ : StrongDual ℝ S₀ →L[ℝ] StrongDual ℝ S₀},
      n₁ = n₂ → i₁ = i₂ → j₁ = j₂ → m₁ = m₂ → a₁ = a₂ → k₁ = k₂ → o₁ = o₂ →
      (⟨n₁, i₁, j₁, m₁, a₁, k₁, o₁⟩ : PrimaryTaylorSource (MeanIntensityField Ad) R.packet.commonBody S₀ Model) =
      ⟨n₂, i₂, j₂, m₂, a₂, k₂, o₂⟩ := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl; rfl
  funext z
  unfold MaterialPrimaryTable.operator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let a := (G₀.labels z).symm ⟨i, j⟩
  have hTaylor : (T.source z i j).toTaylor = (old.source z i j).toTaylor := by
    apply mk_eq rfl _ rfl rfl _ _ rfl
    · funext t' x
      unfold MaterialPrimarySource.siteIntensity
      change (match spatialMaterialName (A := Ad) G₀.labels a x with
        | none => 0 | some p => t' p.1 p.2.1 p.2.2) =
        (match spatialMaterialName (A := Aₚ) G₀.labels a x with
        | none => 0 | some p => t' p.1 p.2.1 p.2.2)
      by_cases hx : x ∈ (Nd).domain
      · have hx' : x ∈ (Nₚ).domain := hx
        simp only [spatialMaterialName, dif_pos hx, dif_pos hx']
      · have hx' : x ∉ (Nₚ).domain := hx
        simp only [spatialMaterialName, dif_neg hx, dif_neg hx']
    · funext x
      unfold MaterialPrimarySource.siteLaw
      change (match spatialMaterialName (A := Ad) G₀.labels a x with
        | none => 0 | some p => ((Ad p.1).menu p.2.1).law p.2.2) =
        (match spatialMaterialName (A := Aₚ) G₀.labels a x with
        | none => 0 | some p => ((Aₚ p.1).menu p.2.1).law p.2.2)
      by_cases hx : x ∈ (Nd).domain
      · have hx' : x ∈ (Nₚ).domain := hx
        simp only [spatialMaterialName, dif_pos hx, dif_pos hx']
        rfl
      · have hx' : x ∉ (Nₚ).domain := hx
        simp only [spatialMaterialName, dif_neg hx, dif_neg hx']
    · funext q x y θ
      unfold MaterialPrimarySource.kernelCoefficient
      apply congrArg ((q.factorial : ℝ)⁻¹ • ·)
      apply congrArg (fun f : ℝ → StrongDual ℝ S₀ => iteratedDeriv q f 0)
      funext d
      change (if x ∈ (G₀.plan a).tube.centerWindow then
          (G₀.transport a).symm (GaussianSourcePlan.extended («D» := Nd) (G := G₀.menu a) y θ (d, x)) else 0) =
        (if x ∈ (G₀.plan a).tube.centerWindow then
          (G₀.transport a).symm (GaussianSourcePlan.extended («D» := Nₚ) (G := G₀.menu a) y θ (d, x)) else 0)
      by_cases hx : x ∈ (G₀.plan a).tube.centerWindow
      · simp only [if_pos hx]
        apply congrArg (G₀.transport a).symm
        unfold GaussianSourcePlan.extended
        rw [hOfSlots]
      · simp only [if_neg hx]
  exact congrArg (fun L : PrimaryTaylorSource (MeanIntensityField Ad) R.packet.commonBody S₀ Model =>
    L.coefficient t k) hTaylor

private theorem OriginalSpatialSiteRoom.divided_constructedMeanGrade_eq (order:ℕ) (C₀:ℝ) :
    let G := R.dividedGaussian part₀ regular cc inside order
    let pol := R.dividedEnergy part₀ regular cc inside order
    let T := G.table pol
    let old := R.table part₀ regular cc inside order
    let target := fun z:(Nd).domain=>(Nd).readGlobalMeanTensor site.demand z.val
    let base := fun z:(Nₚ).domain=>(Nₚ).readGlobalMeanTensor site.demand z.val
    ∀ k, constructedMeanGrade Ad target C₀ T.operator k =
      constructedMeanGrade Aₚ base C₀ old.operator k := by
  intro G pol T old target base k
  have hSel := R.divided_selected_eq part₀ regular cc inside order C₀
  have hOp := R.divided_operator_eq part₀ regular cc inside order
  have hTarget : target = base := rfl
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      apply Prod.ext
      · rw [(constructedMeanGrade_initial Ad target C₀ T.operator).1,
            (constructedMeanGrade_initial Aₚ base C₀ old.operator).1]
        exact hTarget
      · rw [(constructedMeanGrade_initial Ad target C₀ T.operator).2,
            (constructedMeanGrade_initial Aₚ base C₀ old.operator).2]
        funext z
        exact hSel z 0 (target z)
    | succ d₀ =>
      have h1 : (constructedMeanGrade Ad target C₀ T.operator (d₀ + 1)).1 =
          (constructedMeanGrade Aₚ base C₀ old.operator (d₀ + 1)).1 := by
        funext z
        rw [constructedMeanGrade_higher Ad target C₀ T.operator d₀ z,
            constructedMeanGrade_higher Aₚ base C₀ old.operator d₀ z]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => by
          have hlt : d₀ + 1 - (j.val + 1) < d₀ + 1 := by omega
          exact (congrFun (hOp (j.val + 1) _) z).trans
            (congrArg (fun p : ((Nₚ).domain → StrongDual ℝ S₀) × MeanIntensityField Aₚ =>
              old.operator (j.val + 1) p.2 z) (ih _ hlt)))
      apply Prod.ext h1
      rw [constructedMeanGrade_intensity Ad target C₀ T.operator (d₀ + 1),
          constructedMeanGrade_intensity Aₚ base C₀ old.operator (d₀ + 1)]
      funext z
      exact (hSel z (d₀ + 1) _).trans (congrArg ((Aₚ z).selected (d₀ + 1) C₀) (congrFun h1 z))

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
  have hSel := R.divided_selected_eq part₀ regular cc inside order C₀
  have hOp := R.divided_operator_eq part₀ regular cc inside order
  have hGrade := R.divided_constructedMeanGrade_eq part₀ regular cc inside order C₀
  refine ⟨hSel, hOp, ?_⟩
  intro k
  funext z
  unfold NormalMeanChart.materialMeanDifference
  by_cases hz : z ∈ (Nd).domain
  · have hz' : z ∈ (Nₚ).domain := hz
    simp only [dif_pos hz, dif_pos hz']
    exact congrArg₂ Sub.sub
      ((congrFun (hOp 0 _) ⟨z, hz⟩).trans
        (congrArg (fun p : ((Nₚ).domain → StrongDual ℝ S₀) × MeanIntensityField Aₚ =>
          old.operator 0 p.2 ⟨z, hz'⟩) (hGrade k)))
      (congrArg (fun p : ((Nₚ).domain → StrongDual ℝ S₀) × MeanIntensityField Aₚ =>
        p.1 ⟨z, hz'⟩) (hGrade k))
  · have hz' : z ∉ (Nₚ).domain := hz
    simp only [dif_neg hz, dif_neg hz']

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
  rw [R.divided_constructedMeanGrade_eq part₀ regular cc inside order C₀ k]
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



end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
