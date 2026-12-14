import CriticalEmbedding.Coefficients.NativeTerminalComparisonJets
import CriticalEmbedding.Coefficients.NativeComparisonPrices
import CriticalEmbedding.Convergence.Smoothing.FrozenAffineFramePrice
import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Convergence.Smoothing.PhysicalTransport

/-!
# Uniform prepaid affine row and frame prices

The affine calibration is the actual one of a selected normal-mean chart.
Both the unit-scale first-order table and the smoothing-scale finite table
are priced before the reference Hessian bound. The same row, frame and
affine change occur in the conclusion; only the amplitude cap is chosen
when the incoming Hessian is known.
-/

noncomputable section
open Set Function Filter Bundle Manifold IsManifold Matrix
open GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass
open Installation.PolarGap GlobalEmbedding.NormalPolar CriticalEmbedding.NewBatch09

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {qFrame : ℕ} {«ι» : Type*} [Fintype «ι»]
  {atlas : BufferedScalarAtlas «ι» n M}
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
variable (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

theorem prepaid_normal_projector_smooth (F : Model→Target) {O : Set Model}
    (opened : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
    (imm : ∀ z∈O,Injective (fderiv ℝ F z)) :
    ContDiffOn ℝ ∞ (fun z => (firstJetNormal (fderiv ℝ F z)).starProjection) O := by
  let A (z : Model) := fderiv ℝ F z
  let B (z : Model) := (A z).adjoint
  let met := (InnerProductSpace.toDual ℝ Target).toContinuousLinearEquiv
  have read (v w : Target) : met v w=inner ℝ v w := rfl
  have positive (v : Target) (nz : v≠0) : 0<met v v := real_inner_self_pos.mpr nz
  have onto (z : Model) (hz : z∈O) : Surjective (B z) := by
    apply LinearMap.range_eq_top.mp
    have ker : (A z).toLinearMap.ker=⊥ := LinearMap.ker_eq_bot.mpr (imm z hz)
    have eq := (A z).toLinearMap.orthogonal_ker
    rw [ker,Submodule.bot_orthogonal_eq_top] at eq
    exact eq.symm
  let adj : (Model→L[ℝ] Target)≃ₗᵢ[ℝ](Target→L[ℝ] Model) := ContinuousLinearMap.adjoint
  have hB : ContDiffOn ℝ ∞ B O := adj.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
    (hF.fderiv_of_isOpen opened (m:=∞) (by simp))
  have h := contDiffOn_metricKernelProjection (fun _ : Model => met) B
    contDiffOn_const hB (fun _ _ => positive) onto
  exact h.congr fun z hz => by
    change (A z).rangeᗮ.starProjection=metricKernelProjection met (B z)
    exact (congrArg (fun S : Submodule ℝ Target => S.starProjection)
      (A z).orthogonal_range).trans
      (metricKernelProjection_eq_starProjection met read _ (onto z hz)).symm

theorem prepaid_physical_shape_row_smooth (σ : ℝ) (F : Model→Target) {O : Set Model}
    (opened : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) (frame : Model→ObsOut→L[ℝ] Target)
    (hframe : ContDiffOn ℝ ∞ frame O) (normal : ∀ z∈O,∀ v,frame z v∈firstJetNormal (fderiv ℝ F z)) :
    ContDiffOn ℝ ∞ (physicalMaterialShapeRow tensor σ F frame (fun _=>ContinuousLinearMap.id ℝ ObsOut)) O := by
  apply physicalMaterialShapeRow_smooth
  intro i
  apply contDiffOn_infty.mpr
  intro m
  let U := fun z => frame z (EuclideanSpace.single i (1:ℝ))
  have hU : ContDiffOn ℝ ∞ U O := hframe.clm_apply contDiffOn_const
  exact contDiffOn_normalizedNormalShapeRow σ F U opened m (hF.of_le (by simp))
    (hU.of_le (by simp)) (fun z hz => normal z hz _)



/-- Both identities are equalities of functions on the full coordinate model.
The reference frame is projected from the actual center frame, and the
same affine change is used for the row and for the adjoint frame. -/
def AffineMeasuredShapeChart (component : Fibre≃ₗ[ℝ]SymmetricSquare Model)
    (F : M→Target) (e : OpenPartialHomeomorph M Model) (σ : ℝ) (y : Model)
    (actual : Model→ObsOut→L[ℝ] Target) (D₁ : NormalMeanChart Fibre qFrame F e σ) : Prop :=
  let f := F ∘ (e.symm : Model→M)
  let ref := fun z=>(firstJetNormal (fderiv ℝ f z)).starProjection.comp (actual y)
  let row := physicalMaterialShapeRow component σ f ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
  ∃ L : Model→L[ℝ](ObsOut→L[ℝ] ObsOut),
    D₁.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+L (z-y)).comp (row z)) ∧
    D₁.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+L (z-y)).adjoint)

theorem prepaid_scaled_terminal_shape_reading {O : Set Model} (opened : IsOpen O)
    (F f₁ : Model→Target) (hF : ContDiffOn ℝ ∞ F O)
    (s : ℝ) (hs : 0<s) (μ : ℝ) (offset : Target) (centered : ∀ z,f₁ z=s⁻¹ • F z-offset)
    (frame : Model→ObsOut→L[ℝ] Target) (strength : Model→ObsOut→L[ℝ] ObsOut) :
    let combined := fun z => (frame z).comp (strength z)
    let row := physicalMaterialShapeRow tensor μ f₁ frame strength
    ∀ z∈O,firstJetNormal (fderiv ℝ f₁ z)=firstJetNormal (fderiv ℝ F z) ∧
      PhysicalRowReading tensor (s*μ) F combined (fun _=>ContinuousLinearMap.id ℝ ObsOut) row z := by
  intro combined row
  have all : f₁=fun z=>s⁻¹ • F z-offset := funext centered
  have smooth : ContDiffOn ℝ ∞ f₁ O := by
    rw [all]
    exact (hF.const_smul s⁻¹).sub contDiffOn_const
  have first : EqOn (fderiv ℝ f₁) (fun z=>s⁻¹ • fderiv ℝ F z) O := by
    intro z hz
    have hd := ((hF.contDiffAt (opened.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    rw [all]
    exact ((hd.const_smul s⁻¹).sub_const offset).fderiv
  have secondReg : ContDiffOn ℝ ∞ (fderiv ℝ F) O := hF.fderiv_of_isOpen opened (m:=∞) (by simp)
  intro z hz
  have second : fderiv ℝ (fderiv ℝ f₁) z =
      fderiv ℝ (fun w => s⁻¹ • fderiv ℝ F w) z :=
    (first.eventuallyEq_of_mem (opened.mem_nhds hz)).fderiv_eq
  have hd := ((secondReg.contDiffAt (opened.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have two : fderiv ℝ (fderiv ℝ f₁) z=s⁻¹ • fderiv ℝ (fderiv ℝ F) z :=
    second.trans (hd.const_smul s⁻¹).fderiv
  have same : firstJetNormal (fderiv ℝ f₁ z)=firstJetNormal (fderiv ℝ F z) := by
    unfold firstJetNormal
    congr 1
    rw [first hz]
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨s⁻¹ • v,map_smul _ _ _⟩
    · rintro ⟨v,rfl⟩
      refine ⟨s • v,?_⟩
      change s⁻¹ • (fderiv ℝ F z) (s • v) = (fderiv ℝ F z) v
      rw [map_smul,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
  have sameProjection := congrArg (fun S : Submodule ℝ Target => S.starProjection) same
  refine ⟨same,?_⟩
  intro v w
  rw [physicalMaterialShapeRow_read tensor μ f₁ frame strength (smooth.contDiffAt (opened.mem_nhds hz)) v w]
  change μ⁻¹ • (combined z).adjoint ((firstJetNormal (fderiv ℝ f₁ z)).starProjection
      (fderiv ℝ (fderiv ℝ f₁) z v w)) =
    (s*μ)⁻¹ • ((combined z).comp (ContinuousLinearMap.id ℝ ObsOut)).adjoint
      ((firstJetNormal (fderiv ℝ F z)).starProjection (fderiv ℝ (fderiv ℝ F) z v w))
  rw [sameProjection,two]
  simp only [ContinuousLinearMap.comp_id,ContinuousLinearMap.smul_apply,map_smul,smul_smul,_root_.mul_inv_rev]

theorem prepaid_physical_chart_immersion (F : M→Target) (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) F x)) (e : OpenPartialHomeomorph M Model)
    (he : e∈IsManifold.maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (F ∘ (e.symm : Model→M)) e.target ∧
    ∀ z∈e.target,Injective (fderiv ℝ (F ∘ (e.symm : Model→M)) z) := by
  refine ⟨fun z hz => (((smooth (e.symm z)).comp z
    (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt).contDiffWithinAt,?_⟩
  intro z hz
  have chart : e.MDifferentiable IM IM := ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have inv : Injective (inverseChartTangent e z) :=
    (chart.symm.mfderiv_injective hz).comp (tangentSpaceCastModel IM z).symm.injective
  intro v w eq
  rw [fderiv_chart_repr_apply F e he hz ((smooth _).mdifferentiableAt (by simp)) v,
    fderiv_chart_repr_apply F e he hz ((smooth _).mdifferentiableAt (by simp)) w] at eq
  exact inv ((imm (e.symm z)) ((tangentSpaceCastModel 𝓘(ℝ,Target) (F (e.symm z))).injective eq))



/-- Recover the zeroth order row estimate from its value at the
center and its unscaled first derivative on a convex set. -/
theorem prepaid_positive_row_jets_with_center
    {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f:X→Y)
    {Ω B:Set X} (opened:IsOpen Ω) (sub:B⊆Ω) (conv:Convex ℝ B)
    (reg:ContDiffOn ℝ ∞ f Ω) {y:X} (center:y∈B) (unit:B⊆Metric.closedBall y 1)
    {baseBound firstBound highBound:ℝ} (atCenter:‖f y‖≤baseBound)
    (first:∀z∈B,‖fderiv ℝ f z‖≤firstBound) (J:ℕ) (v:Scale)
    (positiveJets:∀k,0<k → k≤J → ∀z∈B,(v:ℝ)^k*‖iteratedFDeriv ℝ k f z‖≤highBound) :
    WeightedJetBound J v B f (max (baseBound+firstBound) highBound) := by
  have hbase:0≤baseBound:=(norm_nonneg _).trans atCenter
  have hfirst:0≤firstBound:=(norm_nonneg _).trans (first y center)
  have upper:baseBound+firstBound≤max (baseBound+firstBound) highBound:=le_max_left _ _
  refine ⟨(add_nonneg hbase hfirst).trans upper,?_⟩
  intro k hk z hz
  cases k with
  | zero =>
    have along:=conv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(reg.contDiffAt (opened.mem_nhds (sub hx))).differentiableAt (by simp))
      first center hz
    have short:‖z-y‖≤1:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using unit hz
    have delta:‖f z-f y‖≤firstBound:=
      along.trans (mul_le_of_le_one_right hfirst short)
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    exact (calc
      ‖f z‖ = ‖f z-f y+f y‖ := by rw [sub_add_cancel]
      _ ≤ ‖f z-f y‖+‖f y‖ := norm_add_le _ _
      _ ≤ baseBound+firstBound := by linarith only [delta,atCenter]).trans upper
  | succ k => exact (positiveJets _ (by omega) hk z hz).trans (le_max_right _ _)

/-- The two bounds for the original calibrated fields with their common affine
change. The cap for the terminal amplitude may depend on the paid zeroth
curvature of the original installation. -/
def InitialAffineFlightPrices
    (m₀ J:ℕ) (L₀ a₀ bill low U₀ valueCost firstCost K rowLow rowHigh frameLow frameHigh Λ:ℝ) : Prop :=
    let I:=max 1 J
    ∀ H:ℝ,0≤H → ∃ amplitudeCap>0,
    ∀ (block:ℕ→TransferBlock) (stage order:ℕ), (block stage).grade=m₀ → I+1≤order →
    ∀ (centers:«ι»→Model) (s₀:Scale) (small:(s₀:ℝ)≤1) (μ:ℝ),0<μ → μ≤amplitudeCap →
    ∀ (g₁:Reference.Draft.Metric n M) (F:M→Target),
    ContMDiff IM 𝓘(ℝ,Target) ∞ F →
    ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers s₀ block g₁ F μ L₀ a₀ lowCheck stage order state →
    ‖state.low atlas centers s₀‖≤low →
    let β:=state.width*state.amplitude^(block stage).ε
    ∀ (bp:0<β), β≤1 → 2*β≤atlas.radius →
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s₀ small
    let σ:=(s₀:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g₁ current σ state.amplitude
    let pair:=smoothedCorrectionPair (block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (i:«ι») (Ω B₁:Set Model), IsOpen Ω → B₁⊆Ω → Convex ℝ B₁ →
    let e:=native.chart i
    Ω⊆atlas.observationSet centers s₀ i∩e.target →
    let f₀:=nativePosition (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) s₀
    (∀ z∈B₁,∀ k≤I,‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖≤bill+1+(if k=0 then H else 1)) →
    ∀ y∈B₁,B₁⊆Metric.closedBall y β → ∀ actual:Model→ObsOut→L[ℝ]Target,‖actual y‖≤U₀ →
    ∀ N:NormalMeanChart Fibre qFrame Fbar e σ,
    AffineMeasuredShapeChart tensor Fbar e σ y actual N →
    ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre,FullMetricRowJetPrice metric 1 K (N.row y) →
    ‖N.row y‖≤valueCost → ‖fderiv ℝ N.row y‖≤firstCost →
    let G₁:=Fbar ∘ (e.symm:Model→M)
    let ref:=fun z=>(firstJetNormal (fderiv ℝ G₁ z)).starProjection.comp (actual y)
    let rawRow:=physicalMaterialShapeRow tensor σ G₁ ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
    (∃ change:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),‖change‖≤Λ ∧
      N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+change (z-y)).comp (rawRow z)) ∧
      N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+change (z-y)).adjoint)) ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.row rowLow ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.row rowHigh ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.frame frameLow ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.frame frameHigh

theorem prepaid_affine_jet_bound_of_eqOn {Y:Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω Z:Set Model} {f₁ f₂:Model→Y} {v:Scale} {order:ℕ} {price:ℝ}
    (opened:IsOpen Ω) (inside:Z⊆Ω) (agree:EqOn f₁ f₂ Ω)
    (bound:WeightedJetBound order v Z f₂ price) :
    WeightedJetBound order v Z f₁ (1+price) := by
  have larger : price≤1+price := by linarith
  refine ⟨bound.1.trans larger,?_⟩
  intro k hk z hz
  rw [((agree.eventuallyEq_of_mem (opened.mem_nhds (inside hz))).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (bound.2 k hk z hz).trans larger

/-- The two spatial scales of the same calibrated physical row and
normal frame. All four prices and the unscaled affine slope bound are
chosen before the zeroth reference curvature and the terminal
amplitude. Only the amplitude cap depends on that curvature. -/
theorem initial_elected_affine_row_frame_prices
    (m₀ J:ℕ) (a₀ L₀ bill low U₀ valueCost firstCost K:ℝ) (hα₀:0<a₀)
    (hb:0≤bill) (hl:0≤low) (hu:0≤U₀) (hc:0≤valueCost) (hf:0≤firstCost) (hk:0≤K) :
    let I:=max 1 J
    ∃ rowLow>0,∃ rowHigh>0,∃ frameLow>0,∃ frameHigh>0,∃ Λ≥0,
    ∀ H:ℝ,0≤H → ∃ amplitudeCap>0,
    ∀ (block:ℕ→TransferBlock) (stage order:ℕ), (block stage).grade=m₀ → I+1≤order →
    ∀ (centers:«ι»→Model) (s₀:Scale) (small:(s₀:ℝ)≤1) (μ:ℝ),0<μ → μ≤amplitudeCap →
    ∀ (g₁:Reference.Draft.Metric n M) (F:M→Target),
    ContMDiff IM 𝓘(ℝ,Target) ∞ F →
    ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers s₀ block g₁ F μ L₀ a₀ lowCheck stage order state →
    ‖state.low atlas centers s₀‖≤low →
    let β:=state.width*state.amplitude^(block stage).ε
    ∀ (bp:0<β), β≤1 → 2*β≤atlas.radius →
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s₀ small
    let σ:=(s₀:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g₁ current σ state.amplitude
    let pair:=smoothedCorrectionPair (block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (i:«ι») (Ω B₁:Set Model), IsOpen Ω → B₁⊆Ω → Convex ℝ B₁ →
    let e:=native.chart i
    Ω⊆atlas.observationSet centers s₀ i∩e.target →
    let f₀:=nativePosition (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) s₀
    (∀ z∈B₁,∀ k≤I,‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖≤bill+1+(if k=0 then H else 1)) →
    ∀ y∈B₁,B₁⊆Metric.closedBall y β → ∀ actual:Model→ObsOut→L[ℝ]Target,‖actual y‖≤U₀ →
    ∀ N:NormalMeanChart Fibre qFrame Fbar e σ,
    AffineMeasuredShapeChart tensor Fbar e σ y actual N →
    ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre,FullMetricRowJetPrice metric 1 K (N.row y) →
    ‖N.row y‖≤valueCost → ‖fderiv ℝ N.row y‖≤firstCost →
    let G₁:=Fbar ∘ (e.symm:Model→M)
    let ref:=fun z=>(firstJetNormal (fderiv ℝ G₁ z)).starProjection.comp (actual y)
    let rawRow:=physicalMaterialShapeRow tensor σ G₁ ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
    (∃ change:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),‖change‖≤Λ ∧
      N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+change (z-y)).comp (rawRow z)) ∧
      N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+change (z-y)).adjoint)) ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.row rowLow ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.row rowHigh ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.frame frameLow ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.frame frameHigh := by
  classical
  intro I
  obtain ⟨p₁,hp₁,selectLow⟩:=elected_original_frozen_positive_jet_prices (q₀:=qFrame)
    tensor atlas m₀ 1 a₀ L₀ bill low U₀ hα₀ hb hl hu
  obtain ⟨pJ,hpJ,selectHigh⟩:=elected_original_frozen_positive_jet_prices (q₀:=qFrame)
    tensor atlas m₀ I a₀ L₀ bill low U₀ hα₀ hb hl hu
  let P:=max L₀ 1
  have hP:0≤P:=zero_le_one.trans (le_max_right _ _)
  obtain ⟨c₁,hc₁,frame₁⟩:=exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame 1 a₀ P hα₀ hP
  obtain ⟨cJ,hcJ,frameJ⟩:=exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame I a₀ P hα₀ hP
  let r₁:=max (valueCost+p₁) p₁
  let rJ:=max (valueCost+p₁) pJ
  have hr₁:0≤r₁:=hp₁.le.trans (le_max_right _ _)
  have hrJ:0≤rJ:=hpJ.le.trans (le_max_right _ _)
  let Λ:=(firstCost+r₁)*K
  have hΛ:0≤Λ:=mul_nonneg (add_nonneg hf hr₁) hk
  let rate (d:ℕ):ℝ:=1+((d:ℝ)+1)*Λ
  have rateNN (d:ℕ):0≤rate d:=by dsimp only [rate]; positivity
  let rowFee (d:ℕ) (r:ℝ):ℝ:=1+rate d*r
  have feePos (d:ℕ) {r:ℝ} (hr:0≤r):0<rowFee d r:=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (rateNN d) hr)
  refine ⟨rowFee 1 r₁,feePos _ hr₁,rowFee I rJ,feePos _ hrJ,
    rowFee 1 (U₀*c₁),feePos _ (mul_nonneg hu hc₁.le),
    rowFee I (U₀*cJ),feePos _ (mul_nonneg hu hcJ.le),Λ,hΛ,?_⟩
  intro H hH
  obtain ⟨amp₁,pa₁,smallJet⟩:=selectLow H hH
  obtain ⟨ampJ,paJ,largeJet⟩:=selectHigh H hH
  refine ⟨min amp₁ ampJ,lt_min pa₁ paJ,?_⟩
  intro block stage order gradeEq grade centers s₀ small μ posμ amp g₁ F baseSmooth state lowCheck
    source reached β bp bu buffer native σ current demand pair Fbar i Ω B₁ opened sub convex e
    obs f₀ frozen y hy window actual column N affine metric inverse atCenter firstAt G₁ ref rawRow
  let one:Scale:=⟨1,zero_lt_one⟩
  let scale:Scale:=⟨β,bp⟩
  let target₁:=Fbar ∘ (e.symm:Model→M)
  let offset:=(s₀:ℝ)⁻¹ • Fbar ((atlas.chart i).symm (centers i))
  let fn:=nativePosition (Fbar ∘ ((atlas.chart i).symm:Model→M)) (centers i) s₀
  have centered:(fun z=>(s₀:ℝ)⁻¹ • target₁ z-offset)=fn:=by
    funext z
    exact (smul_sub (s₀:ℝ)⁻¹ _ _).symm
  have obsAll:Ω⊆atlas.observationSet centers s₀ i:=fun _ hx=>(obs hx).1
  have obsB:B₁⊆atlas.observationSet centers s₀ i:=sub.trans obsAll
  have obsTarget:Ω⊆e.target:=fun _ hx=>(obs hx).2
  have Ipos:1≤I:=le_max_left _ _
  have lowSource:=normalized_native_shape_budget_at_source_order atlas centers s₀ small block g₁ F μ L₀ a₀
    lowCheck stage state order source 1 (by omega) one le_rfl (Or.inl le_rfl) i Ω obsAll
  have highSource:=normalized_native_shape_budget_at_source_order atlas centers s₀ small block g₁ F μ L₀ a₀
    lowCheck stage state order source I grade scale bu (Or.inr le_rfl) i Ω obsAll
  have cls:∀ z∈Ω,fderiv ℝ fn z∈FirstJetClass.firstJets L₀ a₀:=lowSource.1
  have clsB:∀ z∈B₁,fderiv ℝ fn z∈FirstJetClass.firstJets L₀ a₀:=fun z hz=>cls z (sub hz)
  have slopes₁:WeightedJetBound 1 one B₁ (fderiv ℝ fn) P:=
    ⟨lowSource.2.1.1,fun k kh z hz=>lowSource.2.1.2 k kh z (sub hz)⟩
  have slopesJ:WeightedJetBound I scale B₁ (fderiv ℝ fn) P:=
    ⟨highSource.2.1.1,fun k kh z hz=>highSource.2.1.2 k kh z (sub hz)⟩
  have nativeFacts:=source.native_source small
  have reg:ContDiffOn ℝ ∞ target₁ Ω:=
    (prepaid_physical_chart_immersion Fbar nativeFacts.1 nativeFacts.2.1 e (native.maximal i)).1.mono obsTarget
  have normReg:ContDiffOn ℝ ∞ fn Ω:=by
    rw [←centered]
    exact (reg.const_smul _).sub contDiffOn_const
  have inj:∀z∈Ω,Injective (fderiv ℝ fn z):=by
    intro z hz u v heq
    by_contra hne
    have h: a₀*‖u-v‖≤‖fderiv ℝ fn z (u-v)‖:=(cls z hz).2 _
    rw [map_sub,heq,sub_self,norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos hα₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  let normRef:=fun z=>(firstJetNormal (fderiv ℝ fn z)).starProjection.comp (actual y)
  let id₀:=fun _:Model=>ContinuousLinearMap.id ℝ ObsOut
  let normRow:=physicalMaterialShapeRow tensor μ fn normRef id₀
  have smoothRef:ContDiffOn ℝ ∞ normRef Ω:=
    (prepaid_normal_projector_smooth fn opened normReg inj).clm_comp contDiffOn_const
  have smoothNorm:ContDiffOn ℝ ∞ normRow Ω:=prepaid_physical_shape_row_smooth tensor μ fn opened normReg normRef
    smoothRef (fun z _ v=>(firstJetNormal (fderiv ℝ fn z)).starProjection_apply_mem _)
  have aligned:=prepaid_scaled_terminal_shape_reading tensor opened target₁ fn reg s₀ s₀.property μ offset
    (fun z=>congrFun centered.symm z) normRef id₀
  have sameRow:EqOn normRow rawRow Ω:=by
    intro z hz
    obtain ⟨same,read⟩:=aligned z hz
    have here:PhysicalRowReading tensor σ target₁ ref id₀ normRow z:=by
      intro u w
      have h:=read u w
      change normRow z (tensor.symm (symmetricSquareProduct Model u w))=
        σ⁻¹ • (((normRef z).comp (id₀ z)).comp (ContinuousLinearMap.id ℝ ObsOut)).adjoint
          (nativeSecondFormArray target₁ z u w) at h
      change normRow z (tensor.symm (symmetricSquareProduct Model u w))=
        σ⁻¹ • ((ref z).comp (id₀ z)).adjoint (nativeSecondFormArray target₁ z u w)
      simpa only [normRef,ref,G₁,target₁,id₀,ContinuousLinearMap.comp_id,same] using h
    exact here.eq_material (reg.contDiffAt (opened.mem_nhds hz))
  obtain ⟨change,field,frameEq⟩:=affine
  let mat:=fun z:Model=>ContinuousLinearMap.id ℝ ObsOut+change (z-y)
  have rowEq:EqOn N.row (fun z=>(mat z).comp (normRow z)) Ω:=by
    intro z hz
    rw [field]
    change (mat z).comp (rawRow z)=(mat z).comp (normRow z)
    rw [sameRow hz]
  have frameOn:EqOn N.frame (fun z=>(normRef z).comp (mat z).adjoint) Ω:=by
    intro z hz
    rw [frameEq]
    change (ref z).comp (mat z).adjoint=(normRef z).comp (mat z).adjoint
    have plane:firstJetNormal (fderiv ℝ fn z)=firstJetNormal (fderiv ℝ target₁ z):=(aligned z hz).1
    simp only [normRef,ref,G₁,target₁,plane]
  have N0:N.row y=normRow y:=by
    simpa only [mat,sub_self,map_zero,add_zero,ContinuousLinearMap.id_comp] using rowEq (sub hy)
  rw [←gradeEq] at smallJet largeJet
  have lowJet:=smallJet centers s₀ small β μ bp bu buffer posμ (amp.trans (min_le_left _ _))
    F state.position baseSmooth state.smooth reached demand i Ω B₁ one opened sub obsB le_rfl
    (Or.inl le_rfl) normReg inj clsB (fun z hz k kh=>frozen z hz k (kh.trans Ipos))
    (actual y) column
  have highJet:=largeJet centers s₀ small β μ bp bu buffer posμ (amp.trans (min_le_right _ _))
    F state.position baseSmooth state.smooth reached demand i Ω B₁ scale opened sub obsB bu
    (Or.inr le_rfl) normReg inj clsB frozen (actual y) column
  have firstRef:∀ z∈B₁,‖fderiv ℝ normRow z‖≤p₁:=by
    intro z hz
    simpa only [one,pow_one,one_mul,norm_iteratedFDeriv_one] using lowJet 1 (by decide) le_rfl z hz
  have ball₁:B₁⊆Metric.closedBall y 1:=window.trans (Metric.closedBall_subset_closedBall bu)
  have c0:‖normRow y‖≤valueCost:=N0 ▸ atCenter
  have bounds₁:WeightedJetBound 1 one B₁ normRow r₁:=
    prepaid_positive_row_jets_with_center normRow opened sub convex smoothNorm hy ball₁ c0 firstRef 1 one lowJet
  have boundsJ:WeightedJetBound I scale B₁ normRow rJ:=
    prepaid_positive_row_jets_with_center normRow opened sub convex smoothNorm hy ball₁ c0 firstRef I scale highJet
  have calibrated:‖change‖≤Λ:=by
    have jets: fderiv ℝ (fun z=>(mat z).comp (normRow z)) y=fderiv ℝ N.row y:=
      (rowEq.eventuallyEq_of_mem (opened.mem_nhds (sub hy))).fderiv_eq.symm
    have p:=weighted_affine_slope_from_measured_jet (M₀:=firstCost) (K:=K) (R:=r₁) metric normRow N.row y change opened smoothNorm
      one 1 hy sub ball₁ bounds₁ (N0 ▸ inverse) (by simpa only [one,one_mul] using firstAt) jets
    simpa only [one,one_mul,Λ] using p
  have slopeJ:(scale:ℝ)*‖change‖≤Λ:=
    (mul_le_of_le_one_left (norm_nonneg change) bu).trans calibrated
  have slope₁:(one:ℝ)*‖change‖≤Λ:=by simpa only [one,one_mul] using calibrated
  have lower (z:Model) (hz:z∈B₁) (v:Model):a₀*‖v‖≤‖fderiv ℝ fn z v‖:=(clsB z hz).2 v
  have fr₁:=frame₁ one Ω B₁ opened sub fn normReg inj lower slopes₁ (actual y) U₀ column y ball₁ change Λ slope₁
  have frJ:=frameJ scale Ω B₁ opened sub fn normReg inj lower slopesJ (actual y) U₀ column y window change Λ slopeJ
  have ro₁:=weighted_affine_output_row normRow y change opened smoothNorm one 1 sub ball₁ bounds₁ slope₁
  have roJ:=weighted_affine_output_row normRow y change opened smoothNorm scale I sub window boundsJ slopeJ
  exact ⟨⟨change,calibrated,field,frameEq⟩,
    prepaid_affine_jet_bound_of_eqOn opened sub rowEq ro₁,
    prepaid_affine_jet_bound_of_eqOn opened sub rowEq roJ,
    prepaid_affine_jet_bound_of_eqOn opened sub frameOn fr₁,
    prepaid_affine_jet_bound_of_eqOn opened sub frameOn frJ⟩

theorem AffineMeasuredShapeChart.row_smooth_of_immersion
    (F:M→Target) (e:OpenPartialHomeomorph M Model) (σ:ℝ) (y:Model)
    (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Fibre qFrame F e σ)
    (affine:AffineMeasuredShapeChart tensor F e σ y actual N)
    (smooth:ContDiffOn ℝ ∞ (F ∘ (e.symm:Model→M)) e.target)
    (imm:∀z∈e.target,Injective (fderiv ℝ (F ∘ (e.symm:Model→M)) z)) :
    ContDiffOn ℝ ∞ N.row e.target := by
  let G := F ∘ (e.symm:Model→M)
  let ref := fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
  have hs : ContDiffOn ℝ ∞ ref e.target :=
    (prepaid_normal_projector_smooth G e.open_target smooth imm).clm_comp contDiffOn_const
  have row := prepaid_physical_shape_row_smooth tensor σ G e.open_target smooth ref hs
    (fun z _ v=>(firstJetNormal (fderiv ℝ G z)).starProjection_apply_mem _)
  obtain ⟨L,eq,_⟩ := affine
  rw [eq]
  exact (contDiffOn_const.add (L.contDiff.comp_contDiffOn
    (contDiffOn_id.sub contDiffOn_const))).clm_comp row


theorem AffineMeasuredShapeChart.frame_smooth_of_immersion
    (F:M→Target) (e:OpenPartialHomeomorph M Model) (σ:ℝ) (y:Model)
    (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Fibre qFrame F e σ)
    (affine:AffineMeasuredShapeChart tensor F e σ y actual N)
    (smooth:ContDiffOn ℝ ∞ (F ∘ (e.symm:Model→M)) e.target)
    (imm:∀z∈e.target,Injective (fderiv ℝ (F ∘ (e.symm:Model→M)) z)) :
    ContDiffOn ℝ ∞ N.frame e.target := by
  let G:=F ∘ (e.symm:Model→M)
  let ref:=fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
  have base:ContDiffOn ℝ ∞ ref e.target:=
    (prepaid_normal_projector_smooth G e.open_target smooth imm).clm_comp contDiffOn_const
  obtain ⟨change,_,frame⟩:=affine
  let T:=fun z=>ContinuousLinearMap.id ℝ ObsOut+change (z-y)
  have smoothT:ContDiffOn ℝ ∞ T e.target:=contDiffOn_const.add
    (change.contDiff.comp_contDiffOn (contDiffOn_id.sub contDiffOn_const))
  let star:(ObsOut→L[ℝ]ObsOut)≃ₗᵢ[ℝ](ObsOut→L[ℝ]ObsOut):=ContinuousLinearMap.adjoint
  let read:=star.toContinuousLinearEquiv.toContinuousLinearMap
  have adj:ContDiffOn ℝ ∞ (fun z=>(T z).adjoint) e.target:=
    read.contDiff.comp_contDiffOn smoothT
  rw [frame]
  exact base.clm_comp adj

#print axioms prepaid_physical_shape_row_smooth
#print axioms prepaid_scaled_terminal_shape_reading
#print axioms initial_elected_affine_row_frame_prices
#print axioms AffineMeasuredShapeChart.row_smooth_of_immersion
#print axioms AffineMeasuredShapeChart.frame_smooth_of_immersion

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
