import CriticalEmbedding.Feedback.RegisteredAffineFailure
noncomputable section

open Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace CriticalEmbedding.Coefficients.ReachedShape
open Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 Installation Installation.PolarGap
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget NewBatch09 Endpoint

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev materialRowDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] materialRowDualSeminorm

private abbrev materialRowFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev materialRowFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] materialRowFormNorm materialRowFormSeminorm

private abbrev materialRowFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] materialRowFormSpace

private abbrev materialRowFormAddCommMonoid (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    AddCommMonoid (V →L[ℝ] V →L[ℝ] ℝ) :=
  (materialRowFormNorm V).toAddCommGroup.toAddCommMonoid

attribute [local instance 2400] materialRowFormAddCommMonoid

variable {n q p : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
private theorem registered_single_row (μ : ℝ) (F : X → E p) (U : Fin q → X → E p) (i : Fin q) (x : X) :
    normalRowSynthesis μ F U x (EuclideanSpace.basisFun (Fin q) ℝ i) = normalizedNormalShapeRow μ F (U i) x := by
  rw [normalRowSynthesis_apply,Finset.sum_eq_single i]
  · apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change (EuclideanSpace.basisFun (Fin q) ℝ i) i * normalizedNormalShapeRow μ F (U i) x a b = _
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  · intro k _ hki
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change (EuclideanSpace.basisFun (Fin q) ℝ i) k * normalizedNormalShapeRow μ F (U k) x a b = 0
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, hki]
  · simp
variable {M «ι» : Type*} [Fintype «ι»] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- Keep the differentiability actually obtained for the error from the
same native interpolation estimate, including at a stationary derivative. -/
private theorem registered_new_row_diff (g : Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (q : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X) (R : ℝ) :
    ∃ ρ>0, ρ≤1 ∧ ∀ (c : «ι» → X) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
      ∀ (μ : ℝ), 0<μ → μ≤1 → ∀ (F W : M → Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W),
      (∀ x v, |originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      ‖A.lowPosition c s W hW‖≤ρ → ∀ (m : ℕ) (b : ℝ), 0<b → 2*b≤A.radius →
      ∀ tensor : SymmetricTensorSection (I := IM) (M := M),
      let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W tensor
      let current := installedPosition F pair.1 ((s:ℝ)*μ)
      ∀ (i : «ι») (O : Set X), IsOpen O → O⊆A.observationSet c s i →
      let chart := A.chart i
      let f := nativePosition (F ∘ (chart.symm : X → M)) (c i) s
      let fbar := nativePosition (current ∘ (chart.symm : X → M)) (c i) s
      (∀ y∈O,‖iteratedFDeriv ℝ 2 f y‖≤R ∧ ‖iteratedFDeriv ℝ 3 f y‖≤R) →
      ∀ (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q),
        let ν := physicalShapeColumns frame strength
        (∀ k y,y∈O → DifferentiableAt ℝ (ν k) y ∧ ν k y∈firstJetNormal (fderiv ℝ f y) ∧
          ‖ν k y‖≤R ∧ ‖fderiv ℝ (ν k) y‖≤R) →
        let old := physicalMaterialShapeRow j μ f frame strength
        let new := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
        ∀ y∈O, DifferentiableAt ℝ old y →
          DifferentiableAt ℝ new y := by
  obtain ⟨ρ,hρ,hρ1,price⟩ := smoothed_native_shape_jet_window g A q R 1 zero_lt_one
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro c s hs μ hμ hμ1 F W hF hW residual small m b hb hbuf tensor pair current i O opened inside chart
    f fbar hjet frame strength ν columns old new y hy smooth
  let basis := EuclideanSpace.basisFun (Fin q) ℝ
  let N := comparisonNormalColumns chart (c i) s μ F current ν
  let row := fun k : Fin q => rowDifference μ f fbar ν N (basis k)
  have diff (k : Fin q) := price c s hs μ hμ hμ1 F W hF hW residual small m b hb hbuf tensor i O opened inside
    hjet ν columns (basis k) ((EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one k).le y hy
  have equal (z : X) : new z-old z=assembleShapeRows q j (fun i => row i z) := by
    have transported : N=physicalShapeColumns (carrierTransportedFrame f fbar frame) strength :=
      comparisonNormalColumns_eq_frame chart (c i) s hμ.ne' F current frame strength
    change physicalMaterialShapeRow j μ fbar _ strength z -physicalMaterialShapeRow j μ f frame strength z = _
    rw [assembled_material_shape,assembled_material_shape,←map_sub]
    apply congrArg (assembleShapeRows q j)
    funext k
    change normalizedNormalShapeRow μ fbar _ z - normalizedNormalShapeRow μ f _ z =
      normalRowSynthesis μ fbar N z (basis k)-normalRowSynthesis μ f ν z (basis k)
    rw [registered_single_row,registered_single_row,transported]
  let err := fun z => new z-old z
  have exactErr : err = fun z => assembleShapeRows q j (fun i => row i z) := funext equal
  have smoothErr : DifferentiableAt ℝ err y := by
    rw [exactErr]
    exact (assembleShapeRows q j).differentiableAt.comp y (differentiableAt_pi.mpr fun k => (diff k).1)
  have eNew : new=fun z => err z+old z := by funext z; exact (sub_add_cancel _ _).symm
  rw [eNew]
  exact smoothErr.add smooth

end CriticalEmbedding.Coefficients.ReachedShape

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff NNReal BigOperators Topology
open _root_.CriticalEmbedding.Endpoint Installation Convergence Convergence.Smoothing
  Correction.Phase1 Correction.IntegerCarriers Convergence.RegisteredGridSpectrum
  SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {L S J V M : Type*}
  [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open _root_.CriticalEmbedding.Reference
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 10000

@[reducible] private local instance registeredConnectionFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredConnectionFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ V)
  (ag : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry ag)

universe uReg
open Function CriticalEmbedding.Phase1 GlobalEmbedding.NormalPolar
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass
open Installation.PolarGap CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open Installation.TerminalShapeBudget CriticalEmbedding.ThirdBatch06
open Installation.DonorGramJets Installation.PulseStageMetricBudget
variable {qFrame : ℕ} {slotCount : ℕ} {ChartIndex : Type*}
  {original : PrefixChartCollars ag slotCount} {patch : ChartIndex → Set M}
  (rooms : FundedPolarChartCover ag original patch)
local notation "Pnt" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Output" => CriticalEmbedding.E qFrame

/-- The installed fee buys its actual affine normal chart, without assuming
a nonzero phase or a positive Gram form in order to create that chart. -/
theorem registered_stationary_chart_from_installed_jet
    (metric : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q ≠ 0 → 0 < metric q q)
    (A δ : ℝ) (hδ : 0 < δ) (g : Reference.Draft.Metric n M) :
    ∃ K > (0:ℝ), ∃ cap > (0:ℝ), cap ≤ 1 ∧ ∀ (observer : ℕ → ℕ) (b η : ℝ)
      {d : ℕ} {Reg La Do Co : Type*} [Fintype La] [Fintype Do] [Fintype Co]
      (w : Window Reg La Do Co n d (criticalDim n)) (frame : OldFrame n (criticalDim n) qFrame)
      (blocks : PhysicalTransferBlocks ag) (c : L → X) (s : Pos) (small : (s:ℝ) ≤ 1)
      (F : M → Target) (stage order : ℕ) (state : State)
      (low α guard : ℝ) (hg : 0 < guard), guard ≤ cap →
    ∀ (budget paid₀ : ℕ → ℝ) (paidPos : ∀ r, 0 < paid₀ r) (seven : 7 ≤ n)
      (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb db : ℝ) (shapeOrder : ℕ)
      (early fixed : ℝ), 0 < w.μ → w.μ ≤ 1 →
      EmbeddedMetricStart (g:=g) (h₇:=seven) (blocks:=blocks)
        (analytic:=paid₀) (hα:=paidPos) (guard:=guard) (hg:=hg) mark cb db F s w.μ →
      ConnectionSplitRows ag shapeOrder early fixed F s w.μ → 1 ≤ shapeOrder →
      state.amplitude ≤ finiteExitCap ag blocks budget guard hg stage →
      ‖state.low ag c s‖ ≤ guard →
      PhysicalCorrectionOrderAt ag c s blocks.block g F w.μ low α guard stage order state →
      RegisteredAffineBallAt (qFrame:=qFrame) j ag rooms observer 1 (δ/2+A) (δ/2+A) K b η
        blocks.block c s small g F w.μ stage state →
    let β := state.width*state.amplitude^(blocks.block stage).ε
    let native := TransferAtlas.ofBufferedScalarAtlas ag c s small
    let σ := (s:ℝ)*w.μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    ∀ a ∈ rooms.centers, let i := rooms.chart a
    let e := native.chart i
    let f₀ := nativePosition (F ∘ ((ag.chart i).symm : Pnt→M)) (c i) s
    let f₁ := nativePosition (Fbar ∘ ((ag.chart i).symm : Pnt→M)) (c i) s
    let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
    let strength := terminalHeldStrength frame w.C
    let actual := fun z => (moved z).comp (strength z)
    let field := physicalMaterialShapeRow j w.μ f₁ moved strength
    let room := (fun z : Pnt => c i + (s:ℝ) • z) ⁻¹' Metric.ball (ag.chart i a) (rooms.radius a/8)
    let columns := physicalShapeColumns (terminalCarrierFrame w frame) strength
    let baseline := physicalMaterialShapeRow j w.μ f₀ (terminalCarrierFrame w frame) strength
    (∀ k z,z∈room → DifferentiableAt ℝ (columns k) z ∧ columns k z∈firstJetNormal (fderiv ℝ f₀ z) ∧
      ‖columns k z‖≤2 ∧ ‖fderiv ℝ (columns k) z‖≤2) →
    ∀ y∈room, Module.finrank ℝ Target=Module.finrank ℝ Pnt+Module.finrank ℝ Output →
      1 ≤ w.C →
      LinearMap.range (frame.frame y).toLinearMap = firstJetNormal (fderiv ℝ w.old y) →
      (∀ l:Fin qFrame, frame.kind l=.ordinary → 0≤frame.cutoff l y ∧ frame.cutoff l y≤1) →
      fderiv ℝ f₀ y = fderiv ℝ (w.old+w.Z) y →
    ∀ (old : S →L[ℝ] Output) (fast : Pnt →L[ℝ] S →L[ℝ] Output),
      ‖old‖ ≤ A → ‖fast‖ ≤ A →
      (∀ B : S →L[ℝ] Output, ‖B-old‖ ≤ δ → Surjective B) →
      DifferentiableAt ℝ baseline y →
      dist (physicalShapeJetAt baseline y) (old,fast) ≤ 3*δ/8 →
    ∀ (par : PhysicalFeedbackParameters n stage) (x : ℝ),
      blockExponent stage-blockExponent stage/256 ≤ x →
    let t := b*Real.sqrt (state.amplitude^x)
    let V := Metric.closedBall y t
    ∀ force : Pnt → StrongDual ℝ S, ContDiffOn ℝ ∞ force e.target →
    ∃ (N : NormalMeanChart S qFrame Fbar e σ) (ht : 0<t), t≤1 ∧
      V ⊆ ag.observationSet c s i ∩ N.domain ∧
      N.domain=e.target ∩ {z | Surjective (N.row z)} ∧
      N.stress = j ∧ N.metric=(fun _=>metric) ∧
      N.row y = field y ∧ fderiv ℝ N.row y = fderiv ℝ field y ∧
      dist (field y,fderiv ℝ field y) (old,fast) < δ/2 ∧
      AffineMeasuredShapeChart j Fbar e σ y actual N ∧
      (∀ z∈Metric.closedBall y (t/2), N.forcing=ᶠ[𝓝 z] force) ∧
      (∀ z∈V, ∃ R : Output →L[ℝ] S, (N.row z).comp R = ContinuousLinearMap.id ℝ Output ∧ ‖R‖ ≤ 2*K) ∧
      (∀ z ∈ V, ‖N.row z - N.row y‖ ≤ η ∧ ‖fderiv ℝ N.row z - fderiv ℝ N.row y‖ ≤ η ∧
        ‖N.frame z - N.frame y‖ ≤ η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V N.row (δ/2+A+η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V (fderiv ℝ N.row) (δ/2+A+η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V N.frame (1+η) := by
  obtain ⟨K,hK,pay⟩ := registered_polar_center_payment (n:=n) (k:=qFrame) metric positive A δ hδ 1
  obtain ⟨cap,positiveCap,oneCap,move⟩ :=
    ReachedShape.smoothed_material_shape_jet_window g ag qFrame j 2 (δ/8) (by positivity)
  obtain ⟨roomCap,hroomCap,_,regularize⟩ := ReachedShape.registered_new_row_diff g ag qFrame j 2
  refine ⟨K,hK,min cap roomCap,lt_min positiveCap hroomCap,(min_le_left _ _).trans oneCap,?_⟩
  intro observer b η d Reg La Do Co _ _ _ w frame blocks c s small F stage order state
    low α guard hg within budget paid₀ paidPos seven mark cb db shapeOrder early fixed
    hμ unit installed stamp orderPaid entered check source balls
    β native σ current demand pair Fbar a member i e f₀ f₁ moved strength actual field
    room columns baseline paidColumns y marked dim one image cut middle old fast bound₀ bound₁
    rank reg approx par x floorX t V force regular
  obtain ⟨gap,live,collar⟩ := rooms.native_interpolation_collars
  obtain ⟨openRoom,_,roomOK,around⟩ := collar a member c s small
  have inside : room ⊆ ag.observationSet c s i ∩ e.target := by
    intro z hz
    exact roomOK (around 0 live.le z hz (Metric.mem_closedBall_self le_rfl))
  have seen : room ⊆ ag.observationSet c s i := fun _ hz => (inside hz).1
  have visible : y∈e.target := (inside marked).2
  obtain ⟨_,_,_,elliptic,_,_⟩ := installed.2.2.2.2 c
  have baseJets (z : Pnt) (hz : z∈room) :
      ‖iteratedFDeriv ℝ 2 f₀ z‖≤2 ∧ ‖iteratedFDeriv ℝ 3 f₀ z‖≤2 := by
    obtain ⟨two,three⟩ := stamp.low orderPaid c i z (seen hz)
    exact ⟨two.trans (by norm_num),three.trans (by norm_num)⟩
  have width := physicalUniformThreshold_buffer ag blocks.block budget guard hg stage state.positive
    (entered.trans (finiteExitCap_le_uniform ag blocks budget guard hg stage))
    state.width_pos state.width_le_one
  have nativeEq := smoothedCorrectionPair_eq_physical ag c s (blocks.block stage).grade
    (show 0<β from width.1) state.position demand
  have pairEq : pair = smoothedCorrectionPair (blocks.block stage).grade ((s:ℝ)*β)
        ag.part ag.chart ag.cutoff state.position demand := nativeEq
  have close : dist (physicalShapeJetAt field y) (physicalShapeJetAt baseline y) < δ/8 := by
    have estimate := move c s small w.μ hμ unit F state.position installed.1 state.smooth
      elliptic.relative ((check.trans within).trans (min_le_left _ _)) (blocks.block stage).grade β width.1 width.2.2 demand
      i room openRoom seen baseJets (terminalCarrierFrame w frame) strength paidColumns y marked reg
    dsimp only [field,moved,f₁,Fbar]
    rw [pairEq]
    exact estimate
  have reached : dist (field y,fderiv ℝ field y) (old,fast) < δ/2 := by
    refine (dist_triangle (physicalShapeJetAt field y) (physicalShapeJetAt baseline y)
      (old,fast)).trans_lt ?_
    linarith only [close,approx]
  have regularField : DifferentiableAt ℝ field y := by
    have live := regularize c s small w.μ hμ unit F state.position installed.1 state.smooth
      elliptic.relative ((check.trans within).trans (min_le_right _ _))
      (blocks.block stage).grade β width.1 width.2.2 demand i room openRoom seen baseJets
      (terminalCarrierFrame w frame) strength paidColumns y marked reg
    dsimp only [field,moved,f₁,Fbar]
    rw [pairEq]
    exact live
  have sourceFacts := source.native_source small
  let offset := (s:ℝ)⁻¹ • Fbar ((ag.chart i).symm (c i))
  have centered (z : Pnt) : f₁ z = (s:ℝ)⁻¹ • Fbar (e.symm z)-offset :=
    smul_sub (s:ℝ)⁻¹ _ _
  have closeAt : dist (field y,fderiv ℝ field y) (old,fast) ≤ δ/2 := reached.le
  obtain ⟨hF,inj⟩ := prepaid_physical_chart_immersion Fbar sourceFacts.1 sourceFacts.2.1 e (native.maximal i)
  let G := Fbar ∘ (e.symm : Pnt→M)
  have property := prepaid_scaled_terminal_shape_reading j e.open_target G f₁ hF (s:ℝ) s.2 w.μ
    offset centered moved strength
  have normal (z : Pnt) (hz : z∈e.target) (u : Output) :
      actual z u ∈ firstJetNormal (fderiv ℝ G z) := by
    rw [←(property z hz).1]
    change actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ z)).starProjection (firstJetNormal (fderiv ℝ f₀ z)).starProjection
      (terminalCarrierFrame w frame z (strength z u))∈_
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have onto : Surjective (field y) := by
    apply rank
    have v : dist (field y) old ≤ δ/2 := (le_max_left _ (dist (fderiv ℝ field y) fast)).trans closeAt
    rw [dist_eq_norm] at v
    exact v.trans (half_le_self hδ.le)
  obtain ⟨N,domain,affine,atN,stress,met,val,first⟩ := registered_affine_entrance j
    metric positive Fbar e σ y visible dim hF inj actual field normal
    (fun z hz => (property z hz).2) onto regularField
  obtain ⟨_,frameUnit,frameNorm,center,price,speed⟩ := pay j w frame f₀ f₁ y one image cut middle
    old fast bound₀ bound₁ rank closeAt Fbar e σ N visible domain val first affine
  obtain ⟨ht,smallT,inside,inverses,motion,paid⟩ :=
    balls a member y marked actual N domain frameUnit frameNorm affine metric center price speed par x floorX
  have outer : Metric.closedBall y (2*(t/2)) ⊆ N.domain := by
    rw [show 2*(t/2)=t by ring]
    exact fun z hz => (inside hz).2
  obtain ⟨W,sameDomain,sameStress,sameMet,sameRow,sameFrame,fee⟩ :=
    registered_affine_ball_force N y (t/2) (half_pos ht) outer force (regular.mono N.inside)
  have sameChart : AffineMeasuredShapeChart j Fbar e σ y actual W := by
    obtain ⟨change,values,frames⟩ := affine
    exact ⟨change,sameRow.trans values,sameFrame.trans frames⟩
  refine ⟨W,ht,smallT,?_,?_,sameStress.trans stress,sameMet.trans met,?_,?_,reached,sameChart,fee,?_,?_,?_⟩
  · rw [sameDomain]; exact inside
  · rw [sameDomain,sameRow]; exact domain
  · rw [sameRow]; exact val
  · rw [sameRow]; exact first
  · rw [sameRow]; exact inverses
  · rw [sameRow,sameFrame]; exact motion
  · rw [sameRow,sameFrame]; exact paid

#print axioms registered_stationary_chart_from_installed_jet
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
