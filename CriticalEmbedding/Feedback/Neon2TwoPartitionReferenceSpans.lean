import CriticalEmbedding.Feedback.Neon2TwoPartitionWidePhase

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SprayComparison
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint.UniformEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

universe u v

/-! ## Section 1: Wide-Body Phase Extension & Two-Register Maps -/

/-! ## Section 3: Two-Partition Visible Cell Words, Reference Jacobians & Determinant Transfer -/

section TwoPartitionVisibilityAndDet

/-- A finite buffered atlas covers the manifold by compact observation bodies. -/
private theorem compact_window_of_buffer {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (atlas : BufferedScalarAtlas L n M) {V : Set M} (closed : IsClosed V) : IsCompact V := by
  classical
  apply (isCompact_iUnion (fun i => atlas.compact_observationBody i)).of_isClosed_subset closed
  intro x _
  obtain ⟨i,pos⟩ := atlas.part.exists_pos_of_mem (Set.mem_univ x)
  have live : x ∈ tsupport (atlas.part i) := subset_tsupport _ pos.ne'
  have atX : atlas.cutoff i (atlas.chart i x) = 1 :=
    atlas.plateau i x live (Metric.mem_ball_self atlas.radius_pos)
  exact Set.mem_iUnion.mpr ⟨i,atlas.chart i x,subset_tsupport _ (atX.trans_ne one_ne_zero),
    (atlas.chart i).left_inv (atlas.subordinate i live)⟩

/-- Pre-state two-partition atlas transition price (order `2` on `atlas.observationBody i ∪ windows.window i`),
bounding BOTH 1st derivatives (observer ↔ owner, owner ↔ owner) AND 2nd derivatives (owner ↔ owner). -/
def twoPartitionTransitionPrice {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas) : ℝ :=
  (compact_material_native_transition_price atlas.chart atlas.smoothChart
    (fun i => atlas.observationBody i ∪ windows.window i)
    (fun i => (atlas.compact_observationBody i).union (compact_window_of_buffer atlas (windows.closed i)))
    (fun i => union_subset (atlas.observationBody_subset_source i) (windows.inside i)) 2).choose

theorem twoPartitionTransitionPrice_spec {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas) :
    let B := twoPartitionTransitionPrice atlas windows
    1 ≤ B ∧ ∀ i l (ci cl : E n) (scale : {s : ℝ // 0 < s}), (scale : ℝ) ≤ 1 →
      ∀ k, 1 ≤ k → k ≤ 2 → ∀ z : E n,
        z ∈ (atlas.nativeCharts (fun j => if j = l then cl else ci) scale l).target →
        (atlas.nativeCharts (fun j => if j = l then cl else ci) scale l).symm z ∈
          (atlas.observationBody i ∪ windows.window i) ∩ (atlas.observationBody l ∪ windows.window l) →
        ‖iteratedFDeriv ℝ k ((atlas.nativeCharts (fun j => if j = l then cl else ci) scale i) ∘
          (atlas.nativeCharts (fun j => if j = l then cl else ci) scale l).symm) z‖ ≤ B ^ k := by
  classical
  have h := (compact_material_native_transition_price atlas.chart atlas.smoothChart
    (fun i => atlas.observationBody i ∪ windows.window i)
    (fun i => (atlas.compact_observationBody i).union (compact_window_of_buffer atlas (windows.closed i)))
    (fun i => union_subset (atlas.observationBody_subset_source i) (windows.inside i)) 2).choose_spec
  refine ⟨h.1, fun i l ci cl scale small k hk1 hk2 z hz hcores => ?_⟩
  by_cases hil : i = l
  · subst hil
    have h1 := h.2 i i cl cl scale small k hk1 hk2 z
      (by simpa [BufferedScalarAtlas.nativeCharts] using hz)
      (by simpa [BufferedScalarAtlas.nativeCharts] using hcores)
    simpa [BufferedScalarAtlas.nativeCharts, twoPartitionTransitionPrice] using! h1
  · have h1 := h.2 i l ci cl scale small k hk1 hk2 z
      (by simpa [BufferedScalarAtlas.nativeCharts] using hz)
      (by simpa [BufferedScalarAtlas.nativeCharts] using hcores)
    simpa [BufferedScalarAtlas.nativeCharts, twoPartitionTransitionPrice, hil] using! h1

theorem twoPartition_transition_bound {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (i l : L) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (z : E n) (hz : z ∈ (site.chart l).target)
    (hi : (site.chart l).symm z ∈ site.atlas.observationBody i ∪ site.window i)
    (hl : (site.chart l).symm z ∈ site.atlas.observationBody l ∪ site.window l) :
    ‖iteratedFDeriv ℝ k (((site.chart i : M → E n) ∘ ((site.chart l).symm : E n → M))) z‖ ≤
      twoPartitionTransitionPrice site.atlas ⟨site.window, site.closed, site.inside⟩ ^ k := by
  have h := (compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
    (fun j => site.atlas.observationBody j ∪ site.window j)
    (fun j => (site.atlas.compact_observationBody j).union (compact_window_of_buffer site.atlas (site.closed j)))
    (fun j => union_subset (site.atlas.observationBody_subset_source j) (site.inside j)) 2).choose_spec
  exact h.2 i l (site.center i) (site.center l) site.scale site.smallScale k hk1 hk2 z hz ⟨hi, hl⟩

/-- **Cross-Partition Reference Jacobians**:
Generalizes `ReachedGaussianPartition.charged_reference_jacobians` to ANY pair of charts `(i₁, i₂)`
(Band 0 or Band 1!) sharing coarse width `w₀` and coarse window containment! -/
theorem twoPartition_reference_jacobians {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (o i₁ i₂ : L) (z : E n) (seen : z ∈ site.obs o)
    {y₁ y₂ c₁ c₂ : E n} {w₀ t₁ t₂ cut₁ cut₂ δ A : ℝ}
    (first : ChargedLatticeLetterAt site i₁ y₁ c₁ w₀ t₁ cut₁ ((site.chart o).symm z))
    (second : ChargedLatticeLetterAt site i₂ y₂ c₂ w₀ t₂ cut₂ ((site.chart o).symm z))
    (center₁ : c₁ ∈ Metric.closedBall y₁ (8 * w₀))
    (coarseWin₁ : (site.chart i₁).symm '' Metric.closedBall y₁ (8 * w₀) ⊆ site.window i₁ ∧
      Metric.closedBall y₁ (8 * w₀) ⊆ (site.chart i₁).target)
    (coarseWin₂ : (site.chart i₂).symm '' Metric.closedBall y₂ (8 * w₀) ⊆ site.window i₂ ∧
      Metric.closedBall y₂ (8 * w₀) ⊆ (site.chart i₂).target)
    (step : t₁ ≤ 4 * w₀) (hA : 0 ≤ A)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A)
    (collar : (site.scale : ℝ) * (t₁ + cut₁) ≤ δ)
    (fit : A * (t₁ + cut₁) + t₂ ≤ 4 * w₀) :
    let B := twoPartitionTransitionPrice site.atlas ⟨site.window, site.closed, site.inside⟩
    let ob := site.chart o
    let e₁ := site.chart i₁
    let e₂ := site.chart i₂
    let firstLeg : E n → E n := (e₁ : M → E n) ∘ (ob.symm : E n → M)
    let cross : E n → E n := (e₂ : M → E n) ∘ (e₁.symm : E n → M)
    let direct : E n → E n := (e₂ : M → E n) ∘ (ob.symm : E n → M)
    let C := fderiv ℝ direct z
    let Z := (fderiv ℝ cross c₁).comp (fderiv ℝ firstLeg z)
    1 ≤ B ∧ ‖C‖ ≤ B ∧ ‖C - Z‖ ≤ B ^ 3 * (t₁ + cut₁) ∧
      ∀ ξ η : StrongDual ℝ (E n), ‖ξ.comp C - η.comp Z‖ ≤
        ‖ξ - η‖ * B + ‖η‖ * (B ^ 3 * (t₁ + cut₁)) := by
  intro B ob e₁ e₂ firstLeg cross direct C Z
  have bpos : 1 ≤ B := (twoPartitionTransitionPrice_spec site.atlas ⟨site.window, site.closed, site.inside⟩).1
  let p := ob.symm z
  let x := e₁ p
  have hz : z ∈ ob.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  have hObsBody : p ∈ site.atlas.observationBody o := by
    have nativeCut : site.center o + (site.scale : ℝ) • z ∈ tsupport (site.atlas.cutoff o) := by
      change z ∈ tsupport (site.atlas.nativeCutoffs site.center site.scale o) at seen
      rwa [nativeOuterCutoff_tsupport] at seen
    exact ⟨_, nativeCut, rfl⟩
  have ps₁ : p ∈ e₁.source := site.inside i₁ first.ownerWindow
  have maxOb : ob ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have max₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i₁) (site.center i₁) site.scale
  have max₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i₂) (site.center i₂) site.scale
  have fcost : ‖fderiv ℝ firstLeg z‖ ≤ B := by
    have h1 := twoPartition_transition_bound site i₁ o 1 le_rfl (by decide) z hz
      (Or.inr first.ownerWindow) (Or.inl hObsBody)
    simpa only [norm_iteratedFDeriv_one, pow_one] using h1
  have dcost : ‖C‖ ≤ B := by
    have h1 := twoPartition_transition_bound site i₂ o 1 le_rfl (by decide) z hz
      (Or.inr second.ownerWindow) (Or.inl hObsBody)
    simpa only [norm_iteratedFDeriv_one, pow_one] using h1
  let K := Metric.closedBall y₁ (8 * w₀) ∩ Metric.closedBall x (t₁ + cut₁)
  have nonneg : 0 ≤ t₁ + cut₁ := dist_nonneg.trans first.toLattice
  have startDist : dist x y₁ ≤ 8 * w₀ := first.toRoom.trans (by linarith only [step])
  have hx : x ∈ K := ⟨Metric.mem_closedBall.mpr startDist, Metric.mem_closedBall_self nonneg⟩
  have hc : c₁ ∈ K := ⟨center₁, Metric.mem_closedBall.mpr (by simpa only [dist_comm c₁ x] using first.toLattice)⟩
  have hhδ : 0 ≤ δ := (mul_nonneg site.scale.property.le nonneg).trans collar
  let Ω := e₁.target ∩ (e₁.symm : E n → M) ⁻¹' e₂.source
  have op : IsOpen Ω := e₁.isOpen_inter_preimage_symm e₂.open_source
  have paid (q : E n) (hq : q ∈ K) :
      q ∈ Ω ∧ e₁.symm q ∈ site.window i₂ ∧ e₁.symm q ∈ site.window i₁ := by
    have qTgt : q ∈ e₁.target := coarseWin₁.2 hq.1
    have qWin₁ : e₁.symm q ∈ site.window i₁ := coarseWin₁.1 ⟨q, hq.1, rfl⟩
    have d : dist (e₁ (e₁.symm q)) (e₁ p) ≤ t₁ + cut₁ := by
      rw [e₁.right_inv qTgt]
      exact Metric.mem_closedBall.mp hq.2
    obtain ⟨visible, small⟩ := compare site.center site.scale i₁ i₂ p p (e₁.symm q)
      second.ownerWindow first.ownerWindow (e₁.map_target qTgt) ps₁
      (by simpa only [dist_self, mul_zero] using hhδ)
      ((mul_le_mul_of_nonneg_left d site.scale.property.le).trans collar)
    have move : dist (e₂ (e₁.symm q)) (e₂ p) ≤ A * (t₁ + cut₁) :=
      small.trans (mul_le_mul_of_nonneg_left d hA)
    have room : dist (e₂ (e₁.symm q)) y₂ ≤ 8 * w₀ :=
      (dist_triangle _ (e₂ p) _).trans ((add_le_add move second.toRoom).trans (by linarith only [fit]))
    have qWin₂ : e₁.symm q ∈ site.window i₂ := by
      have hmem : e₂.symm (e₂ (e₁.symm q)) ∈ site.window i₂ :=
        coarseWin₂.1 ⟨e₂ (e₁.symm q), Metric.mem_closedBall.mpr room, rfl⟩
      rwa [e₂.left_inv visible] at hmem
    exact ⟨⟨qTgt, visible⟩, qWin₂, qWin₁⟩
  have sc : ContDiffOn ℝ ∞ cross Ω := maximalTransition_contDiffOn max₂ max₁
  have ds := sc.fderiv_of_isOpen op (m := ∞) (by simp)
  have hess (q : E n) (hq : q ∈ K) : ‖fderiv ℝ (fderiv ℝ cross) q‖ ≤ B ^ 2 := by
    have iq := paid q hq
    have secondJet := twoPartition_transition_bound site i₂ i₁ 2 (by decide) le_rfl q iq.1.1
      (Or.inr iq.2.1) (Or.inr iq.2.2)
    have eq : ‖fderiv ℝ (fderiv ℝ cross) q‖ = ‖iteratedFDeriv ℝ 2 cross q‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact eq.trans_le secondJet
  have cv : Convex ℝ K := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have move := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun q hq => (ds.contDiffAt (op.mem_nhds (paid q hq).1)).differentiableAt (by simp)) hess hc hx
  have changeJ : ‖fderiv ℝ cross x - fderiv ℝ cross c₁‖ ≤ B ^ 2 * (t₁ + cut₁) :=
    move.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using first.toLattice) (sq_nonneg B))
  let O := ob.target ∩ (ob.symm : E n → M) ⁻¹' e₁.source
  have openO : IsOpen O := ob.isOpen_inter_preimage_symm e₁.open_source
  have reg : ContDiffOn ℝ ∞ firstLeg O := maximalTransition_contDiffOn max₁ maxOb
  have agrees : direct =ᶠ[𝓝 z] cross ∘ firstLeg := by
    filter_upwards [openO.mem_nhds (show z ∈ O from ⟨hz, ps₁⟩)] with v hv
    change e₂ (ob.symm v) = e₂ (e₁.symm (e₁ (ob.symm v)))
    rw [e₁.left_inv hv.2]
  have chain : C = (fderiv ℝ cross x).comp (fderiv ℝ firstLeg z) := agrees.fderiv_eq.trans
    (fderiv_comp z ((sc.contDiffAt (op.mem_nhds (paid x hx).1)).differentiableAt (by simp))
      ((reg.contDiffAt (openO.mem_nhds (show z ∈ O from ⟨hz, ps₁⟩))).differentiableAt (by simp)))
  have actual : C - Z = (fderiv ℝ cross x - fderiv ℝ cross c₁).comp (fderiv ℝ firstLeg z) := by
    rw [chain]; ext u; rfl
  have drift : ‖C - Z‖ ≤ B ^ 3 * (t₁ + cut₁) := by
    rw [actual]
    calc
      _ ≤ _ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (B ^ 2 * (t₁ + cut₁)) * B := mul_le_mul changeJ fcost (norm_nonneg _) (mul_nonneg (sq_nonneg B) nonneg)
      _ = _ := by ring
  refine ⟨bpos, dcost, drift, ?_⟩
  intro ξ η
  have sep : ξ.comp C - η.comp Z = (ξ - η).comp C + η.comp (C - Z) := by
    ext u
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [sep]
  exact (norm_add_le _ _).trans (add_le_add
    (((ξ - η).opNorm_comp_le C).trans (mul_le_mul_of_nonneg_left dcost (norm_nonneg _)))
    ((η.opNorm_comp_le (C - Z)).trans (mul_le_mul_of_nonneg_left drift (norm_nonneg _))))

/-- **Two-Partition Determinant Transfer from Donor Center to Observing Cell Center**:
Works identically whether the donor `a` belongs to Band 0 OR Band 1, using only coarse `8 * w₀` room
containment in `(R a).packet.window` and `PurchasedNormalRowBounds` on `(R a).packet.window`! -/
theorem twoPartition_grid_det_from_first_center
    {n h : ℕ} {L M : Type*} {S : Type} {F₁ Idx : Type*}
    [Fintype L] [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis Idx ℝ F₁)
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas) (cap : ℝ) :
    ∃ chartFee : ℝ, 1 ≤ chartFee ∧ ∃ rowFee : ℝ, 1 ≤ rowFee ∧
    ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M),
      site.atlas = atlas → site.window = windows.window →
      ∀ (o i : L) (N : NormalMeanChart S h site.G (site.chart i) site.slope) (roomCenter y z : E n)
        (w₀ cut : ℝ) (win : Set (E n)),
        N.stress = tensor →
        z ∈ site.obs o →
        (site.chart o).symm z ∈ site.window i →
        Metric.closedBall roomCenter (8 * w₀) ⊆ win →
        win ⊆ N.domain →
        y ∈ Metric.closedBall roomCenter (8 * w₀) →
        (site.chart i) ((site.chart o).symm z) ∈ Metric.closedBall roomCenter (8 * w₀) →
        dist ((site.chart i) ((site.chart o).symm z)) y ≤ cut →
      ∀ (t R₀ K : ℝ) (J : ℕ), 0 < t → PurchasedNormalRowBounds N metric J win t R₀ K →
        let back : E n → E n := (site.chart i : M → E n) ∘ ((site.chart o).symm : E n → M)
        let row := physicalMaterialShapeRow tensor site.slope (site.G ∘ ((site.chart o).symm : E n → M))
          (N.frame ∘ back) (fun _ : E n => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) z
        let motion := K * (R₀ * cut)
        motion ≤ 1 → ∀ (oldBasis : (N.row y).ker ≃ₗᵢ[ℝ] F₁) (gridBasis : row.ker ≃ₗᵢ[ℝ] F₁)
          (ξ η : StrongDual ℝ (E n)), ‖ξ‖ ≤ cap → ‖η‖ ≤ cap → ∀ Δ : ℝ,
        rowFee * (chartFee * (2 * Δ) + motion + ‖ξ - η‖) ≤
          |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis ξ).det| →
        2 * Δ ≤ |(materialGridCenterMatrix tensor dual basis row gridBasis (η.comp (fderiv ℝ back z))).det| := by
  let B := twoPartitionTransitionPrice atlas windows
  obtain ⟨U₀, hU, V₀, hV, transfer⟩ := purchased_grid_det_from_owner_reference (M := M) tensor dual basis B cap
  refine ⟨U₀, hU, V₀, hV, ?_⟩
  intro site hAtlas hWin o i N roomCenter y z w₀ cut win hStress seen visit hBallWin hWinDom hy hBackZ hDist
    t R₀ K J ht prices back row motion small oldBasis gridBasis ξ η cap₁ cap₂ Δ gap
  let obs := site.chart o
  let own := site.chart i
  have target : z ∈ obs.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  have inChart : obs.symm z ∈ own.source := site.inside i visit
  have hObsBody : obs.symm z ∈ site.atlas.observationBody o := by
    have nativeCut : site.center o + (site.scale : ℝ) • z ∈ tsupport (site.atlas.cutoff o) := by
      change z ∈ tsupport (site.atlas.nativeCutoffs site.center site.scale o) at seen
      rwa [nativeOuterCutoff_tsupport] at seen
    exact ⟨_, nativeCut, rfl⟩
  have hB_eq : twoPartitionTransitionPrice site.atlas ⟨site.window, site.closed, site.inside⟩ = B := by
    subst hAtlas
    congr 1
    cases windows
    congr
  have forward : ‖fderiv ℝ back z‖ ≤ B := by
    have h1 := twoPartition_transition_bound site i o 1 le_rfl (by decide) z target
      (Or.inr visit) (Or.inl hObsBody)
    rw [norm_iteratedFDeriv_one, pow_one, hB_eq] at h1
    exact h1
  have backward : ‖fderiv ℝ ((obs : M → E n) ∘ (own.symm : E n → M)) (back z)‖ ≤ B := by
    have hTgtOwn : back z ∈ own.target := own.map_source inChart
    have hSymm : own.symm (back z) = obs.symm z := own.left_inv inChart
    have h1 := twoPartition_transition_bound site o i 1 le_rfl (by decide) (back z) hTgtOwn
      (by rw [hSymm]; exact Or.inl hObsBody) (by rw [hSymm]; exact Or.inr visit)
    rw [norm_iteratedFDeriv_one, pow_one, hB_eq] at h1
    exact h1
  have smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun u : E (criticalDim n) => (site.scale : ℝ)⁻¹ • u) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  have lower : 0 ≤ R₀ := (prices.unweighted_first ht hBallWin).1
  have kNN : 0 ≤ K := (norm_nonneg _).trans (prices.section_at (hBallWin hBackZ)).2
  have move : K * (R₀ * ‖back z - y‖) ≤ motion :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (show ‖back z - y‖ ≤ cut from (dist_eq_norm (back z) y).ge.trans hDist) lower) kNN
  have maxOb : obs ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have maxOwn : own ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have read := transfer site.G smooth obs own maxOb maxOwn h site.slope N hStress metric J win t R₀ K ht prices
    roomCenter (8 * w₀) hBallWin (hBallWin.trans hWinDom) y hy z target inChart hBackZ forward backward
    (move.trans small) oldBasis gridBasis ξ η cap₁ cap₂ Δ
  apply read
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl move) le_rfl) (zero_le_one.trans hV)).trans gap

private theorem twoPartition_chart_jacobian_right_inverse {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (ob own : OpenPartialHomeomorph M (E n))
    (hb : ob ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) (ho : own ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (z : E n) (hz : z ∈ ob.target) (hx : ob.symm z ∈ own.source) :
    let f : E n → E n := (own : M → E n) ∘ (ob.symm : E n → M)
    let g : E n → E n := (ob : M → E n) ∘ (own.symm : E n → M)
    (fderiv ℝ f z).comp (fderiv ℝ g (f z)) = ContinuousLinearMap.id ℝ (E n) := by
  intro f g
  let U := ob.target ∩ (ob.symm : E n → M) ⁻¹' own.source
  let V := own.target ∩ (own.symm : E n → M) ⁻¹' ob.source
  have hU : IsOpen U := ob.isOpen_inter_preimage_symm own.open_source
  have hV : IsOpen V := own.isOpen_inter_preimage_symm ob.open_source
  have inside : f z ∈ V := by
    refine ⟨own.map_source hx, ?_⟩
    change own.symm (own (ob.symm z)) ∈ ob.source
    rw [own.left_inv hx]
    exact ob.map_target hz
  have gf : g (f z) = z := by
    change ob (own.symm (own (ob.symm z))) = z
    rw [own.left_inv hx, ob.right_inv hz]
  have smoothF : ContDiffOn ℝ ∞ f U := maximalTransition_contDiffOn ho hb
  have smoothG : ContDiffOn ℝ ∞ g V := maximalTransition_contDiffOn hb ho
  have df := (smoothF.contDiffAt (hU.mem_nhds (show z ∈ U from ⟨hz, hx⟩))).differentiableAt (by simp)
  have dg := (smoothG.contDiffAt (hV.mem_nhds inside)).differentiableAt (by simp)
  have pair : f ∘ g =ᶠ[𝓝 (f z)] id := by
    filter_upwards [hV.mem_nhds inside] with b h
    change own (ob.symm (ob (own.symm b))) = b
    rw [ob.left_inv h.2, own.right_inv h.1]
  have chain := fderiv_comp (f z) (show DifferentiableAt ℝ f (g (f z)) by simpa only [gf] using df) dg
  rw [gf] at chain
  exact chain.symm.trans (pair.fderiv_eq.trans (by simp only [fderiv_id]))

/-- Continuous linear equivalence pullback `ξ ↦ ξ.comp (fderiv ℝ cross c)` on `StrongDual ℝ (E n)`
for two overlapping charts, falling back to `refl` outside the overlap; its inverse norm is bounded
by `twoPartitionTransitionPrice` at every visible pair! -/
def twoPartitionCoordPullback {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (i₁ i₂ : L) (c : E n) :
    StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n) :=
  let e₁ := site.chart i₁
  let e₂ := site.chart i₂
  if h : c ∈ e₁.target ∧ e₁.symm c ∈ e₂.source then
    let f : E n → E n := (e₂ : M → E n) ∘ (e₁.symm : E n → M)
    let g : E n → E n := (e₁ : M → E n) ∘ (e₂.symm : E n → M)
    let A : E n →L[ℝ] E n := fderiv ℝ f c
    let B : E n →L[ℝ] E n := fderiv ℝ g (f c)
    have max₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart i₁) (site.center i₁) site.scale
    have max₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart i₂) (site.center i₂) site.scale
    have hfg : A.comp B = ContinuousLinearMap.id ℝ (E n) :=
      twoPartition_chart_jacobian_right_inverse e₁ e₂ max₁ max₂ c h.1 h.2
    have hgf : B.comp A = ContinuousLinearMap.id ℝ (E n) := by
      have h1 := twoPartition_chart_jacobian_right_inverse e₂ e₁ max₂ max₁ (f c) (e₂.map_source h.2)
        (by change e₂.symm (e₂ (e₁.symm c)) ∈ e₁.source; rw [e₂.left_inv h.2]; exact e₁.map_target h.1)
      have hback : g (f c) = c := by
        change e₁ (e₂.symm (e₂ (e₁.symm c))) = c
        rw [e₂.left_inv h.2, e₁.right_inv h.1]
      simpa only [A, B, f, g, hback] using h1
    { toFun := fun ξ => ξ.comp A
      map_add' := fun ξ η => by ext u; simp
      map_smul' := fun r ξ => by ext u; simp
      invFun := fun η => η.comp B
      left_inv := fun ξ => by
        ext u
        change ξ (A (B u)) = ξ u
        have hu := congrArg (fun T : E n →L[ℝ] E n => T u) hfg
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using congrArg ξ hu
      right_inv := fun η => by
        ext u
        change η (B (A u)) = η u
        have hu := congrArg (fun T : E n →L[ℝ] E n => T u) hgf
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using congrArg η hu
      continuous_toFun := (ContinuousLinearMap.compL ℝ (E n) (E n) ℝ).flip A |>.continuous
      continuous_invFun := (ContinuousLinearMap.compL ℝ (E n) (E n) ℝ).flip B |>.continuous }
  else
    ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))

theorem twoPartitionCoordPullback_apply_and_symm_norm {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (i₁ i₂ : L) (c : E n)
    (hc : c ∈ (site.chart i₁).target) (hsrc : (site.chart i₁).symm c ∈ (site.chart i₂).source)
    (hWin₁ : (site.chart i₁).symm c ∈ site.window i₁)
    (hWin₂ : (site.chart i₁).symm c ∈ site.window i₂) :
    (∀ ξ : StrongDual ℝ (E n), twoPartitionCoordPullback site i₁ i₂ c ξ =
      ξ.comp (fderiv ℝ (((site.chart i₂ : M → E n) ∘ ((site.chart i₁).symm : E n → M))) c)) ∧
    ‖(twoPartitionCoordPullback site i₁ i₂ c).symm.toContinuousLinearMap‖ ≤
      twoPartitionTransitionPrice site.atlas ⟨site.window, site.closed, site.inside⟩ := by
  have hcond : c ∈ (site.chart i₁).target ∧ (site.chart i₁).symm c ∈ (site.chart i₂).source := ⟨hc, hsrc⟩
  refine ⟨fun ξ => ?_, ?_⟩
  · simp only [twoPartitionCoordPullback, dif_pos hcond]; rfl
  · apply ContinuousLinearMap.opNorm_le_bound _
      (zero_le_one.trans (twoPartitionTransitionPrice_spec site.atlas ⟨site.window, site.closed, site.inside⟩).1)
    intro η
    have hVal : (twoPartitionCoordPullback site i₁ i₂ c).symm η =
        η.comp (fderiv ℝ (((site.chart i₁ : M → E n) ∘ ((site.chart i₂).symm : E n → M)))
          ((site.chart i₂) ((site.chart i₁).symm c))) := by
      simp only [twoPartitionCoordPullback, dif_pos hcond]; rfl
    change ‖(twoPartitionCoordPullback site i₁ i₂ c).symm η‖ ≤ _
    rw [hVal]
    have hB := twoPartition_transition_bound site i₁ i₂ 1 le_rfl (by decide)
      ((site.chart i₂) ((site.chart i₁).symm c)) ((site.chart i₂).map_source hsrc)
      (by rw [(site.chart i₂).left_inv hsrc]; exact Or.inr hWin₁)
      (by rw [(site.chart i₂).left_inv hsrc]; exact Or.inr hWin₂)
    rw [norm_iteratedFDeriv_one, pow_one] at hB
    exact (η.opNorm_comp_le _).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hB (norm_nonneg η))

/-- Pre-state halo span constant for enlarged 1-hop / 2-hop palette radius `C_hit * h^(e/2 - par.β)`. -/
def twoPartitionEnlargedSpan (n : ℕ) (A C_hit : ℝ) : ℝ :=
  (A + 1) * (A * (((n : ℝ) + 1) + C_hit) + 2 * Real.sqrt (n : ℝ))

/-- Enlarged-palette counterpart of `exists_charged_lattice_reference_entry_with_span`:
replaces the standard diameter `2 * (n + 1) * d₀` by `((n + 1) * d₀) + C_hit * h^(e/2 - par.β)`
with ZERO extra exponent loss (the constant `C_hit` enters only into `twoPartitionEnlargedSpan n A C_hit`). -/
theorem exists_enlarged_lattice_reference_entry_with_span {n stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (A δ fee tolerance C_hit : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ) (feeNN : 0 ≤ fee)
    (tol : 0 < tolerance) (hC : 0 ≤ C_hit) :
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      let e := blockExponent stage
      let w := 33 * h ^ (e / 2 - e / 640) / 128
      let R_hit := C_hit * h ^ (e / 2 - par.β)
      let diam := ((n : ℝ) + 1) * Real.sqrt (h ^ e) + R_hit
      let step := A * diam
      let cut := fun x : ℝ => Real.sqrt (n : ℝ) * (Real.sqrt (h ^ x) * (2 / h ^ par.β))
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x y : ℝ, (x = e ∨ x = e + 2 * par.β) → (y = e ∨ y = e + 2 * par.β) →
        twoPartitionEnlargedSpan n A C_hit * h ^ (e / 2 - par.β) ≤ w ∧
        A * (step + cut x) + step + cut y ≤ twoPartitionEnlargedSpan n A C_hit * h ^ (e / 2 - par.β) ∧
        s * diam ≤ δ ∧ step ≤ 4 * w ∧ s * (step + cut x) ≤ δ ∧ A * (step + cut x) + step ≤ 4 * w ∧
        fee * ((A * (step + cut x) + step + cut y) / w) ≤ tolerance * (h ^ (2 * par.β)) ^ n * h ^ par.η := by
  let base := A * (((n : ℝ) + 1) + C_hit) + 2 * Real.sqrt (n : ℝ)
  let span := twoPartitionEnlargedSpan n A C_hit
  have nn : 0 ≤ A := zero_le_one.trans hA
  have mon : 0 ≤ base := by dsimp only [base]; positivity
  have spanNN : 0 ≤ span := mul_nonneg (by linarith only [hA]) mon
  let target := min δ (min 1 tolerance)
  have positive : 0 < target := lt_min hδ (lt_min one_pos tol)
  let cost := max 1 fee
  have costOne : 1 ≤ cost := le_max_left _ _
  obtain ⟨entry, pos, one, paid⟩ := exists_registered_cluster_transfer_entry par span cost target 1
    spanNN (zero_le_one.trans costOne) positive one_pos
  refine ⟨entry, pos, one, ?_⟩
  intro h hp low e w R_hit diam step cut s hs ss x y xb yb
  let u := h ^ (e / 2 - par.β)
  have small := low.trans one
  have hβ : 0 < h ^ par.β := Real.rpow_pos_of_pos hp _
  have hu : 0 ≤ u := Real.rpow_nonneg hp.le _
  have wp : 0 < w := by dsimp only [w]; positivity
  have wone : w ≤ 1 := by
    have p := Real.rpow_le_one hp.le small
      (show 0 ≤ e / 2 - e / 640 by dsimp only [e]; linarith only [blockExponent_pos stage])
    change 33 * h ^ (e / 2 - e / 640) / 128 ≤ 1
    linarith only [p]
  have uratio : h ^ (e / 2) / h ^ par.β = u := by dsimp only [u]; rw [Real.rpow_sub hp]
  have sqrtBound (a : ℝ) (band : a = e ∨ a = e + 2 * par.β) : Real.sqrt (h ^ a) ≤ h ^ (e / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    rcases band with eq | eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have widen : h ^ (e / 2) ≤ u :=
    Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [par.beta_pos])
  have dBound : diam ≤ (((n : ℝ) + 1) + C_hit) * u := by
    have h1 : ((n : ℝ) + 1) * Real.sqrt (h ^ e) ≤ ((n : ℝ) + 1) * u :=
      mul_le_mul_of_nonneg_left ((sqrtBound e (Or.inl rfl)).trans widen) (by positivity)
    dsimp only [diam, R_hit, u]
    linarith only [h1]
  have cutBound (a : ℝ) (band : a = e ∨ a = e + 2 * par.β) : cut a ≤ (2 * Real.sqrt (n : ℝ)) * u := by
    calc
      cut a = (2 * Real.sqrt (n : ℝ)) * (Real.sqrt (h ^ a) / h ^ par.β) := by dsimp only [cut]; ring
      _ ≤ (2 * Real.sqrt (n : ℝ)) * (h ^ (e / 2) / h ^ par.β) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sqrtBound a band) hβ.le) (by positivity)
      _ = (2 * Real.sqrt (n : ℝ)) * u := by rw [uratio]
  have leg (a : ℝ) (band : a = e ∨ a = e + 2 * par.β) : step + cut a ≤ base * u := by
    have bound := add_le_add (mul_le_mul_of_nonneg_left dBound nn) (cutBound a band)
    dsimp only [step, base]
    linarith only [bound]
  have total : A * (step + cut x) + step + cut y ≤ span * u := by
    have bound := add_le_add (mul_le_mul_of_nonneg_left (leg x xb) nn) (leg y yb)
    dsimp only [span, twoPartitionEnlargedSpan, base] at bound ⊢
    linarith only [bound]
  have diamNN : 0 ≤ diam := by dsimp only [diam, R_hit]; positivity
  have stepNN : 0 ≤ step := mul_nonneg nn diamNN
  have cutNN (a : ℝ) : 0 ≤ cut a := by dsimp only [cut]; positivity
  have firstNN := add_nonneg stepNN (cutNN x)
  have bigNN : 0 ≤ span * u := mul_nonneg spanNN hu
  have weight : (h ^ (2 * par.β)) ^ n * h ^ par.η ≤ 1 := by
    have v := Real.rpow_le_one hp.le small (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) par.beta_pos.le)
    calc
      (h ^ (2 * par.β)) ^ n * h ^ par.η ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ (Real.rpow_nonneg hp.le _) v)
          (Real.rpow_le_one hp.le small par.eta_pos.le) (Real.rpow_nonneg hp.le _) zero_le_one
      _ = 1 := one_mul _
  have shrunk := (paid h hp low).2 (span * u) bigNN le_rfl
  have ratio : span * u / w ≤ target := by
    have unit : span * u / w ≤ cost * (span * u / w) :=
      le_mul_of_one_le_left (div_nonneg bigNN wp.le) costOne
    have tar : target * (h ^ (2 * par.β)) ^ n * h ^ par.η ≤ target := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right positive.le weight
    exact unit.trans (shrunk.trans tar)
  have cap : span * u ≤ target :=
    ((div_le_iff₀ wp).mp ratio).trans (mul_le_of_le_one_right positive.le wone)
  have tδ : target ≤ δ := min_le_left _ _
  have tOne : target ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have budget : span * u ≤ w := (div_le_one wp).mp (ratio.trans tOne)
  have scaleMotion : s * (step + cut x) ≤ δ := by
    have enlarge : step + cut x ≤ A * (step + cut x) := le_mul_of_one_le_left firstNN hA
    have sBound : step + cut x ≤ target := by linarith only [enlarge, total, cap, stepNN, cutNN y]
    exact (mul_le_of_le_one_left firstNN ss).trans (sBound.trans tδ)
  have diamStep : diam ≤ step := le_mul_of_one_le_left diamNN hA
  have smallDiagram : s * diam ≤ δ :=
    (mul_le_mul_of_nonneg_left (diamStep.trans (le_add_of_nonneg_right (cutNN x))) hs).trans scaleMotion
  have full : A * (step + cut x) + step ≤ w := by linarith only [total, budget, cutNN y]
  refine ⟨budget, total, smallDiagram, by linarith only [full, mul_nonneg nn firstNN, wp],
    scaleMotion, by linarith only [full, wp], ?_⟩
  have hTtol : target ≤ tolerance := (min_le_right _ _).trans (min_le_right _ _)
  have hPowNN : 0 ≤ (h ^ (2 * par.β)) ^ n := pow_nonneg (Real.rpow_nonneg hp.le _) _
  have hEtaNN : 0 ≤ h ^ par.η := Real.rpow_nonneg hp.le _
  calc
    fee * ((A * (step + cut x) + step + cut y) / w)
        ≤ cost * (span * u / w) :=
      mul_le_mul (le_max_right 1 fee) (div_le_div_of_nonneg_right total wp.le)
        (div_nonneg (by linarith only [mul_nonneg nn firstNN, stepNN, cutNN y]) wp.le)
        (zero_le_one.trans costOne)
    _ ≤ target * (h ^ (2 * par.β)) ^ n * h ^ par.η := shrunk
    _ ≤ tolerance * (h ^ (2 * par.β)) ^ n * h ^ par.η := by
      rw [mul_assoc target, mul_assoc tolerance]
      exact mul_le_mul_of_nonneg_right hTtol (mul_nonneg hPowNN hEtaNN)

theorem enlarged_window_subset_of_le {n : ℕ} {L M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (origins : L → E n) (b : {t : ℝ // 0 < t})
    (o : L) (idx : Fin n → ℤ) {R₁ R₂ : ℝ} (hLe : R₁ ≤ R₂) :
    twoPartitionEnlargedWindow site origins b o idx R₁ ⊆
      twoPartitionEnlargedWindow site origins b o idx R₂ :=
  inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hLe)

theorem twoPartitionEnlarged_radii_le {n stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {h : ℝ} (hp : 0 < h) (h1 : h ≤ 1)
    {C_cell_0 C_cell_1 : ℝ} (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1) :
    let e := blockExponent stage
    let C_hit := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    let R_hit := C_hit * h ^ (e / 2 - par.β)
    let d₀ := Real.sqrt (h ^ e)
    ((n : ℝ) + 1) * d₀ ≤ R_hit ∧ C_cell_0 * d₀ * h ^ (-par.β) ≤ R_hit ∧ C_cell_1 * d₀ ≤ R_hit := by
  intro e C_hit R_hit d₀
  have hd₀Eq : d₀ = h ^ (e / 2) := by
    dsimp only [d₀]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    congr 1; ring
  have hd₀Le : d₀ ≤ h ^ (e / 2 - par.β) := by
    rw [hd₀Eq]
    exact Real.rpow_le_rpow_of_exponent_ge hp h1 (by linarith only [par.beta_pos])
  have hd₀Beta : d₀ * h ^ (-par.β) = h ^ (e / 2 - par.β) := by
    rw [hd₀Eq, ← Real.rpow_add hp, sub_eq_add_neg]
  have huNN : 0 ≤ h ^ (e / 2 - par.β) := Real.rpow_nonneg hp.le _
  have hC0Le : C_cell_0 ≤ C_hit := (le_max_left _ _).trans (le_max_right _ _)
  have hC1Le : C_cell_1 ≤ C_hit := (le_max_right _ _).trans (le_max_right _ _)
  have hnLe : (n : ℝ) + 1 ≤ C_hit := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · calc
      ((n : ℝ) + 1) * d₀ ≤ ((n : ℝ) + 1) * h ^ (e / 2 - par.β) :=
        mul_le_mul_of_nonneg_left hd₀Le (by positivity)
      _ ≤ C_hit * h ^ (e / 2 - par.β) := mul_le_mul_of_nonneg_right hnLe huNN
  · rw [mul_assoc, hd₀Beta]
    exact mul_le_mul_of_nonneg_right hC0Le huNN
  · calc
      C_cell_1 * d₀ ≤ C_cell_1 * h ^ (e / 2 - par.β) := mul_le_mul_of_nonneg_left hd₀Le hC1
      _ ≤ C_hit * h ^ (e / 2 - par.β) := mul_le_mul_of_nonneg_right hC1Le huNN

/-- Monotonicity inclusions showing that the single unified enlarged palette window
`twoPartitionEnlargedWindow ... R_hit` (with `C_hit = max (n + 1) (max C_cell_0 C_cell_1)`)
simultaneously contains the standard `nativeGridPaletteWindow`, the 1-hop / 2-hop Band-0 window
`C_cell_0 * d₀ * h^(-par.β)`, and the 1-hop Band-1 window `C_cell_1 * d₀`! -/
theorem twoPartition_enlarged_palette_inclusions {n stage : ℕ} {L M : Type*}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (par : PhysicalFeedbackParameters n stage)
    (installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (hSmall : installed.amplitude ≤ 1)
    {U₀ P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀)
    (origins : L → E n) (o : L) (idx : Fin n → ℤ)
    {C_cell_0 C_cell_1 : ℝ} (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1) :
    let e := blockExponent stage
    let d₀ : {t : ℝ // 0 < t} := ⟨Real.sqrt (installed.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos installed.positive _)⟩
    let C_hit := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    let R_hit := C_hit * installed.amplitude ^ (e / 2 - par.β)
    fourierCellPrimaryPalette installed U₀ cover₀ o (nativeGridPaletteWindow installed origins d₀ o idx) ⊆
      fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow installed origins d₀ o idx R_hit) ∧
    fourierCellPrimaryPalette installed P₀ cover₁ o (nativeGridPaletteWindow installed origins d₀ o idx) ⊆
      fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow installed origins d₀ o idx R_hit) ∧
    fourierCellPrimaryPalette installed U₀ cover₀ o
        (twoPartitionEnlargedWindow installed origins d₀ o idx (C_cell_0 * (d₀ : ℝ) * installed.amplitude ^ (-par.β))) ⊆
      fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow installed origins d₀ o idx R_hit) ∧
    fourierCellPrimaryPalette installed P₀ cover₁ o
        (twoPartitionEnlargedWindow installed origins d₀ o idx (C_cell_1 * (d₀ : ℝ))) ⊆
      fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow installed origins d₀ o idx R_hit) := by
  intro e d₀ C_hit R_hit
  have hRad := twoPartitionEnlarged_radii_le par installed.positive hSmall hC0 hC1
  exact ⟨fourierCellPrimaryPalette_mono installed U₀ cover₀ o
      (nativeGridPaletteWindow_subset_enlarged installed origins d₀ o idx hRad.1),
    fourierCellPrimaryPalette_mono installed P₀ cover₁ o
      (nativeGridPaletteWindow_subset_enlarged installed origins d₀ o idx hRad.1),
    fourierCellPrimaryPalette_mono installed U₀ cover₀ o
      (enlarged_window_subset_of_le installed origins d₀ o idx hRad.2.1),
    fourierCellPrimaryPalette_mono installed P₀ cover₁ o
      (enlarged_window_subset_of_le installed origins d₀ o idx hRad.2.2)⟩

/-- Direct pointwise-hit membership helper for enlarged palettes: if mode `a`'s body hits some point
`y ∈ (installed.chart o).source` within chart distance `R_hit` of `nativeGridCenter (origins o) b idx`,
then `cover.primary a` belongs to `fourierCellPrimaryPalette installed W cover o (twoPartitionEnlargedWindow ... R_hit)`. -/
theorem mem_fourierCellPrimaryPalette_enlarged_of_hit {n : ℕ} {L M : Type*}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) {W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (cover : MixedPrimaryCover installed W) (origins : L → E n) (b : {t : ℝ // 0 < t})
    (o : L) (idx : Fin n → ℤ) (R_hit : ℝ) (a : Fin W.weight.count) {y : M}
    (hySrc : y ∈ (installed.chart o).source)
    (hyBall : dist (installed.chart o y) (nativeGridCenter (origins o) b idx) ≤ R_hit)
    (hyBody : y ∈ (installed.chart (cover.source a)).symm '' cover.body a) :
    cover.primary a ∈ fourierCellPrimaryPalette installed W cover o
      (twoPartitionEnlargedWindow installed origins b o idx R_hit) := by
  classical
  have ⟨hMem, hLeft⟩ := mem_twoPartitionEnlargedWindow_of_source_ball installed origins b o idx hySrc hyBall
  refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, installed.chart o y, hMem, ?_⟩, rfl⟩
  rw [hLeft]
  exact hyBody

end TwoPartitionVisibilityAndDet


end CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
