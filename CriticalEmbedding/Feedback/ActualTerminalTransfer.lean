import CriticalEmbedding.Feedback.ActualTerminalPayment

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport
open Installation Correction.Phase1 Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open Correction.IntegerCarriers GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff Topology BigOperators TensorProduct
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ⊕ℕ) L n M

private theorem terminal_chart_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : X → V} {x : X} (vanish : q =ᶠ[𝓝 x] fun _ => 0) (k : ℕ) :
    ‖iteratedFDeriv ℝ k q x‖ = 0 := by
  rw [(vanish.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]

/-- The closed sample set need not lie in the solving chart. Only
points in the actual support use a chart change. The complementary
points have zero germs, including at the grid boundary. -/
private theorem terminal_chart_transfer (site : Site) (o b : L) {O Z : Set X}
    (op : IsOpen O) (samples : Z ⊆ site.obs b) {H : Set M} (closed : IsClosed H)
    (window : H ⊆ site.window o) (inside : site.chart o '' H ⊆ O)
    {w : Pos} (small : (w:ℝ) ≤ 1) {J : ℕ} {C : ℝ}
    (p q : X → ChartForm X) (jet : ForcingJet J w O O p C) :
    let e := site.chart o
    let ob := site.chart b
    let R := (e : M → X) ∘ (ob.symm : X → M)
    (∀ x ∈ integerModeSolveOverlap e ob O,
      q x = (p (R x)).bilinearComp (fderiv ℝ R x) (fderiv ℝ R x)) →
    (∀ x ∈ ob.target, ob.symm x ∉ H → q x = 0) →
    ForcingJet J w ob.target Z q (forcingTransitionPrice (site.transition J) J*C) := by
  intro e ob R same away
  let overlap := integerModeSolveOverlap e ob O
  let T := site.transition J
  let moved := fun y => (p (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y)
  have atlas (i : L) : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have opened : IsOpen overlap := isOpen_integerModeSolveOverlap e ob (atlas o) (atlas b) op
  have smooth : ContDiffOn ℝ ∞ R overlap :=
    (maximalTransition_contDiffOn (atlas o) (atlas b)).mono inter_subset_left
  have maps : MapsTo R overlap O := fun _ hx => hx.2
  have reg : ContDiffOn ℝ ∞ moved overlap :=
    chartForm_pullback_contDiffOn (jet.smooth.comp smooth maps)
      (smooth.fderiv_of_isOpen opened (by simp))
  have member (x : X) (hx : x ∈ ob.target) (live : ob.symm x ∈ H) : x ∈ overlap :=
    ⟨⟨hx,site.inside o (window live)⟩,inside ⟨_,live,rfl⟩⟩
  have germ (x : X) (hx : x ∈ overlap) : q =ᶠ[𝓝 x] moved :=
    (show EqOn q moved overlap from fun z hz => same z hz).eventuallyEq_of_mem (opened.mem_nhds hx)
  have dead (x : X) (hx : x ∈ ob.target) (inactive : ob.symm x ∉ H) :
      q =ᶠ[𝓝 x] fun _ => 0 := by
    have outside : ∀ᶠ y in 𝓝 x, ob.symm y ∉ H :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hx)).preimage_mem_nhds
        (closed.isOpen_compl.mem_nhds inactive)
    filter_upwards [ob.open_target.mem_nhds hx,outside] with y hy out
    exact away y hy out
  have globalSmooth : ContDiffOn ℝ ∞ q ob.target := by
    intro x hx
    by_cases hit : ob.symm x ∈ H
    · have hd := member x hx hit
      exact ((reg.contDiffAt (opened.mem_nhds hd)).congr_of_eventuallyEq (germ x hd)).contDiffWithinAt
    · have atPoint : ContDiffAt ℝ ∞ q x := contDiffAt_const.congr_of_eventuallyEq (dead x hx hit)
      exact atPoint.contDiffWithinAt
  have cost := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside J
  have tn : 0 ≤ T := zero_le_one.trans cost.1
  have nn : 0 ≤ forcingTransitionPrice T J := by
    apply Finset.sum_nonneg
    intro k _
    unfold packetTransportPrice
    positivity
  have amount := mul_nonneg nn jet.budget.2.1
  refine ⟨globalSmooth,globalSmooth.of_le (by simp),amount,?_⟩
  intro k hk x hx
  have hz : x ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ (samples hx)
  by_cases live : ob.symm x ∈ H
  · have hit := member x hz live
    have bound : ForcingJet J w O (R '' {x}) p C := by
      have sub : R '' {x} ⊆ O := by
        rw [Set.image_singleton]
        exact singleton_subset_iff.mpr (maps hit)
      exact ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
        fun l hl y hy => jet.budget.2.2 l hl y (sub hy)⟩
    have tr : ∀ z ∈ ({x} : Set X), ∀ k, 1 ≤ k → k ≤ J+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ T^k := by
      intro z h k lo hi
      rw [mem_singleton_iff.mp h]
      exact cost.2 site.center site.scale site.smallScale o b x (samples hx) (window live) k lo (by omega)
    have paid := ForcingJet.pullback op opened (singleton_subset_iff.mpr hit) R smooth maps
      small T tn tr bound
    rw [((germ x hit).iteratedFDeriv ℝ k).eq_of_nhds]
    exact paid.budget.2.2 k hk x (mem_singleton _)
  rw [terminal_chart_zero (dead x hz live) k,mul_zero]
  exact amount

private theorem terminal_grid_slots {J : ℕ} {w : Pos} {O Z : Set X}
    (op : IsOpen O) (sub : Z ⊆ O) {f : X → ChartForm X} {C : ℝ}
    (jet : ForcingJet J w O Z f C) :
    ∀ k ≤ J, ∀ u v : X, ForcingJet k w O Z (fun z => f z u v) (C*‖u‖*‖v‖) := by
  intro k hk u v
  have sm : ContDiffOn ℝ ∞ (fun z => f z u v) O :=
    (jet.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  refine ⟨sm,sm.of_le (by simp),mul_nonneg (mul_nonneg jet.budget.2.1 (norm_nonneg _))
    (norm_nonneg _),?_⟩
  intro i hi z hz
  have reg : ContDiffAt ℝ i f z := (jet.smooth.contDiffAt (op.mem_nhds (sub hz))).of_le (by simp)
  have bound := bilinear_coefficient_jet_norm_le reg u v
  apply (mul_le_mul_of_nonneg_left bound (pow_nonneg w.property.le i)).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (jet.budget.2.2 i (hi.trans hk) z hz) (norm_nonneg u)) (norm_nonneg v)

/-- Transport the real terminal strain from the projecting owner to
the grid chart. The two principal rows use the same physical mask
and need agree only after transporting the oscillating product. -/
theorem registered_terminal_grid_strain (site : Site) (o b : L)
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ownerRows gridRows : (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    (ownerPhase gridPhase : X → ℂ) (mask : M → ℝ)
    (U : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    {O Z : Set X} (op : IsOpen O) (samples : Z ⊆ site.obs b)
    (window : tsupport U ∪ tsupport mask ⊆ site.window o)
    (where₀ : site.chart o '' (tsupport U ∪ tsupport mask) ⊆ O)
    {w : Pos} (small : (w:ℝ) ≤ 1) {J : ℕ} {C : ℝ}
    (err : X → ChartForm X) (jet : ForcingJet J w O O err C) :
    let e := site.chart o
    let ob := site.chart b
    let R := (e : M → X) ∘ (ob.symm : X → M)
    let ur := linearStrain (I:=IM) site.σ site.reference U
    let total := forcingTransitionPrice (site.transition J) J * C
    (∀ z ∈ O, ∀ u v : X, quarticPacketComponent e u v ur z -
      (ownerPhase z * integerReturnPrincipal j ownerRows u v z).re = err z u v) →
    (∀ z ∈ ob.target, ob.symm z ∈ e.source → ∀ u v : X,
      gridPhase z * integerReturnPrincipal j gridRows u v z =
      ownerPhase (R z) * integerReturnPrincipal j ownerRows (fderiv ℝ R z u) (fderiv ℝ R z v) (R z)) →
    (∀ z ∈ ob.target, ob.symm z ∉ tsupport mask → ∀ u v : X,
      gridPhase z * integerReturnPrincipal j gridRows u v z = 0) →
    0 ≤ total ∧ ∃ g : X → ChartForm X,
      ContDiffOn ℝ ∞ g ob.target ∧
      (∀ z ∈ ob.target, ∀ u v : X, quarticPacketComponent ob u v ur z -
        (gridPhase z * integerReturnPrincipal j gridRows u v z).re = g z u v) ∧
      (∀ k ≤ J, ∀ u v : X,
        ForcingJet k w ob.target Z (fun z => g z u v) (total*‖u‖*‖v‖)) ∧
      ForcingJet J w ob.target Z g total := by
  intro e ob R ur total read agree extinct
  let forcing := fun z => Complex.ofRealCLM.comp (gridRows.1 z) +
    Complex.I • (Complex.ofRealCLM.comp (gridRows.2 z))
  let g := fun z => chartTensorField ob ur z -
    normalMeanStressReader j (Complex.reCLM.comp (gridPhase z • forcing z))
  have formula (z u v : X) : quarticPacketComponent ob u v ur z -
      (gridPhase z * integerReturnPrincipal j gridRows u v z).re = g z u v := by rfl
  have full : ForcingJet J w ob.target Z g total := by
    apply terminal_chart_transfer site o b op samples
      ((isClosed_tsupport U).union (isClosed_tsupport mask)) window where₀ small err g jet
    · intro z hz
      have atlas (i : L) : site.chart i ∈ maximalAtlas IM ∞ M :=
        nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      have cross := quarticPacketComponent_chart_transition e ob (atlas o) (atlas b)
        ur z u v hz.1.1 hz.1.2
      change quarticPacketComponent ob u v ur z =
        quarticPacketComponent e (fderiv ℝ R z u) (fderiv ℝ R z v) ur (R z) at cross
      rw [← formula,cross,agree z hz.1.1 hz.1.2 u v]
      exact read (R z) hz.2 _ _
    · intro z hz out
      have off : ob.symm z ∉ tsupport U := fun h => out (Or.inl h)
      have gone : ob.symm z ∉ tsupport mask := fun h => out (Or.inr h)
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      have curve := quarticMetricPath_off_support site.reference U (ob.symm z) off
        (inverseChartTangent ob z u) (inverseChartTangent ob z v)
      rw [deriv_actual_metric_path site.reference U site.smooth su] at curve
      rw [← formula,extinct z hz gone u v,Complex.zero_re,sub_zero]
      change site.σ⁻¹ * metricCrossTerm (I:=IM) site.reference U (ob.symm z)
        (inverseChartTangent ob z u) (inverseChartTangent ob z v) = 0
      rw [curve,mul_zero]
  have sub : Z ⊆ ob.target :=
    samples.trans (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _)
  exact ⟨full.budget.2.1,g,full.smooth,fun z _ => formula z,
    terminal_grid_slots ob.open_target sub full,full⟩

#print axioms registered_terminal_grid_strain

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
