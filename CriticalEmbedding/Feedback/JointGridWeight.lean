import CriticalEmbedding.Feedback.JointHessian

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore
section QuarterGauge
section SupportPrice

/-- A strict failure is witnessed by an actual differentiated scalar
projection in the interior of the chosen body. Neither direction can be
zero, and an observation at the center must be of order at least two. -/
def RegisteredJointExcess {site : Site} (A : FixedGaussianMaterial site)
    (m : ℕ) (δ : Pos) (C ε : ℝ) : Prop :=
  ∃ x ∈ interior A.body,
    ε < min C ((max (dist x A.center) (δ:ℝ))^2 * registeredJointCurvature A m δ) ∧
    ∃ u v : X, u ≠ 0 ∧ v ≠ 0 ∧ ∃ k ≤ m, (x = A.center → 2 ≤ k) ∧
      ε*(‖u‖*‖v‖) < (δ:ℝ)^k * ‖iteratedFDeriv ℝ k
        (A.spatialSite.sourceProjection site.reference site.σ u v) x‖

theorem registered_joint_test {site : Site} (A : FixedGaussianMaterial site)
    (m : ℕ) (δ : Pos) (C ε : ℝ) (nn : 0 ≤ ε)
    (core : ∀ u v : X, ForcingJet 1 δ A.chart.target {A.center}
      (A.spatialSite.sourceProjection site.reference site.σ u v) 0)
    (paid : ∀ x ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {x}
      (A.spatialSite.sourceProjection site.reference site.σ u v)
      (min C ((max (dist x A.center) (δ:ℝ))^2 * registeredJointCurvature A m δ) * (‖u‖*‖v‖)))
    (no : ¬ RegisteredJointExcess A m δ C ε) :
    ∀ x ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {x}
      (A.spatialSite.sourceProjection site.reference site.σ u v) (ε*(‖u‖*‖v‖)) := by
  intro x hx u v
  have slot := paid x hx u v
  have ok := mul_nonneg nn (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  by_cases hi : x ∈ interior A.body
  · refine ⟨slot.smooth,slot.budget.1,ok,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    by_contra! bad
    have strict := bad.trans_le (slot.budget.2.2 k hk x (mem_singleton x))
    have nu : u ≠ 0 := by
      intro h
      simp [h] at strict
    have nv : v ≠ 0 := by
      intro h
      simp [h] at strict
    have costly : ε < min C ((max (dist x A.center) (δ:ℝ))^2 * registeredJointCurvature A m δ) :=
      lt_of_not_ge fun h => strict.not_ge
        (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg u) (norm_nonneg v)))
    refine no ⟨x,hi,costly,u,v,nu,nv,k,hk,?_,bad⟩
    intro atCenter
    by_contra! low
    rw [atCenter] at bad
    exact bad.not_ge (((core u v).budget.2.2 k (by omega) A.center (mem_singleton _)).trans ok)
  exact (registered_joint_boundary A x (A.target hx) hi m δ u v).increase ok

#print axioms registered_joint_test

theorem registered_joint_chart_gram {site : Site} (T : FixedGaussianMaterial site)
    {Θ : Type*} (F : GlobalSamplingPrimary Θ n M) (θ : Θ) (amp : ℝ)
    (re : F.realPosition θ = amp • T.onManifold T.nativeReal)
    (im : F.imagPosition θ = amp • T.onManifold T.nativeImag)
    (x : X) (hx : x ∈ T.chart.target) (u v : X) :
    F.chartMean T.chart θ x u v = amp^2 * registeredJointPairGram T.nativeReal T.nativeImag x u v := by
  let e := T.chart
  have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart T.source) (site.center T.source) site.scale
  have vel (f : M → Y) (g : X → Y) (hf : ContMDiff IM 𝓘(ℝ,Y) ∞ f) (hg : ContDiff ℝ ∞ g)
      (eq : f = amp • T.onManifold g) (loc : T.onManifold g ∘ (e.symm : X → M) =ᶠ[𝓝 x] g)
      (w : X) : weightChartVelocity e f x w = amp • fderiv ℝ g x w := by
    have germ : f ∘ (e.symm : X → M) =ᶠ[𝓝 x] fun y => amp • g y := by
      rw [eq]
      filter_upwards [loc] with y hy
      exact congrArg (fun b : Y => amp • b) hy
    have d := (germ.fderiv_eq (𝕜:=ℝ)).trans
      (((hg.differentiable (by simp) x).hasFDerivAt.const_smul amp).fderiv)
    exact (fderiv_chart_repr_apply f e atlas hx (hf.contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
      (congrArg (fun l : X →L[ℝ] Y => l w) d)
  have dr := vel _ _ (F.realSmooth θ) T.native_regular.1 re (T.real_spec.2.2 x hx)
  have di := vel _ _ (F.imagSmooth θ) T.native_regular.2 im (T.imag_spec.2.2 x hx)
  change (1/2:ℝ)*(inner ℝ (weightChartVelocity e (F.realPosition θ) x u)
    (weightChartVelocity e (F.realPosition θ) x v) +
    inner ℝ (weightChartVelocity e (F.imagPosition θ) x u)
      (weightChartVelocity e (F.imagPosition θ) x v)) = _
  simp only [dr,di,real_inner_smul_left,real_inner_smul_right,registeredJointPairGram]
  ring

set_option maxHeartbeats 14000000 in
/-- Sum all sites and angles in one room before differentiating. Only the
active room overlap enters the price of changing the observation chart. -/
theorem ReachedGaussianPartition.registered_joint_diagonal_local
    (order J : ℕ) (step w δ : Pos) (one : (δ:ℝ) ≤ 1) (bumps : E₀.PhysicalBumps R w)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (old fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) :
    let held := fun (i : ↥E₀.labels) l (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) =>
      let G := (atoms i l).positions P
      ∀ j, tsupport (G.realPosition j) ⊆ tsupport (E₀.amplitude R i) ∧
        tsupport (G.imagPosition j) ⊆ tsupport (E₀.amplitude R i)
    let field := fun (i : ↥E₀.labels) (o : L) (y : X) =>
      (∑ l, (atoms i l).diagonal (old i l) (site.chart o) y) -
      (∑ l, (atoms i l).diagonal (fresh i l) (site.chart o) y)
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside J
    (∀ i l, held i l (old i l) ∧ held i l (fresh i l)) →
    ∀ C : ℝ, 0 ≤ C →
    (∀ i, registeredWindowCost J δ
      (site.chart (owner i.val) '' tsupport (E₀.amplitude R i)) (field i (owner i.val)) ≤ C) →
    ∀ o, registeredWindowCost J δ (site.obs o)
      (fun y => (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (old i l) (site.chart o) y) -
        (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (fresh i l) (site.chart o) y)) ≤
        (physicalMaterialOverlap (n:=n) M L : ℝ) * (materialTensorPullbackPrice J T * C) := by
  classical
  intro held field T support C cn paid o
  let ob := site.chart o
  have atlas (b : L) : site.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have domain : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  have smooth (i b) : ContDiffOn ℝ ∞ (field i b) (site.chart b).target :=
    (ContDiffOn.sum (s:=Finset.univ) (fun l _ =>
      (atoms i l).diagonal_smooth (old i l) _ (atlas b))).sub
      (ContDiffOn.sum (s:=Finset.univ) (fun l _ => (atoms i l).diagonal_smooth (fresh i l) _ (atlas b)))
  have away (i z) (hz : z ∈ site.obs o) (off : ob.symm z ∉ tsupport (E₀.amplitude R i)) :
      field i o =ᶠ[𝓝 z] 0 := by
    have outside : ∀ᶠ y in 𝓝 z, ob.symm y ∉ tsupport (E₀.amplitude R i) :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds (domain hz))).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
    filter_upwards [outside,ob.open_target.mem_nhds (domain hz)] with y hy mem
    have gone (l P) (hP : held i l P) : (atoms i l).diagonal P ob y = 0 := by
      unfold OriginalAngularAtoms.diagonal
      apply Finset.sum_eq_zero
      intro j _
      exact (((atoms i l).positions P).chartMean_eventually_zero_off ob (atlas o) _
        (isClosed_tsupport _) hP mem hy).self_of_nhds j
    change (∑ l, (atoms i l).diagonal (old i l) ob y) -
      (∑ l, (atoms i l).diagonal (fresh i l) ob y) = 0
    exact sub_eq_zero.mpr (Finset.sum_congr rfl fun l _ =>
      (gone l _ (support i l).1).trans (gone l _ (support i l).2).symm)
  have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside J
  have tn : 0 ≤ T := zero_le_one.trans tr.1
  have pn : 0 ≤ materialTensorPullbackPrice J T * C := by
    dsimp only [materialTensorPullbackPrice]; positivity
  have all : ContDiffOn ℝ ∞ (fun y => ∑ i, field i o y) ob.target :=
    ContDiffOn.sum fun i _ => smooth i o
  have compact : IsCompact (site.obs o) :=
    nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff o) (site.center o) site.scale
  rw [show (fun y => (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (old i l) (site.chart o) y) -
      (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (fresh i l) (site.chart o) y)) =
      (fun y => ∑ i, field i o y) by funext y; simp only [field,Finset.sum_sub_distrib]]
  refine (registered_window_jet J δ _ _ _ compact ob.open_target domain all).2 _
    ⟨all,all.of_le (by simp),weighted_jet_sum_overlap (fun i => field i o) ob.open_target
      (fun i => smooth i o) domain δ J (physicalMaterialOverlap (n:=n) M L) ?_ pn ?_⟩
  · intro i
    refine ⟨pn,?_⟩
    intro k hk z hz
    by_cases live : ob.symm z ∈ tsupport (E₀.amplitude R i)
    · let e := site.chart (owner i.val)
      let g := (e : M → X) ∘ (ob.symm : X → M)
      let Ω := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
      let V := field i (owner i.val)
      have sub : tsupport (E₀.amplitude R i) ⊆ e.source := by
        rw [((E₀.amplitude_data R).1 i).2.2.1]
        exact (E₀.subordinate i).trans inter_subset_left
      have here : z ∈ Ω := ⟨domain hz,sub live⟩
      have opened : IsOpen Ω := ob.isOpen_inter_preimage_symm e.open_source
      have he := atlas (owner i.val)
      have sg : ContDiffOn ℝ ∞ g Ω := maximalTransition_contDiffOn he (atlas o)
      have sv := smooth i (owner i.val)
      have native := ((registered_window_jet J δ (e '' tsupport (E₀.amplitude R i)) e.target V
        ((isClosed_tsupport _).isCompact.image_of_continuousOn (e.continuousOn.mono sub))
        e.open_target (by rintro _ ⟨p,hp,rfl⟩; exact e.map_source (sub hp)) sv).1).increase (paid i)
      have atSource : WeightedJetBound J δ {g z} V C := by
        refine ⟨cn,?_⟩
        intro l hl y hy
        rw [mem_singleton_iff.mp hy]
        exact native.budget.2.2 l hl (g z) ⟨ob.symm z,live,rfl⟩
      have hp : ob.symm z ∈ tsupport (E₀.part i : M → ℝ) := by
        rwa [← ((E₀.amplitude_data R).1 i).2.2.1]
      have hit : g z ∈ (R i.val).active := ((E₀.buffer i.val).2
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (half_le_self (E₀.buffer i.val).1.le) (E₀.subordinate i hp).2))).1
      have window : ob.symm z ∈ site.window (owner i.val) := by
        have h : e.symm (g z) ∈ site.window (owner i.val) :=
          (interior_subset ((R i.val).source (subset_closure hit))).2
        exact (e.left_inv (sub live) : e.symm (g z) = ob.symm z) ▸ h
      have bounds (l : ℕ) (lo : 1 ≤ l) (hi : l ≤ J+1) :
          ‖iteratedFDeriv ℝ l g z‖ ≤ T^l :=
        tr.2 site.center site.scale site.smallScale (owner i.val) o z hz window l lo (by omega)
      have pull := material_tensor_pullback_point_price g V opened e.open_target sg sv z here
        (e.map_source (sub live)) δ one J tr.1 atSource bounds
      have eq : field i o =ᶠ[𝓝 z] (fun y => (V (g y)).bilinearComp (fderiv ℝ g y) (fderiv ℝ g y)) := by
        filter_upwards [opened.mem_nhds here] with y hy
        ext u v : 2
        have move (l) (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) :
            (atoms i l).diagonal P ob y u v =
            (atoms i l).diagonal P e (g y) (fderiv ℝ g y u) (fderiv ℝ g y v) := by
          simp only [OriginalAngularAtoms.diagonal,ContinuousLinearMap.sum_apply]
          apply Finset.sum_congr rfl
          intro j _
          let G := (atoms i l).positions P
          exact quarticPacketComponent_chart_transition e ob he (atlas o)
            (physicalHermitianMeanTensor (G.realPosition j) (G.imagPosition j)).val y u v hy.1 hy.2
        change field i o y u v = V (g y) (fderiv ℝ g y u) (fderiv ℝ g y v)
        simp only [V,field,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply]
        exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun l _ => move l (old i l))
          (Finset.sum_congr rfl fun l _ => move l (fresh i l))
      rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
      exact pull.2 k hk z (mem_singleton _)
    · have zero : iteratedFDeriv ℝ k (field i o) z = 0 := by
        simpa only [iteratedFDeriv_zero,Pi.zero_apply] using
          ((away i z hz live).iteratedFDeriv ℝ k).eq_of_nhds
      rw [zero,norm_zero,mul_zero]
      exact pn
  · obtain ⟨hw,_,_,_,overlap,supports,_⟩ := bumps
    intro x hx
    let patch := fun i : ↥E₀.labels => materialPhysicalBump (site.chart (owner i.val))
      (R i.val).center (⟨(w:ℝ),hw⟩ : Pos)
    have subset : Finset.univ.filter (fun i : ↥E₀.labels => x ∈ tsupport (field i o)) ⊆
        Finset.univ.filter (fun i : ↥E₀.labels => ob.symm x ∈ tsupport (patch i)) := by
      intro i hi
      have hit : ob.symm x ∈ tsupport (E₀.amplitude R i) := by
        by_contra off
        exact (notMem_tsupport_iff_eventuallyEq.mpr (away i x hx off)) (Finset.mem_filter.mp hi).2
      have names : tsupport (E₀.amplitude R i) = tsupport (patch i) :=
        (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (supports i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,names ▸ hit⟩
    exact (Finset.card_le_card subset).trans (overlap (ob.symm x))

#print axioms ReachedGaussianPartition.registered_joint_diagonal_local


set_option maxHeartbeats 4000000 in
/-- Freeze the active cells at the observation point. All the omitted angular
terms vanish on one common neighborhood, so every derivative uses this bill. -/
theorem registered_joint_live_sum {I V : Type*} [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (δ : Pos) (Z : Set X) (count : I → ℕ)
    (gain : ∀ l, Fin (count l) → X → V) (fee : ∀ l, Fin (count l) → ℝ)
    (paid : ∀ l j, ForcingJet J δ univ Z (gain l j) (fee l j))
    (C : ℝ) (cn : 0 ≤ C)
    (bound : ∀ x ∈ Z, (∑ l ∈ Finset.univ.filter (fun l => ∃ j, x ∈ tsupport (gain l j)),
      ∑ j, fee l j) ≤ C) :
    ForcingJet J δ univ Z (fun y => ∑ l, ∑ j, gain l j y) C := by
  classical
  have per (l : I) := ForcingJet.sum isOpen_univ (subset_univ Z) Finset.univ (gain l) (fee l)
    (fun j _ => paid l j)
  have sm : ContDiffOn ℝ ∞ (fun y => ∑ l, ∑ j, gain l j y) univ :=
    ContDiffOn.sum fun l _ => (per l).smooth
  refine ⟨sm,sm.of_le (by simp),cn,?_⟩
  intro k hk x hx
  let keep := Finset.univ.filter (fun l => ∃ j, x ∈ tsupport (gain l j))
  have kept := ForcingJet.sum isOpen_univ (subset_univ Z) keep
    (fun l y => ∑ j, gain l j y) (fun l => ∑ j, fee l j) (fun l _ => per l)
  have dead : ∀ᶠ y in 𝓝 x, ∀ (l : I) (j : Fin (count l)), l ∉ keep → gain l j y = 0 := by
    apply eventually_all.mpr
    intro l
    apply eventually_all.mpr
    intro j
    by_cases hit : l ∈ keep
    · exact Eventually.of_forall fun _ off => (off hit).elim
    have miss : x ∉ tsupport (gain l j) := fun h =>
      hit (Finset.mem_filter.mpr ⟨Finset.mem_univ l,j,h⟩)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp miss] with y hy
    exact fun _ => hy
  have germ : (fun y => ∑ l, ∑ j, gain l j y) =ᶠ[𝓝 x]
      (fun y => ∑ l ∈ keep, ∑ j, gain l j y) := by
    filter_upwards [dead] with y hy
    symm
    apply Finset.sum_subset (Finset.subset_univ keep)
    exact fun l _ off => Finset.sum_eq_zero fun j _ => hy l j off
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (kept.budget.2.2 k hk x hx).trans (bound x hx)

#print axioms registered_joint_live_sum

set_option maxHeartbeats 6000000 in
/-- Pay the active cells in each source chart, then transport once and use
the overlap bound for the original material rooms. -/
theorem ReachedGaussianPartition.registered_joint_diagonal_aggregate_live
    (order J : ℕ) (step w δ : Pos) (one : (δ:ℝ) ≤ 1) (bumps : E₀.PhysicalBumps R w)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (old fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (gain : ∀ i l, Fin (atoms i l).count → X → ChartForm X)
    (fee : ∀ i l, Fin (atoms i l).count → ℝ) :
    let held := fun (i : ↥E₀.labels) l (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) =>
      let G := (atoms i l).positions P
      ∀ j, tsupport (G.realPosition j) ⊆ tsupport (E₀.amplitude R i) ∧
        tsupport (G.imagPosition j) ⊆ tsupport (E₀.amplitude R i)
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside J
    (∀ i l, held i l (old i l) ∧ held i l (fresh i l)) →
    (∀ (i : ↥E₀.labels) l j, ∀ x ∈ (site.chart (owner i.val)).target,
      ((atoms i l).positions (fresh i l)).chartMean (site.chart (owner i.val)) j x -
      ((atoms i l).positions (old i l)).chartMean (site.chart (owner i.val)) j x = gain i l j x) →
    (∀ (i : ↥E₀.labels) l j, ForcingJet J δ univ (site.chart (owner i.val) '' tsupport (E₀.amplitude R i))
      (gain i l j) (fee i l j)) →
    ∀ C : ℝ, 0 ≤ C →
    (∀ (i : ↥E₀.labels) x, x ∈ site.chart (owner i.val) '' tsupport (E₀.amplitude R i) →
      (∑ l ∈ Finset.univ.filter (fun l => ∃ j, x ∈ tsupport (gain i l j)), ∑ j, fee i l j) ≤ C) →
    ∀ o, registeredWindowCost J δ (site.obs o)
      (fun y => (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (old i l) (site.chart o) y) -
        (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (fresh i l) (site.chart o) y)) ≤
        (physicalMaterialOverlap (n:=n) M L : ℝ) * (materialTensorPullbackPrice J T * C) := by
  classical
  intro held T support read paid C cn bound
  refine E₀.registered_joint_diagonal_local R order J step w δ one bumps atoms old fresh
    support C cn ?_
  intro i
  let ob := site.chart (owner i.val)
  let Z := ob '' tsupport (E₀.amplitude R i)
  have sub : tsupport (E₀.amplitude R i) ⊆ ob.source := by
    rw [((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have positive := registered_joint_live_sum J δ Z (fun l => (atoms i l).count)
    (gain i) (fee i) (paid i) C cn (bound i)
  have total := ForcingJet.neg isOpen_univ (subset_univ Z) positive
  let field := fun y => (∑ l, (atoms i l).diagonal (old i l) ob y) -
    (∑ l, (atoms i l).diagonal (fresh i l) ob y)
  have eq (z : X) (hz : z ∈ Z) : field =ᶠ[𝓝 z] -(fun y => ∑ l, ∑ j, gain i l j y) := by
    obtain ⟨p,hp,rfl⟩ := hz
    filter_upwards [ob.open_target.mem_nhds (ob.map_source (sub hp))] with y hy
    simp only [field,Pi.neg_apply]
    rw [← neg_sub]
    apply congrArg Neg.neg
    simp only [OriginalAngularAtoms.diagonal,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => read i l j y hy
  change registeredWindowCost J δ Z field ≤ C
  unfold registeredWindowCost
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  intro t ht
  rcases ht with rfl | ⟨k,hk,z,hz,rfl⟩
  · exact total.budget.2.1
  rw [((eq z hz).iteratedFDeriv ℝ k).eq_of_nhds]
  exact total.budget.2.2 k hk z hz

#print axioms ReachedGaussianPartition.registered_joint_diagonal_aggregate_live

theorem ReachedGaussianPartition.registered_joint_live_count
    (i : ↥E₀.labels) (step : Pos) {s ρ radius : ℝ}
    (spacing : (step:ℝ) = s * ρ) (hp : 0 < ρ) (hr : 0 ≤ radius)
    (y : X) (live : Finset (Fin (Fintype.card (E₀.chargedGridIndex R i step)))) :
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
    let node := fun l => physicalLatticeSite (step:ℝ) (loc l).2.val
    (∀ l ∈ live, ∀ k, |(y - node l) k| ≤ s * radius) →
    (live.card:ℝ) ≤ ((R i.val).packet.count:ℝ) * (2*(radius/ρ)+3)^n := by
  intro loc node hit
  let idx := fun l => -(loc l).2.val
  have inj : Injective (fun l => ((),(loc l).1.val,(0:ℕ),idx l)) := by
    intro a b h
    have hs : (loc a).1.val = (loc b).1.val := congrArg (fun p => p.2.1) h
    have hi : -(loc a).2.val = -(loc b).2.val := congrArg (fun p => p.2.2.2) h
    exact loc.injective (Prod.ext (Fin.ext hs) (Subtype.ext (neg_injective hi)))
  let coord := fun _ : Unit => fun k : Fin n => ((step:ℝ)⁻¹ • (y-(0:X))) k
  have close (l) (hl : l ∈ live) : ∀ k, |coord () k - (idx l k:ℝ)| ≤ radius/ρ := by
    apply primaryGrid_coordinate_bound (0:X) y step (idx l)
    intro k
    rw [← show node l = nativeGridCenter (0:X) step (idx l) from physicalLatticeSite_original step _]
    exact (hit l hl k).trans_eq (by rw [spacing,mul_assoc,mul_div_cancel₀ _ hp.ne'])
  have count := registered_site_count live ({()} : Finset Unit) (fun _ => ())
    (fun l => (loc l).1.val) (fun _ => 0) idx inj 1 (R i.val).packet.count 1
    (by simp) (fun _ _ => by simp) (fun l _ => (loc l).1.isLt) (fun _ _ => Nat.zero_lt_one)
    coord (div_nonneg hr hp.le) close
  simpa only [Nat.one_mul,Nat.mul_one] using count

#print axioms ReachedGaussianPartition.registered_joint_live_count

/-- A coordinate support radius of four packet widths cancels the lattice
density, with no dependence on the number of angles at a node. -/
theorem ReachedGaussianPartition.registered_joint_live_flat
    (i : ↥E₀.labels) (step a : Pos) (β : ℝ) {s radius budget : ℝ} {sheets : ℕ}
    (counts : (R i.val).packet.count ≤ sheets) (bn : 0 ≤ budget)
    (y : X) (live : Finset (Fin (Fintype.card (E₀.chargedGridIndex R i step))))
    {angles : Fin (Fintype.card (E₀.chargedGridIndex R i step)) → ℕ}
    (fee : ∀ l, Fin (angles l) → ℝ) :
    let ρ := (a:ℝ)^β
    let jac := (a:ℝ)^((n:ℝ)*β)
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
    let node := fun l => physicalLatticeSite (step:ℝ) (loc l).2.val
    ρ ≤ 1 → (step:ℝ) = s * ρ →
    (∀ l ∈ live, ∀ k, |(y - node l) k| ≤ 4 * s) →
    (∀ l ∈ live, ∑ j, fee l j ≤ jac * radius^2 * budget) →
    (∑ l ∈ live, ∑ j, fee l j) ≤ (sheets:ℝ) * 11^n * radius^2 * budget := by
  intro ρ jac loc node small spacing hit per
  have hp : 0 < ρ := Real.rpow_pos_of_pos a.property _
  have card := E₀.registered_joint_live_count R i step (radius:=4)
    spacing hp (by norm_num) y live (fun l hl k => (hit l hl k).trans_eq (mul_comm 4 s))
  have box : (2*(4/ρ)+3)*ρ ≤ 11 := by
    rw [add_mul,mul_assoc (2:ℝ),div_mul_cancel₀ _ hp.ne']
    linarith only [small]
  have volume : (live.card:ℝ) * jac ≤ (sheets:ℝ) * 11^n := by
    rw [show jac = ρ^n by
      dsimp only [jac,ρ]
      rw [mul_comm (n:ℝ),Real.rpow_mul_natCast a.property.le]]
    apply (mul_le_mul_of_nonneg_right card (pow_nonneg hp.le n)).trans
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul (Nat.cast_le.mpr counts) (pow_le_pow_left₀ (by positivity) box n)
      (by positivity) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _l ∈ live, jac * radius^2 * budget := Finset.sum_le_sum per
    _ = (live.card:ℝ) * jac * radius^2 * budget := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right volume (sq_nonneg _)) bn

#print axioms ReachedGaussianPartition.registered_joint_live_flat

set_option maxHeartbeats 6000000 in
/-- Add signed chart differences at the sampled positions. The angular mass
is already in each chart mean. Take the maximum room bill before pullback. -/
theorem ReachedGaussianPartition.registered_joint_diagonal_aggregate
    (order J : ℕ) (step w δ : Pos) (one : (δ:ℝ) ≤ 1) (bumps : E₀.PhysicalBumps R w)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (old fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (V : ∀ i l, Fin (atoms i l).count → X → ChartForm X)
    (bill : ∀ i l, Fin (atoms i l).count → ℝ) :
    let held := fun (i : ↥E₀.labels) l (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) =>
      let G := (atoms i l).positions P
      ∀ j, tsupport (G.realPosition j) ⊆ tsupport (E₀.amplitude R i) ∧
        tsupport (G.imagPosition j) ⊆ tsupport (E₀.amplitude R i)
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside J
    (∀ i l, held i l (old i l) ∧ held i l (fresh i l)) →
    (∀ (i : ↥E₀.labels) l j, ∀ x ∈ (site.chart (owner i.val)).target,
      ((atoms i l).positions (fresh i l)).chartMean (site.chart (owner i.val)) j x -
      ((atoms i l).positions (old i l)).chartMean (site.chart (owner i.val)) j x = V i l j x) →
    (∀ (i : ↥E₀.labels) l j, ForcingJet J δ univ (site.chart (owner i.val) '' tsupport (E₀.amplitude R i))
      (V i l j) (bill i l j)) →
    ∀ o, registeredWindowCost J δ (site.obs o)
      (fun y => (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (old i l) (site.chart o) y) -
        (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (fresh i l) (site.chart o) y)) ≤
        (physicalMaterialOverlap (n:=n) M L : ℝ) * (materialTensorPullbackPrice J T *
          sSup (insert 0 (Set.range (fun i => ∑ l, ∑ j, bill i l j)))) := by
  classical
  intro held T support read paid
  let cost := fun i => ∑ l, ∑ j, bill i l j
  have top := ((Set.finite_range cost).insert 0).bddAbove
  refine E₀.registered_joint_diagonal_aggregate_live R order J step w δ one bumps
    atoms old fresh V bill support read paid _ (le_csSup top (Set.mem_insert _ _)) ?_
  intro i x _
  refine le_trans ?_ (le_csSup top (Or.inr ⟨i,rfl⟩) : cost i ≤ _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun l _ _ => Finset.sum_nonneg fun j _ => (paid i l j).budget.2.1)

#print axioms ReachedGaussianPartition.registered_joint_diagonal_aggregate

private theorem registered_joint_column_pull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {g : X → V} {K : ℝ} (z : X) (d : Pos) (Z : Set X)
    (jet : ForcingJet J ⟨1,one_pos⟩ univ univ g K) :
    ForcingJet J d univ Z (g ∘ GaussianPrimary.offset z d) K := by
  let f := g ∘ GaussianPrimary.offset z d
  have sw : ContDiff ℝ ∞ (GaussianPrimary.offset z d) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have sm : ContDiff ℝ ∞ f := (contDiffOn_univ.mp jet.smooth).comp sw
  have same : (fun y => f (z+(d:ℝ) • y)) = g :=
    funext fun y => congrArg g (GaussianPrimary.offset_centered d.property.ne' z y)
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),jet.budget.2.1,?_⟩
  intro k hk x _
  let y := GaussianPrimary.offset z d x
  have back : z+(d:ℝ) • y = x := by
    change z+(d:ℝ) • ((d:ℝ)⁻¹ • (x-z)) = x
    rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
  have b : (1:ℝ)^k * ‖iteratedFDeriv ℝ k g y‖ ≤ K :=
    jet.budget.2.2 k hk y (mem_univ _)
  rw [one_pow,one_mul,← same,registered_affine_jet_norm,back] at b
  exact b

/-- The same angular gain has a jet at the packet width with the normalized
local cap. Its physical bill at the squared width can be smaller. -/
theorem registered_joint_column_width {site : Site} (B U : FixedGaussianMaterial site)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) {N : ℕ} {K : ℝ}
    (receipt : RegisteredJointReceipt B mask sm N K U)
    (J : ℕ) (Z : Set X) {q : ℝ} (hq : 0 ≤ q) :
    let T := B.masked mask sm
    let A := registeredCoreProfile U false - registeredCoreProfile T false
    let w := GaussianPrimary.offset B.center B.width
    let P := registeredWindowCost (J+1) ⟨1,one_pos⟩ (w '' T.body) A
    let cap := (2:ℝ)^J * ((B.width:ℝ)^2 + ‖B.frequency‖^2) * P^2 / 2
    ForcingJet J B.width univ Z
      (q • registeredJointSlowForm A B.frequency B.center B.width) (q * cap) := by
  intro T A w P cap
  obtain ⟨_,_,_,_,_,cut,_⟩ := receipt
  obtain ⟨_,jet,_⟩ := registered_joint_actual_profile T U cut J
  have deriv : ForcingJet J ⟨1,one_pos⟩ univ univ (fderiv ℝ A) P := by
    apply ForcingJet.derivative isOpen_univ jet.smooth jet.budget.2.1
    intro k hk y hy
    simpa only [one_pow,one_mul] using jet.budget.2.2 (k+1) (Nat.succ_le_succ hk) y hy
  have value := registered_joint_column_pull B.center B.width Z (registered_lower_jet jet)
  have slope := registered_joint_column_pull B.center B.width Z deriv
  have raw := (registered_joint_slow_jet isOpen_univ (subset_univ Z) A B.frequency
    B.center B.width value slope).1
  have eq : cap = (2:ℝ)^J * ((B.width:ℝ)^2 * P^2 + ‖B.frequency‖^2 * P^2) / 2 := by
    unfold cap
    ring
  rw [eq]
  simpa only [abs_of_nonneg hq] using ForcingJet.scale isOpen_univ (subset_univ Z) q raw

#print axioms registered_joint_column_width

/-- All coefficients act on the same selected grid. The history recursion needs
the packet width, before passage to the shorter oscillation length. -/
def ReachedGaussianPartition.RegisteredJointStart
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (old fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (J : ℕ) (d : Pos) (C : ℝ) : Prop :=
  0 ≤ C ∧
  (∀ (i : ↥E₀.labels) l o, ∀ z ∈ (site.chart o).target,
    (site.chart o).symm z ∉ tsupport (E₀.amplitude R i) →
    (atoms i l).diagonal (old i l) (site.chart o) z -
      (atoms i l).diagonal (fresh i l) (site.chart o) z = 0) ∧
  ∀ (i : ↥E₀.labels) (t : Fin (Fintype.card (E₀.chargedGridIndex R i step)) → ℝ),
    (∀ l, |t l| ≤ 1) →
    let e := site.chart (owner i.val)
    WeightedJetBound J d (E₀.equation R i).domain (fun y =>
      ∑ l, t l • ((atoms i l).diagonal (old i l) e y -
        (atoms i l).diagonal (fresh i l) e y)) C

set_option maxHeartbeats 9000000 in
theorem ReachedGaussianPartition.registered_joint_start
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (old fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (J : ℕ) (d : Pos) (C : ℝ) (cn : 0 ≤ C)
    (gain : ∀ i l, Fin (atoms i l).count → X → ChartForm X)
    (fee : ∀ i l, Fin (atoms i l).count → ℝ) :
    let held := fun (i : ↥E₀.labels) l (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) =>
      let G := (atoms i l).positions P
      ∀ j, tsupport (G.realPosition j) ⊆ tsupport (E₀.amplitude R i) ∧
        tsupport (G.imagPosition j) ⊆ tsupport (E₀.amplitude R i)
    (∀ i l, held i l (old i l) ∧ held i l (fresh i l)) →
    (∀ (i : ↥E₀.labels) l j, ∀ x ∈ (site.chart (owner i.val)).target,
      ((atoms i l).positions (fresh i l)).chartMean (site.chart (owner i.val)) j x -
      ((atoms i l).positions (old i l)).chartMean (site.chart (owner i.val)) j x = gain i l j x) →
    (∀ i l j, ForcingJet J d univ univ (gain i l j) (fee i l j)) →
    (∀ (i : ↥E₀.labels) (y : X) (live : Finset (Fin (Fintype.card (E₀.chargedGridIndex R i step)))),
      (∀ l ∈ live, ∃ j, y ∈ tsupport (gain i l j)) → (∑ l ∈ live, ∑ j, fee i l j) ≤ C) →
    E₀.RegisteredJointStart R order step atoms old fresh J d C := by
  classical
  intro held support read paid amount
  refine ⟨cn,?_,?_⟩
  · intro i l o z hz gone
    have atlas : site.chart o ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have vanish (P) (hp : held i l P) : (atoms i l).diagonal P (site.chart o) z = 0 := by
      unfold OriginalAngularAtoms.diagonal
      apply Finset.sum_eq_zero
      intro j _
      exact (((atoms i l).positions P).chartMean_eventually_zero_off (site.chart o) atlas _
        (isClosed_tsupport _) hp hz gone).self_of_nhds j
    rw [vanish _ (support i l).1,vanish _ (support i l).2,sub_zero]
  intro i t bounded e
  let diff := fun l => (atoms i l).diagonal (old i l) e - (atoms i l).diagonal (fresh i l) e
  let V := fun l j => (-t l) • gain i l j
  have weighted (l j) : ForcingJet J d univ univ (V l j) (fee i l j) := by
    apply (ForcingJet.scale isOpen_univ (Subset.refl univ) (-t l) (paid i l j)).increase
    rw [abs_neg]
    exact mul_le_of_le_one_left (paid i l j).budget.2.1 (bounded l)
  have total := registered_joint_live_sum J d univ (fun l => (atoms i l).count) V
    (fee i) weighted C cn (by
      intro y _
      apply amount i y
      intro l hl
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hl).2
      exact ⟨j,tsupport_smul_subset_right (fun _ : X => -t l) (gain i l j) hj⟩)
  refine ⟨cn,?_⟩
  intro k hk x hx
  have germ : (fun y => ∑ l, t l • diff l y) =ᶠ[𝓝 x] (fun y => ∑ l, ∑ j, V l j y) := by
    filter_upwards [e.open_target.mem_nhds ((E₀.equation R i).inside hx)] with y hy
    apply Finset.sum_congr rfl
    intro l _
    simp only [diff,Pi.sub_apply,OriginalAngularAtoms.diagonal,← Finset.sum_sub_distrib,
      Finset.smul_sum,V,Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [← read i l j y hy,neg_smul,← smul_neg,neg_sub]
  change (d:ℝ)^k * ‖iteratedFDeriv ℝ k (fun y => ∑ l, t l • diff l y) x‖ ≤ C
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact total.budget.2.2 k hk x (mem_univ _)

#print axioms ReachedGaussianPartition.registered_joint_start

/-- Scaling a primary by a nonnegative gain multiplies both of its angular
positions by the square root of that gain. Keep the original angular mass. -/
theorem registered_joint_weight_positions {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (G : GlobalSamplingPrimary Θ n M)
    (j : Fin Q.count) (u : ℝ) :
    let H := G.reweight (fun _ => u)
    (Q.positions H).realPosition j = Real.sqrt u • (Q.positions G).realPosition j ∧
    (Q.positions H).imagPosition j = Real.sqrt u • (Q.positions G).imagPosition j := by
  intro H
  constructor
  · change Real.sqrt (Q.weight j) • (Real.sqrt u • G.realPosition (Q.point j)) =
      Real.sqrt u • (Real.sqrt (Q.weight j) • G.realPosition (Q.point j))
    exact smul_comm _ _ _
  · change Real.sqrt (Q.weight j) • (Real.sqrt u • G.imagPosition (Q.point j)) =
      Real.sqrt u • (Real.sqrt (Q.weight j) • G.imagPosition (Q.point j))
    exact smul_comm _ _ _

/-- The multiplier can also be priced with a sharper known envelope than two. -/
theorem registered_joint_weight_intensity {u t c b r : ℝ}
    (hu : 0 ≤ u) (hc : u ≤ c) (hb : 0 ≤ b) (ht : t ≤ b^2)
    (paid : Real.sqrt c * b ≤ r) : u * t ≤ r^2 := by
  calc
    _ ≤ u * b^2 := mul_le_mul_of_nonneg_left ht hu
    _ ≤ c * b^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = (Real.sqrt c * b)^2 := by rw [mul_pow,Real.sq_sqrt (hu.trans hc)]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hb) paid 2

#print axioms registered_joint_weight_positions
#print axioms registered_joint_weight_intensity

set_option maxHeartbeats 15000000 in
/-- The original purchase and the reweighted purchase share the same material
at each address. Only the slot intensity changes. The exact slot test can
be discharged by registered_joint_weight_intensity with c = 2. -/
theorem RegisteredFailedStage.radial_room_secondary_reweight
    {q : ℕ} {Idx V : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ V)
    (C sheets slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (reply : RegisteredPhysicalQuote) (B K u : ℝ)
    {spatialLoss : ℕ}
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let count := registeredCoarseCount n C M L sheets
    let site := roomSite
    (reply.withPrimaryCount count slots).PaidFailure (q:=q) tensor dual basis geometry stage m
      count slots det dv power P B K u chosen centers e small g Fout smooth μ hμ hμ₁ failed.state spatialLoss →
    ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x,
    (∀ x, (R x).packet.count ≤ sheets) →
    ∀ (T : SymmetricTensorSection (I:=IM) (M:=M))
      (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target),
    let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    let exit : Site := {(site.fourthExit stage) with demand := T}
    ∀ E₀ : ReachedGaussianPartition F, E₀.PhysicalBumps F w →
    let s := Real.sqrt (secondaryAmplitude site.amplitude ^ blockExponent stage)
    let step : Pos := ⟨s*site.amplitude^P.β,mul_pos (Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos site.positive (4097/4096:ℝ)) _)) (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ (order deg : ℕ) (scalar : ℝ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1)
      (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
        RadialFixedMomentPacket (arity i) deg slots),
    ∀ prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
    let W := secondarySiteLatticeWeight atoms prim (fun _ => exit.δ)
    let roomAt := E₀.chargedGridRoom F order step atoms
    let address := E₀.chargedGridPhaseData F order step d atoms
    let H₀ := quarticFeedbackOrder m depth
    let radius := reply.mass*reply.intensity
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial exit) (t : Fin W.weight.count → ℝ),
      (∀ a, (src a).width = d) →
      (∀ a, (src a).source = (address a).1 ∧
        (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
        ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
      (∀ a, t a ≤ (radius:ℝ)^2) →
      ∀ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
      (∀ a, (raw a).profile ≤ reply.shape) → (∀ a, ‖(raw a).frequency‖ ≤ reply.frequency) →
      (∀ a, ∀ x ∈ (src a).body, ∀ u v : X,
        ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet m ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩ O {x}
            ((src a).spatialSite.sourceProjection site.reference site.σ u v)
            ((site.amplitude^(2:ℝ))*((reply.error:ℝ)*‖u‖*‖v‖))) →
      let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t a)
      (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) →
      (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) →
      (W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
        ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
          site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
            (site.fourthExit stage).δ 11 11)) ∧
      let grid := Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step))
      let index := Σ j : grid, Fin 1 × Fin (atoms j.1 j.2).count
      let key := fun a : Fin W.weight.count => ((Fintype.equivFin index).symm a).1
      ∀ (gain : grid → ℝ), (∀ j, 0 ≤ gain j) →
      let fresh := fun i l => (prim i l).reweight (fun _ => gain ⟨i,l⟩)
      let W₁ := secondarySiteLatticeWeight atoms fresh (fun _ => exit.δ)
      let t₁ := fun a => gain (key a) * t a
      let ρ₁ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β)) * Real.sqrt (t₁ a)
      (∀ a, W₁.weight.realField a = ρ₁ a • (src a).onManifold (src a).nativeReal) ∧
      (∀ a, W₁.weight.imagField a = ρ₁ a • (src a).onManifold (src a).nativeImag) ∧
      ((∀ a, t₁ a ≤ (radius:ℝ)^2) →
        W₁.weight.mean = 0 ∧ W₁.label = secondaryRegisterLabel ∧
        ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W₁.weight
          site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
            (site.fourthExit stage).δ 11 11)) := by
  intro stage m depth count site paid R counts T reg w fit F exit E₀ bumps s step order deg scalar arity
    layout packets prim atoms d W roomAt address H₀ radius src t width located intensity raw profile frequency
    projection ρ re im
  constructor
  · exact RegisteredFailedStage.radial_room_secondary_changed (q:=q) (h:=h) (owner:=owner)
      (spatialLoss:=spatialLoss) (metric:=metric) (H:=H) (r:=r) failed smooth hμ hμ₁ P geometry
      phase₀ wave₀ tensor dual basis C sheets slots det dv power reply B K u paid R counts T reg fit
      E₀ bumps order deg scalar arity layout packets prim src t width located intensity raw
      profile frequency projection re im
  intro grid index key gain nn fresh W₁ t₁ ρ₁
  let enum := (Fintype.equivFin index).symm
  have moved (a : Fin W.weight.count) :
      W₁.weight.realField a = Real.sqrt (gain (key a)) • W.weight.realField a ∧
      W₁.weight.imagField a = Real.sqrt (gain (key a)) • W.weight.imagField a :=
    registered_joint_weight_positions (atoms (key a).1 (key a).2)
      (prim (key a).1 (key a).2) (enum a).2.2 (gain (key a))
  have scale (a : Fin W.weight.count) : Real.sqrt (gain (key a)) * ρ a = ρ₁ a := by
    dsimp only [ρ,ρ₁,t₁]
    rw [Real.sqrt_mul (nn (key a)),mul_left_comm (Real.sqrt (gain (key a)))]
  have re₁ (a : Fin W.weight.count) :
      W₁.weight.realField a = ρ₁ a • (src a).onManifold (src a).nativeReal := by
    rw [(moved a).1,re a,smul_smul,scale a]
  have im₁ (a : Fin W.weight.count) :
      W₁.weight.imagField a = ρ₁ a • (src a).onManifold (src a).nativeImag := by
    rw [(moved a).2,im a,smul_smul,scale a]
  refine ⟨re₁,im₁,?_⟩
  intro capped
  exact RegisteredFailedStage.radial_room_secondary_changed (q:=q) (h:=h) (owner:=owner)
    (spatialLoss:=spatialLoss) (metric:=metric) (H:=H) (r:=r) failed smooth hμ hμ₁ P geometry
    phase₀ wave₀ tensor dual basis C sheets slots det dv power reply B K u paid R counts T reg fit
    E₀ bumps order deg scalar arity layout packets fresh src t₁ width located capped raw
    profile frequency projection re₁ im₁

#print axioms RegisteredFailedStage.radial_room_secondary_reweight

end SupportPrice
end QuarterGauge
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
