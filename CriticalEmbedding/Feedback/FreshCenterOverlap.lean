import CriticalEmbedding.Coefficients.NativeQuantitativePhysicalBumps

noncomputable section
open Set Function Filter Manifold CriticalEmbedding.Installation
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Coefficients.Continuation

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "X₀" => CriticalEmbedding.E n
local notation "Pos₀" => {v : ℝ // 0 < v}

set_option maxHeartbeats 1600000

/-- Width of the observation mask for one fixed material owner.
Its unit plateau has radius 6w and its closed support radius 12w. -/
def freshObserverWidth (w : Pos₀) : Pos₀ := ⟨3*(w:ℝ), mul_pos (by norm_num) w.property⟩

/-- A single model net for all charts and all scales. This is the radius
12 specialization of the cluster-room net argument. -/
private theorem fresh_cluster_tiles {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    ∃ net : Finset X, ∀ origin x : X, ∀ w : ℝ, 0<w → dist x origin≤12*w →
      ∃ b∈net, dist (origin+w • b) x≤w := by
  classical
  obtain ⟨net,cover⟩ := (isCompact_closedBall (0:X) 12).elim_finite_subcover
    (fun x:X=>Metric.ball x 1) (fun _=>Metric.isOpen_ball) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self zero_lt_one⟩)
  refine ⟨net,?_⟩
  intro origin x w positive close
  let u:=w⁻¹ • (x-origin)
  have unit : u∈Metric.closedBall (0:X) 12 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    dsimp only [u]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos positive,←dist_eq_norm]
    calc
      _ ≤ w⁻¹*(12*w) := mul_le_mul_of_nonneg_left close (inv_nonneg.mpr positive.le)
      _ = 12 := by field_simp [positive.ne']
  obtain ⟨b,hb,inside⟩:=Set.mem_iUnion₂.mp (cover unit)
  have restore : w • u=x-origin := by simp [u,smul_smul,positive.ne']
  have diff : (origin+w • b)-x=w • (b-u) := by rw [smul_sub,restore]; abel
  refine ⟨b,hb,?_⟩
  rw [dist_eq_norm,diff,norm_smul,Real.norm_eq_abs,abs_of_pos positive,←dist_eq_norm,dist_comm b u]
  exact mul_le_of_le_one_right positive.le (Metric.mem_ball.mp inside).le

/-- Determined by dimension alone, before the chart, mesh and labels. -/
def freshObserverCount (n : ℕ) : ℕ :=
  (fresh_cluster_tiles (X:=CriticalEmbedding.E n)).choose.card

private theorem fresh_observer_target (chart : OpenPartialHomeomorph M X₀)
    (center : X₀) (w : Pos₀)
    (outer : Metric.closedBall center (16*(w:ℝ)) ⊆ chart.target) :
    Metric.closedBall center (4*(freshObserverWidth w:ℝ)) ⊆ chart.target := by
  refine (Metric.closedBall_subset_closedBall ?_).trans outer
  change (4:ℝ)*(3*(w:ℝ)) ≤ 16*(w:ℝ)
  linarith only [w.property]

/-- A material center z is within the closed original bump and a
nonzero physical packet is within one more w of z. Its observer mask
is identically one on a neighborhood, including both boundaries. -/
theorem fresh_observer_plateau (chart : OpenPartialHomeomorph M X₀)
    (center z x : X₀) (w : Pos₀)
    (outer : Metric.closedBall center (16*(w:ℝ)) ⊆ chart.target)
    (live : dist z center ≤ 4*(w:ℝ)) (flight : dist x z ≤ (w:ℝ)) :
    x ∈ chart.target ∧
    (fun y => materialPhysicalBump chart center (freshObserverWidth w) (chart.symm y))
      =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
  have inside : x ∈ Metric.ball center (6*(w:ℝ)) := by
    rw [Metric.mem_ball]
    linarith only [dist_triangle x z center, live, flight, w.property]
  have target : Metric.ball center (6*(w:ℝ)) ⊆ chart.target := by
    intro y hy
    exact outer (Metric.mem_closedBall.mpr
      (by linarith only [Metric.mem_ball.mp hy, w.property]))
  refine ⟨target inside, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds inside] with y hy
  apply materialPhysicalBump_one _ _ _ (chart.map_target (target hy))
  rw [chart.right_inv (target hy)]
  change dist y center ≤ (2:ℝ)*(3*(w:ℝ))
  linarith only [Metric.mem_ball.mp hy]

/-- Enlarging the observer cut does not spend any extra jet powers.
This price is in the original, smaller, coarse scale w. -/
theorem fresh_observer_charge (J : ℕ) :
    ∃ B > (0:ℝ), ∀ (chart : OpenPartialHomeomorph M (CriticalEmbedding.E n))
      (center : CriticalEmbedding.E n) (w : Pos₀),
      Metric.closedBall center (16*(w:ℝ)) ⊆ chart.target →
      WeightedJetBound J w univ
        (materialChartPart chart (materialPhysicalBump chart center (freshObserverWidth w))) B := by
  obtain ⟨B, bp, pay⟩ := materialScaledBump_prices (n:=n) J
  refine ⟨B,bp,?_⟩
  intro chart center w outer
  rw [materialPhysicalBump_chart _ _ _ (fresh_observer_target chart center w outer)]
  refine ⟨bp.le,?_⟩
  intro k hk z hz
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.property.le
    (show (w:ℝ) ≤ (freshObserverWidth w:ℝ) from by
      change (w:ℝ) ≤ 3*(w:ℝ)
      linarith only [w.property]) k) (norm_nonneg _)).trans
    ((pay center (freshObserverWidth w)).2 k hk z hz)

/-- Transport the purchased overlap to the actual enlarged physical
bumps. Representatives are chosen separately in each owner chart,
and only used after proving they lie in that chart's target. -/
theorem fresh_observer_overlap [Fintype L] {I : Type*} [Fintype I]
    (charts : L → OpenPartialHomeomorph M X₀) (owner : I → L)
    (center : I → X₀) (w : Pos₀) (cap : ℕ)
    (outer : ∀ i, Metric.closedBall (center i) (16*(w:ℝ)) ⊆ (charts (owner i)).target)
    (paid : ∀ x : M, (Finset.univ.filter (fun i : I =>
      x ∈ tsupport (materialPhysicalBump (charts (owner i)) (center i) w))).card ≤ cap)
    (y : M) :
    (Finset.univ.filter (fun i : I =>
      y ∈ tsupport (materialPhysicalBump (charts (owner i)) (center i)
        (freshObserverWidth w)))).card ≤ (Fintype.card L * freshObserverCount n) * cap := by
  classical
  let net := (fresh_cluster_tiles (X:=X₀)).choose
  have cover := (fresh_cluster_tiles (X:=X₀)).choose_spec
  let pt (a : L × ↥net) := (charts a.1).symm (charts a.1 y + (w:ℝ) • a.2.val)
  let labels (a : L × ↥net) := Finset.univ.filter (fun i : I =>
    pt a ∈ tsupport (materialPhysicalBump (charts (owner i)) (center i) w))
  let kept := Finset.univ.biUnion labels
  have bound : kept.card ≤ (Fintype.card L * freshObserverCount n) * cap := by
    have h : kept.card ≤ (Finset.univ : Finset (L × ↥net)).card * cap := by
      apply Finset.card_biUnion_le_card_mul
      intro a _
      exact paid (pt a)
    simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_coe,net,
      freshObserverCount] using h
  refine (Finset.card_le_card ?_).trans bound
  intro i hi
  let e := charts (owner i)
  have touch := (Finset.mem_filter.mp hi).2
  obtain ⟨_, distIn⟩ := materialPhysicalBump_support_read e (center i)
    (freshObserverWidth w) (fresh_observer_target e (center i) w (outer i)) touch
  have nearCenter : dist (center i) (e y) ≤ 12*(w:ℝ) := by
    rw [dist_comm]
    change dist (e y) (center i) ≤ 4*(3*(w:ℝ)) at distIn
    linarith only [distIn]
  obtain ⟨b,hb,close⟩ := cover (e y) (center i) (w:ℝ) w.property nearCenter
  let a : L × ↥net := ⟨owner i, ⟨b,hb⟩⟩
  let z := e y + (w:ℝ) • b
  have target : z ∈ e.target := outer i (Metric.mem_closedBall.mpr
    (show dist z (center i) ≤ 16*(w:ℝ) by
      change dist z (center i) ≤ (w:ℝ) at close
      linarith only [close, w.property]))
  have one : materialPhysicalBump e (center i) w (pt a) = 1 := by
    apply materialPhysicalBump_one _ _ _ (e.map_target target)
    change dist (e (e.symm z)) (center i) ≤ 2*(w:ℝ)
    rw [e.right_inv target]
    change dist z (center i) ≤ (w:ℝ) at close
    linarith only [close,w.property]
  refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,?_⟩⟩
  apply subset_tsupport
  exact one.trans_ne one_ne_zero

/-- Sum the actual enlarged, masked readings in an arbitrary true
observing chart. There is no assumption comparing distances between
the observing chart and the bump owners' charts. -/
theorem fresh_observer_sum [Fintype L] {I V : Type*} [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (charts : L → OpenPartialHomeomorph M X₀) (owner : I → L)
    (center : I → X₀) (w : Pos₀) (cap : ℕ)
    (outer : ∀ i, Metric.closedBall (center i) (16*(w:ℝ)) ⊆ (charts (owner i)).target)
    (paid : ∀ x : M, (Finset.univ.filter (fun i : I =>
      x ∈ tsupport (materialPhysicalBump (charts (owner i)) (center i) w))).card ≤ cap)
    (ob : OpenPartialHomeomorph M X₀) (O : Set X₀) (inside : O ⊆ ob.target)
    (raw : I → X₀ → V) (J : ℕ) (fee : ℝ) (nn : 0 ≤ fee) :
    let cut := fun i => materialPhysicalBump (charts (owner i)) (center i) (freshObserverWidth w)
    let field := fun i x => cut i (ob.symm x) • raw i x
    (∀ i, ContDiffOn ℝ ∞ (field i) ob.target) →
    (∀ i x, x ∈ O → ob.symm x ∈ tsupport (cut i) →
      WeightedJetBound J w {x} (field i) fee) →
    WeightedJetBound J w O (fun x => ∑ i, field i x)
      (((Fintype.card L * freshObserverCount n * cap : ℕ) : ℝ)*fee) := by
  classical
  intro cut field smooth price
  have vanishes (i : I) (x) (hx : x ∈ O) (off : ob.symm x ∉ tsupport (cut i)) :
      field i =ᶠ[𝓝 x] 0 := by
    have outside : ∀ᶠ y in 𝓝 x, ob.symm y ∉ tsupport (cut i) :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds (inside hx))).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
    filter_upwards [outside] with y hy
    change cut i (ob.symm y) • raw i y = 0
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
  have each (i : I) : WeightedJetBound J w O (field i) fee := by
    refine ⟨nn,?_⟩
    intro p hp x hx
    by_cases hit : ob.symm x ∈ tsupport (cut i)
    · exact (price i x hx hit).2 p hp x (mem_singleton _)
    · have zero : iteratedFDeriv ℝ p (field i) x = 0 := by
        simpa only [iteratedFDeriv_zero,Pi.zero_apply] using
          ((vanishes i x hx hit).iteratedFDeriv ℝ p).eq_of_nhds
      rw [zero,norm_zero,mul_zero]
      exact nn
  apply weighted_jet_sum_overlap field ob.open_target smooth inside w J
    (Fintype.card L * freshObserverCount n * cap) each nn
  intro x hx
  refine (Finset.card_le_card ?_).trans (fresh_observer_overlap charts owner center w cap outer paid (ob.symm x))
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  by_contra off
  exact (notMem_tsupport_iff_eventuallyEq.mpr (vanishes i x hx off)) (Finset.mem_filter.mp hi).2

#print axioms fresh_observer_sum
#print axioms fresh_observer_plateau
#print axioms fresh_observer_charge
#print axioms fresh_observer_overlap
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
