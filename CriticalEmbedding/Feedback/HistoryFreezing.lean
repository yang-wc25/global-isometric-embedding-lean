import CriticalEmbedding.Feedback.FirstOrderPackets

/-! All retained Taylor coefficients of the angular history on the
same finite owner stencil. Only the constant term needs evenness. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal InnerProductSpace
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 260000

theorem floor_gaussian_first_moment (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : E n => Real.exp (-c*‖y‖^2) * ‖y‖) := by
  have total := (integrable_floor_gaussian n hc).add (floor_gaussian_second_moment n hc)
  apply total.mono'
    (by fun_prop : Continuous (fun y : E n => Real.exp (-c*‖y‖^2) * ‖y‖)).aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
    Pi.add_apply]
  have le : ‖y‖ ≤ 1+‖y‖^2 := by nlinarith [sq_nonneg (‖y‖-1)]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left le (Real.exp_pos (-c*‖y‖^2)).le

variable {n k : ℕ} {M «ι» P I : Type*} {S : Type}
  [Fintype «ι»] [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Pos" => {r:ℝ // 0<r}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1600000
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ} {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily

variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))


/-- There is one unused factor of d at positive orders. -/
theorem windowedOriginalTensor_first_price (j : ℕ) (a : I) (t : MeanIntensityField A)
    (coeff : G.Coefficients a t) (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (inside : tsupport χ ⊆ «D».domain)
    (weight : X → ℝ) (sw : ContDiff ℝ ∞ weight) (support : HasCompactSupport weight)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    let H := G.windowedOriginalTensor pol a t j χ
    ∃ fee ≥ (0:ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (r d v : Pos), (r:ℝ) = (d:ℝ) * h^par.β →
      (d:ℝ) = Real.sqrt (h^(blockExponent stage + 2*par.β)) →
      (v:ℝ) = Real.sqrt (h^(blockExponent stage)) →
        let S₀ := physicalLatticeSites (tsupport χ) compact r
        ForcingJet J v univ univ ((d:ℝ)⁻¹ • freezeDifference S₀ r d weight H) fee := by
  intro H
  let N := J+q+1
  let m := J+N+n+2
  obtain ⟨C,_,price⟩ := normalized_first_packet.{0} par J q high
  obtain ⟨sh,off,c,hc,F,nn,all⟩ :=
    G.exists_windowedOriginalTensor_mixed_rows pol a t coeff j m χ smooth compact inside
  let g := fun y : X => F*Real.exp (-c*‖y‖^2)
  have hg : Integrable g := (integrable_floor_gaussian n hc).const_mul F
  have moment : Integrable (fun y => g y * ‖y‖) := by
    simpa only [g,mul_assoc] using (floor_gaussian_first_moment n hc).const_mul F
  obtain ⟨P,rows⟩ := growingPrimary_cutoff_price weight support sw m
  have paid : WeightedJetBound m ⟨1,one_pos⟩ univ weight P := by
    refine ⟨P.2,?_⟩
    intro i hi x _
    have e := (rows 1 (by simp) univ).budget.2.2 i hi x (mem_univ _)
    simpa only [one_smul] using e
  let fee := (2:ℝ)^J * (P:ℝ) * firstPacketPrice n N C g +
    firstPacketPrice n N C (fun y => (2:ℝ)^m * (P:ℝ) * g y)
  refine ⟨max 0 fee, le_max_left _ _, ?_⟩
  intro h hp small r d v spacing physical coarse S₀
  exact (price g hg moment P h hp small r d v spacing physical coarse
    (tsupport χ) compact Cov H sh off
    all weight sw paid).increase (le_max_right 0 fee)

#print axioms windowedOriginalTensor_first_price

/-- A factor from either the intensity or its response suffices.
Only the pair of zero indices invokes the parity lemma. -/
theorem coefficient_freezing (b l : ℕ) (a : I) (t : MeanIntensityField A)
    (coeff : G.Coefficients a t) (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (inside : tsupport χ ⊆ «D».domain)
    (W : X → ℝ) (sw : ContDiff ℝ ∞ W) (support : HasCompactSupport W)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    let H := G.windowedOriginalTensor pol a t l χ
    ∃ fee ≥ (0:ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (r d v : Pos), (r:ℝ) = (d:ℝ) * h^par.β →
      (d:ℝ) = Real.sqrt (h^(blockExponent stage + 2*par.β)) →
      (v:ℝ) = Real.sqrt (h^(blockExponent stage)) →
        let S₀ := physicalLatticeSites (tsupport χ) compact r
        ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ • ((d:ℝ)^(b+l) •
          freezeDifference S₀ r d W H)) fee := by
  by_cases zero : b+l = 0
  · have first : b = 0 := by omega
    have next : l = 0 := by omega
    subst b
    subst l
    simpa only [Nat.add_zero, pow_zero, one_smul] using
      G.windowedOriginalTensor_freezing pol a t coeff χ smooth compact inside W sw support par J q high
  intro H
  obtain ⟨fee,nn,paid⟩ := G.windowedOriginalTensor_first_price pol l a t coeff χ
    smooth compact inside W sw support par J q high
  refine ⟨fee,nn,?_⟩
  intro h hp small r d v mesh fd fv S₀
  let k := b+l-1
  have exp : b+l=k+1 := by unfold k; omega
  have pos : 0 < (d:ℝ) := d.property
  have unit : (d:ℝ) ≤ 1 := by
    rw [fd]
    exact Real.sqrt_le_one.mpr (Real.rpow_le_one hp.le small
      (add_nonneg (blockExponent_pos stage).le (by have := par.beta_pos; positivity)))
  have scaled := ForcingJet.scale isOpen_univ (subset_univ _) ((d:ℝ)^k)
    (paid h hp small r d v mesh fd fv)
  have amount : ((d:ℝ)^2)⁻¹ * (d:ℝ)^(b+l) = (d:ℝ)^k * (d:ℝ)⁻¹ := by
    rw [exp,pow_succ]
    field_simp [pos.ne']
    exact pow_succ' (d:ℝ) k
  rw [smul_smul,amount,← smul_smul]
  apply scaled.increase
  rw [abs_of_pos (pow_pos pos _)]
  exact mul_le_of_le_one_left nn (pow_le_one₀ pos.le unit)

#print axioms coefficient_freezing

/-- Sum all retained sheets and all orders on the original triangular
index set. The field and the price do not change with the observation
point or with the direction of the tested derivative. -/
theorem history_freezing (p : ℕ) (hist : Fin (p+1) → MeanIntensityField A)
    (coeff : ∀ j a, G.Coefficients a (hist j))
    (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ «D».domain)
    (W : X → ℝ) (sw : ContDiff ℝ ∞ W) (support : HasCompactSupport W)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    let T := Σ j : Fin (p+1), Fin (p-j.val+1) × I
    let H := fun u : T => G.windowedOriginalTensor pol u.2.2 (hist u.1) u.2.1.val χ
    ∃ fee ≥ (0:ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (r d v : Pos), (r:ℝ) = (d:ℝ) * h^par.β →
      (d:ℝ) = Real.sqrt (h^(blockExponent stage + 2*par.β)) →
      (v:ℝ) = Real.sqrt (h^(blockExponent stage)) →
        let S₀ := physicalLatticeSites (tsupport χ) compact r
        let table := fun (F : T → X × X → Cov) z => ∑ u : T,
          (d:ℝ)^(u.1.val+u.2.1.val) • packetLattice S₀ r d (F u) z
        ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ •
          (fun z => W z • table H z - table (fun u => centreWeighted W (H u)) z)) fee := by
  classical
  intro T H
  have buy (u : T) :=
    G.coefficient_freezing pol u.1.val u.2.1.val u.2.2 (hist u.1) (coeff u.1 u.2.2)
      χ smooth compact inside W sw support par J q high
  choose fee nn paid using buy
  refine ⟨∑ u, fee u,Finset.sum_nonneg (fun u _ => nn u),?_⟩
  intro h hp small r d v mesh fd fv S₀ table
  let row := fun u : T => ((d:ℝ)^2)⁻¹ • ((d:ℝ)^(u.1.val+u.2.1.val) •
    freezeDifference S₀ r d W (H u))
  have bound := ForcingJet.sum isOpen_univ (subset_univ _) Finset.univ row fee
    (fun u _ => paid u h hp small r d v mesh fd fv)
  have eq :
      ((d:ℝ)^2)⁻¹ • (fun z => W z • table H z - table (fun u => centreWeighted W (H u)) z) =
      (fun z => ∑ u, row u z) := by
    funext z
    simp only [Pi.smul_apply,table, Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    simp only [row,freezeDifference,Pi.smul_apply,smul_sub]
    rw [smul_comm (W z) ((d:ℝ)^(u.1.val+u.2.1.val))]
  rw [eq]
  exact bound

#print axioms history_freezing

/-- The triangular history on the closed owner stencil. In the frozen
sum the auxiliary outer bump cancels exactly against the support condition. -/
theorem history_freezing_owner (p : ℕ) (hist : Fin (p+1) → MeanIntensityField A)
    (coeff : ∀ j a, G.Coefficients a (hist j))
    (c : X) (w : ℝ) (pos : 0 < w) (inside : closedBall c w ⊆ «D».domain)
    (W : X → ℝ) (sw : ContDiff ℝ ∞ W) (support : tsupport W ⊆ closedBall c (w/2))
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    let T := Σ j : Fin (p+1), Fin (p-j.val+1) × I
    let H := fun (χ : X → ℝ) (u : T) => G.windowedOriginalTensor pol u.2.2 (hist u.1) u.2.1.val χ
    let χ := ownerPacketWindow c w pos
    ∃ fee ≥ (0:ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (r d v : Pos), (r:ℝ) = (d:ℝ) * h^par.β →
      (d:ℝ) = Real.sqrt (h^(blockExponent stage + 2*par.β)) →
      (v:ℝ) = Real.sqrt (h^(blockExponent stage)) →
        let S₀ := physicalLatticeSites (closedBall c w) (isCompact_closedBall _ _) r
        let table := fun (f : X → ℝ) z => ∑ u : T,
          (d:ℝ)^(u.1.val+u.2.1.val) • packetLattice S₀ r d (H f u) z
        ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ •
          (fun z => W z • table χ z - table W z)) fee := by
  intro T H χ
  have region : tsupport (χ : X → ℝ) = closedBall c w := χ.tsupport_eq
  have compact : HasCompactSupport W :=
    (isCompact_closedBall c (w/2)).of_isClosed_subset (isClosed_tsupport W) support
  have erase (u : T) : centreWeighted W (H χ u) = H W u := by
    funext v
    by_cases zero : W v.1 = 0
    · simp only [centreWeighted,H,windowedOriginalTensor,zero,zero_smul]
    have member := support (subset_tsupport W zero)
    have one : χ v.1 = 1 :=
      χ.one_of_mem_closedBall (closedBall_subset_closedBall
        (show w/2 ≤ 3*w/4 by linarith) member)
    simp only [centreWeighted,H,windowedOriginalTensor,one,one_smul]
  obtain ⟨fee,nn,paid⟩ := G.history_freezing pol p hist coeff χ χ.contDiff χ.hasCompactSupport
    (region.subset.trans inside) W sw compact par J q high
  refine ⟨fee,nn,?_⟩
  intro h hp small r d v mesh fd fv S₀ table
  have same : physicalLatticeSites (tsupport (χ : X → ℝ)) χ.hasCompactSupport r = S₀ := by
    ext i
    simp only [S₀,mem_physicalLatticeSites,region]
  have out := paid h hp small r d v mesh fd fv
  let rows := fun (S : Finset (Fin n → ℤ)) (F : T → X × X → Cov) z =>
    ∑ u : T, (d:ℝ)^(u.1.val+u.2.1.val) • packetLattice S r d (F u) z
  let actual := physicalLatticeSites (tsupport (χ : X → ℝ)) χ.hasCompactSupport r
  change ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ •
    (fun z => W z • rows actual (H χ) z -
      rows actual (fun u => centreWeighted W (H χ u)) z)) fee at out
  rw [show actual = S₀ from same, show (fun u => centreWeighted W (H χ u)) = H W from funext erase] at out
  exact out

#print axioms history_freezing_owner

end SpatialGaussianFamily

#print axioms floor_gaussian_first_moment
end CriticalEmbedding.Endpoint
