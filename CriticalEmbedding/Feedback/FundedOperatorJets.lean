import CriticalEmbedding.Feedback.FundedFourthMotion

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedOperatorJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedOperatorJetsFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedOperatorJetsFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- The frozen difference vanishes at the observation. A single
strictly positive derivative order therefore suffices to price all
the terms of the product. The initial radius is kept on both factors. -/
theorem funded_moving_operator_jet {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set (E n)} {z : E n} (op : IsOpen U) (hit : z ∈ U)
    {A : E n → V →L[ℝ] W} (smooth : ContDiffOn ℝ ∞ A U)
    {f : E n → V} {w : {t : ℝ // 0 < t}} {C : ℝ} {k : ℕ}
    (field : ForcingJet (k+1) w U {z} f C) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧
      (w:ℝ)^(k+1) * ‖iteratedFDeriv ℝ (k+1) (fun y ↦ (A y - A z) (f y)) z‖ ≤
        (2:ℝ)^(k+1)*((w:ℝ)^i * ‖iteratedFDeriv ℝ i A z‖)*C := by
  let price := fun i : ℕ ↦ (w:ℝ)^i * ‖iteratedFDeriv ℝ i A z‖
  have nonempty : (Finset.Icc 1 (k+1)).Nonempty :=
    ⟨k+1,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  obtain ⟨i,hi,peak⟩ := Finset.exists_max_image (Finset.Icc 1 (k+1)) price nonempty
  have nn : 0 ≤ price i := mul_nonneg (pow_nonneg w.property.le _) (norm_nonneg _)
  let B := A - fun _ : E n ↦ A z
  have reg : ContDiffOn ℝ ∞ B U := smooth.sub contDiffOn_const
  have paid : ForcingJet (k+1) w U {z} B (price i) := by
    refine ⟨reg,reg.of_le (by simp),nn,?_⟩
    intro r hr y hy
    rw [mem_singleton_iff.mp hy]
    by_cases zero : r = 0
    · have vanish : B z = 0 := sub_self (A z)
      rw [zero,norm_iteratedFDeriv_zero,vanish,norm_zero,mul_zero]
      exact nn
    have localReg : ContDiffAt ℝ r A z := (smooth.contDiffAt (op.mem_nhds hit)).of_le (by simp)
    dsimp only [B]
    rw [iteratedFDeriv_sub_apply localReg (contDiffAt_const (c:=A z)),
      iteratedFDeriv_const_of_ne zero (A z),Pi.zero_apply,sub_zero]
    exact peak r (Finset.mem_Icc.mpr ⟨by omega,hr⟩)
  have bill := ForcingJet.bilinear op (singleton_subset_iff.mpr hit)
    (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) ContinuousLinearMap.norm_id_le paid field
  exact ⟨i,(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,
    bill.budget.2.2 (k+1) le_rfl z (mem_singleton _)⟩

/-- Exact scale transfer. The order left on the Gram earns an extra
factor of the ratio between the coarse and fine radii. -/
theorem funded_moving_operator_scale {h x b τ M a Q D : ℝ} (hp : 0 < h) (ha : 0 ≤ a)
    (A : ForcingSeedRate) (k i : ℕ)
    (bad : (M*h^(-(1/40:ℝ))*(h^x)^(-9/2:ℝ))/2 < a*((h^x)^k*Q))
    (paid : Real.sqrt (h^b)^(k+1)*Q ≤ (2:ℝ)^(k+1)*(Real.sqrt (h^b)^i*D)*
      ((2:ℝ)^(k+1)*A.value h (h^x) τ 1*A.value h (h^x) τ 1)) :
    let gain := (1/40:ℝ) - 2*(A.loss:ℝ)*τ + x/2 + (x-b/2)*((k:ℝ)+1-(i:ℝ))
    M*h^(-gain) < 2*a*((2:ℝ)^(k+1))^2*(A.coefficient:ℝ)^2*((h^x)^i*D) := by
  intro gain
  let w := Real.sqrt (h^b)
  let H := h^(-(A.loss:ℝ)*τ) * (h^x)^(-3/2:ℝ)
  let scale := (h^x)^k * w^i * H^2
  have dp : 0 < h^x := Real.rpow_pos_of_pos hp _
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have sp : 0 ≤ scale := mul_nonneg (mul_nonneg (pow_nonneg dp.le _)
    (pow_nonneg wp.le _)) (sq_nonneg _)
  have shift : h^(-(1/40:ℝ))*(h^x)^(-9/2:ℝ)*w^(k+1)*(h^x)^i =
      h^(-gain)*scale := by
    dsimp only [scale,w,H]
    rw [pow_two]
    simp only [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_add hp]
    congr 1
    dsimp only [gain]
    push_cast
    ring
  apply lt_of_not_ge
  intro low
  apply not_lt_of_ge (mul_le_mul_of_nonneg_right low sp)
  calc
    _ = (M*h^(-(1/40:ℝ))*(h^x)^(-9/2:ℝ))/2 * (2*w^(k+1)*(h^x)^i) := by
      rw [mul_assoc M,← shift]
      ring
    _ < a*((h^x)^k*Q) * (2*w^(k+1)*(h^x)^i) :=
      mul_lt_mul_of_pos_right bad (by positivity)
    _ = (w^(k+1)*Q) * (2*a*(h^x)^k*(h^x)^i) := by ring
    _ ≤ ((2:ℝ)^(k+1)*(w^i*D)*((2:ℝ)^(k+1)*A.value h (h^x) τ 1*A.value h (h^x) τ 1)) *
          (2*a*(h^x)^k*(h^x)^i) := mul_le_mul_of_nonneg_right paid (by positivity)
    _ = _ := by
      simp only [ForcingSeedRate.value,Nat.cast_one,mul_one,scale,H]
      ring

#print axioms funded_moving_operator_jet
#print axioms funded_moving_operator_scale

/-- The denominator uses only the stage grade and the posted quadratic
coefficient. Adding one avoids any positivity restriction on the seed. -/
def fundedOperatorJetDenominator (d : ℕ) (c : ℝ) : ℝ :=
  1 + 2*((d+3:ℕ):ℝ)*((2:ℝ)^(d+3))^2*c^2

def fundedOperatorJetFloor (d : ℕ) (c h x b : ℝ) (k i : ℕ) : ℝ :=
  h^(-((1/80:ℝ)+x/2+(x-b/2)*((k:ℝ)+1-(i:ℝ)))) / fundedOperatorJetDenominator d c

/-- A desired coefficient can be bought while retaining half of the
uniform amplitude gain and all of the radius gain. -/
def fundedOperatorJetLimit (d : ℕ) (c : ℝ) (target : ℝ≥0) : {t : ℝ // 0 < t} :=
  let K := (target:ℝ)*fundedOperatorJetDenominator d c
  ⟨fixedSourceThreshold (max 0 K) (1/160) 1,
    (fixedSourceThreshold_spec (le_max_left 0 K) (by norm_num : (0:ℝ) < 1/160) zero_lt_one).1⟩

theorem fundedOperatorJetLimit_spec (d : ℕ) (c : ℝ) (target : ℝ≥0)
    {h : ℝ} (hp : 0 < h) (cap : h ≤ (fundedOperatorJetLimit d c target:ℝ))
    (x b : ℝ) (k i : ℕ) :
    (target:ℝ)*h^(-((1/160:ℝ)+x/2+(x-b/2)*((k:ℝ)+1-(i:ℝ)))) ≤
      fundedOperatorJetFloor d c h x b k i := by
  let D := fundedOperatorJetDenominator d c
  have dp : 0 < D := by dsimp only [D,fundedOperatorJetDenominator]; positivity
  let g := (x-b/2)*((k:ℝ)+1-(i:ℝ))
  have price : (target:ℝ)*D*h^(1/160:ℝ) ≤ 1 := by
    have buy := fixedSourceThreshold_spec (le_max_left 0 ((target:ℝ)*D))
      (by norm_num : (0:ℝ) < 1/160) zero_lt_one
    have nn := mul_nonneg target.2 dp.le
    simpa only [one_mul,pow_one,mul_comm] using buy.2.2 h 1 hp cap
      zero_lt_one le_rfl 1 le_rfl ((target:ℝ)*D) nn (le_max_right _ _)
  unfold fundedOperatorJetFloor
  apply (le_div_iff₀ dp).mpr
  calc
    _ = ((target:ℝ)*D*h^(1/160:ℝ))*h^(-((1/80:ℝ)+x/2+g)) := by
      change (target:ℝ)*h^(-((1/160:ℝ)+x/2+g))*D = _
      rw [show -((1/160:ℝ)+x/2+g) = 1/160 + -((1/80:ℝ)+x/2+g) by ring,Real.rpow_add hp]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right price (Real.rpow_nonneg hp.le _)).trans_eq (one_mul _)

theorem funded_operator_jet_floor {h x b τ M t : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (unit : 1 ≤ M) (A : ForcingSeedRate) (loss : (A.loss:ℝ)*τ ≤ 1/160)
    (d k i : ℕ) (hk : k ≤ d+2) (nn : 0 ≤ t)
    (high : M*h^(-((1/40:ℝ) - 2*(A.loss:ℝ)*τ + x/2 + (x-b/2)*((k:ℝ)+1-(i:ℝ)))) <
      2*((d+3:ℕ):ℝ)*((2:ℝ)^(k+1))^2*(A.coefficient:ℝ)^2*((h^x)^i*t)) :
    fundedOperatorJetFloor d (A.coefficient:ℝ) h x b k i < (h^x)^i*t := by
  let D := fundedOperatorJetDenominator d (A.coefficient:ℝ)
  have dp : 0 < D := by dsimp only [D,fundedOperatorJetDenominator]; positivity
  have power : (2:ℝ)^(k+1) ≤ (2:ℝ)^(d+3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have bill : 2*((d+3:ℕ):ℝ)*((2:ℝ)^(k+1))^2*(A.coefficient:ℝ)^2 ≤ D := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) power 2) (by positivity)) (sq_nonneg _)).trans ?_
    exact le_add_of_nonneg_left zero_le_one
  unfold fundedOperatorJetFloor
  apply (div_lt_iff₀ dp).mpr
  rw [mul_comm _ D]
  refine lt_of_le_of_lt ?_ (high.trans_le
    (mul_le_mul_of_nonneg_right bill (mul_nonneg (pow_nonneg (Real.rpow_nonneg hp.le _) _) nn)))
  refine le_trans ?_ (le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) unit)
  apply Real.rpow_le_rpow_of_exponent_ge hp small
  linarith only [loss]

#print axioms fundedOperatorJetLimit_spec
#print axioms funded_operator_jet_floor

variable {idx J F M Room : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key idx n M
variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
  (basis : Module.Basis J ℝ F) (site : Site) (r m : ℕ)
  (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
  (chart : Room → idx) (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
  (means : Room → QuarticMeanField n M)
local notation "params" => pricedGridParameters (κ:=Key) (q:=q) j dual basis site.atlas
  (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m
  (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i)) cost

/-- There is no need to preselect the derivative index. It is forced
by the actual variable part, on the same chart and at the same point. -/
theorem funded_fourth_motion_jet
    (src : ∀ l, tsupport (part l) ⊆ (site.chart (chart l)).source)
    (mapped : ∀ l, (N l).support = site.chart (chart l) '' tsupport (part l))
    (unit : 1 ≤ (cost.meanMovement 2:ℝ))
    (P : QuarticMeanField n M)
    (quiet : ¬ FundedTotalVelocity site P r m ((params).β+(params).η) cost)
    (a : idx) (z : X) (hz : z ∈ site.obs a) (k : ℕ) :
    let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
    let L₂ := (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
    let A := fundedReturnOperator site chart part N a
    let f := chartTensorField (site.chart a) (fundedNegativeGram P).val
    k ≤ d+2 →
    L₂/2 < ((d+3:ℕ):ℝ) * (site.δ^k * ‖iteratedFDeriv ℝ (k+1)
      (fun y ↦ (A y - A z) (f y)) z‖) →
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧
      fundedOperatorJetFloor d ((cost.mean 0).coefficient:ℝ) site.amplitude
        site.exponent (blockExponent r) k i < site.δ^i * ‖iteratedFDeriv ℝ i A z‖ := by
  intro d L₂ A f hk high
  let e := site.chart a
  have hit : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have smooth : ContDiffOn ℝ ∞ A e.target := fun y hy ↦
    (fundedReturnOperator_smooth site chart part N src mapped a y hy).contDiffWithinAt
  have step : k+1 ≤ d+3 := by omega
  have raw := funded_negative_gram_jet site P r m cost ((params).β+(params).η)
    a z hz (k+1) step quiet
  obtain ⟨i,ip,ik,price⟩ := funded_moving_operator_jet e.open_target hit smooth raw
  have scale := funded_moving_operator_scale (h:=site.amplitude) (x:=site.exponent)
    (b:=blockExponent r) (τ:=(params).β+(params).η) (M:=(cost.meanMovement 2:ℝ))
    (a:=((d+3:ℕ):ℝ)) site.positive (Nat.cast_nonneg _) (cost.mean 0) k i high price
  have loss := funded_mean_loss (q:=q) j dual basis site r m inverse cost
  refine ⟨i,ip,ik,?_⟩
  exact funded_operator_jet_floor (x:=site.exponent) (b:=blockExponent r) site.positive
    site.small unit (cost.mean 0) loss d k i hk (norm_nonneg _) scale

/-- Actual non-kernel fourth failures force a positive-order jet of
the very same aggregate operator. The kernel alternative is unchanged. -/
theorem funded_fourth_operator_excess
    (src : ∀ l, tsupport (part l) ⊆ (site.chart (chart l)).source)
    (mapped : ∀ l, (N l).support = site.chart (chart l) '' tsupport (part l))
    (unit : 1 ≤ (cost.meanMovement 2:ℝ))
    (bad : FundedFourthMotion j dual basis site r m inverse cost chart part N means) :
    let name := (Fintype.equivFin Room).symm
    let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
    let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
    let K := fundedRoomResidual site part (fun l ↦ site.chart (chart l)) N (fundedNegativeGram P)
    (¬ FundedTotalVelocity site P r m ((params).β+(params).η) cost) →
    (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d+2, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧
      fundedOperatorJetFloor d ((cost.mean 0).coefficient:ℝ) site.amplitude
        site.exponent (blockExponent r) k i <
          site.δ^i * ‖iteratedFDeriv ℝ i (fundedReturnOperator site chart part N a) z‖) ∨
    (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d, ∃ u v : X,
      ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖) <
        site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖) := by
  intro name P d K quiet
  rcases bad quiet with ⟨a,z,hz,k,hk,high,_⟩ | kernel
  · exact Or.inl ⟨a,z,hz,k,hk,funded_fourth_motion_jet j dual basis site r m inverse cost
      chart part N src mapped unit P quiet a z hz k hk high⟩
  exact Or.inr kernel

#print axioms funded_fourth_motion_jet
#print axioms funded_fourth_operator_excess
end FundedOperatorJets
end CriticalEmbedding.Convergence
end
