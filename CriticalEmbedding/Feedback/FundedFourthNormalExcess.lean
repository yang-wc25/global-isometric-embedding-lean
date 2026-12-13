import CriticalEmbedding.Feedback.FundedFirstMotion

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedFourthNormalExcess
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedFourthNormalFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedFourthNormalFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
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
  (returned : Room → QuarticMeanField n M) {B : ℝ}
local notation "params" => pricedGridParameters (κ:=Key) (q:=q) j dual basis site.atlas
  (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m
  (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i)) cost

local notation "owner" => (fun l ↦ site.chart (chart l))
local notation "τ₀" => ((params).β + (params).η)
local notation "V₀" => (cost.mean 0).value site.amplitude site.δ τ₀ 1
local notation "A₀" => ((cost.mean 0).coefficient:ℝ)
local notation "G₄" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
local notation "count₄" => ((G₄+3:ℕ):ℝ)
local notation "fee₄" => ((cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ))

/-- The quadratic tangent cap pays every smaller order, including the
entire returned grade. No further reduction of the selected height is needed. -/
theorem fundedTangentLimit_antitone (r : ℕ) (L α : ℝ) (ha : 0 < α)
    {k d : ℕ} (le : k ≤ d) :
    (fundedTangentLimit r d L α ha : ℝ) ≤ (fundedTangentLimit r k L α ha : ℝ) := by
  have nn : 0 ≤ max L 1 := zero_le_one.trans (le_max_right _ _)
  have c : (2:ℝ)^(k+1) * max L 1 ≤ (2:ℝ)^(d+1) * max L 1 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ le)) nn
  have p : 0 < (2:ℝ)^(k+1)*max L 1 + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) nn) zero_lt_one
  have den := add_le_add c (le_refl (1:ℝ))
  have t : 0 ≤ α / 4 := div_nonneg ha.le (by norm_num)
  dsimp only [fundedTangentLimit,fixedSourceThreshold]
  exact min_le_min le_rfl (Real.rpow_le_rpow (div_nonneg t (p.le.trans den))
    (div_le_div_of_nonneg_left t p den) (inv_nonneg.mpr (half_pos (blockExponent_pos r)).le))

#print axioms fundedTangentLimit_antitone

/-- The zero-order input of the returned field costs one extra
factor of the width compared with the derivative allowance. -/
theorem funded_negative_gram_fixed_value {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : QuarticMeanField n M) (quiet : ¬ FundedTotalVelocity site P r m τ₀ cost)
    (a : idx) (z : X) (hz : z ∈ site.obs a) (L : ChartForm X →L[ℝ] Z) :
    let f := chartTensorField (site.chart a) (fundedNegativeGram P).val
    let W := count₄*‖L‖*(2:ℝ)^(G₄+3)*A₀*A₀
    count₄ * ‖L (f z)‖ ≤
      site.δ * ((W*site.amplitude^(1/80:ℝ)) * site.amplitude^(-(1/40:ℝ)) * site.δ^(-9/2:ℝ)) := by
  intro f W
  have h := site.positive
  have dp : 0 < site.δ := Real.rpow_pos_of_pos h _
  have d1 : site.δ ≤ 1 := Real.rpow_le_one h.le site.small site.exponent_nonneg
  have jet := funded_negative_gram_jet site P r m cost τ₀ a z hz (G₄+3) le_rfl quiet
  have quote : ‖f z‖ ≤ (2:ℝ)^(G₄+3)*V₀*V₀ := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      jet.budget.2.2 0 (Nat.zero_le _) z (mem_singleton _)
  have bound := (L.le_opNorm (f z)).trans (mul_le_mul_of_nonneg_left quote (norm_nonneg _))
  have loss := funded_mean_loss (q:=q) j dual basis site r m inverse cost
  have height : (site.amplitude^(-((cost.mean 0).loss:ℝ)*τ₀))^2 ≤
      site.amplitude^(1/80:ℝ)*site.amplitude^(-(1/40:ℝ)) := by
    rw [pow_two,← Real.rpow_add h,← Real.rpow_add h]
    apply Real.rpow_le_rpow_of_exponent_ge h site.small
    change ((cost.mean 0).loss:ℝ)*τ₀ ≤ 1/160 at loss
    linarith only [loss]
  have radius : (site.δ^(-3/2:ℝ))^2 ≤ site.δ * site.δ^(-9/2:ℝ) := by
    rw [pow_two,← Real.rpow_add dp,show site.δ * site.δ^(-9/2:ℝ) =
      site.δ^(1 + -9/2:ℝ) by rw [Real.rpow_add dp,Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_ge dp d1 (by norm_num)
  have Wn : 0 ≤ W := by dsimp only [W]; positivity
  let count := ((G₄+3:ℕ):ℝ)
  have countNN : 0 ≤ count := Nat.cast_nonneg _
  calc
    _ ≤ count * (‖L‖*((2:ℝ)^(G₄+3)*V₀*V₀)) := mul_le_mul_of_nonneg_left bound countNN
    _ = W * (site.amplitude^(-((cost.mean 0).loss:ℝ)*τ₀))^2 * (site.δ^(-3/2:ℝ))^2 := by
      simp only [count,W,ForcingSeedRate.value,Nat.cast_one,mul_one]
      ring
    _ ≤ W * (site.amplitude^(1/80:ℝ)*site.amplitude^(-(1/40:ℝ))) *
        (site.δ * site.δ^(-9/2:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left height Wn) radius (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- The returned field uses the same operator and projection as the
quadratic response. Convert the velocity obstruction to a normal jet at
the very same observer point with the same count factor. -/
theorem funded_fourth_normal_excess
    {order : ℕ} {L α : ℝ} {tol : {t : ℝ // 0 < t}}
    (band : FundedBandRows site.atlas (params) cost.buffered order L tol site)
    (low : (tol:ℝ) ≤ (cost.buffered.determinant 0:ℝ))
    (width : site.exponent = blockExponent r + 2*(params).β)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (covered : ∀ l, (N l).support ⊆ site.obs (chart l))
    (stress : ∀ l, (N l).stress = j)
    (frame : ∀ l, ∀ p ∈ (N l).domain, ‖(N l).frame p‖ ≤ 1)
    (inv : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (unit : 1 ≤ (cost.meanMovement 2:ℝ))
    (cap : site.amplitude ≤ (fundedFourthMotionLimit site.atlas j r m cost B:ℝ))
    (P : QuarticMeanField n M)
    (formula : FundedOwnerFormula site part owner N (fundedNegativeGram P) returned)
    (quiet : ¬ FundedTotalVelocity site P r m τ₀ cost)
    (a : idx) (z : X) (hz : z ∈ site.obs a)
    (ha : 0 < α) (lower : ∀ v, α * ‖v‖ ≤
      ‖fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z v‖)
    (enough : G₄ + 3 ≤ order)
    (entry : site.amplitude ≤ (fundedTangentLimit r (G₄+2) L α ha : ℝ)) :
    let A := fundedReturnOperator site chart part N a
    let f := chartTensorField (site.chart a) (fundedNegativeGram P).val
    let R := fun y ↦ (A y - A z) (f y)
    let T := fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z
    (∃ k ≤ G₄+2, fee₄/2 < count₄ * (site.δ^k * ‖iteratedFDeriv ℝ (k+1) R z‖)) →
    ∃ i ≤ G₄+2, fee₄/2 < count₄ * (site.δ^i * ‖iteratedFDeriv ℝ (i+1) R z‖) ∧
      fee₄/4 < count₄ * (site.δ^i * ‖(firstJetNormal T).starProjection.compContinuousMultilinearMap
        (iteratedFDeriv ℝ (i+1) R z)‖) := by
  intro A f R T bad
  let U := (1/2:ℝ)*B*‖integerFeedbackStressRead j‖*(fundedReturnOverlap site.atlas)^2
  let W := count₄*‖A z‖*(2:ℝ)^(G₄+3)*A₀*A₀
  let W₀ := count₄*U*(2:ℝ)^(G₄+3)*A₀*A₀
  have bound : ‖A z‖ ≤ U :=
    fundedReturnOperator_bound site chart part N j B src mapped covered stress frame inv a z hz
  have le : W ≤ W₀ := by
    dsimp only [W,W₀]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
        (by positivity)) (cost.mean 0).coefficient.2) (cost.mean 0).coefficient.2
  have paid : 2*W*site.amplitude^(1/80:ℝ) ≤ (cost.meanMovement 2:ℝ) := by
    have price := fixedSourceThreshold_spec (le_max_left 0 (2*W₀))
      (by norm_num : (0:ℝ) < 1/80) zero_lt_one
    have nn : 0 ≤ 2*W := by dsimp only [W]; positivity
    have limit : 2*W ≤ max 0 (2*W₀) :=
      (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_right _ _)
    refine le_trans ?_ unit
    simpa only [one_mul,pow_one,mul_comm] using
      price.2.2 site.amplitude 1 site.positive cap zero_lt_one le_rfl 1 le_rfl (2*W) nn limit
  have hp := site.positive
  have dp : 0 < site.δ := Real.rpow_pos_of_pos hp _
  have cp : 0 < count₄ := by positivity
  have fn : 0 ≤ fee₄ :=
    mul_nonneg (mul_nonneg (cost.meanMovement 2).2 (Real.rpow_nonneg hp.le _)) (Real.rpow_nonneg dp.le _)
  let H := fee₄ / 2 / count₄
  have hn : 0 ≤ H := by dsimp only [H]; exact div_nonneg (div_nonneg fn (by norm_num)) cp.le
  have limit : W*site.amplitude^(1/80:ℝ) ≤ (cost.meanMovement 2:ℝ)/2 := by linarith only [paid]
  have allowed : W*site.amplitude^(1/80:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ) ≤ fee₄/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right limit
      (Real.rpow_nonneg hp.le (-(1/40:ℝ)))) (Real.rpow_nonneg dp.le (-9/2:ℝ))).trans_eq (by ring)
  have val : ‖A z (f z)‖ ≤ site.δ * (2*H) := by
    have frozen := funded_negative_gram_fixed_value (q:=q) j dual basis site r m inverse cost
      P quiet a z hz (A z)
    have first : ‖A z (f z)‖ ≤ site.δ * H := by
      dsimp only [H]
      rw [← mul_div_assoc]
      exact (le_div_iff₀' cp).mpr (frozen.trans (mul_le_mul_of_nonneg_left allowed dp.le))
    exact first.trans (mul_le_mul_of_nonneg_left (show H ≤ 2*H by linarith only [hn]) dp.le)
  have fixed (i : ℕ) (hi : i ≤ G₄+2) : site.δ^i * ‖iteratedFDeriv ℝ (i+1) (A z ∘ f) z‖ ≤ H :=
    (le_div_iff₀' cp).mpr ((funded_negative_gram_fixed_velocity (q:=q) site P r m cost j dual basis
      inverse quiet width a z hz i hi (A z)).trans allowed)
  have hit : z ∈ (site.chart a).target := nativeOuterCutoff_support_in_chart
    (site.atlas.supportCutoff a) _ _ hz
  have he : site.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have reg : ContDiffAt ℝ ∞ f z := (fundedNegativeGram_smooth P he).contDiffAt
    ((site.chart a).open_target.mem_nhds hit)
  have wide : site.δ ≤ Real.sqrt (site.amplitude^(blockExponent r)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp site.small
    linarith only [width,(params).beta_pos,site.exponent_nonneg]
  obtain ⟨k,hk,high⟩ := bad
  obtain ⟨i,hi,_,large,normal⟩ := fundedReturnOperator_first_normal site chart part N
    band low formula src mapped a z hz ha lower (m:=G₄+2) enough entry dp wide hn reg
    val fixed ⟨k,hk,(div_lt_iff₀' cp).mpr high⟩
  refine ⟨i,hi,(div_lt_iff₀' cp).mp large,(div_lt_iff₀' cp).mp ?_⟩
  exact lt_of_eq_of_lt (by dsimp only [H]; ring : fee₄/4/count₄ = H/2) normal

#print axioms funded_negative_gram_fixed_value
#print axioms funded_fourth_normal_excess
end FundedFourthNormalExcess
end CriticalEmbedding.Convergence
end
