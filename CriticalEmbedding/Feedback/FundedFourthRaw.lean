import CriticalEmbedding.Feedback.FundedAggregateMean

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedRawGram
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedRawGramFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedRawGramFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
open scoped InnerProductSpace
variable {idx J F M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key idx n M

private def fundedGramPair {n : ℕ} :
    (E n →L[ℝ] E (criticalDim n)) →L[ℝ] (E n →L[ℝ] E (criticalDim n)) →L[ℝ] ChartForm (E n) :=
  (LinearMap.mk₂ ℝ (fun (A B : E n →L[ℝ] E (criticalDim n)) ↦
    (innerSL ℝ (E := E (criticalDim n))).bilinearComp A B)
    (by intro A B «D»; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,inner_add_left])
    (by intro r A B; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,real_inner_smul_left])
    (by intro A B «D»; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,inner_add_right])
    (by intro r A B; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,real_inner_smul_right])).toContinuousBilinearMap

private theorem fundedGramPair_norm : ‖fundedGramPair (n:=n)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro B
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖inner ℝ (A u) (B v)‖ ≤ 1*‖A‖*‖B‖*‖u‖*‖v‖
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (A.le_opNorm _) (B.le_opNorm _)
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

variable (site : Site) (P : QuarticMeanField n M)
  (r m : ℕ) (cost : NativeGridSeedCosts)
local notation "w₀" => Real.sqrt (site.amplitude^(blockExponent r))
local notation "G₀" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
local notation "G₄" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
/-- The entire negative Gram is controlled at the coarse radius up to
the last fourth velocity order. -/
theorem funded_negative_gram_jet (τ : ℝ) (a : idx) (z : X) (hz : z ∈ site.obs a)
    (k : ℕ) (hk : k ≤ G₄+3)
    (quiet : ¬ FundedTotalVelocity site P r m τ cost) :
    let e := site.chart a
    let V := (cost.mean 0).value site.amplitude site.δ τ 1
    let w : {t : ℝ // 0 < t} := ⟨w₀,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ForcingJet k w e.target {z} (chartTensorField e (fundedNegativeGram P).val)
      ((2:ℝ)^k*V*V) := by
  intro e V w
  have levels : G₄+3 ≤ G₀+2 := by
    obtain ⟨zero,_,two⟩ := quarticFeedbackBase_values m (nativeGridFeedbackDepth n r)
    rw [zero,two]
    omega
  have hit : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have op := e.open_target
  have seen := singleton_subset_iff.mpr hit
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  let f := P.field ∘ (e.symm : X → M)
  have reg : ContDiffOn ℝ ∞ f e.target :=
    (P.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have nn : 0 ≤ V := (cost.mean 0).value_nonneg site.positive.le (Real.rpow_nonneg site.positive.le _) τ 1
  have paid : ForcingJet k w e.target {z} (fderiv ℝ f) V := by
    apply ForcingJet.derivative op reg nn
    intro t ht y hy
    rw [mem_singleton_iff.mp hy]
    exact le_of_not_gt fun high ↦ quiet ⟨a,z,hz,t,ht.trans (hk.trans levels),high⟩
  have gram := ForcingJet.neg op seen
    (ForcingJet.bilinear op seen fundedGramPair fundedGramPair_norm paid paid)
  apply ForcingJet.congr op seen gram
  intro y hy
  ext u v
  exact fundedNegativeGram_component P he u v y hy

/-- The orders in a product add up to k. The exponent gain is paid
once for their sum, even in the two endpoint Leibniz terms. -/
private theorem funded_raw_order {h b x τ t : ℝ} (hp : 0 < h)
    (A : ForcingSeedRate) (k : ℕ)
    (paid : Real.sqrt (h^b)^k * t ≤ (2:ℝ)^k*A.value h (h^x) τ 1*A.value h (h^x) τ 1) :
    (h^x)^k * t ≤ (2:ℝ)^k*(A.coefficient:ℝ)*(A.coefficient:ℝ)*
      h^((x-b/2)*(k:ℝ)-2*(A.loss:ℝ)*τ-3*x) := by
  let y := (x-b/2)*(k:ℝ)
  have scale : (h^x)^k = h^y * Real.sqrt (h^b)^k := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 1
    dsimp only [y]
    ring
  rw [scale,mul_assoc]
  refine (mul_le_mul_of_nonneg_left paid (Real.rpow_nonneg hp.le y)).trans_eq ?_
  simp only [ForcingSeedRate.value,Nat.cast_one,mul_one,← Real.rpow_mul hp.le]
  rw [show (x-b/2)*(k:ℝ)-2*(A.loss:ℝ)*τ-3*x =
    y+(-(A.loss:ℝ)*τ+x*(-3/2))+(-(A.loss:ℝ)*τ+x*(-3/2)) by dsimp only [y]; ring]
  simp only [Real.rpow_add hp]
  ring

variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
  (basis : Module.Basis J ℝ F) (inverse : Fin 3 → MixedInverseRates)
local notation "params" => pricedGridParameters (κ:=Key) (q:=q) j dual basis site.atlas
  (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m
  (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i)) cost
local notation "τ₀" => ((params).β+(params).η)
local notation "V₀" => (cost.mean 0).value site.amplitude site.δ τ₀ 1
local notation "quiet₀" => (¬ FundedTotalVelocity site P r m τ₀ cost)
local notation "A₀" => ((cost.mean 0).coefficient:ℝ)

/-- The full tensor jet already meets the original fourth error fee at
high orders. The conclusion concerns the input before applying any
variable projector, room mask or change of coordinates. -/
theorem funded_negative_gram_high (paid : fundedFourthBudget (n:=n) r m cost)
    (quiet : quiet₀) (a : idx) (z : X) (hz : z ∈ site.obs a)
    (k : ℕ) (hk : k ≤ G₄)
    (high : 11/80+3*site.exponent ≤ (site.exponent-blockExponent r/2)*(k:ℝ)) :
    site.δ^k * ‖iteratedFDeriv ℝ k
      (chartTensorField (site.chart a) (fundedNegativeGram P).val) z‖ ≤
      (cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ) := by
  have jet := funded_negative_gram_jet site P r m cost τ₀ a z hz k (by omega) quiet
  have coarse := jet.budget.2.2 k le_rfl z (mem_singleton _)
  have exactPrice := funded_raw_order (b:=blockExponent r) (x:=site.exponent) (τ:=τ₀)
    site.positive (cost.mean 0) k coarse
  have loss := funded_mean_loss (q:=q) j dual basis site r m inverse cost
  have power : (2:ℝ)^k ≤ (2:ℝ)^G₄ := pow_le_pow_right₀ (by norm_num) hk
  have reserve : (2:ℝ)^k*A₀*A₀ ≤ (cost.meanError 2:ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right power (cost.mean 0).coefficient.2)
      (cost.mean 0).coefficient.2).trans paid
  apply exactPrice.trans
  refine mul_le_mul reserve ?_ (Real.rpow_nonneg site.positive.le _) (cost.meanError 2).2
  apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
  change ((cost.mean 0).loss:ℝ)*τ₀ ≤ 1/160 at loss
  linarith only [loss,high]

/-- A single fixed linear map of the raw Gram is cheaper than the
fourth velocity scale at every order, including zero. The displayed
allowance is for the entire finite sum of d+3 derivative prices. -/
theorem funded_negative_gram_fixed_velocity {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (quiet : quiet₀) (width : site.exponent = blockExponent r + 2*(params).β)
    (a : idx) (z : X) (hz : z ∈ site.obs a)
    (k : ℕ) (hk : k ≤ G₄+2) (L : ChartForm X →L[ℝ] Z) :
    let f := chartTensorField (site.chart a) (fundedNegativeGram P).val
    let W := ((G₄+3:ℕ):ℝ)*‖L‖*(2:ℝ)^(G₄+3)*A₀*A₀
    ((G₄+3:ℕ):ℝ) * (site.δ^k * ‖iteratedFDeriv ℝ (k+1) (L ∘ f) z‖) ≤
      (W*site.amplitude^(1/80:ℝ)) * site.amplitude^(-(1/40:ℝ)) * site.δ^(-9/2:ℝ) := by
  intro f W
  have step : k+1 ≤ G₄+3 := by omega
  have jet := funded_negative_gram_jet site P r m cost τ₀ a z hz (k+1) step quiet
  have hit : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have lin := ForcingJet.linear (site.chart a).open_target (singleton_subset_iff.mpr hit) L jet
  have h := site.positive
  have dp : 0 < site.δ := Real.rpow_pos_of_pos h _
  have d1 : site.δ ≤ 1 := Real.rpow_le_one h.le site.small site.exponent_nonneg
  have coarse : site.δ ≤ w₀ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul h.le]
    apply Real.rpow_le_rpow_of_exponent_ge h site.small
    linarith only [width,(params).beta_pos,site.exponent_nonneg]
  let t := ‖iteratedFDeriv ℝ (k+1) (L ∘ f) z‖
  have bound : site.δ^(k+1)*t ≤ ‖L‖*((2:ℝ)^(G₄+3)*V₀*V₀) := by
    have smaller := pow_le_pow_left₀ dp.le coarse (k+1)
    have nn : 0 ≤ V₀ := (cost.mean 0).value_nonneg h.le dp.le _ _
    have power : (2:ℝ)^(k+1) ≤ (2:ℝ)^(G₄+3) := pow_le_pow_right₀ (by norm_num) step
    exact (mul_le_mul_of_nonneg_right smaller (norm_nonneg _)).trans
      ((lin.budget.2.2 (k+1) le_rfl z (mem_singleton _)).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right power nn) nn) (norm_nonneg _)))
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
  refine le_of_mul_le_mul_left ?_ dp
  calc
    _ = count * (site.δ^(k+1)*t) := by dsimp only [count,t]; rw [pow_succ]; ring
    _ ≤ count * (‖L‖*((2:ℝ)^(G₄+3)*V₀*V₀)) := mul_le_mul_of_nonneg_left bound countNN
    _ = W * (site.amplitude^(-((cost.mean 0).loss:ℝ)*τ₀))^2 * (site.δ^(-3/2:ℝ))^2 := by
      simp only [count,W,ForcingSeedRate.value,Nat.cast_one,mul_one]
      ring
    _ ≤ W * (site.amplitude^(1/80:ℝ)*site.amplitude^(-(1/40:ℝ))) *
        (site.δ * site.δ^(-9/2:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left height Wn) radius (sq_nonneg _) (by positivity)
    _ = _ := by ring

local notation "count₄" => ((G₄+3:ℕ):ℝ)
local notation "fee₄" => ((cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ))

/-- The operator is frozen at the same observation as the derivative.
Failure either costs more than half the velocity fee on the moving
coefficient, or the explicit quote for the frozen map is too small. -/
theorem funded_fourth_velocity_split
    (quiet : quiet₀) (width : site.exponent = blockExponent r + 2*(params).β)
    (a : idx) (z : X) (hz : z ∈ site.obs a)
    (k : ℕ) (hk : k ≤ G₄+2) (Q : QuarticMeanField n M)
    (A : X → ChartForm X →L[ℝ] Y) :
    let e := site.chart a
    let f := chartTensorField e (fundedNegativeGram P).val
    let g := Q.field ∘ (e.symm : X → M)
    let W := count₄*‖A z‖*(2:ℝ)^(G₄+3)*A₀*A₀
    g =ᶠ[𝓝 z] (fun y ↦ A y (f y)) →
    fee₄ < count₄ * (site.δ^k * ‖iteratedFDeriv ℝ (k+1) g z‖) →
    (cost.meanMovement 2:ℝ) < 2*W*site.amplitude^(1/80:ℝ) ∨
      fee₄/2 < count₄ * (site.δ^k *
        ‖iteratedFDeriv ℝ (k+1) (fun y ↦ (A y - A z) (f y)) z‖) := by
  intro e f g W same big
  apply or_iff_not_imp_left.mpr
  intro small
  have paid := funded_negative_gram_fixed_velocity (q:=q) site P r m cost j dual basis
    inverse quiet width a z hz k hk (A z)
  have hp := site.positive
  have dp : 0 < site.δ := Real.rpow_pos_of_pos hp _
  have limit : W*site.amplitude^(1/80:ℝ) ≤ (cost.meanMovement 2:ℝ)/2 := by
    linarith only [le_of_not_gt small]
  have low : count₄ * (site.δ^k * ‖iteratedFDeriv ℝ (k+1) (A z ∘ f) z‖) ≤ fee₄/2 := by
    refine paid.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right limit (Real.rpow_nonneg hp.le _))
        (Real.rpow_nonneg dp.le _)).trans_eq ?_)
    ring
  have hit : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have sg : ContDiffAt ℝ (k+1 : ℕ) g z :=
    (((Q.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).contDiffAt
      (e.open_target.mem_nhds hit)).of_le (by simp)
  have sf : ContDiffAt ℝ (k+1 : ℕ) (A z ∘ f) z :=
    (((A z).contDiff.comp_contDiffOn (fundedNegativeGram_smooth P he)).contDiffAt
      (e.open_target.mem_nhds hit)).of_le (by simp)
  have diff : (fun y ↦ (A y - A z) (f y)) =ᶠ[𝓝 z] g - (A z ∘ f) := by
    filter_upwards [same] with y hy
    change A y (f y) - A z (f y) = g y - A z (f y)
    rw [hy]
  rw [(diff.iteratedFDeriv ℝ (k+1)).eq_of_nhds,iteratedFDeriv_sub_apply sg sf]
  let U := iteratedFDeriv ℝ (k+1) g z
  let V := iteratedFDeriv ℝ (k+1) (A z ∘ f) z
  have triangle : ‖U‖ ≤ ‖U-V‖+‖V‖ := by
    simpa only [sub_add_cancel] using norm_add_le (U-V) V
  have nn : 0 ≤ count₄ := Nat.cast_nonneg _
  have cmp := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left triangle (pow_nonneg dp.le k)) nn
  dsimp only [U,V] at cmp
  linarith only [cmp,low,big]

/-- At the first derivative the moving price is precisely the derivative
of the coefficient applied to the value of the negative Gram. -/
theorem funded_fourth_velocity_zero
    (quiet : quiet₀) (width : site.exponent = blockExponent r + 2*(params).β)
    (a : idx) (z : X) (hz : z ∈ site.obs a)
    (Q : QuarticMeanField n M) (A : X → ChartForm X →L[ℝ] Y)
    (reg : DifferentiableAt ℝ A z) :
    let e := site.chart a
    let f := chartTensorField e (fundedNegativeGram P).val
    let g := Q.field ∘ (e.symm : X → M)
    let W := count₄*‖A z‖*(2:ℝ)^(G₄+3)*A₀*A₀
    g =ᶠ[𝓝 z] (fun y ↦ A y (f y)) →
    fee₄ < count₄ * ‖fderiv ℝ g z‖ →
    (cost.meanMovement 2:ℝ) < 2*W*site.amplitude^(1/80:ℝ) ∨
      fee₄/2 < count₄ * ‖(fderiv ℝ A z).flip (f z)‖ := by
  intro e f g W same big
  have bad := funded_fourth_velocity_split (q:=q) site P r m cost j dual basis inverse quiet
    width a z hz 0 (Nat.zero_le _) Q A same
  have over : fee₄ < count₄ * (site.δ^0 * ‖iteratedFDeriv ℝ (0+1) g z‖) := by
    rw [pow_zero,one_mul,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero]
    exact big
  rcases bad over with first | more
  · exact Or.inl first
  right
  rw [pow_zero,one_mul,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at more
  have hit : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have df : DifferentiableAt ℝ f z := ((fundedNegativeGram_smooth P he).contDiffAt
    (e.open_target.mem_nhds hit)).differentiableAt (by simp)
  have eq : fderiv ℝ (fun y ↦ (A y - A z) (f y)) z = (fderiv ℝ A z).flip (f z) := by
    have diff := reg.sub (differentiableAt_const (A z))
    have sub : fderiv ℝ (fun y ↦ A y - A z) z = fderiv ℝ A z := by
      rw [fderiv_sub_const]
    apply ContinuousLinearMap.ext
    intro u
    have test := congrArg (fun T : X →L[ℝ] Y ↦ T u) (fderiv_clm_apply diff df)
    change fderiv ℝ (fun y ↦ (A y - A z) (f y)) z u =
      (A z - A z) (fderiv ℝ f z u) + fderiv ℝ (fun y ↦ A y - A z) z u (f z) at test
    rw [sub_self,ContinuousLinearMap.zero_apply,zero_add,sub] at test
    exact test
  rw [eq] at more
  exact more

#print axioms funded_negative_gram_jet
#print axioms funded_negative_gram_high
#print axioms funded_negative_gram_fixed_velocity
#print axioms funded_fourth_velocity_split
#print axioms funded_fourth_velocity_zero
end FundedRawGram
end CriticalEmbedding.Convergence
end
