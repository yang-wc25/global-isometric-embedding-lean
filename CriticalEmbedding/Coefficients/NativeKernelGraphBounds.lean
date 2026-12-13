import CriticalEmbedding.Foundations.Phase1.KernelAtlas
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set Function Filter GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

section QuantitativeKernelGraph

set_option maxHeartbeats 1100000

variable {X₀ S₀ W₀ Y₀ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
  [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [FiniteDimensional ℝ Y₀]

/-- The inverse estimate uses the genuine finite-dimensional operator.
It also applies to the zero space. -/
theorem near_identity_equiv_with_inverse_bound (a : Y₀ →L[ℝ] Y₀)
    («near» : ‖a - ContinuousLinearMap.id ℝ Y₀‖ ≤ (1:ℝ)/2) :
    ∃ q : Y₀ ≃L[ℝ] Y₀, q.toContinuousLinearMap = a ∧
      ‖q.symm.toContinuousLinearMap‖ ≤ 2 := by
  have lower (v : Y₀) : ‖v‖ ≤ 2 * ‖a v‖ := by
    have split : v = a v - (a - ContinuousLinearMap.id ℝ Y₀) v := by simp
    have bound : ‖v‖ ≤ ‖a v‖ + ((1:ℝ)/2) * ‖v‖ := by
      calc
        ‖v‖ = ‖a v - (a - ContinuousLinearMap.id ℝ Y₀) v‖ := congrArg norm split
        _ ≤ ‖a v‖ + ‖(a - ContinuousLinearMap.id ℝ Y₀) v‖ := norm_sub_le _ _
        _ ≤ ‖a v‖ + ((1:ℝ)/2) * ‖v‖ := add_le_add_right
          (((a - ContinuousLinearMap.id ℝ Y₀).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right «near» (norm_nonneg v))) _
    linarith
  have injective : Injective a := by
    intro u v same
    have zero : a (u-v) = 0 := by rw [map_sub,same,sub_self]
    have bound := lower (u-v)
    rw [zero,norm_zero,mul_zero] at bound
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))
  let q := (LinearEquiv.ofBijective a.toLinearMap
    ⟨injective,LinearMap.surjective_of_injective injective⟩).toContinuousLinearEquiv
  refine ⟨q,rfl,?_⟩
  apply q.symm.toContinuousLinearMap.opNorm_le_bound (by norm_num)
  intro v
  have same : a (q.symm v) = v := q.apply_symm_apply v
  change ‖q.symm v‖ ≤ 2 * ‖v‖
  simpa only [same] using lower (q.symm v)

/-- The numerical row radius uses the actual inverse on the center
kernel complement. It is fixed before any spatial ball is tested. -/
def nativeKernelRowCost (b₀ : S₀ →L[ℝ] W₀) (onto : Surjective b₀) : ℝ :=
  1 + ‖(supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap‖

theorem nativeKernelRowCost_pos (b₀ : S₀ →L[ℝ] W₀) (onto : Surjective b₀) :
    0 < nativeKernelRowCost b₀ onto := by
  unfold nativeKernelRowCost
  positivity

/-- Any already paid right inverse bounds the same orthogonal
complement inverse. The projection is the original center projection. -/
theorem kernel_complement_inverse_eq_projection_rightInverse
    (b₀ : S₀ →L[ℝ] W₀) (onto : Surjective b₀) (R₀ : W₀ →L[ℝ] S₀)
    (right : RightInverse R₀ b₀) :
    (supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap =
      b₀.kerᗮ.orthogonalProjectionOnto.comp R₀ := by
  apply ContinuousLinearMap.ext
  intro w
  change (supportedRankKernelComplementEquiv b₀ onto).symm w = b₀.kerᗮ.orthogonalProjectionOnto (R₀ w)
  apply (supportedRankKernelComplementEquiv b₀ onto).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change w = b₀ (b₀.kerᗮ.orthogonalProjectionOnto (R₀ w))
  rw [b₀.ker.orthogonalProjectionOnto_orthogonal]
  change w = b₀ (R₀ w - b₀.ker.starProjection (R₀ w))
  have killed : b₀ (b₀.ker.starProjection (R₀ w)) = 0 :=
    (b₀.ker.orthogonalProjectionOnto (R₀ w)).property
  rw [map_sub,killed,sub_zero]
  exact (right w).symm

theorem nativeKernelRowCost_le_of_rightInverse
    (b₀ : S₀ →L[ℝ] W₀) (onto : Surjective b₀) (R₀ : W₀ →L[ℝ] S₀)
    (right : RightInverse R₀ b₀) {K₀ : ℝ} (price : ‖R₀‖ ≤ K₀) :
    nativeKernelRowCost b₀ onto ≤ 1 + K₀ := by
  have invPrice :
      ‖(supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap‖ ≤ ‖R₀‖ := by
    rw [kernel_complement_inverse_eq_projection_rightInverse b₀ onto R₀ right]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    exact (b₀.kerᗮ.norm_orthogonalProjectionOnto_apply_le (R₀ w)).trans (R₀.le_opNorm w)
  exact add_le_add_right (invPrice.trans price) 1

/-- The actual left and right blocks have the same center inverse fee;
the product-coordinate norm introduces no extra dimension factor. -/
theorem kernel_blocks_norm_le (b₀ : S₀ →L[ℝ] W₀) (onto : Surjective b₀)
    (c₀ : S₀ →L[ℝ] W₀) :
    ‖supportedKernelLeftBlock (supportedRankKernelChartOperator b₀ onto c₀)‖ ≤
        ‖(supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap‖ * ‖c₀‖ ∧
      ‖supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀)‖ ≤
        ‖(supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap‖ * ‖c₀‖ := by
  let q := (supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖q (c₀ ((u:S₀)+0))‖ ≤ (‖q‖*‖c₀‖)*‖u‖
    rw [add_zero]
    calc
      _ ≤ ‖q‖ * ‖c₀ (u:S₀)‖ := q.le_opNorm _
      _ ≤ ‖q‖ * (‖c₀‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (c₀.le_opNorm (u:S₀)) (norm_nonneg q)
      _ = _ := by ring
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖q (c₀ (0+(u:S₀)))‖ ≤ (‖q‖*‖c₀‖)*‖u‖
    rw [zero_add]
    calc
      _ ≤ ‖q‖ * ‖c₀ (u:S₀)‖ := q.le_opNorm _
      _ ≤ ‖q‖ * (‖c₀‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (c₀.le_opNorm (u:S₀)) (norm_nonneg q)
      _ = _ := by ring

/-- A numerical ball of rows pays both the actual invertible right
block and the norm of the original kernel parametrization. -/
theorem kernel_parametrization_normalized_of_row
    (b₀ : S₀ →L[ℝ] W₀) (onto : Surjective b₀) (c₀ : S₀ →L[ℝ] W₀)
    («near» : nativeKernelRowCost b₀ onto * ‖c₀-b₀‖ < (1:ℝ)/4) :
    (supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀)).IsInvertible ∧
      ‖supportedKernelParametrization b₀ onto c₀‖ ≤ 2 := by
  let q := (supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap
  have fee : ‖q‖ ≤ nativeKernelRowCost b₀ onto := by
    change ‖q‖ ≤ 1+‖q‖
    linarith
  have paid : ‖q‖*‖c₀-b₀‖ < (1:ℝ)/4 :=
    (mul_le_mul_of_nonneg_right fee (norm_nonneg _)).trans_lt «near»
  have leftEq :
      supportedKernelLeftBlock (supportedRankKernelChartOperator b₀ onto c₀) =
      supportedKernelLeftBlock (supportedRankKernelChartOperator b₀ onto (c₀-b₀)) := by
    simp only [map_sub,supportedRankKernelChartOperator_left,sub_zero]
  have rightEq :
      supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀) -
        ContinuousLinearMap.id ℝ b₀.kerᗮ =
      supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto (c₀-b₀)) := by
    simp only [map_sub,supportedRankKernelChartOperator_right]
  have leftPrice :
      ‖supportedKernelLeftBlock (supportedRankKernelChartOperator b₀ onto c₀)‖ < (1:ℝ)/4 := by
    rw [leftEq]
    exact (kernel_blocks_norm_le b₀ onto (c₀-b₀)).1.trans_lt paid
  have rightPrice :
      ‖supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀) -
        ContinuousLinearMap.id ℝ b₀.kerᗮ‖ ≤ (1:ℝ)/2 := by
    rw [rightEq]
    exact ((kernel_blocks_norm_le b₀ onto (c₀-b₀)).2.trans_lt paid).le.trans (by norm_num)
  obtain ⟨e₀,same,inversePrice⟩ := near_identity_equiv_with_inverse_bound
    (supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀)) rightPrice
  refine ⟨⟨e₀,same⟩,?_⟩
  have graphPrice : ‖supportedRankKernelGraph b₀ onto c₀‖ ≤ (1:ℝ)/2 := by
    unfold supportedRankKernelGraph supportedKernelBlockGraph
    rw [←same,ContinuousLinearMap.inverse_equiv]
    calc
      _ ≤ ‖e₀.symm.toContinuousLinearMap‖ *
          ‖supportedKernelLeftBlock (supportedRankKernelChartOperator b₀ onto c₀)‖ :=
        by
          have h := ContinuousLinearMap.opNorm_comp_le (-e₀.symm.toContinuousLinearMap)
            (supportedKernelLeftBlock (supportedRankKernelChartOperator b₀ onto c₀))
          rw [norm_neg] at h
          exact h
      _ ≤ 2*((1:ℝ)/4) :=
        mul_le_mul inversePrice leftPrice.le (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  change ‖(u:S₀)+(supportedRankKernelGraph b₀ onto c₀ u:S₀)‖ ≤ 2*‖u‖
  calc
    _ ≤ ‖u‖+‖supportedRankKernelGraph b₀ onto c₀ u‖ := norm_add_le _ _
    _ ≤ ‖u‖+((1:ℝ)/2)*‖u‖ := add_le_add_right
      (((supportedRankKernelGraph b₀ onto c₀).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right graphPrice (norm_nonneg _))) _
    _ ≤ _ := by nlinarith [norm_nonneg u]

/-- The domain of this normalized graph is the displayed numerical
row neighborhood. It is not chosen by a later continuity shrink. -/
theorem exists_quantitative_normalized_kernel_graph
    (B₀ : X₀ → S₀ →L[ℝ] W₀) {O₀ : Set X₀} (opened : IsOpen O₀)
    (regular : ContDiffOn ℝ ∞ B₀ O₀) (y₀ : X₀) (atCenter : y₀∈O₀)
    (onto : Surjective (B₀ y₀)) :
    ∃ graph : KernelAtlasChart B₀ (B₀ y₀).ker y₀,
      graph.domain = O₀ ∩ {z | nativeKernelRowCost (B₀ y₀) onto *
        ‖B₀ z-B₀ y₀‖ < (1:ℝ)/4} ∧
      graph.coordinates = (B₀ y₀).ker.orthogonalProjectionOnto ∧
      (∀ z∈graph.domain,‖graph.inclusion z‖≤2) ∧
      ∀ z,graph.inclusion z=supportedKernelParametrization (B₀ y₀) onto (B₀ z) := by
  classical
  let U₀ := O₀ ∩ {z | nativeKernelRowCost (B₀ y₀) onto *
    ‖B₀ z-B₀ y₀‖ < (1:ℝ)/4}
  have continuousPrice : ContinuousOn
      (fun z => nativeKernelRowCost (B₀ y₀) onto * ‖B₀ z-B₀ y₀‖) O₀ :=
    continuousOn_const.mul (regular.continuousOn.sub continuousOn_const).norm
  have openU : IsOpen U₀ :=
    continuousPrice.isOpen_inter_preimage opened (isOpen_Iio (a:=(1:ℝ)/4))
  have centerU : y₀∈U₀ := ⟨atCenter,by norm_num⟩
  have blocks (z : X₀) (hz : z∈U₀) :=
    kernel_parametrization_normalized_of_row (B₀ y₀) onto (B₀ z) hz.2
  have charts (z : X₀) (hz : z∈U₀) :=
    kernelParametrization_chart (B₀ y₀) onto (B₀ z) (blocks z hz).1
  choose eqv forward backward using charts
  let inclusion := fun z => supportedKernelParametrization (B₀ y₀) onto (B₀ z)
  have smoothInclusion : ContDiffOn ℝ ∞ inclusion U₀ := by
    intro z hz
    obtain ⟨e₀,same⟩ := (blocks z hz).1
    exact (supportedKernelParametrization_contDiffAt (B₀ y₀) onto (B₀ z) e₀ same.symm).comp_contDiffWithinAt z ((regular.mono (show U₀⊆O₀ from inter_subset_left)) z hz)
  exact ⟨{
      domain:=U₀,isOpen_domain:=openU,center_mem:=centerU,
      inclusion:=inclusion,smooth_inclusion:=smoothInclusion,
      coordinates:=(B₀ y₀).ker.orthogonalProjectionOnto,
      fiberEquiv:=eqv,inclusion_eq:=fun z hz u => (forward z hz u).symm,
      coordinates_eq:=fun z hz u => (backward z hz u).symm},
    rfl,rfl,fun z hz => (blocks z hz).2,fun _ => rfl⟩

/-- Test a preselected closed spatial ball in the same graph. A paid
first spatial derivative gives its actual row oscillation. -/
theorem quantitative_kernel_graph_closedBall
    (B₀ : X₀ → S₀ →L[ℝ] W₀) {O₀ : Set X₀} (opened : IsOpen O₀)
    (regular : ContDiffOn ℝ ∞ B₀ O₀) (y₀ : X₀)
    (onto : Surjective (B₀ y₀))
    (graph : KernelAtlasChart B₀ (B₀ y₀).ker y₀)
    (domain : graph.domain=O₀∩{z | nativeKernelRowCost (B₀ y₀) onto *
      ‖B₀ z-B₀ y₀‖<(1:ℝ)/4})
    {s₀ w₀ R₀ : ℝ} (hs : 0≤s₀) (hw : 0<w₀) (hR : 0≤R₀)
    (inside : Metric.closedBall y₀ s₀⊆O₀)
    (first : ∀ z∈Metric.closedBall y₀ s₀,w₀*‖fderiv ℝ B₀ z‖≤R₀)
    (small : nativeKernelRowCost (B₀ y₀) onto * R₀ * s₀ < w₀/4) :
    Metric.closedBall y₀ s₀⊆graph.domain := by
  have derivative (z : X₀) (hz : z∈Metric.closedBall y₀ s₀) :
      ‖fderiv ℝ B₀ z‖ ≤ R₀/w₀ := by
    apply (le_div_iff₀ hw).2
    simpa only [mul_comm] using first z hz
  intro z hz
  rw [domain]
  refine ⟨inside hz,?_⟩
  have oscillation := (convex_closedBall y₀ s₀).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (regular.contDiffAt (opened.mem_nhds (inside hu))).differentiableAt (by simp))
    derivative (Metric.mem_closedBall_self hs) hz
  have distance : ‖z-y₀‖≤s₀ := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  have scaled : nativeKernelRowCost (B₀ y₀) onto * (R₀/w₀*s₀)<(1:ℝ)/4 := by
    rw [show nativeKernelRowCost (B₀ y₀) onto * (R₀/w₀*s₀) =
      (nativeKernelRowCost (B₀ y₀) onto*R₀*s₀)/w₀ by ring]
    apply (div_lt_iff₀ hw).2
    exact small.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left
    (oscillation.trans (mul_le_mul_of_nonneg_left distance (div_nonneg hR hw.le)))
    (nativeKernelRowCost_pos (B₀ y₀) onto).le).trans_lt scaled

/-- An early bound for an already chosen right inverse can be used in
the same numerical test. The tested graph and spatial ball do not change. -/
theorem quantitative_kernel_graph_closedBall_of_rightInverse
    (B₀ : X₀ → S₀ →L[ℝ] W₀) {O₀ : Set X₀} (opened : IsOpen O₀)
    (regular : ContDiffOn ℝ ∞ B₀ O₀) (y₀ : X₀)
    (onto : Surjective (B₀ y₀))
    (graph : KernelAtlasChart B₀ (B₀ y₀).ker y₀)
    (domain : graph.domain=O₀∩{z | nativeKernelRowCost (B₀ y₀) onto *
      ‖B₀ z-B₀ y₀‖<(1:ℝ)/4})
    (inverse : W₀→L[ℝ]S₀) (right : RightInverse inverse (B₀ y₀))
    {K₀ s₀ w₀ R₀ : ℝ} (price : ‖inverse‖≤K₀)
    (hs : 0≤s₀) (hw : 0<w₀) (hR : 0≤R₀)
    (inside : Metric.closedBall y₀ s₀⊆O₀)
    (first : ∀ z∈Metric.closedBall y₀ s₀,w₀*‖fderiv ℝ B₀ z‖≤R₀)
    (small : (1+K₀)*R₀*s₀<w₀/4) :
    Metric.closedBall y₀ s₀⊆graph.domain := by
  apply quantitative_kernel_graph_closedBall B₀ opened regular y₀ onto graph domain hs hw hR inside first
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (nativeKernelRowCost_le_of_rightInverse (B₀ y₀) onto inverse right price) hR) hs).trans_lt small


/-- Invertibility of the genuine complement block proves surjectivity
of the same nearby row, before a normal-mean domain is constructed. -/
theorem kernel_row_surjective_of_right_block
    (b₀ : S₀→L[ℝ]W₀) (onto : Surjective b₀) (c₀ : S₀→L[ℝ]W₀)
    (invertible :
      (supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀)).IsInvertible) :
    Surjective c₀ := by
  obtain ⟨e₀,same⟩ := invertible
  let base := supportedRankKernelComplementEquiv b₀ onto
  have rightValue (u : b₀.kerᗮ) :
      supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀) u =
        base.symm (c₀ (u:S₀)) := by
    change base.symm (c₀ (0+(u:S₀)))=base.symm (c₀ (u:S₀))
    rw [zero_add]
  intro w
  refine ⟨(e₀.symm (base.symm w):S₀),?_⟩
  apply base.symm.injective
  rw [←rightValue,←same]
  exact e₀.apply_symm_apply (base.symm w)

theorem kernel_row_surjective_of_row
    (b₀ : S₀→L[ℝ]W₀) (onto : Surjective b₀) (c₀ : S₀→L[ℝ]W₀)
    («near» : nativeKernelRowCost b₀ onto*‖c₀-b₀‖<(1:ℝ)/4) :
    Surjective c₀ :=
  kernel_row_surjective_of_right_block b₀ onto c₀
    (kernel_parametrization_normalized_of_row b₀ onto c₀ «near»).1

/-- The numerical derivative test supplies the original surjective-row
locus on the prescribed ball. No normal-mean neighborhood is assumed. -/
theorem quantitative_kernel_surjective_closedBall
    (B₀ : X₀→S₀→L[ℝ]W₀) {O₀ : Set X₀} (opened : IsOpen O₀)
    (regular : ContDiffOn ℝ ∞ B₀ O₀) (y₀ : X₀) (atCenter : y₀∈O₀)
    (onto : Surjective (B₀ y₀))
    (inverse : W₀→L[ℝ]S₀) (right : RightInverse inverse (B₀ y₀))
    {K₀ s₀ w₀ R₀ : ℝ} (price : ‖inverse‖≤K₀)
    (hs : 0≤s₀) (hw : 0<w₀) (hR : 0≤R₀)
    (inside : Metric.closedBall y₀ s₀⊆O₀)
    (first : ∀ z∈Metric.closedBall y₀ s₀,w₀*‖fderiv ℝ B₀ z‖≤R₀)
    (small : (1+K₀)*R₀*s₀<w₀/4) :
    ∀ z∈Metric.closedBall y₀ s₀,Surjective (B₀ z) := by
  obtain ⟨graph,domain,_,_,_⟩ :=
    exists_quantitative_normalized_kernel_graph B₀ opened regular y₀ atCenter onto
  have included := quantitative_kernel_graph_closedBall_of_rightInverse
    B₀ opened regular y₀ onto graph domain inverse right price hs hw hR inside first small
  intro z hz
  have atGraph := included hz
  rw [domain] at atGraph
  exact kernel_row_surjective_of_row (B₀ y₀) onto (B₀ z) atGraph.2


end QuantitativeKernelGraph

#print axioms near_identity_equiv_with_inverse_bound
#print axioms nativeKernelRowCost
#print axioms nativeKernelRowCost_pos
#print axioms kernel_complement_inverse_eq_projection_rightInverse
#print axioms nativeKernelRowCost_le_of_rightInverse
#print axioms kernel_blocks_norm_le
#print axioms kernel_parametrization_normalized_of_row
#print axioms exists_quantitative_normalized_kernel_graph
#print axioms quantitative_kernel_graph_closedBall
#print axioms quantitative_kernel_graph_closedBall_of_rightInverse
#print axioms kernel_row_surjective_of_right_block
#print axioms kernel_row_surjective_of_row
#print axioms quantitative_kernel_surjective_closedBall

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
