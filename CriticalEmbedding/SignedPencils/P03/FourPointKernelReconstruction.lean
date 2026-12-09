import CriticalEmbedding.SignedPencils.P03.FourPointRealCubicCharts
import CriticalEmbedding.SignedPencils.P03.CubicGoodSheetOpen
import CriticalEmbedding.Foundations.Phase1.KernelAtlas
import CriticalEmbedding.Foundations.Phase1.MetricProjection

/-!
# Recovering the single Grassmann parameter from an actual held kernel

A complement of the fixed free directions in the common annihilator
is a graph over the original kernel. At every nearby graph of the same
left nullities the actual left frames are recovered by Schur pivots.
Together with the old unmarked kernel coordinates these frames still
span. Changing the marked rows and restricting the graph map on the
unmarked part therefore reconstructs the *whole* starting graph.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Filter Set Topology SignedPencilScratch
open scoped ContDiff

section MovingKernel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A map within operator norm one of the fixed kernel inclusion identifies
that kernel with any target subspace of the same finite dimension containing its image. -/
theorem kernel_codRestrict_bijective_of_norm_sub_lt_one (K Q : Submodule ℝ X)
    [FiniteDimensional ℝ K] [FiniteDimensional ℝ Q] (P : K →L[ℝ] X)
    (hmem : ∀ k, P k ∈ Q) (hdim : finrank ℝ K = finrank ℝ Q)
    (hclose : ‖P - K.subtypeL‖ < 1) :
    Function.Bijective (P.codRestrict Q hmem) := by
  have hinj : Function.Injective (P.codRestrict Q hmem) := by
    intro u v huv
    by_contra hne
    have hzero : P (u - v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val huv)
    have hpos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hbound := (P - K.subtypeL).le_opNorm (u - v)
    change ‖P (u - v) - ((u - v : K) : X)‖ ≤ ‖P - K.subtypeL‖ * ‖u - v‖ at hbound
    rw [hzero, zero_sub, norm_neg] at hbound
    change ‖u - v‖ ≤ ‖P - K.subtypeL‖ * ‖u - v‖ at hbound
    have hlt : ‖P - K.subtypeL‖ * ‖u - v‖ < ‖u - v‖ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hclose hpos
    exact (not_lt_of_ge hbound) hlt
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (P.codRestrict Q hmem).toLinearMap) hdim).mp hinj⟩

/-- A perturbation of the inclusion of norm less than one half identifies
the two kernels with operator norm at most two in each direction. -/
theorem kernel_equiv_of_norm_sub_lt_half (K Q : Submodule ℝ X)
    [FiniteDimensional ℝ K] [FiniteDimensional ℝ Q] (P : K →L[ℝ] X)
    (hmem : ∀ k, P k ∈ Q) (hdim : finrank ℝ K = finrank ℝ Q)
    (hclose : ‖P - K.subtypeL‖ < 1/2) :
    ∃ e : K ≃L[ℝ] Q, (∀ k : K, (e k : X) = P k) ∧
      ‖e.toContinuousLinearMap‖ ≤ 2 ∧ ‖e.symm.toContinuousLinearMap‖ ≤ 2 := by
  let f := P.codRestrict Q hmem
  have hf : Function.Bijective f :=
    kernel_codRestrict_bijective_of_norm_sub_lt_one K Q P hmem hdim (hclose.trans (by norm_num))
  let e := (LinearEquiv.ofBijective f.toLinearMap hf).toContinuousLinearEquiv
  have bounds (k : K) : ‖e k‖ ≤ 2 * ‖k‖ ∧ ‖k‖ ≤ 2 * ‖e k‖ := by
    have hd : ‖P k - (k : X)‖ ≤ (1/2 : ℝ) * ‖k‖ :=
      ((P - K.subtypeL).le_opNorm k).trans (mul_le_mul_of_nonneg_right hclose.le (norm_nonneg k))
    have hnorm : |‖P k‖ - ‖k‖| ≤ (1/2 : ℝ) * ‖k‖ :=
      (abs_norm_sub_norm_le (P k) (k : X)).trans hd
    obtain ⟨hl,hu⟩ := abs_le.mp hnorm
    change ‖P k‖ ≤ 2 * ‖k‖ ∧ ‖k‖ ≤ 2 * ‖P k‖
    constructor
    · linarith only [hu, norm_nonneg k]
    · linarith only [hl]
  refine ⟨e, fun _ => rfl, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun k => (bounds k).1), ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound e.symm.toContinuousLinearMap (by norm_num)
  intro q
  change ‖e.symm q‖ ≤ 2 * ‖q‖
  calc
    ‖e.symm q‖ ≤ 2 * ‖e (e.symm q)‖ := (bounds (e.symm q)).2
    _ = 2 * ‖q‖ := by rw [e.apply_symm_apply]

/-- Both norm bounds hold on the same parameter neighborhood as the
identification by the original family of maps. -/
theorem eventuallyWithin_kernel_equiv_norm_le_two {T : Type*} [TopologicalSpace T]
    {U : Set T} {c : T} (K : Submodule ℝ X) [FiniteDimensional ℝ K]
    (Q : T → Submodule ℝ X) [∀ x, FiniteDimensional ℝ (Q x)]
    (P : T → K →L[ℝ] X) (hP : ContinuousWithinAt P U c) (hc : P c = K.subtypeL)
    (hmem : ∀ x ∈ U, ∀ k, P x k ∈ Q x) (hdim : ∀ x ∈ U, finrank ℝ K = finrank ℝ (Q x)) :
    ∀ᶠ x in 𝓝[U] c, ∃ e : K ≃L[ℝ] Q x, (∀ k : K, (e k : X) = P x k) ∧
      ‖e.toContinuousLinearMap‖ ≤ 2 ∧ ‖e.symm.toContinuousLinearMap‖ ≤ 2 := by
  have hnorm : ContinuousWithinAt (fun x => ‖P x - (K.subtypeL : K →L[ℝ] X)‖) U c := by
    have hsub : ContinuousWithinAt (fun x => P x - (K.subtypeL : K →L[ℝ] X)) U c :=
      hP.sub continuousWithinAt_const
    have hn := ContinuousWithinAt.norm (E := K →L[ℝ] X) hsub
    with_unfolding_all exact hn
  have hcenter : ‖P c - K.subtypeL‖ < (1/2 : ℝ) := by
    rw [hc, sub_self, ContinuousLinearMap.opNorm_zero]
    norm_num
  have hnear : ∀ᶠ x in 𝓝[U] c, ‖P x - K.subtypeL‖ < (1/2 : ℝ) :=
    hnorm.tendsto.eventually (Iio_mem_nhds hcenter)
  filter_upwards [self_mem_nhdsWithin, hnear] with x hx hclose
  exact kernel_equiv_of_norm_sub_lt_half K (Q x) (P x) (hmem x hx) (hdim x hx) hclose

/-- If the map is the fixed kernel inclusion at the center, its restriction
onto the moving kernel is a bijection throughout the nearby equal-rank locus. -/
theorem eventually_kernel_codRestrict_bijective {T : Type*} [TopologicalSpace T] {c : T}
    (K : Submodule ℝ X) [FiniteDimensional ℝ K] (Q : T → Submodule ℝ X)
    [∀ x, FiniteDimensional ℝ (Q x)] (P : T → K →L[ℝ] X)
    (hP : ContinuousAt P c) (hc : P c = K.subtypeL) (hmem : ∀ x k, P x k ∈ Q x)
    (hdim : ∀ᶠ x in 𝓝 c, finrank ℝ K = finrank ℝ (Q x)) :
    ∀ᶠ x in 𝓝 c, Function.Bijective ((P x).codRestrict (Q x) (hmem x)) := by
  have hnorm : ContinuousAt (fun x => ‖P x - (K.subtypeL : K →L[ℝ] X)‖) c := by
    have hsub : ContinuousAt (fun x => P x - (K.subtypeL : K →L[ℝ] X)) c :=
      hP.sub continuousAt_const
    have hn := ContinuousAt.norm (E := K →L[ℝ] X) hsub
    with_unfolding_all exact hn
  have hcenter : ‖P c - K.subtypeL‖ < (1 : ℝ) := by
    rw [hc, sub_self, ContinuousLinearMap.opNorm_zero]
    exact zero_lt_one
  have hnear : ∀ᶠ x in 𝓝 c, ‖P x - K.subtypeL‖ < (1 : ℝ) :=
    hnorm.tendsto.eventually (Iio_mem_nhds hcenter)
  filter_upwards [hnear, hdim] with x hclose hdimx
  exact kernel_codRestrict_bijective_of_norm_sub_lt_one K (Q x) (P x) (hmem x) hdimx hclose

/-- On a restricted parameter window, membership of the image in the
moving kernel and the dimension identity are needed only on that window. -/
theorem eventuallyWithin_kernel_codRestrict_bijective {T : Type*} [TopologicalSpace T]
    {U : Set T} {c : T} (K : Submodule ℝ X) [FiniteDimensional ℝ K]
    (Q : T → Submodule ℝ X) [∀ x, FiniteDimensional ℝ (Q x)]
    (P : T → K →L[ℝ] X) (hP : ContinuousWithinAt P U c) (hc : P c = K.subtypeL)
    (hmem : ∀ x ∈ U, ∀ k, P x k ∈ Q x) (hdim : ∀ x ∈ U, finrank ℝ K = finrank ℝ (Q x)) :
    ∀ᶠ x in 𝓝[U] c, ∃ hx : x ∈ U, Function.Bijective ((P x).codRestrict (Q x) (hmem x hx)) := by
  filter_upwards [self_mem_nhdsWithin,
    eventuallyWithin_kernel_equiv_norm_le_two K Q P hP hc hmem hdim] with x hx he
  obtain ⟨e,hmap,_,_⟩ := he
  have hsame : (P x).codRestrict (Q x) (hmem x hx) = e.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro k
    exact Subtype.ext (hmap k).symm
  refine ⟨hx, ?_⟩
  rw [hsame]
  exact e.bijective

end MovingKernel

/-- For a fixed positive metric the weighted projection depends only on
the kernel of a surjective row, even when the row targets differ. -/
theorem metricKernelProjection_eq_of_ker_eq
    {V W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    (A : V ≃L[ℝ] StrongDual ℝ V) (hp : ∀ v : V, v ≠ 0 → 0 < A v v)
    (B : V →L[ℝ] W) (B' : V →L[ℝ] W') (hs : Function.Surjective B)
    (hs' : Function.Surjective B') (hker : B.ker = B'.ker) :
    Phase1.metricKernelProjection A B = Phase1.metricKernelProjection A B' := by
  apply ContinuousLinearMap.ext
  intro v
  apply Phase1.metricKernelProjection_unique A hp B' hs'
  · rw [← hker]
    exact Phase1.metricKernelProjection_mem A hp B hs v
  · intro q hq
    rw [← hker] at hq
    exact Phase1.metricKernelProjection_orthogonal A B v q hq

/-- Rescaling a surjective row by a nonzero scalar leaves its weighted
kernel projection unchanged for the same metric on the stress space. -/
theorem metricKernelProjection_smul_row
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : V ≃L[ℝ] StrongDual ℝ V) (hp : ∀ v : V, v ≠ 0 → 0 < A v v)
    (B : V →L[ℝ] W) (hs : Function.Surjective B) (μ : ℝ) (hμ : μ ≠ 0) :
    Phase1.metricKernelProjection A (μ • B) = Phase1.metricKernelProjection A B := by
  have hsμ : Function.Surjective (μ • B) := by
    intro w
    obtain ⟨v, hv⟩ := hs (μ⁻¹ • w)
    refine ⟨v, ?_⟩
    change μ • B v = w
    rw [hv, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  apply metricKernelProjection_eq_of_ker_eq A hp (μ • B) B hsμ hs
  ext v
  change μ • B v = 0 ↔ B v = 0
  simp [hμ]

/-- Recover the projection for the chosen stress metric from the Riesz
projection for the same row. The change of metric on the kernel extends
by the identity on its orthogonal complement to an invertible operator. -/
theorem metricKernelProjection_eq_inverse_riesz_block
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : V ≃L[ℝ] StrongDual ℝ V) (hp : ∀ v : V, v ≠ 0 → 0 < A v v)
    (B : V →L[ℝ] W) (hs : Function.Surjective B) :
    let J : V ≃L[ℝ] StrongDual ℝ V := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv
    let P := Phase1.metricKernelProjection J B
    let L := J.symm.toContinuousLinearMap.comp A.toContinuousLinearMap
    let H := P.comp (L.comp P) + (ContinuousLinearMap.id ℝ V - P)
    H.IsInvertible ∧ Phase1.metricKernelProjection A B = H.inverse.comp (P.comp L) := by
  intro J P L H
  have hj (v : V) (hv : v ≠ 0) : 0 < J v v := real_inner_self_pos.mpr hv
  have metric (v q : V) : J (L v) q = A v q :=
    DFunLike.congr_fun (J.apply_symm_apply (A v)) q
  have row (v : V) : B (P v) = 0 := Phase1.metricKernelProjection_mem J hj B hs v
  have fixes (v : V) (hv : v ∈ B.ker) : P v = v :=
    Phase1.metricKernelProjection_of_mem J B v hv
  have onKernel (v : V) (hv : v ∈ B.ker) : H v = P (L v) := by
    change P (L (P v)) + (v - P v) = P (L v)
    rw [fixes v hv, sub_self, add_zero]
  have hinj : Function.Injective H := by
    apply (injective_iff_map_eq_zero H).mpr
    intro v hv
    have hrow := congrArg B hv
    change B (P (L (P v)) + (v - P v)) = B 0 at hrow
    simp only [map_add, map_sub, row, map_zero, zero_add, sub_zero] at hrow
    have hz : P (L v) = 0 := (onKernel v hrow).symm.trans hv
    have ho := Phase1.metricKernelProjection_orthogonal J B (L v) v hrow
    change J (L v - P (L v)) v = 0 at ho
    rw [hz, sub_zero, metric] at ho
    by_contra hn
    exact (ne_of_gt (hp v hn)) ho
  let e := H.toLinearMap.linearEquivOfInjective hinj rfl
  have hH : H.IsInvertible := ⟨e.toContinuousLinearEquiv, rfl⟩
  refine ⟨hH, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  let p := Phase1.metricKernelProjection A B v
  have hmem : p ∈ B.ker := Phase1.metricKernelProjection_mem A hp B hs v
  have hres : 0 = P (L (v - p)) := by
    apply Phase1.metricKernelProjection_unique J hj B hs _ 0 B.ker.zero_mem
    intro q hq
    rw [sub_zero, metric]
    exact Phase1.metricKernelProjection_orthogonal A B v q hq
  have heq : P (L v) = P (L p) := by
    rw [map_sub, map_sub] at hres
    exact sub_eq_zero.mp hres.symm
  change p = H.inverse (P (L v))
  rw [heq, ← onKernel p hmem, hH.inverse_apply_self]

private theorem metric_lower_bound_of_sphere
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V ≃L[ℝ] StrongDual ℝ V) {c : ℝ}
    (hunit : ∀ u ∈ Metric.sphere (0 : V) 1, c ≤ A u u) (v : V) :
    c * ‖v‖ ^ 2 ≤ A v v := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
  let u : V := ‖v‖⁻¹ • v
  have hu : u ∈ Metric.sphere (0 : V) 1 := by
    change dist (‖v‖⁻¹ • v) 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hn]
  have hr : ‖v‖ • u = v := by
    change ‖v‖ • (‖v‖⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hscale (s : ℝ) (z : V) : A (s • z) (s • z) = s ^ 2 * A z z := by
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, pow_two, mul_assoc]
  calc
    c * ‖v‖ ^ 2 ≤ A u u * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hunit u hu) (sq_nonneg _)
    _ = ‖v‖ ^ 2 * A u u := mul_comm _ _
    _ = A (‖v‖ • u) (‖v‖ • u) := (hscale _ _).symm
    _ = A v v := by rw [hr]

/-- A fixed positive metric has one quadratic lower bound in every direction. -/
theorem exists_pos_coercivity_of_metric
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : V ≃L[ℝ] StrongDual ℝ V) (hp : ∀ v : V, v ≠ 0 → 0 < A v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : V, c * ‖v‖ ^ 2 ≤ A v v := by
  have hf : Continuous (fun v : V => A v v) := A.continuous.clm_apply continuous_id
  obtain ⟨c, hc, hunit⟩ := (isCompact_sphere (0 : V) (1 : ℝ)).exists_forall_le'
    hf.continuousOn (fun x hx => hp x (by rintro rfl; simpa using hx))
  exact ⟨c, hc, metric_lower_bound_of_sphere A hunit⟩

/-- All metrics in a compact continuous family have a common quadratic lower bound. -/
theorem exists_pos_coercivity_of_metric_on_compact
    {T V : Type*} [TopologicalSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Set T} (hK : IsCompact K)
    (A : T → V ≃L[ℝ] StrongDual ℝ V)
    (hA : ContinuousOn (fun t => (A t).toContinuousLinearMap) K)
    (hp : ∀ t ∈ K, ∀ v : V, v ≠ 0 → 0 < A t v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ K, ∀ v : V, c * ‖v‖ ^ 2 ≤ A t v v := by
  let Z := K ×ˢ Metric.sphere (0 : V) 1
  have hZ : IsCompact Z := hK.prod (isCompact_sphere _ _)
  have hA' : ContinuousOn (fun z : T × V => (A z.1).toContinuousLinearMap) Z :=
    hA.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hf : ContinuousOn (fun z : T × V => A z.1 z.2 z.2) Z :=
    (hA'.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hpos (z : T × V) (hz : z ∈ Z) : 0 < A z.1 z.2 z.2 := by
    apply hp z.1 hz.1
    intro he
    have hdist : dist z.2 0 = 1 := hz.2
    rw [he, dist_self] at hdist
    exact zero_ne_one hdist
  obtain ⟨c, hc, hunit⟩ := hZ.exists_forall_le' hf hpos
  exact ⟨c, hc, fun t ht => metric_lower_bound_of_sphere (A t)
    (fun v hv => hunit (t,v) ⟨ht,hv⟩)⟩

/-- A specified quadratic lower bound controls the inverse Riesz block
for every surjective row with this metric. -/
theorem inverse_riesz_block_norm_bound_of_coercivity
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : V ≃L[ℝ] StrongDual ℝ V) {c : ℝ}
    (hc : 0 < c) (hA : ∀ v : V, c * ‖v‖ ^ 2 ≤ A v v)
    (B : V →L[ℝ] W) (hs : Function.Surjective B) :
    let J : V ≃L[ℝ] StrongDual ℝ V := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv
    let P := Phase1.metricKernelProjection J B
    let L := J.symm.toContinuousLinearMap.comp A.toContinuousLinearMap
    let H := P.comp (L.comp P) + (ContinuousLinearMap.id ℝ V - P)
    ‖H.inverse‖ ≤ (min c 1)⁻¹ := by
  let d : ℝ := min c 1
  have hd : 0 < d := lt_min hc zero_lt_one
  intro J P L H
  change ‖H.inverse‖ ≤ d⁻¹
  have hp (v : V) (hv : v ≠ 0) : 0 < A v v :=
    (mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le (hA v)
  have hI : H.IsInvertible := (metricKernelProjection_eq_inverse_riesz_block A hp B hs).1
  have hstar : P = B.ker.starProjection :=
    Phase1.metricKernelProjection_eq_starProjection J (fun _ _ => rfl) B hs
  have hmain (v : V) : inner ℝ (P (L (P v))) v = A (P v) (P v) := by
    calc
      _ = inner ℝ (L (P v)) (P v) := by
        rw [hstar, Submodule.inner_starProjection_left_eq_right]
      _ = _ := DFunLike.congr_fun (J.apply_symm_apply (A (P v))) (P v)
  have hrem (v : V) : inner ℝ (v - P v) v = ‖B.ker.orthogonal.starProjection v‖ ^ 2 := by
    rw [hstar, ← Submodule.starProjection_orthogonal_val]
    exact B.ker.orthogonal.re_inner_starProjection_eq_normSq v
  have henergy (v : V) : d * ‖v‖ ^ 2 ≤ inner ℝ (H v) v := by
    have hsum : ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖B.ker.orthogonal.starProjection v‖ ^ 2 := by
      rw [hstar]
      exact B.ker.norm_sq_eq_add_norm_sq_starProjection v
    change d * ‖v‖ ^ 2 ≤ inner ℝ (P (L (P v)) + (v - P v)) v
    rw [inner_add_left, hmain, hrem, hsum, mul_add]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg _)).trans (hA _)
    · simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (min_le_right c (1 : ℝ))
          (sq_nonneg ‖B.ker.orthogonal.starProjection v‖)
  have hbelow (v : V) : d * ‖v‖ ≤ ‖H v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp
    calc
      d * ‖v‖ * ‖v‖ ≤ inner ℝ (H v) v := by simpa only [pow_two, mul_assoc] using henergy v
      _ ≤ ‖H v‖ * ‖v‖ := real_inner_le_norm _ _
  apply H.inverse.opNorm_le_bound (inv_nonneg.mpr hd.le)
  intro w
  calc
    ‖H.inverse w‖ = d⁻¹ * (d * ‖H.inverse w‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    _ ≤ d⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_left
      (by simpa only [hI.self_apply_inverse] using hbelow (H.inverse w)) (inv_nonneg.mpr hd.le)

/-- The inverses of the Riesz blocks for a fixed metric have one operator
norm bound as the surjective row and its kernel vary. -/
theorem exists_uniform_inverse_riesz_block_norm_bound
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : V ≃L[ℝ] StrongDual ℝ V) (hp : ∀ v : V, v ≠ 0 → 0 < A v v) :
    ∃ D : ℝ, 0 < D ∧ ∀ B : V →L[ℝ] W, Function.Surjective B →
      let J : V ≃L[ℝ] StrongDual ℝ V := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv
      let P := Phase1.metricKernelProjection J B
      let L := J.symm.toContinuousLinearMap.comp A.toContinuousLinearMap
      let H := P.comp (L.comp P) + (ContinuousLinearMap.id ℝ V - P)
      ‖H.inverse‖ ≤ D := by
  obtain ⟨c, hc, hA⟩ := exists_pos_coercivity_of_metric A hp
  exact ⟨(min c 1)⁻¹, inv_pos.mpr (lt_min hc zero_lt_one),
    fun B hs => inverse_riesz_block_norm_bound_of_coercivity A hc hA B hs⟩

/-- The same inverse bound holds for every metric in the compact family and
every surjective row, with the Riesz projection formed from that row. -/
theorem exists_uniform_inverse_riesz_block_norm_bound_on_compact
    {T V W : Type*} [TopologicalSpace T] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {K : Set T} (hK : IsCompact K) (A : T → V ≃L[ℝ] StrongDual ℝ V)
    (hA : ContinuousOn (fun t => (A t).toContinuousLinearMap) K)
    (hp : ∀ t ∈ K, ∀ v : V, v ≠ 0 → 0 < A t v v) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ K, ∀ B : V →L[ℝ] W, Function.Surjective B →
      let J : V ≃L[ℝ] StrongDual ℝ V := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv
      let P := Phase1.metricKernelProjection J B
      let L := J.symm.toContinuousLinearMap.comp (A t).toContinuousLinearMap
      let H := P.comp (L.comp P) + (ContinuousLinearMap.id ℝ V - P)
      ‖H.inverse‖ ≤ D := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_coercivity_of_metric_on_compact hK A hA hp
  exact ⟨(min c 1)⁻¹, inv_pos.mpr (lt_min hc zero_lt_one),
    fun t ht B hs => inverse_riesz_block_norm_bound_of_coercivity (A t) hc (hlow t ht) B hs⟩

section RieszBlockDerivatives

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "EndV" => (V →L[ℝ] V)

/-- Bounds on the Riesz projection, the changed metric and the actual inverse block
control the joint derivatives of the weighted projection reconstruction.
The original row enters only through its Riesz projection. -/
theorem exists_uniform_inverse_riesz_block_jet_bound (RP RL RU : ℝ) (r : ℕ) :
    let H := fun z : EndV × EndV => z.1.comp (z.2.comp z.1) + (ContinuousLinearMap.id ℝ V - z.1)
    let F := fun z : EndV × EndV => (H z).inverse.comp (z.1.comp z.2)
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ r, ∀ P L U : EndV,
      ‖P‖ ≤ RP → ‖L‖ ≤ RL → ‖U‖ ≤ RU →
      (H (P,L)).comp U = ContinuousLinearMap.id ℝ V →
      U.comp (H (P,L)) = ContinuousLinearMap.id ℝ V →
      ‖iteratedFDeriv ℝ k F (P,L)‖ ≤ C := by
  intro H F
  have hP : ContDiff ℝ ∞ (Prod.fst : EndV × EndV → EndV) := contDiff_fst
  have hL : ContDiff ℝ ∞ (Prod.snd : EndV × EndV → EndV) := contDiff_snd
  have hH : ContDiff ℝ ∞ H :=
    (hP.clm_comp (hL.clm_comp hP)).add (contDiff_const.sub hP)
  let Z : Set ((EndV × EndV) × EndV) :=
    ((Metric.closedBall 0 RP).prod (Metric.closedBall 0 RL)).prod (Metric.closedBall 0 RU) ∩
      {z | (H z.1).comp z.2 = ContinuousLinearMap.id ℝ V ∧
        z.2.comp (H z.1) = ContinuousLinearMap.id ℝ V}
  have hHZ : Continuous (fun z : (EndV × EndV) × EndV => H z.1) :=
    hH.continuous.comp continuous_fst
  have hU : Continuous (Prod.snd : (EndV × EndV) × EndV → EndV) := continuous_snd
  have hZ : IsCompact Z :=
    (((isCompact_closedBall _ RP).prod (isCompact_closedBall _ RL)).prod
      (isCompact_closedBall _ RU)).inter_right
      ((isClosed_eq (hHZ.clm_comp hU) continuous_const).inter
        (isClosed_eq (hU.clm_comp hHZ) continuous_const))
  let K := Prod.fst '' Z
  have hK : IsCompact K := hZ.image continuous_fst
  have each (k : ℕ) : ∃ b : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ k F z‖ ≤ b := by
    have hc : ContinuousOn (iteratedFDeriv ℝ k F) K := by
      rintro z ⟨t, ht, rfl⟩
      have inv : (H t.1).IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse ht.2.1 ht.2.2
      have smooth : ContDiffAt ℝ ∞ F t.1 :=
        ((inv.contDiffAt_map_inverse (n := ∞)).comp t.1 hH.contDiffAt).clm_comp
          (hP.clm_comp hL).contDiffAt
      exact (smooth.continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    have hnorm : ContinuousOn (fun z => ‖iteratedFDeriv ℝ k F z‖) K := by
      with_unfolding_all
        exact ContinuousOn.norm (f := iteratedFDeriv ℝ k F) (s := K) hc
    obtain ⟨b, hb⟩ := hK.bddAbove_image (f := fun z => ‖iteratedFDeriv ℝ k F z‖)
      hnorm
    exact ⟨b, fun z hz => hb ⟨z, hz, rfl⟩⟩
  choose b hb using each
  obtain ⟨c, hc⟩ := (Set.finite_range (fun i : Fin (r+1) => b i.val)).bddAbove
  refine ⟨max 1 c, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro k hk P L U hP' hL' hU' hHU hUH
  have mem : (P,L) ∈ K := by
    refine ⟨((P,L),U), ⟨⟨⟨?_, ?_⟩, ?_⟩, hHU, hUH⟩, rfl⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hP'
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hL'
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hU'
  have bound : b k ≤ c := hc ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
  exact (hb k (P,L) mem).trans (bound.trans (le_max_right _ _))

/-- A compact positive metric family pays for the joint reconstruction derivatives
at the Riesz projections of all surjective rows. -/
theorem exists_uniform_inverse_riesz_block_jet_bound_on_compact
    {T S W : Type*} [TopologicalSpace T] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {K : Set T} (hK : IsCompact K) (A : T → S ≃L[ℝ] StrongDual ℝ S)
    (hA : ContinuousOn (fun t => (A t).toContinuousLinearMap) K)
    (hp : ∀ t ∈ K, ∀ v : S, v ≠ 0 → 0 < A t v v) (r : ℕ) :
    let J : S ≃L[ℝ] StrongDual ℝ S := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    let H := fun z : (S →L[ℝ] S) × (S →L[ℝ] S) =>
      z.1.comp (z.2.comp z.1) + (ContinuousLinearMap.id ℝ S - z.1)
    let F := fun z : (S →L[ℝ] S) × (S →L[ℝ] S) => (H z).inverse.comp (z.1.comp z.2)
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ B : S →L[ℝ] W, Function.Surjective B →
      let P := Phase1.metricKernelProjection J B
      let L := J.symm.toContinuousLinearMap.comp (A t).toContinuousLinearMap
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k F (P,L)‖ ≤ C := by
  intro J H F
  let metricOp (t : T) := J.symm.toContinuousLinearMap.comp (A t).toContinuousLinearMap
  have continuousMetricOp : ContinuousOn metricOp K :=
    (continuousOn_const : ContinuousOn (fun _ : T => J.symm.toContinuousLinearMap) K).clm_comp hA
  have continuousNorm : ContinuousOn (fun t => ‖metricOp t‖) K := by
    with_unfolding_all
      exact ContinuousOn.norm (f := metricOp) (s := K) continuousMetricOp
  obtain ⟨RL, hRL⟩ := hK.bddAbove_image (f := fun t => ‖metricOp t‖) continuousNorm
  obtain ⟨RU, _, hRU⟩ :=
    exists_uniform_inverse_riesz_block_norm_bound_on_compact (W := W) hK A hA hp
  obtain ⟨C, hC, bound⟩ := exists_uniform_inverse_riesz_block_jet_bound (V := S) 1 RL RU r
  refine ⟨C, hC, ?_⟩
  intro t ht B hs P L k hk
  have hP : P = B.ker.starProjection :=
    Phase1.metricKernelProjection_eq_starProjection J (fun _ _ => rfl) B hs
  have hPN : ‖P‖ ≤ 1 := by
    rw [hP]
    exact B.ker.starProjection_norm_le
  have hLN : ‖L‖ ≤ RL := hRL ⟨t, ht, rfl⟩
  have inv : (H (P,L)).IsInvertible :=
    (metricKernelProjection_eq_inverse_riesz_block (A t) (hp t ht) B hs).1
  exact bound k hk P L (H (P,L)).inverse hPN hLN (hRU t ht B hs)
    inv.self_comp_inverse inv.inverse_comp_self

end RieszBlockDerivatives

/-- On one neighborhood within the parameter domain, the weighted kernel projection
and its inverse on the moving kernel have operator norm at most two. -/
theorem eventuallyWithin_metricKernelProjection_equiv_norm_le_two
    {T V W : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {U : Set T} {c : T} (hc : c ∈ U)
    (A : T → V ≃L[ℝ] StrongDual ℝ V) (B : T → V →L[ℝ] W)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x).toContinuousLinearMap) U)
    (hB : ContDiffOn ℝ ∞ B U)
    (hp : ∀ x ∈ U, ∀ v : V, v ≠ 0 → 0 < A x v v)
    (hs : ∀ x ∈ U, Function.Surjective (B x)) :
    let P := fun x => (Phase1.metricKernelProjection (A x) (B x)).comp (B c).ker.subtypeL
    ∀ᶠ x in 𝓝[U] c, ∃ e : (B c).ker ≃L[ℝ] (B x).ker,
      (∀ k : (B c).ker, (e k : V) = P x k) ∧
      ‖e.toContinuousLinearMap‖ ≤ 2 ∧ ‖e.symm.toContinuousLinearMap‖ ≤ 2 := by
  intro P
  have hP : ContDiffOn ℝ ∞ P U :=
    (Phase1.contDiffOn_metricKernelProjection A B hA hB hp hs).clm_comp contDiffOn_const
  have hcenter : P c = (B c).ker.subtypeL := by
    ext k
    exact Phase1.metricKernelProjection_of_mem (A c) (B c) (k : V) k.property
  exact eventuallyWithin_kernel_equiv_norm_le_two (B c).ker (fun x => (B x).ker) P
    (hP.continuousOn c hc) hcenter
    (fun x hx k => Phase1.metricKernelProjection_mem (A x) (hp x hx) (B x) (hs x hx) (k : V))
    (fun x hx => (Phase1.kernelAtlasModel_finrank (B c) (hs c hc)).symm.trans
      (Phase1.kernelAtlasModel_finrank (B x) (hs x hx)))

/-- The weighted kernel projection sends the center kernel bijectively onto
the moving kernel near the center, within the given parameter domain. -/
theorem eventuallyWithin_metricKernelProjection_bijective
    {T V W : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {U : Set T} {c : T} (hc : c ∈ U)
    (A : T → V ≃L[ℝ] StrongDual ℝ V) (B : T → V →L[ℝ] W)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x).toContinuousLinearMap) U)
    (hB : ContDiffOn ℝ ∞ B U)
    (hp : ∀ x ∈ U, ∀ v : V, v ≠ 0 → 0 < A x v v)
    (hs : ∀ x ∈ U, Function.Surjective (B x)) :
    let P := fun x => (Phase1.metricKernelProjection (A x) (B x)).comp (B c).ker.subtypeL
    ∀ᶠ x in 𝓝[U] c, ∃ hx : x ∈ U, Function.Bijective ((P x).codRestrict (B x).ker
      (fun k => Phase1.metricKernelProjection_mem (A x) (hp x hx) (B x) (hs x hx) (k : V))) := by
  intro P
  filter_upwards [self_mem_nhdsWithin, eventuallyWithin_metricKernelProjection_equiv_norm_le_two
    hc A B hA hB hp hs] with x hx he
  obtain ⟨e,he,_,_⟩ := he
  refine ⟨hx,?_⟩
  have hmap : (P x).codRestrict (B x).ker
      (fun k => Phase1.metricKernelProjection_mem (A x) (hp x hx) (B x) (hs x hx) (k : V)) =
      e.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro k
    exact Subtype.ext (he k).symm
  rw [hmap]
  exact e.bijective

/-- The weighted projections identify the center kernel with its nearby fibers.
Their inverses on these fibers extend to one smooth family of maps on the
ambient space by first applying the fixed center projection. -/
theorem metricKernelProjection_smooth_inverse_on
    {T V W : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {U : Set T} {c : T} (hU : IsOpen U) (hc : c ∈ U)
    (A : T → V ≃L[ℝ] StrongDual ℝ V) (B : T → V →L[ℝ] W)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x).toContinuousLinearMap) U)
    (hB : ContDiffOn ℝ ∞ B U)
    (hp : ∀ x ∈ U, ∀ v : V, v ≠ 0 → 0 < A x v v)
    (hs : ∀ x ∈ U, Function.Surjective (B x)) :
    let P := fun x => (Phase1.metricKernelProjection (A x) (B x)).comp (B c).ker.subtypeL
    let R₀ : V →L[ℝ] (B c).ker :=
      (Phase1.metricKernelProjection (A c) (B c)).codRestrict (B c).ker
        (fun v => Phase1.metricKernelProjection_mem (A c) (hp c hc) (B c) (hs c hc) v)
    let M := fun x => R₀.comp (P x)
    let R := fun x => (M x).inverse.comp R₀
    ∃ O : Set T, IsOpen O ∧ c ∈ O ∧ O ⊆ U ∧ (∀ x ∈ O, (M x).IsInvertible) ∧
      ContDiffOn ℝ ∞ R O ∧ ∀ x ∈ O,
        (∀ k : (B c).ker, R x (P x k) = k) ∧
        (∀ v : (B x).ker, P x (R x (v : V)) = (v : V)) ∧
        ‖P x‖ ≤ 2 ∧ ‖(R x).comp (B x).ker.subtypeL‖ ≤ 2 := by
  intro P R₀ M R
  have hP : ContDiffOn ℝ ∞ P U :=
    (Phase1.contDiffOn_metricKernelProjection A B hA hB hp hs).clm_comp contDiffOn_const
  have hM : ContDiffOn ℝ ∞ M U := contDiffOn_const.clm_comp hP
  have hcenter : P c = (B c).ker.subtypeL := by
    apply ContinuousLinearMap.ext
    intro k
    exact Phase1.metricKernelProjection_of_mem (A c) (B c) (k : V) k.property
  have hMc : M c = ContinuousLinearMap.id ℝ (B c).ker := by
    change R₀.comp (P c) = _
    rw [hcenter]
    apply ContinuousLinearMap.ext
    intro k
    apply Subtype.ext
    exact Phase1.metricKernelProjection_of_mem (A c) (B c) (k : V) k.property
  let G : Set T := U ∩ {x | (M x).IsInvertible}
  have hG : IsOpen G := hM.continuousOn.isOpen_inter_preimage hU
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hcG : c ∈ G := by
    refine ⟨hc, ?_⟩
    change (M c).IsInvertible
    rw [hMc]
    exact ⟨ContinuousLinearEquiv.refl ℝ (B c).ker, rfl⟩
  have heqv : ∀ᶠ x in 𝓝 c, ∃ e : (B c).ker ≃L[ℝ] (B x).ker,
      (∀ k : (B c).ker, (e k : V) = P x k) ∧
      ‖e.toContinuousLinearMap‖ ≤ 2 ∧ ‖e.symm.toContinuousLinearMap‖ ≤ 2 := by
    simpa only [hU.nhdsWithin_eq hc] using
      eventuallyWithin_metricKernelProjection_equiv_norm_le_two hc A B hA hB hp hs
  have hg : ∀ᶠ x in 𝓝 c, x ∈ G := hG.mem_nhds hcG
  obtain ⟨O, hsub, hO, hcO⟩ := mem_nhds_iff.mp (hg.and heqv)
  have hOU : O ⊆ U := fun _ hx => (hsub hx).1.1
  have hInv (x : T) (hx : x ∈ O) : (M x).IsInvertible := (hsub hx).1.2
  refine ⟨O, hO, hcO, hOU, hInv, ?_, ?_⟩
  · intro x hx
    have hi : ContDiffAt ℝ ∞ (fun y => (M y).inverse) x :=
      (hInv x hx).contDiffAt_map_inverse.comp x (hM.contDiffAt (hU.mem_nhds (hOU hx)))
    exact (hi.clm_comp contDiffAt_const).contDiffWithinAt
  · intro x hx
    obtain ⟨e, he, hf, hi⟩ := (hsub hx).2
    have hleft (k : (B c).ker) : R x (P x k) = k := (hInv x hx).inverse_apply_self k
    have hpre (v : (B x).ker) : P x (e.symm v) = (v : V) :=
      (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply v))
    have hback (v : (B x).ker) : R x (v : V) = e.symm v := by
      rw [← hpre v]
      exact hleft (e.symm v)
    refine ⟨hleft, fun v => (congrArg (P x) (hback v)).trans (hpre v), ?_, ?_⟩
    · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro k
      rw [← he k]
      exact (e.toContinuousLinearMap.le_opNorm k).trans
        (mul_le_mul_of_nonneg_right hf (norm_nonneg k))
    · have hsame : (R x).comp (B x).ker.subtypeL = e.symm.toContinuousLinearMap := by
        apply ContinuousLinearMap.ext
        exact hback
      rw [hsame]
      exact hi

section RecoverMarks

variable {I K H Z : Type*} [Fintype I]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup Z] [Module ℝ Z]
    {q : I → K} (a : MarkedKernelCoordinates q ℝ)

private theorem mark_rebuild (k : K) :
    Fintype.linearCombination ℝ q (a.read k) + (a.freePart k : K) = k := by
  change Fintype.linearCombination ℝ q (a.read k) +
    (k - Fintype.linearCombination ℝ q (a.read k)) = k
  abel

private theorem ext_on_marks_free {F G : K →ₗ[ℝ] Z}
    (hmark : ∀ i, F (q i) = G (q i)) (hfree : ∀ k : a.read.ker, F k = G k) : F = G := by
  apply LinearMap.ext
  intro k
  have hm : F (Fintype.linearCombination ℝ q (a.read k)) =
      G (Fintype.linearCombination ℝ q (a.read k)) := by
    simp only [Fintype.linearCombination_apply,map_sum,map_smul,hmark]
  calc
    F k = F (Fintype.linearCombination ℝ q (a.read k) + (a.freePart k : K)) :=
      congrArg F (mark_rebuild a k).symm
    _ = G (Fintype.linearCombination ℝ q (a.read k) + (a.freePart k : K)) := by rw [map_add,map_add,hm,hfree]
    _ = G k := congrArg G (mark_rebuild a k)

private def recoveredFrameMap (x : I → K) : K →ₗ[ℝ] K :=
  a.displacement x a.read.ker.subtype

private theorem recoveredFrameMap_center : recoveredFrameMap a q = LinearMap.id := by
  apply ext_on_marks_free a
  · intro i
    exact a.displacement_mark _ _ i
  · intro k
    exact a.displacement_free _ _ k

/-- A pivot on the entire nominated frame and its fixed complementary
space is open. It tests exactly the coordinates used to reconstruct the
kernel, including cross terms from the other three points. -/
private theorem recoveredFrameMap_pivot :
    ∃ O : Set (I → RealRowCoordinates K), IsOpen O ∧
      (fun i => realRowCoordinates K (q i)) ∈ O ∧
      ∀ x : I → K, (fun i => realRowCoordinates K (x i)) ∈ O →
        Function.Bijective (recoveredFrameMap a x) := by
  classical
  let b := finBasis ℝ K
  let E := realRowCoordinates K
  let T (z : I → RealRowCoordinates K) (j : Fin (finrank ℝ K)) :=
    (∑ i : I, a.read (b j) i • z i) + E (a.freePart (b j) : K)
  have ht (x : I → K) (j) : T (fun i => E (x i)) j = E (recoveredFrameMap a x (b j)) := by
    simp [T,recoveredFrameMap,MarkedKernelCoordinates.displacement,Fintype.linearCombination_apply]
  have hT : Continuous T := continuous_pi fun j =>
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).const_smul (a.read (b j) i))).add continuous_const
  let O := {z | LinearIndependent ℝ (T z)}
  have hi : LinearIndependent ℝ (fun j => E (b j)) :=
    b.linearIndependent.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  have h₀ : (fun i => E (q i)) ∈ O := by
    change LinearIndependent ℝ (T (fun i => E (q i)))
    rw [funext (ht q),recoveredFrameMap_center]
    exact hi
  refine ⟨O,isOpen_setOfPred_linearIndependent.preimage hT,h₀,?_⟩
  intro x hx
  have hlin : LinearIndependent ℝ (fun j => recoveredFrameMap a x (b j)) := by
    apply LinearIndependent.of_comp E.toLinearMap
    change LinearIndependent ℝ (fun j => E (recoveredFrameMap a x (b j)))
    rwa [← funext (ht x)]
  have hs := hlin.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis b).symm
  have hsur : Function.Surjective (recoveredFrameMap a x) := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hs]
    exact span_le.mpr fun _ ⟨j,hj⟩ => ⟨b j,hj⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsur,hsur⟩

/-- If the inverse chart returns the marked rows from the given graph,
and uses the original graph on the free part, its image is the given graph. -/
private theorem recoveredMark_range (base : K →ₗ[ℝ] Z) (inc : H →ₗ[ℝ] Z)
    (g : K →ₗ[ℝ] H) (x : I → K) (w : I → Z)
    (hx : Function.Surjective (recoveredFrameMap a x))
    (hw : ∀ i, base (q i)+w i = (base + inc.comp g) (x i)) :
    (base + a.displacement w ((inc.comp g).comp a.read.ker.subtype)).range =
      (base + inc.comp g).range := by
  let M := base + inc.comp g
  have he : base + a.displacement w ((inc.comp g).comp a.read.ker.subtype) =
      M.comp (recoveredFrameMap a x) := by
    apply ext_on_marks_free a
    · intro j
      change base (q j) + a.displacement w _ (q j) = M (a.displacement x _ (q j))
      rw [a.displacement_mark,a.displacement_mark]
      exact hw j
    · intro k
      change base (k : K) + a.displacement w _ (k : K) = M (a.displacement x _ (k : K))
      rw [a.displacement_free,a.displacement_free]
      rfl
  rw [he,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hx)]

end RecoverMarks

section Grassmann

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (K H : Submodule ℝ V)

def algebraicGraphLift (g : K →ₗ[ℝ] H) : K →ₗ[ℝ] V := K.subtype + H.subtype.comp g

/-- Every complement in the affine Grassmann chart is represented by
one graph. The inverse takes the projection along the actual plane. -/
theorem existsUnique_algebraicGraph (hc : IsCompl K H) (K' : Submodule ℝ V) (hc' : IsCompl K' H) :
    ∃! g : K →ₗ[ℝ] H, (algebraicGraphLift K H g).range = K' := by
  let g : K →ₗ[ℝ] H := -((H.projectionOnto K' hc'.symm).comp K.subtype)
  have h (k : K) : algebraicGraphLift K H g k = (K'.projectionOnto H hc' (k : V) : V) := by
    have he := Submodule.projection_add_projection_eq_self hc' (k : V)
    change (K'.projectionOnto H hc' (k : V) : V) + (H.projectionOnto K' hc'.symm (k : V) : V) = k at he
    change (k : V) + -(H.projectionOnto K' hc'.symm (k : V) : V) = _
    simpa only [sub_eq_add_neg] using (eq_sub_of_add_eq he).symm
  have heq : (algebraicGraphLift K H g).range = K' := by
    ext v
    constructor
    · rintro ⟨k,rfl⟩
      rw [h]
      exact (K'.projectionOnto H hc' _).property
    · intro hv
      obtain ⟨k,z,he,_⟩ := Submodule.existsUnique_add_of_isCompl hc v
      have hproj := congrArg (K'.projectionOnto H hc') he
      rw [map_add,Submodule.projectionOnto_apply_right,add_zero,
        Submodule.projectionOnto_apply_of_mem_left hc' hv] at hproj
      exact ⟨k,(h k).trans (congrArg Subtype.val hproj)⟩
  refine ⟨g,heq,?_⟩
  intro f hf
  apply LinearMap.ext
  intro k
  have hv : algebraicGraphLift K H f k ∈ (algebraicGraphLift K H g).range := by
    rw [heq,← hf]
    exact ⟨k,rfl⟩
  obtain ⟨j,hj⟩ := hv
  have he := congrArg (K.projectionOnto H hc) hj
  change K.projectionOnto H hc ((j : V)+(g j : V)) = K.projectionOnto H hc ((k : V)+(f k : V)) at he
  simp only [map_add,Submodule.projectionOnto_apply_left,Submodule.projectionOnto_apply_right,add_zero] at he
  subst j
  apply Subtype.ext
  change (k : V) + (g k : V) = (k : V) + (f k : V) at hj
  exact (add_left_cancel hj).symm

end Grassmann

section LeftFrameContinuation

variable {κ K H Z X : Type*} [Fintype κ] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

private def graphEvaluationChange (B : Z →ₗ[ℝ] Module.Dual ℝ X) (inc : H →ₗ[ℝ] Z) :
    (K →ₗ[ℝ] H) →ₗ[ℝ] (K →ₗ[ℝ] Module.Dual ℝ X) where
  toFun g := (B.comp inc).comp g
  map_add' f g := by ext k x; simp
  map_smul' c f := by ext k x; simp

private theorem kernel_finrank_near_of_range_le {T D Y : Type*} [TopologicalSpace T] [Zero T]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : D ≃ₗ[ℝ] Y) (F₀ : K →ₗ[ℝ] D) (F : T → K →ₗ[ℝ] D) (hzero : F 0 = F₀)
    (hcont : ∀ j, Continuous (fun z => E (F z j))) (hsub : ∀ z, (F z).range ≤ F₀.range) :
    ∀ᶠ z in 𝓝 0, finrank ℝ (F z).ker = finrank ℝ F₀.ker := by
  classical
  letI : AddCommGroup F₀.range := Module.addCommMonoidToAddCommGroup ℝ
  let b := finBasis ℝ F₀.range
  choose k hk using fun i : Fin (finrank ℝ F₀.range) => (b i).property
  let y (z : T) (i : Fin (finrank ℝ F₀.range)) := E (F z (k i))
  have hy : Continuous y := continuous_pi fun i => hcont (k i)
  let emb : F₀.range →ₗ[ℝ] Y := E.toLinearMap.comp F₀.range.subtype
  have hi : Function.Injective emb := E.injective.comp Subtype.val_injective
  have hy₀ : y 0 = emb ∘ b := by
    funext i
    change E (F 0 (k i)) = E (b i : D)
    rw [hzero, hk i]
  have hlin : LinearIndependent ℝ (y 0) := by
    rw [hy₀]
    exact b.linearIndependent.map' emb (LinearMap.ker_eq_bot.mpr hi)
  filter_upwards [hy.continuousAt.eventually
    (isOpen_setOfPred_linearIndependent.mem_nhds hlin)] with z hz
  letI : AddCommGroup (F z).range := Module.addCommMonoidToAddCommGroup ℝ
  let v (i : Fin (finrank ℝ F₀.range)) : (F z).range := ⟨F z (k i), ⟨k i, rfl⟩⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (E.toLinearMap.comp (F z).range.subtype) hz
  have hrange := Submodule.eq_of_le_of_finrank_le (hsub z) (by simpa using hv.fintype_card_le_finrank)
  have hdim := (F z).finrank_range_add_finrank_ker
  rw [hrange] at hdim
  exact Nat.add_left_cancel (hdim.trans F₀.finrank_range_add_finrank_ker.symm)

/-- If the complementary evaluations land in the original image, that image
and hence the left nullity persist near the center of the graph chart. -/
private theorem graphLeftKernel_finrank_near (B : Z →ₗ[ℝ] Module.Dual ℝ X)
    (base : K →ₗ[ℝ] Z) (inc : H →ₗ[ℝ] Z)
    (hinc : (B.comp inc).range ≤ (B.comp base).range) :
    ∀ᶠ z in 𝓝 (0 : RealRowCoordinates (K →ₗ[ℝ] H)),
      finrank ℝ (B.comp (base + inc.comp ((realRowCoordinates (K →ₗ[ℝ] H)).symm z))).ker =
        finrank ℝ (B.comp base).ker := by
  let S := realRowCoordinates (K →ₗ[ℝ] H)
  let E := realRowCoordinates (Module.Dual ℝ X)
  let F₀ := B.comp base
  let F := fun z => B.comp (base + inc.comp (S.symm z))
  apply kernel_finrank_near_of_range_le E F₀ F
  · apply LinearMap.ext
    intro j
    change B (base j + inc (S.symm 0 j)) = B (base j)
    simp
  · intro j
    let A := ((E.toLinearMap.comp ((graphEvaluationChange B inc).flip j)).comp
      S.symm.toLinearMap).toContinuousLinearMap
    have he (z) : E (F z j) = E (F₀ j) + A z := by
      change E (B (base j + inc (S.symm z j))) = E (B (base j)) + E (B (inc (S.symm z j)))
      rw [map_add, map_add]
    simp_rw [he]
    exact continuous_const.add A.continuous
  · rintro z _ ⟨j, rfl⟩
    change B (base j + inc (S.symm z j)) ∈ F₀.range
    rw [map_add]
    exact F₀.range.add_mem ⟨j, rfl⟩ (hinc ⟨S.symm z j, rfl⟩)

/-- The pulled-back left kernel is measured on the original kernel
space. Under the graph its Schur-continued basis is an actual basis,
and its coordinates vary continuously at the original graph. -/
private theorem graphLeftFrame_continues (B : Z →ₗ[ℝ] Module.Dual ℝ X)
    (base : K →ₗ[ℝ] Z) (inc : H →ₗ[ℝ] Z) (L : Basis κ ℝ (B.comp base).ker) :
    ∃ x : RealRowCoordinates (K →ₗ[ℝ] H) → κ → RealRowCoordinates K,
      (∀ j, x 0 j = realRowCoordinates K (L j : K)) ∧
      (∀ j, ContDiffAt ℝ ∞ (fun z => x z j) 0) ∧
      ∀ᶠ z in 𝓝 0,
        let g := (realRowCoordinates (K →ₗ[ℝ] H)).symm z
        let F := B.comp (base + inc.comp g)
        finrank ℝ F.ker = finrank ℝ (B.comp base).ker →
          ∃ L' : Basis κ ℝ F.ker, ∀ j, (L' j : K) = (realRowCoordinates K).symm (x z j) := by
  let S := realRowCoordinates (K →ₗ[ℝ] H)
  let E := realRowCoordinates (K →ₗ[ℝ] Module.Dual ℝ X)
  let M := E.symm.toLinearMap
  let c := E (B.comp base)
  have hc : M c = B.comp base := E.symm_apply_apply _
  let L₀ : Basis κ ℝ (M c).ker := L.map (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker hc.symm))
  obtain ⟨Z',hZ,hsm,hnear⟩ := exists_cubic_kernel_basis_sections M c L₀
  let T := ((E.toLinearMap.comp (graphEvaluationChange B inc)).comp S.symm.toLinearMap).toContinuousLinearMap
  let A (s : RealRowCoordinates (K →ₗ[ℝ] H)) := c + T s
  have hA : ContDiff ℝ ∞ A := contDiff_const.add T.contDiff
  have h₀ : A 0 = c := by simp [A]
  have he (s) : M (A s) = B.comp (base + inc.comp (S.symm s)) := by
    change E.symm (c + E ((B.comp inc).comp (S.symm s))) = _
    simp only [map_add,c,LinearEquiv.symm_apply_apply]
    ext k y
    simp
  let out := ((cubicKernelCoordinatesEquiv K).symm.trans (realRowCoordinates K)).toContinuousLinearEquiv
  refine ⟨fun s j => out (Z' (A s) j),?_,?_,?_⟩
  · intro j
    change out (Z' (A 0) j) = realRowCoordinates K (L j : K)
    rw [h₀,hZ]
    change realRowCoordinates K ((cubicKernelCoordinatesEquiv K).symm
      (cubicKernelCoordinatesEquiv K (L₀ j : K))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · intro j
    have reg : ContDiffAt ℝ ∞ (fun v => Z' v j) (A 0) := by rw [h₀]; exact hsm j
    exact out.contDiff.contDiffAt.comp 0 (reg.comp 0 hA.contDiffAt)
  have hAc : Tendsto A (𝓝 0) (𝓝 c) := by
    rw [← h₀]
    exact hA.continuous.continuousAt.tendsto
  have hev := hAc.eventually hnear
  filter_upwards [hev] with s hs
  dsimp only
  intro hr
  have hdim : finrank ℝ (M (A s)).ker = finrank ℝ (M c).ker := by
    rw [he s,hc]
    exact hr
  obtain ⟨L₁,hL₁⟩ := hs hdim
  let L' := L₁.map (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (he s)))
  refine ⟨L',fun j => ?_⟩
  change (L₁ j : K) = (realRowCoordinates K).symm (realRowCoordinates K
    ((cubicKernelCoordinatesEquiv K).symm (Z' (A s) j)))
  rw [LinearEquiv.symm_apply_apply,hL₁]

/-- A common neighborhood works for all four continued bases and for the
joint marked-frame pivot. Use abstract kernel and complement spaces here. -/
private theorem markedGraph_bases_near {r : ℕ} (B : Fin 4 → Z →ₗ[ℝ] Module.Dual ℝ X)
    (base : K →ₗ[ℝ] Z) (inc : H →ₗ[ℝ] Z)
    (L : (i : Fin 4) → Basis (Fin r) ℝ ((B i).comp base).ker)
    (a : MarkedKernelCoordinates (fun k : Fin 4 × Fin r => (L k.1 k.2 : K)) ℝ) :
    ∃ U : Set (RealRowCoordinates (K →ₗ[ℝ] H)), IsOpen U ∧ 0 ∈ U ∧
      ∀ g : K →ₗ[ℝ] H, realRowCoordinates _ g ∈ U →
        (∀ i, finrank ℝ ((B i).comp (base + inc.comp g)).ker = finrank ℝ ((B i).comp base).ker) →
        ∃ L' : (i : Fin 4) → Basis (Fin r) ℝ ((B i).comp (base + inc.comp g)).ker,
          Function.Bijective (recoveredFrameMap a (fun k => (L' k.1 k.2 : K))) := by
  classical
  let S := realRowCoordinates (K →ₗ[ℝ] H)
  let Y := realRowCoordinates K
  choose x hx hsm hL using fun i : Fin 4 => graphLeftFrame_continues (B i) base inc (L i)
  let y (s : RealRowCoordinates (K →ₗ[ℝ] H)) (k : Fin 4 × Fin r) := x k.1 s k.2
  have hy (k : Fin 4 × Fin r) : y 0 k = Y (L k.1 k.2 : K) := hx k.1 k.2
  have hcy : ContinuousAt y 0 := continuousAt_pi.mpr fun k => (hsm k.1 k.2).continuousAt
  obtain ⟨O,hO,h₀,hbasis⟩ := recoveredFrameMap_pivot a
  have hyO : ∀ᶠ s in 𝓝 0, y s ∈ O :=
    hcy.eventually (hO.mem_nhds (show y 0 ∈ O from (funext hy).symm ▸ h₀))
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (hyO.and (Filter.eventually_all.mpr hL))
  refine ⟨U,ho,hu,?_⟩
  intro g hg hdim
  obtain ⟨hgood,hn⟩ := hU hg
  have lift (i : Fin 4) : ∃ frame : Basis (Fin r) ℝ ((B i).comp (base + inc.comp g)).ker,
      ∀ j, (frame j : K) = Y.symm (x i (S g) j) := by
    have h := hn i
    change (finrank ℝ ((B i).comp (base + inc.comp (S.symm (S g)))).ker =
      finrank ℝ ((B i).comp base).ker →
        ∃ L' : Basis (Fin r) ℝ ((B i).comp (base + inc.comp (S.symm (S g)))).ker,
          ∀ j, (L' j : K) = Y.symm (x i (S g) j)) at h
    rw [show S.symm (S g) = g from S.symm_apply_apply g] at h
    exact h (hdim i)
  choose frame hit using lift
  refine ⟨frame,hbasis _ ?_⟩
  have coord : (fun k : Fin 4 × Fin r => Y (frame k.1 k.2 : K)) = y (S g) :=
    funext fun k => (congrArg Y (hit k.1 k.2)).trans (Y.apply_symm_apply _)
  rwa [coord]

private theorem markedGraph_neighborhood_of_frames {r : ℕ}
    (B : Fin 4 → Z →ₗ[ℝ] Module.Dual ℝ X) (base : K →ₗ[ℝ] Z) (inc : H →ₗ[ℝ] Z)
    (L : (i : Fin 4) → Basis (Fin r) ℝ ((B i).comp base).ker)
    (a : MarkedKernelCoordinates (fun k : Fin 4 × Fin r => (L k.1 k.2 : K)) ℝ)
    (out : (K →ₗ[ℝ] H) → Prop)
    (finish : ∀ g : K →ₗ[ℝ] H,
      ∀ frame : (i : Fin 4) → Basis (Fin r) ℝ ((B i).comp (base + inc.comp g)).ker,
      Function.Bijective (recoveredFrameMap a (fun k => (frame k.1 k.2 : K))) → out g) :
    ∃ U : Set (RealRowCoordinates (K →ₗ[ℝ] H)), IsOpen U ∧ 0 ∈ U ∧
      ∀ g : K →ₗ[ℝ] H, realRowCoordinates _ g ∈ U →
        (∀ i,finrank ℝ ((B i).comp (base + inc.comp g)).ker = finrank ℝ ((B i).comp base).ker) → out g := by
  obtain ⟨U,op,center,localFrames⟩ := markedGraph_bases_near B base inc L a
  refine ⟨U,op,center,?_⟩
  intro g nearby equal
  obtain ⟨frame,bij⟩ := localFrames g nearby equal
  exact finish g frame bij

end LeftFrameContinuation

section FourActualGraphs

private local instance (priority := low) reconstructionSubspaceGroup {A : Type*}
    [AddCommMonoid A] [Module ℝ A] (H : Submodule ℝ A) : AddCommGroup H :=
  Module.addCommMonoidToAddCommGroup ℝ

variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) ℝ (rightAt W C (u i)))
    (L : (i : Fin 4) → Basis (Fin r) ℝ (leftAt W C (u i)))
    (a : MarkedKernelCoordinates (fourMarkedLeft W C u L) ℝ)

abbrev FourGrassmannMap := C.ker →ₗ[ℝ] fourFreeDirections W C u R

def fourComplementInclusion : fourFreeDirections W C u R →ₗ[ℝ] W :=
  (fourRightAnnihilator W C u R).subtype.comp (fourFreeDirections W C u R).subtype

def fourGrassmannLift (g : FourGrassmannMap W C u R) : C.ker →ₗ[ℝ] W :=
  C.ker.subtype + (fourComplementInclusion W C u R).comp g

def fourGrassmannLeft (g : FourGrassmannMap W C u R) (i : Fin 4) : Submodule ℝ C.ker :=
  ((W.subtype.flip (u i)).comp (fourGrassmannLift W C u R g)).ker

/-- Before the mixed readings are frozen, each marked displacement ranges
in the entire intersection of the common annihilator and the left radical. -/
def fourUnfrozenRows (i : Fin 4) : Submodule ℝ W :=
  fourRightAnnihilator W C u R ⊓ (W.subtype.flip (u i)).ker

private theorem fourGrassmannLift_mem (g : FourGrassmannMap W C u R) (k : C.ker) :
    fourGrassmannLift W C u R g k ∈ fourRightAnnihilator W C u R :=
  add_mem (fourRightAnnihilator_contains_kernel W C u R k.property) (g k).val.property

/-- The original right kernels persist along any graph whose range is the
new measurement kernel, since all its forms kill the original right bases. -/
theorem fourGrassmann_rightAt_le (C' : W →ₗ[ℝ] E) (g : FourGrassmannMap W C u R)
    (he : (fourGrassmannLift W C u R g).range = C'.ker) (i : Fin 4) :
    rightAt W C (u i) ≤ rightAt W C' (u i) := by
  have hX : C'.ker ≤ fourRightAnnihilator W C u R := by
    rw [← he]
    rintro _ ⟨k, rfl⟩
    exact fourGrassmannLift_mem W C u R g k
  intro x hx
  apply LinearMap.ext
  intro w
  let f := ((w : W) : LinearMap.BilinForm ℝ X) (u i)
  have hz : f.comp (rightAt W C (u i)).subtype = 0 := by
    apply (R i).ext
    intro j
    exact (mem_fourRightAnnihilator W C u R w).mp (hX w.property) i j
  exact DFunLike.congr_fun hz (⟨x,hx⟩ : rightAt W C (u i))

private theorem fourComplement_evaluation_range_le (i : Fin 4) :
    ((W.subtype.flip (u i)).comp (fourComplementInclusion W C u R)).range ≤
      ((W.subtype.flip (u i)).comp C.ker.subtype).range := by
  let F := (W.subtype.flip (u i)).comp C.ker.subtype
  have hright : F.range.dualCoannihilator = rightAt W C (u i) :=
    LinearMap.dualCoannihilator_range_eq_ker_flip F
  rintro _ ⟨v, rfl⟩
  let f := (W.subtype.flip (u i)) (fourComplementInclusion W C u R v)
  change f ∈ F.range
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := F.range), hright,
    Submodule.mem_dualAnnihilator]
  intro x hx
  have hz : f.comp (rightAt W C (u i)).subtype = 0 := by
    apply (R i).ext
    intro j
    exact (mem_fourRightAnnihilator W C u R (fourComplementInclusion W C u R v)).mp v.val.property i j
  exact DFunLike.congr_fun hz (⟨x, hx⟩ : rightAt W C (u i))

private theorem four_graph_left_kernel_window {K H Z : Type*}
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup Z] [Module ℝ Z] (B : Fin 4 → Z →ₗ[ℝ] Module.Dual ℝ X)
    (base : K →ₗ[ℝ] Z) (inc : H →ₗ[ℝ] Z)
    (hinc : ∀ i, ((B i).comp inc).range ≤ ((B i).comp base).range) :
    ∃ U : Set (RealRowCoordinates (K →ₗ[ℝ] H)), IsOpen U ∧ 0 ∈ U ∧
      ∀ g : K →ₗ[ℝ] H, realRowCoordinates _ g ∈ U → ∀ i : Fin 4,
        finrank ℝ ((B i).comp (base + inc.comp g)).ker = finrank ℝ ((B i).comp base).ker := by
  let S := realRowCoordinates (K →ₗ[ℝ] H)
  let holds (g : K →ₗ[ℝ] H) (i : Fin 4) :=
    finrank ℝ ((B i).comp (base + inc.comp g)).ker = finrank ℝ ((B i).comp base).ker
  have each (i : Fin 4) : ∀ᶠ z in 𝓝 (0 : RealRowCoordinates (K →ₗ[ℝ] H)), holds (S.symm z) i :=
    graphLeftKernel_finrank_near (K := K) (H := H) (Z := Z) (X := X) (B i) base inc (hinc i)
  have hall : ∀ᶠ z in 𝓝 (0 : RealRowCoordinates (K →ₗ[ℝ] H)), ∀ i, holds (S.symm z) i :=
    Filter.eventually_all.mpr each
  obtain ⟨U, hU, hopen, hzero⟩ := mem_nhds_iff.mp hall
  refine ⟨U, hopen, hzero, ?_⟩
  intro g hg i
  have h : holds (S.symm (S g)) i := hU hg i
  rw [S.symm_apply_apply] at h
  exact h

/-- All four left nullities are constant on one open neighborhood of the
original graph in its actual parameter space. -/
theorem fourGrassmann_left_finrank_near :
    ∃ U : Set (RealRowCoordinates (FourGrassmannMap W C u R)), IsOpen U ∧ 0 ∈ U ∧
      ∀ g : FourGrassmannMap W C u R, realRowCoordinates _ g ∈ U → ∀ i : Fin 4,
        finrank ℝ (fourGrassmannLeft W C u R g i) = finrank ℝ (leftAt W C (u i)) :=
  four_graph_left_kernel_window (K := C.ker) (H := fourFreeDirections W C u R) (Z := W) (X := X)
    (fun i => W.subtype.flip (u i)) C.ker.subtype (fourComplementInclusion W C u R)
    (fourComplement_evaluation_range_le W C u R)

private theorem four_recovered_differences (g : FourGrassmannMap W C u R)
    (frame : (i : Fin 4) → Basis (Fin r) ℝ (fourGrassmannLeft W C u R g i))
    (hz : Function.Bijective (recoveredFrameMap a (fun k => (frame k.1 k.2 : C.ker)))) :
    ∃ v : (k : FourCubicIndex r) → fourUnfrozenRows W C u R k.1,
          (∀ k : FourCubicIndex r, fourGrassmannLift W C u R g (frame k.1 k.2 : C.ker) =
            ((L k.1 k.2 : C.ker) : W) + (v k : W)) ∧
          (C.ker.subtype + a.displacement (fun k => (v k : W))
            ((fourComplementInclusion W C u R).comp (g.comp a.read.ker.subtype))).range =
              (fourGrassmannLift W C u R g).range := by
  let X₀ := fourRightAnnihilator W C u R
  let q := fourMarkedLeft W C u L
  let inc := fourComplementInclusion W C u R
  let z (k : FourCubicIndex r) := (frame k.1 k.2 : C.ker)
  let v (k : FourCubicIndex r) := fourGrassmannLift W C u R g (z k) + (-1 : ℝ) • (q k : W)
  have hmem (k : FourCubicIndex r) : v k ∈ fourUnfrozenRows W C u R k.1 := by
    constructor
    · exact X₀.add_mem (fourGrassmannLift_mem W C u R g (z k))
        (X₀.smul_mem (-1 : ℝ) (fourRightAnnihilator_contains_kernel W C u R (q k).property))
    · change W.subtype.flip (u k.1) (fourGrassmannLift W C u R g (z k) + (-1 : ℝ) • (q k : W)) = 0
      rw [map_add,map_smul,show W.subtype.flip (u k.1) (fourGrassmannLift W C u R g (z k)) = 0
        from (frame k.1 k.2).property,show W.subtype.flip (u k.1) (q k : W) = 0
        from (L k.1 k.2).property,smul_zero,add_zero]
  have hmark (k) : (q k : W) + v k = fourGrassmannLift W C u R g (z k) := by
    let w := fourGrassmannLift W C u R g (z k)
    change (q k : W) + (w + (-1 : ℝ) • (q k : W)) = w
    calc
      _ = w + ((1 : ℝ) • (q k : W) + (-1 : ℝ) • (q k : W)) := by
        rw [one_smul,add_left_comm (q k : W)]
      _ = w := by rw [← add_smul,add_neg_cancel,zero_smul,add_zero]
  exact ⟨fun k => ⟨v k,hmem k⟩,fun k => (hmark k).symm,
    recoveredMark_range a C.ker.subtype inc g z v hz.2 hmark⟩

private def fourRecoveredAt (g : FourGrassmannMap W C u R) : Prop :=
  ∃ (L' : (i : Fin 4) → Basis (Fin r) ℝ (fourGrassmannLeft W C u R g i))
    (v : (k : FourCubicIndex r) → fourUnfrozenRows W C u R k.1),
    (∀ k : FourCubicIndex r, fourGrassmannLift W C u R g (L' k.1 k.2 : C.ker) =
      ((L k.1 k.2 : C.ker) : W) + (v k : W)) ∧
    (C.ker.subtype + a.displacement (fun k => (v k : W))
      ((fourComplementInclusion W C u R).comp (g.comp a.read.ker.subtype))).range =
        (fourGrassmannLift W C u R g).range

private theorem fourRecoveredAt_of_frame (g : FourGrassmannMap W C u R)
    (frame : (i : Fin 4) → Basis (Fin r) ℝ (fourGrassmannLeft W C u R g i))
    (bij : Function.Bijective (recoveredFrameMap a (fun k => (frame k.1 k.2 : C.ker)))) :
    fourRecoveredAt W C u R L a g :=
  ⟨frame,four_recovered_differences W C u R L a g frame bij⟩

/-- Every nearby Grassmann graph of equal left nullities yields the
actual full row list in the common annihilator. The completion is
precisely the restriction of its own graph map. The new marked and free
parameters reconstruct this same graph in both directions. -/
theorem fourPoint_recover_nearby_grassmann (a : MarkedKernelCoordinates (fourMarkedLeft W C u L) ℝ) :
    ∃ U : Set (RealRowCoordinates (FourGrassmannMap W C u R)), IsOpen U ∧ 0 ∈ U ∧
      ∀ g : FourGrassmannMap W C u R, realRowCoordinates _ g ∈ U →
        (∀ i, finrank ℝ (fourGrassmannLeft W C u R g i) = finrank ℝ (leftAt W C (u i))) →
        ∃ (L' : (i : Fin 4) → Basis (Fin r) ℝ (fourGrassmannLeft W C u R g i))
          (v : (k : FourCubicIndex r) → fourUnfrozenRows W C u R k.1),
          (∀ k : FourCubicIndex r, fourGrassmannLift W C u R g (L' k.1 k.2 : C.ker) =
            ((L k.1 k.2 : C.ker) : W) + (v k : W)) ∧
          (C.ker.subtype + a.displacement (fun k => (v k : W))
            ((fourComplementInclusion W C u R).comp (g.comp a.read.ker.subtype))).range =
              (fourGrassmannLift W C u R g).range := by
  classical
  let inc := fourComplementInclusion W C u R
  let eval : Fin 4 → W →ₗ[ℝ] Module.Dual ℝ X := fun i => W.subtype.flip (u i)
  let base : C.ker →ₗ[ℝ] W := C.ker.subtype
  let frames : (i : Fin 4) → Basis (Fin r) ℝ ((eval i).comp base).ker := fun i => L i
  let coord : MarkedKernelCoordinates (fun k : Fin 4 × Fin r => (frames k.1 k.2 : C.ker)) ℝ := a
  change ∃ U : Set (RealRowCoordinates (FourGrassmannMap W C u R)), IsOpen U ∧ 0 ∈ U ∧
    ∀ g : FourGrassmannMap W C u R, realRowCoordinates _ g ∈ U →
      (∀ i,finrank ℝ ((eval i).comp (base + inc.comp g)).ker = finrank ℝ ((eval i).comp base).ker) →
      fourRecoveredAt W C u R L a g
  exact markedGraph_neighborhood_of_frames (K := ↥C.ker)
    (H := ↥(fourFreeDirections W C u R)) (Z := ↥W) (X := X) (r := r)
    eval base inc frames coord (fourRecoveredAt W C u R L a) (fourRecoveredAt_of_frame W C u R L a)

private theorem apply_on_graph_neighborhood {G Y : Type*} [TopologicalSpace Y] [Zero Y]
    (encode : G → Y) (P Q : G → Prop)
    (hrec : ∃ U : Set Y, IsOpen U ∧ 0 ∈ U ∧ ∀ g, encode g ∈ U → P g → Q g)
    (hnear : ∃ V : Set Y, IsOpen V ∧ 0 ∈ V ∧ ∀ g, encode g ∈ V → P g) :
    ∃ U : Set Y, IsOpen U ∧ 0 ∈ U ∧ ∀ g, encode g ∈ U → Q g := by
  obtain ⟨U,hU,hzeroU,hrecover⟩ := hrec
  obtain ⟨V,hV,hzeroV,hP⟩ := hnear
  exact ⟨U ∩ V,hU.inter hV,⟨hzeroU,hzeroV⟩,fun g hg => hrecover g hg.1 (hP g hg.2)⟩

/-- The actual graph keeps the four left dimensions on a common neighborhood,
so its complete marked reconstruction needs no independent dimension data. -/
theorem fourPoint_recover_nearby_grassmann_of_graph
    (a : MarkedKernelCoordinates (fourMarkedLeft W C u L) ℝ) :
    ∃ U : Set (RealRowCoordinates (FourGrassmannMap W C u R)), IsOpen U ∧ 0 ∈ U ∧
      ∀ g : FourGrassmannMap W C u R, realRowCoordinates _ g ∈ U →
        ∃ (L' : (i : Fin 4) → Basis (Fin r) ℝ (fourGrassmannLeft W C u R g i))
          (v : (k : FourCubicIndex r) → fourUnfrozenRows W C u R k.1),
          (∀ k : FourCubicIndex r, fourGrassmannLift W C u R g (L' k.1 k.2 : C.ker) =
            ((L k.1 k.2 : C.ker) : W) + (v k : W)) ∧
          (C.ker.subtype + a.displacement (fun k => (v k : W))
            ((fourComplementInclusion W C u R).comp (g.comp a.read.ker.subtype))).range =
              (fourGrassmannLift W C u R g).range := by
  let G := FourGrassmannMap W C u R
  let dims (g : G) := ∀ i, finrank ℝ (fourGrassmannLeft W C u R g i) = finrank ℝ (leftAt W C (u i))
  change ∃ U : Set (RealRowCoordinates G), IsOpen U ∧ 0 ∈ U ∧
    ∀ g : G, realRowCoordinates G g ∈ U → fourRecoveredAt W C u R L a g
  exact apply_on_graph_neighborhood (realRowCoordinates G) dims (fourRecoveredAt W C u R L a)
    (fourPoint_recover_nearby_grassmann W C u R L a) (fourGrassmann_left_finrank_near W C u R)

/-- The graph variable ranges over every actual held plane in this
Grassmann chart. In particular, supplying a plane here does not require
supplying a representing graph. -/
theorem fourPoint_grassmann_chart_surjective (K' : Submodule ℝ W)
    (hK : K' ≤ fourRightAnnihilator W C u R)
    (hcomp : IsCompl (K'.comap (fourRightAnnihilator W C u R).subtype) (fourFreeDirections W C u R)) :
    ∃ g : FourGrassmannMap W C u R, (fourGrassmannLift W C u R g).range = K' := by
  let X₀ := fourRightAnnihilator W C u R
  let K₀ := C.ker.comap X₀.subtype
  let H := fourFreeDirections W C u R
  let A := kernelInsideFourAnnihilator W C u R
  let plane : Submodule ℝ X₀ := K'.comap X₀.subtype
  have first : IsCompl K₀ H := fourFreeDirections_isCompl W C u R
  have second : IsCompl plane H := hcomp
  obtain ⟨f,hf,_⟩ := existsUnique_algebraicGraph (V := ↥X₀) K₀ H first plane second
  let g : FourGrassmannMap W C u R := f.comp A.toLinearMap
  have eval (k : C.ker) : fourGrassmannLift W C u R g k =
      X₀.subtype (algebraicGraphLift K₀ H f (A k)) := rfl
  refine ⟨g,?_⟩
  ext w
  constructor
  · rintro ⟨k,rfl⟩
    rw [eval]
    have h : algebraicGraphLift K₀ H f (A k) ∈ (algebraicGraphLift K₀ H f).range := ⟨A k,rfl⟩
    rw [hf] at h
    exact h
  · intro hw
    let w₀ : X₀ := ⟨w,hK hw⟩
    have h : w₀ ∈ (algebraicGraphLift K₀ H f).range := by
      rw [hf]
      exact hw
    obtain ⟨k,hk⟩ := h
    refine ⟨A.symm k,?_⟩
    rw [eval,A.apply_symm_apply,hk]
    rfl

variable (P : Submodule ℝ X) (pick : Fin 2 ↪ Fin r)

/-- The base coordinates for unfreezing a point are precisely the image
of the actual mixed-reading map. -/
def fourMixedReadingMap (i : Fin 4) :
    fourUnfrozenRows W C u R i →ₗ[ℝ] (Fin 2 → Module.Dual ℝ P) :=
  (freezeCubicRows W P (fun ν => (R i (pick ν) : X))).comp (fourUnfrozenRows W C u R i).subtype

private def reconstructionRangeSection {A Y : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup Y] [Module ℝ Y] (F : A →ₗ[ℝ] Y) :
    F.range →ₗ[ℝ] A :=
  Classical.choose (F.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr F.surjective_rangeRestrict))

private theorem reconstructionRangeSection_read {A Y : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup Y] [Module ℝ Y] (F : A →ₗ[ℝ] Y)
    (y : F.range) : F.rangeRestrict (reconstructionRangeSection F y) = y :=
  DFunLike.congr_fun (Classical.choose_spec
    (F.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr F.surjective_rangeRestrict))) y

def fourMixedReadingSection (i : Fin 4) :
    (fourMixedReadingMap W C u R P pick i).range →ₗ[ℝ] fourUnfrozenRows W C u R i :=
  reconstructionRangeSection (fourMixedReadingMap W C u R P pick i)

private theorem fourMixedReadingSection_spec (i : Fin 4) (y : (fourMixedReadingMap W C u R P pick i).range) :
    (fourMixedReadingMap W C u R P pick i).rangeRestrict (fourMixedReadingSection W C u R P pick i y) = y :=
  reconstructionRangeSection_read (fourMixedReadingMap W C u R P pick i) y

private def reconstructionSectionEquiv {V Y : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
    (U : Submodule ℝ V) (read : V →ₗ[ℝ] Y)
    (sectionMap : (read.comp U.subtype).range →ₗ[ℝ] U)
    (sectionRead : ∀ y, (read.comp U.subtype).rangeRestrict (sectionMap y) = y) :
    U ≃ₗ[ℝ] (read.comp U.subtype).range × (U ⊓ read.ker : Submodule ℝ V) := by
  let p := (read.comp U.subtype).rangeRestrict
  let diff : U →ₗ[ℝ] U := LinearMap.id - sectionMap.comp p
  let K : Submodule ℝ V := U ⊓ read.ker
  have read_section (t : (read.comp U.subtype).range) : read ((sectionMap t : U) : V) = (t : Y) :=
    congrArg Subtype.val (sectionRead t)
  let remainder : U →ₗ[ℝ] K := (U.subtype.comp diff).codRestrict K (fun x => by
    refine ⟨(diff x).property,?_⟩
    change read ((x:V) - ((sectionMap (p x) : U):V)) = 0
    rw [map_sub,read_section]
    exact sub_self _)
  let incl : K →ₗ[ℝ] U := Submodule.inclusion inf_le_left
  have killed (z : K) : p (incl z) = 0 := by
    apply Subtype.ext
    exact z.property.2
  refine LinearEquiv.ofLinearMap (p.prod remainder) (sectionMap.coprod incl) ?_ ?_
  · apply LinearMap.ext
    rintro ⟨y,z⟩
    have recover : p (sectionMap y + incl z) = y := by
      rw [map_add,show p (sectionMap y)=y from sectionRead y,killed,add_zero]
    apply Prod.ext
    · exact recover
    · apply Subtype.ext
      change (((sectionMap y + incl z) - sectionMap (p (sectionMap y + incl z)) : U) : V) = (z:V)
      rw [recover,add_sub_cancel_left]
      rfl
  · apply LinearMap.ext
    intro x
    change sectionMap (p x) + (x-sectionMap (p x)) = x
    abel

/-- Each row is the sum of its mixed readings lifted once and a unique
frozen difference. This pays the moving readings in the inverse chart. -/
def fourUnfreezeEquiv (i : Fin 4) :
    fourUnfrozenRows W C u R i ≃ₗ[ℝ]
      ((fourMixedReadingMap W C u R P pick i).range × fourFrozenRows W C u R P pick i) :=
  reconstructionSectionEquiv (fourUnfrozenRows W C u R i)
    (freezeCubicRows W P (fun ν => (R i (pick ν) : X)))
    (fourMixedReadingSection W C u R P pick i) (fourMixedReadingSection_spec W C u R P pick i)

theorem fourUnfreeze_dimensions (i : Fin 4) :
    finrank ℝ (fourUnfrozenRows W C u R i) =
      finrank ℝ (fourMixedReadingMap W C u R P pick i).range +
        finrank ℝ (fourFrozenRows W C u R P pick i) ∧
      finrank ℝ (fourMixedReadingMap W C u R P pick i).range ≤ 2 * finrank ℝ P := by
  refine ⟨(fourUnfreezeEquiv W C u R P pick i).finrank_eq.trans (by rw [Module.finrank_prod]),?_⟩
  calc
    finrank ℝ (fourMixedReadingMap W C u R P pick i).range ≤ finrank ℝ (Fin 2 → Module.Dual ℝ P) :=
      (fourMixedReadingMap W C u R P pick i).range.finrank_le
    _ = 2 * finrank ℝ P := by
      rw [Module.finrank_pi_fintype]
      simp [Subspace.dual_finrank_eq]

end FourActualGraphs

end CriticalEmbedding.SignedPencils.P03

