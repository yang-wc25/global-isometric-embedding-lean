import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling

noncomputable section

open Set Filter Topology Function MeasureTheory Measure Metric
open scoped ContDiff NNReal ENNReal

namespace CriticalEmbedding.SignedPencils.P04

variable {P Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

section Sampling

variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

/-- A flat angular variable at the marked center would put the whole
unit ball in an interval of length o(a). The original Haar price bounds
the measure of that interval by its length times C/a at every radius. -/
theorem radial_rate_not_flat {μ : Measure Z} [μ.IsAddHaarMeasure]
    {R : P × Z → ℝ} {p : P} {b : Z} {guard : Set (P × Z)}
    {scale C : ℝ} {cutoff : ℕ}
    (sampling : NativeFiberSampling μ R p b guard (closedBall 0 1) scale C cutoff)
    (positive : 0 < scale) (fee : 0 < C) :
    ¬ HasFDerivAt (fun z => R (p,z)) (0 : Z →L[ℝ] ℝ) b := by
  intro flat
  let K := closedBall (0 : Z) 1
  let m := (μ K).toReal
  have hn : 0 < μ K :=
    (Metric.measure_ball_pos μ 0 zero_lt_one).trans_le (measure_mono Metric.ball_subset_closedBall)
  have hf : μ K ≠ (⊤ : ℝ≥0∞) := (isCompact_closedBall (0 : Z) 1).measure_lt_top.ne
  have mp : 0 < m := ENNReal.toReal_pos hn.ne' hf
  let ε := m/(4*C)
  have ep : 0 < ε := div_pos mp (by positivity)
  have localBound : ∀ᶠ z in 𝓝 b, |R (p,z) - R (p,b)| ≤ ε*‖z-b‖ := by
    simpa only [ContinuousLinearMap.zero_apply,sub_zero,Real.norm_eq_abs] using
      flat.isLittleO.bound ep
  obtain ⟨δ, hd, bound⟩ := Metric.eventually_nhds_iff.mp localBound
  let a := min scale (δ/2)
  have ha : 0 < a := lt_min positive (half_pos hd)
  have small : a < δ := (min_le_right _ _).trans_lt (half_lt_self hd)
  let f := fun z => R (p,b + a • z)
  let I := Icc (R (p,b) - ε*a) (R (p,b) + ε*a)
  have incl : K ⊆ f ⁻¹' I := by
    intro z hz
    have zn : ‖z‖ ≤ 1 := by simpa only [K,mem_closedBall,dist_zero_right] using hz
    have shift : ‖b + a • z - b‖ ≤ a := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le zn
    have close : dist (b + a • z) b < δ := by
      rw [dist_eq_norm]
      exact shift.trans_lt small
    have d : |f z - R (p,b)| ≤ ε*a :=
      (bound close).trans (mul_le_mul_of_nonneg_left shift ep.le)
    change R (p,b) - ε*a ≤ f z ∧ f z ≤ R (p,b) + ε*a
    exact ⟨by linarith only [(abs_le.mp d).1],by linarith only [(abs_le.mp d).2]⟩
  have test := (sampling a ha (min_le_left _ _)).2 K measurableSet_closedBall
    Subset.rfl (fun _ => 1) 1 (Filter.Eventually.of_forall fun _ => le_rfl)
  have image : AEMeasurable f (μ.restrict K) ∧
      (μ.restrict K).map f ≤ ENNReal.ofReal (C/a) • (volume : Measure ℝ) := by
    simpa only [MeasureTheory.withDensity_const,one_smul,ENNReal.coe_one,one_mul] using
      And.intro test.1 test.2.1
  have cap : μ K ≤ ENNReal.ofReal (m/2) := by
    calc
      μ K = μ.restrict K K := by rw [Measure.restrict_apply measurableSet_closedBall,inter_self]
      _ ≤ μ.restrict K (f ⁻¹' I) := measure_mono incl
      _ = (μ.restrict K).map f I := (Measure.map_apply_of_aemeasurable image.1 measurableSet_Icc).symm
      _ ≤ (ENNReal.ofReal (C/a) • (volume : Measure ℝ)) I := image.2 I
      _ = ENNReal.ofReal (m/2) := by
        rw [Measure.smul_apply,smul_eq_mul]
        dsimp only [I]
        rw [Real.volume_Icc,← ENNReal.ofReal_mul (div_nonneg fee.le ha.le)]
        congr 1
        dsimp only [ε]
        field_simp
        ring
  have contradiction : m ≤ m/2 := by
    simpa only [ENNReal.toReal_ofReal (half_pos mp).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top cap
  exact (half_lt_self mp).not_ge contradiction

end Sampling

section Local

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Inside a neighborhood of one guard point, one fixed vertical direction
suffices to attain any nearby target. The displacement is linear in the
actual difference of the two rates. -/
private theorem radial_vertical_lift (R : P × Z → ℝ) (p : P) (b : Z)
    (reg : ContDiffAt ℝ ∞ R (p,b))
    (nonflat : ¬ HasFDerivAt (fun z => R (p,z)) (0 : Z →L[ℝ] ℝ) b) :
    ∃ w : ℝ, 0 < w ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧
      ∀ q : P, ∀ z : Z, dist (q,z) (p,b) < w → ∀ y : ℝ, |y - R (q,z)| ≤ r →
        ∃ z' : Z, R (q,z') = y ∧ ‖z'-z‖ ≤ K*|y - R (q,z)| := by
  let D := fderiv ℝ R (p,b)
  have strict : HasStrictFDerivAt R D (p,b) := reg.hasStrictFDerivAt (by simp)
  have nonzero : ∃ v : Z, D (0,v) ≠ 0 := by
    by_contra! none
    have same : D.comp (ContinuousLinearMap.inr ℝ P Z) = 0 := by
      ext v
      exact none v
    apply nonflat
    have vertical := strict.hasFDerivAt.comp b (hasFDerivAt_prodMk_right (𝕜:=ℝ) p b)
    rw [same] at vertical
    exact vertical
  obtain ⟨v,hv⟩ := nonzero
  let u := (D (0,v))⁻¹ • v
  have unit : D (0,u) = 1 := by
    rw [show ((0:P),u) = (D (0,v))⁻¹ • ((0:P),v) by
      apply Prod.ext <;> simp only [u,Prod.smul_fst,Prod.smul_snd,smul_zero]]
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  have up : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => by
    have zero : D (0,u) = 0 := by rw [h]; exact map_zero D
    exact zero_ne_one (zero.symm.trans unit))
  let eps : ℝ≥0 := ⟨1/(2*‖u‖), by positivity⟩
  have epsPos : 0 < eps := show (0:ℝ) < 1/(2*‖u‖) by positivity
  obtain ⟨U,hU,approx⟩ := strict.approximates_deriv_on_nhds (c:=eps) (Or.inr epsPos)
  obtain ⟨_,V,hV,lip⟩ := strict.exists_lipschitzOnWith
  obtain ⟨δ,hd,within⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hV)
  let K := 2*‖u‖
  have kp : 0 < K := mul_pos (by norm_num) up
  refine ⟨δ/2,half_pos hd,(δ/2)/K,div_pos (half_pos hd) kp,K,kp,?_⟩
  intro q z close y fit
  let d := |y - R (q,z)|
  have dn : 0 ≤ d := abs_nonneg _
  have bound : K*d ≤ δ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ kp).mp fit
  let line := fun t : ℝ => (q,z + t • u)
  have moved (t : ℝ) : line t - (q,z) = t • ((0:P),u) := by
    apply Prod.ext
    · change q-q = t • (0:P)
      rw [sub_self,smul_zero]
    · change z + t • u - z = t • u
      rw [add_sub_cancel_left]
  have length (t : ℝ) : ‖line t - (q,z)‖ = |t| * ‖u‖ := by
    rw [moved,norm_smul,Real.norm_eq_abs,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg u)]
  have stays (t : ℝ) (ht : t ∈ Icc (-(2*d)) (2*d)) : line t ∈ U ∩ V := by
    have delta : dist (line t) (q,z) ≤ δ/2 := by
      rw [dist_eq_norm,length]
      calc
        _ ≤ 2*d*‖u‖ := mul_le_mul_of_nonneg_right (abs_le.mpr ht) up.le
        _ = K*d := by dsimp only [K]; ring
        _ ≤ _ := bound
    apply within
    apply Metric.mem_ball.mpr
    exact (dist_triangle _ (q,z) _).trans_lt (by linarith only [delta,close])
  have start : (q,z) ∈ U := (within (Metric.mem_ball.mpr
    (close.trans (half_lt_self hd)))).1
  let f := R ∘ line
  have continuous : ContinuousOn f (Icc (-(2*d)) (2*d)) :=
    lip.continuousOn.comp (show Continuous line by dsimp only [line]; fun_prop).continuousOn
      (fun t ht => (stays t ht).2)
  have step (t : ℝ) (ht : t ∈ Icc (-(2*d)) (2*d)) :
      |f t - R (q,z) - t| ≤ |t|/2 := by
    have h : ‖R (line t) - R (q,z) - D (line t - (q,z))‖ ≤
        (eps:ℝ)*‖line t - (q,z)‖ := approx _ (stays t ht).1 _ start
    rw [length,moved,map_smul,unit,smul_eq_mul,mul_one,Real.norm_eq_abs] at h
    apply h.trans_eq
    change 1/(2*‖u‖) * (|t| * ‖u‖) = |t|/2
    field_simp
  have pos : 0 ≤ 2*d := by positivity
  have ordered : -(2*d) ≤ 2*d := by linarith only [pos]
  have left := (abs_le.mp (step (-(2*d)) ⟨le_rfl,ordered⟩)).2
  have right := (abs_le.mp (step (2*d) ⟨ordered,le_rfl⟩)).1
  rw [abs_neg,abs_of_nonneg pos] at left
  rw [abs_of_nonneg pos] at right
  have gap : -d ≤ y - R (q,z) ∧ y - R (q,z) ≤ d := abs_le.mp le_rfl
  have reaches : y ∈ Icc (f (-(2*d))) (f (2*d)) :=
    ⟨by linarith only [left,gap.1],by linarith only [right,gap.2]⟩
  obtain ⟨t,ht,hit⟩ := intermediate_value_Icc ordered continuous reaches
  refine ⟨z + t • u,hit,?_⟩
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_le.mpr ht) up.le).trans_eq
    (show 2*d*‖u‖ = K*d by dsimp only [K]; ring)

end Local

section Compact

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Holding the original radius fixed, change the marked center from
c to d. This lifts the original rate, with no truncation of denominators. -/
private theorem radial_rate_patch (R : P × Z → ℝ) (x : P × Z)
    (reg : ContDiffAt ℝ ∞ R x)
    (nonflat : ¬ HasFDerivAt (fun z => R (x.1,z)) (0 : Z →L[ℝ] ℝ) x.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ, 0 < B ∧
      ∀ c d : P × Z, dist c x < δ → dist c d ≤ δ →
      ∀ a : ℝ, 0 < a → a ≤ δ → ∀ v : Z, ‖v‖ ≤ 1 →
        ∃ u : Z, R (d.1,d.2+a • u) = R (c.1,c.2+a • v) ∧
          a * ‖u-v‖ ≤ B * dist c d := by
  obtain ⟨w,wp,r,rp,K,kp,lift⟩ := radial_vertical_lift R x.1 x.2 reg nonflat
  obtain ⟨L,V,hV,lip⟩ := (reg.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith
  obtain ⟨s,sp,avail⟩ := Metric.mem_nhds_iff.mp hV
  let A := 1+(L:ℝ)
  have ap : 0 < A := add_pos_of_pos_of_nonneg one_pos L.property
  let δ := min (min s w / 4) (r/A)
  have dp : 0 < δ := lt_min (div_pos (lt_min sp wp) (by norm_num)) (div_pos rp ap)
  have budget : 3*δ < min s w := by linarith only [dp,show δ ≤ min s w / 4 from min_le_left _ _]
  refine ⟨δ,dp,K*A,mul_pos kp ap,?_⟩
  intro c d hc hd a ha tiny v hv
  let t := fun b : P × Z => (b.1,b.2+a • v)
  have offset : dist (t c) c ≤ δ := by
    rw [Prod.dist_eq]
    change max (dist c.1 c.1) (dist (c.2+a • v) c.2) ≤ δ
    rw [dist_self,max_eq_right dist_nonneg,dist_eq_norm,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_le_of_le_one_right ha.le hv).trans tiny
  have same : dist (t c) (t d) = dist c d := by
    rw [Prod.dist_eq,Prod.dist_eq]
    change max (dist c.1 d.1) (dist (c.2+a • v) (d.2+a • v)) = max (dist c.1 d.1) (dist c.2 d.2)
    simp only [dist_eq_norm,add_sub_add_right_eq_sub]
  have tc : dist (t c) x < min s w :=
    (dist_triangle _ c _).trans_lt (by linarith only [offset,hc,budget,dp])
  have td : dist (t d) x < min s w := by
    have d₀ : dist (t d) (t c) ≤ δ := by rw [dist_comm,same]; exact hd
    have c₀ : dist (t c) x < 2*δ :=
      (dist_triangle _ c _).trans_lt (by linarith only [offset,hc])
    exact (dist_triangle _ (t c) _).trans_lt (by linarith only [d₀,c₀,budget])
  have err : |R (t c) - R (t d)| ≤ A * dist c d := by
    have localLip := lip.dist_le_mul (t c) (avail (mem_ball.mpr (lt_min_iff.mp tc).1))
      (t d) (avail (mem_ball.mpr (lt_min_iff.mp td).1))
    rw [Real.dist_eq,same] at localLip
    exact localLip.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) dist_nonneg)
  have small : A * dist c d ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ ap).mp (hd.trans (min_le_right _ _))
  obtain ⟨z,hz,move⟩ := lift d.1 (d.2+a • v) (lt_min_iff.mp td).2 (R (t c)) (err.trans small)
  let u := a⁻¹ • (z - d.2)
  have hit : a • u = z - d.2 := smul_inv_smul₀ ha.ne' _
  refine ⟨u,?_,?_⟩
  · rw [hit,add_comm d.2,sub_add_cancel]
    exact hz
  · calc
      a * ‖u-v‖ = ‖a • (u-v)‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      _ = ‖z - (d.2 + a • v)‖ := by rw [smul_sub,hit,sub_add_eq_sub_sub]
      _ ≤ K*|R (t c) - R (t d)| := move
      _ ≤ K*(A*dist c d) := mul_le_mul_of_nonneg_left err kp.le
      _ = K*A*dist c d := (mul_assoc _ _ _).symm

variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

/-- A finite cover of a compact set of marked centers fixes both constants
before choosing either spatial site, the sample, or the radius. An angular
window can be any preassigned stratum section. The paid margin is explicit. -/
theorem radial_rate_shift {μ : Measure Z} [μ.IsAddHaarMeasure]
    (R : P × Z → ℝ) (centers : Set (P × Z)) (compact : IsCompact centers)
    {guard : Set (P × Z)} {scale C : ℝ} {cutoff : ℕ}
    (smooth : ∀ x ∈ centers, ContDiffAt ℝ ∞ R x)
    (sampling : ∀ x ∈ centers, NativeFiberSampling μ R x.1 x.2 guard
      (closedBall 0 1) scale C cutoff)
    (positive : 0 < scale) (fee : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ, 0 < B ∧
      ∀ c ∈ centers, ∀ d : P × Z, dist c d ≤ δ →
      ∀ a : ℝ, 0 < a → a ≤ δ → ∀ v : Z, ‖v‖ ≤ 1 →
      ∀ window : Set Z, ∀ width : ℝ, closedBall v width ⊆ window → B * dist c d ≤ a*width →
        ∃ u ∈ window, R (d.1,d.2+a • u) = R (c.1,c.2+a • v) ∧
          a * ‖u-v‖ ≤ B * dist c d := by
  classical
  have localTicket (x : centers) := radial_rate_patch R x.val
    (smooth _ x.property) (radial_rate_not_flat (sampling _ x.property) positive fee)
  choose r rp K kp paid using localTicket
  let V := fun x : centers => ball x.val (r x)
  have cover : centers ⊆ ⋃ x : centers, V x := fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (rp _)⟩
  obtain ⟨s,finiteCover⟩ := compact.elim_finite_subcover V (fun _ => isOpen_ball) cover
  let reciprocal : centers → ℝ := fun x => 1 / r x
  have nn (x) : 0 ≤ reciprocal x := div_nonneg zero_le_one (rp x).le
  let D := 1 + ∑ x ∈ s, reciprocal x
  let B := 1 + ∑ x ∈ s, K x
  have dp : 0 < D := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun x _ => nn x)
  have bp : 0 < B := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun x _ => (kp x).le)
  refine ⟨1/D,one_div_pos.mpr dp,B,bp,?_⟩
  intro c hc d close a ha bound v hv window width margin fit
  obtain ⟨x,hit⟩ := mem_iUnion.mp (finiteCover hc)
  obtain ⟨here,within⟩ := mem_iUnion.mp hit
  have price : K x ≤ B := (Finset.single_le_sum (f:=K) (fun y _ => (kp y).le) here).trans
    (le_add_of_nonneg_left zero_le_one)
  have lower : 1/r x ≤ D :=
    (Finset.single_le_sum (f:=reciprocal) (fun y _ => nn y) here).trans (le_add_of_nonneg_left zero_le_one)
  have room : 1/D ≤ r x := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr (rp x)) lower
  obtain ⟨u,exactRate,move⟩ := paid x c d (mem_ball.mp within) (close.trans room)
    a ha (bound.trans room) v hv
  have cost := move.trans (mul_le_mul_of_nonneg_right price dist_nonneg)
  refine ⟨u,margin (mem_closedBall.mpr ?_),exactRate,cost⟩
  rw [dist_eq_norm]
  exact le_of_mul_le_mul_left (cost.trans fit) ha

#print axioms radial_rate_shift

end Compact

#print axioms radial_rate_not_flat

end CriticalEmbedding.SignedPencils.P04
end
