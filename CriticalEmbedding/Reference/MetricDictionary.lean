import CriticalEmbedding.Reference.MetricReserve
import CriticalEmbedding.Installation.NativeResidualNorm
import CriticalEmbedding.Convergence.Smoothing.ChartTensorFrames
import GlobalEmbedding.Offline.ContinuousRankOneBasis
import GlobalEmbedding.Offline.SquareCutoffNormalization
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set Bundle Filter Manifold IsManifold
open GlobalEmbedding.Offline CriticalEmbedding.Phase1 CriticalEmbedding.Convergence.Smoothing
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Reference
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The total principal derivative in the fixed list of phases is controlled by
the diagonal value of the very tensor reconstructed by that list. -/
theorem metric_dictionary_derivative_budget {ι : Type*} [Fintype ι]
    (a φ : ι → M → ℝ) (H : CovariantTwoTensorField n M)
    (h : ∀ x v w, H x v w = ∑ i, (a i x)^2 * mvfderiv 𝓘(ℝ,E n) (φ i) x v *
      mvfderiv 𝓘(ℝ,E n) (φ i) x w)
    (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) :
    ∑ i, |a i x * mvfderiv 𝓘(ℝ,E n) (φ i) x v| ≤
      Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (H x v v) := by
  classical
  let s (i : ι) := a i x * mvfderiv 𝓘(ℝ,E n) (φ i) x v
  have hs : ∑ i, |s i| ^ 2 = H x v v := by
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    rw [sq_abs]
    dsimp only [s]
    ring
  have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι => (1 : ℝ))
    (fun i => |s i|)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hs] using hc

private abbrev DictRows (n : ℕ) := EdgePair (Module.finrank ℝ (E n) + 1)

private theorem dictionary_chart_smooth (H : CovariantTwoTensorField n M)
    (hH : IsSmoothSymmetricTensor H) (p : M) :
    ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,ChartForm (E n)) ∞
      (fun x => formToChart (E n) p x (H x)) (chartAt (E n) p).source := by
  intro x hx
  have hm : x ∈ (formTriv (E n) p).baseSet := ⟨hx, hx, Set.mem_univ _⟩
  have hcoord := ((formTriv (E n) p).contMDiffAt_section_iff
    (IB := 𝓘(ℝ,E n)) (s := H) hm).mp (hH.2.contMDiffAt (x := x))
  unfold formToChart
  exact hcoord.contMDiffWithinAt

private theorem dictionary_chart_recover (H : CovariantTwoTensorField n M)
    (p x : M) (hx : x ∈ (chartAt (E n) p).source)
    (v w : TangentSpace 𝓘(ℝ,E n) x) :
    formToChart (E n) p x (H x) (forwardChartFrame (chartAt (E n) p) x v)
      (forwardChartFrame (chartAt (E n) p) x w) = H x v w := by
  let t := trivializationAt (E n) (TangentSpace 𝓘(ℝ,E n)) p
  have hm : x ∈ t.baseSet := hx
  have hinv (z : TangentSpace 𝓘(ℝ,E n) x) :
      t.symm x (t.continuousLinearMapAt ℝ x z) = z := by
    rw [← t.symmL_apply (R := ℝ) hm, t.symmL_continuousLinearMapAt hm]
  rw [formToChart_apply (E n) hx, forwardChartFrame_chartAt p hx]
  exact congrArg₂ (fun u z => H x u z) (hinv v) (hinv w)

private theorem dictionary_chart_phase (p : M) (ξ : E n →L[ℝ] ℝ) :
    let φ := fun x : M => ξ (chartAt (E n) p x)
    ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ φ (chartAt (E n) p).source ∧
      ∀ x ∈ (chartAt (E n) p).source, ∀ v,
        mvfderiv 𝓘(ℝ,E n) φ x v = ξ (forwardChartFrame (chartAt (E n) p) x v) := by
  let e := chartAt (E n) p
  have he := chart_mem_maximalAtlas (I := 𝓘(ℝ,E n)) (n := ∞) p
  constructor
  · exact ξ.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)
  · intro x hx v
    change mvfderiv 𝓘(ℝ,E n) ((ξ : E n → ℝ) ∘ (e : M → E n)) x v = _
    rw [mvfderiv_comp_apply x ξ.differentiableAt.mdifferentiableAt
      ((contMDiffAt_of_mem_maximalAtlas he hx).mdifferentiableAt (by simp)),
      mvfderiv_eq_fderiv, ξ.fderiv] <;> rfl

private theorem dictionary_chart_symmetric (H : CovariantTwoTensorField n M)
    (hH : IsSmoothSymmetricTensor H) (p x : M) (hx : x ∈ (chartAt (E n) p).source)
    (v w : E n) : formToChart (E n) p x (H x) v w =
      formToChart (E n) p x (H x) w v := by
  rw [formToChart_apply (E n) hx, formToChart_apply (E n) hx]
  exact (hH.1 x).eq _ _

private theorem dictionary_chart_change (g : Draft.Metric n M)
    (H : CovariantTwoTensorField n M) (hH : IsSmoothSymmetricTensor H)
    (p x : M) (hx : x ∈ (chartAt (E n) p).source) {δ : ℝ} (hδ : 0 ≤ δ)
    (hrel : ∀ v, |H x v v - g.inner x v v| ≤ δ * g.inner x v v) :
    ‖formToChart (E n) p x (H x) - formToChart (E n) p x (g.inner x)‖ ≤
      δ * ‖formToChart (E n) p x (g.inner x)‖ := by
  let A := formToChart (E n) p x (H x)
  let B := formToChart (E n) p x (g.inner x)
  refine CriticalEmbedding.Installation.norm_symmetric_bilinear_le_of_diagonal
    (A - B) ?_ (mul_nonneg hδ (norm_nonneg B)) ?_
  · intro v w
    change A v w - B v w = A w v - B w v
    exact congrArg₂ (· - ·) (dictionary_chart_symmetric H hH p x hx v w)
      (dictionary_chart_symmetric g.inner (givenMetric_isSmoothSymmetricTensor g) p x hx v w)
  · intro v
    change |A v v - B v v| ≤ (δ * ‖B‖) * ‖v‖ ^ 2
    have hc : |A v v - B v v| ≤ δ * B v v := by
      simpa only [A, B, formToChart_apply (E n) hx] using
        hrel ((trivializationAt (E n) (TangentSpace 𝓘(ℝ,E n)) p).symm x v)
    have hb : B v v ≤ ‖B‖ * ‖v‖ ^ 2 := calc
      B v v ≤ ‖B v v‖ := le_abs_self _
      _ ≤ ‖B v‖ * ‖v‖ := (B v).le_opNorm v
      _ ≤ (‖B‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg v)
      _ = _ := by ring
    exact hc.trans ((mul_le_mul_of_nonneg_left hb hδ).trans_eq (by ring))

private theorem dictionary_coefficient_change {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Fintype ι] (C : V →L[ℝ] (ι → ℝ)) (a b : V) (j : ι) :
    |C a j - C b j| ≤ ‖C‖ * ‖a - b‖ := calc
  |C a j - C b j| = ‖C (a-b) j‖ := by rw [map_sub] <;> rfl
  _ ≤ ‖C (a-b)‖ := norm_le_pi_norm _ _
  _ ≤ _ := C.le_opNorm _

private theorem dictionary_positive_neighborhood {Z B ι : Type*}
    [TopologicalSpace Z] [NormedAddCommGroup B] [NormedSpace ℝ B] [Fintype ι]
    (p : Z) (G : Z → B) (C : B →L[ℝ] (ι → ℝ)) (hG : ContinuousAt G p)
    (hunit : C (G p) = fun _ => 1) (W : Set Z) (hW : W ∈ 𝓝 p) :
    ∃ (U : Set Z) (δ : ℝ), IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧ 0 < δ ∧
      ∀ x ∈ U, ∀ A : B, ‖A - G x‖ ≤ δ * ‖G x‖ → ∀ j, 0 < C A j := by
  let b : ℝ := ‖G p‖ + 1
  let D : ℝ := ‖C‖ * b + 1
  have hb : 0 < b := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hD : 0 < D := add_pos_of_nonneg_of_pos
    (mul_nonneg (norm_nonneg _) hb.le) zero_lt_one
  let δ : ℝ := 1 / (4 * D)
  have hδ : 0 < δ := one_div_pos.mpr (mul_pos (by norm_num) hD)
  have hbp : ‖G p‖ < b := lt_add_of_pos_right _ zero_lt_one
  have hn : ∀ᶠ x in 𝓝 p, ‖G x‖ < b := hG.norm.eventually (Iio_mem_nhds hbp)
  have hcoeff : ∀ᶠ x in 𝓝 p, ∀ j, (3/4 : ℝ) < C (G x) j := by
    apply Filter.eventually_all.mpr
    intro j
    have hc : ContinuousAt (fun x => C (G x) j) p :=
      (continuous_apply j).continuousAt.comp (C.continuous.continuousAt.comp hG)
    apply hc.eventually_const_lt
    change (3 / 4 : ℝ) < C (G p) j
    rw [hunit]
    norm_num
  obtain ⟨U, hsub, ho, hp⟩ := mem_nhds_iff.mp (inter_mem hW (inter_mem hn hcoeff))
  refine ⟨U, δ, ho, hp, fun _ hx => (hsub hx).1, hδ, ?_⟩
  intro x hx A hA j
  obtain ⟨_, hxb, hxc⟩ := hsub hx
  have hsize : ‖C‖ * (δ * ‖G x‖) ≤ 1/4 := calc
    _ = δ * (‖C‖ * ‖G x‖) := by ring
    _ ≤ δ * D := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hxb.le (norm_nonneg C)).trans
        (le_add_of_nonneg_right zero_le_one)) hδ.le
    _ = _ := by dsimp only [δ]; field_simp [ne_of_gt hD] <;> ring
  have he := (dictionary_coefficient_change C A (G x) j).trans
    ((mul_le_mul_of_nonneg_left hA (norm_nonneg C)).trans hsize)
  linarith only [(abs_le.mp he).1, hxc j]

private abbrev dictionaryOpGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedAddCommGroup

private abbrev dictionaryOpSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedSpace

private theorem dictionary_near_point (g : Draft.Metric n M) (p : M)
    (V : Set M) (hV : V ∈ 𝓝 p) :
    ∃ (U : Set M) (ξ : DictRows n → E n →L[ℝ] ℝ)
      (C : ChartForm (E n) →L[ℝ] (DictRows n → ℝ)) (δ : ℝ),
      IsOpen U ∧ p ∈ U ∧ U ⊆ V ∩ (chartAt (E n) p).source ∧ 0 < δ ∧
      (∀ B : ChartForm (E n), (∀ v w, B v w = B w v) →
        continuousRankOneReconstruct ξ (C B) = B) ∧
      ∀ (H : CovariantTwoTensorField n M), IsSmoothSymmetricTensor H →
        (∀ x v, |H x v v - g.inner x v v| ≤ δ * g.inner x v v) →
        ∀ x ∈ U, ∀ j, 0 < C (formToChart (E n) p x (H x)) j := by
  classical
  letI : NormedAddCommGroup (E n →L[ℝ] ℝ) := dictionaryOpGroup (E n) ℝ
  letI : NormedSpace ℝ (E n →L[ℝ] ℝ) := dictionaryOpSpace (E n) ℝ
  letI : NormedAddCommGroup (ChartForm (E n)) := dictionaryOpGroup (E n) (E n →L[ℝ] ℝ)
  letI : NormedSpace ℝ (ChartForm (E n)) := dictionaryOpSpace (E n) (E n →L[ℝ] ℝ)
  let e := chartAt (E n) p
  let B := fun x : M => formToChart (E n) p x (g.inner x)
  have hp : p ∈ e.source := mem_chart_source _ _
  have hs := givenMetric_isSmoothSymmetricTensor g
  have hpos (v : E n) (hv : v ≠ 0) : 0 < B p v v := by
    change 0 < formToChart (E n) p p (g.inner p) v v
    rw [formToChart_apply (E n) hp]
    let t := trivializationAt (E n) (TangentSpace 𝓘(ℝ,E n)) p
    have hbase : p ∈ t.baseSet := hp
    apply g.pos
    intro h
    apply hv
    calc
      v = t.continuousLinearMapAt ℝ p (t.symmL ℝ p v) :=
        (t.continuousLinearMapAt_symmL hbase v).symm
      _ = 0 := by rw [t.symmL_apply hbase, h, map_zero]
  obtain ⟨ξ, C, _, _, _, hrec, hunit⟩ := positive_continuous_rank_one_basis
    (B p) (dictionary_chart_symmetric _ hs p p hp) hpos
  have hB : ContinuousAt B p :=
    (dictionary_chart_smooth _ hs p).continuousOn.continuousAt (e.open_source.mem_nhds hp)
  obtain ⟨U, δ, ho, hin, hsub, hd, hkeep⟩ :=
    dictionary_positive_neighborhood (B := ChartForm (E n)) p B C hB hunit
      (V ∩ e.source) (inter_mem hV (e.open_source.mem_nhds hp))
  refine ⟨U, ξ, C, δ, ho, hin, hsub, hd, hrec, ?_⟩
  intro H hH hrel x hx
  exact hkeep x hx (formToChart (E n) p x (H x))
    (dictionary_chart_change g H hH p x (hsub hx).2 hd.le (hrel x))

private theorem dictionary_patch_terms
    (p : M) (U : Set M) (hU : IsOpen U) (hUe : U ⊆ (chartAt (E n) p).source)
    (ξ : DictRows n → E n →L[ℝ] ℝ)
    (C : ChartForm (E n) →L[ℝ] (DictRows n → ℝ))
    (hrec : ∀ B : ChartForm (E n), (∀ v w, B v w = B w v) →
      continuousRankOneReconstruct ξ (C B) = B)
    (H : CovariantTwoTensorField n M) (hH : IsSmoothSymmetricTensor H)
    (hc : ∀ x ∈ U, ∀ j, 0 < C (formToChart (E n) p x (H x)) j)
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ χ) (hs : tsupport χ ⊆ U) :
    let φ := fun (j : DictRows n) (x : M) => ξ j (chartAt (E n) p x)
    let a := fun (j : DictRows n) (x : M) =>
      χ x * Real.sqrt (C (formToChart (E n) p x (H x)) j)
    (∀ j, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (a j) ∧ tsupport (a j) ⊆ U) ∧
    ∀ x v w, ∑ j, (a j x)^2 * mvfderiv 𝓘(ℝ,E n) (φ j) x v *
        mvfderiv 𝓘(ℝ,E n) (φ j) x w = (χ x)^2 * H x v w := by
  classical
  intro φ a
  letI : NormedAddCommGroup (E n →L[ℝ] ℝ) := dictionaryOpGroup (E n) ℝ
  letI : NormedSpace ℝ (E n →L[ℝ] ℝ) := dictionaryOpSpace (E n) ℝ
  letI : NormedAddCommGroup (ChartForm (E n)) := dictionaryOpGroup (E n) (E n →L[ℝ] ℝ)
  letI : NormedSpace ℝ (ChartForm (E n)) := dictionaryOpSpace (E n) (E n →L[ℝ] ℝ)
  let B := fun x : M => formToChart (E n) p x (H x)
  have ha (j : DictRows n) : tsupport (a j) ⊆ tsupport χ := tsupport_mul_subset_left
  constructor
  · intro j
    refine ⟨contMDiff_of_tsupport (fun x hx => ?_), (ha j).trans hs⟩
    have hxU := hs (ha j hx)
    have hxE := hUe hxU
    have hB : ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ChartForm (E n)) ∞ B x :=
      (dictionary_chart_smooth H hH p).contMDiffAt ((chartAt (E n) p).open_source.mem_nhds hxE)
    let eval : (DictRows n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hval : ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (fun y => C (B y) j) x :=
      (ContinuousLinearMap.contMDiffAt (eval.comp C)).comp x hB
    have hroot : ContDiffAt ℝ ∞ Real.sqrt (C (B x) j) :=
      Real.contDiffAt_sqrt (ne_of_gt (hc x hxU j))
    exact hχ.contMDiffAt.mul (hroot.contMDiffAt.comp x hval)
  · intro x v w
    by_cases hx : x ∈ U
    · have he := hUe hx
      let f := forwardChartFrame (chartAt (E n) p) x
      have hφ (j : DictRows n) (t : TangentSpace 𝓘(ℝ,E n) x) :
          mvfderiv 𝓘(ℝ,E n) (φ j) x t = ξ j (f t) :=
        (dictionary_chart_phase p (ξ j)).2 x he t
      have hB := hrec (B x) (dictionary_chart_symmetric H hH p x he)
      have hsum : ∑ j, C (B x) j * ξ j (f v) * ξ j (f w) = H x v w := calc
        _ = continuousRankOneReconstruct ξ (C (B x)) (f v) (f w) :=
          (continuousRankOneReconstruct_apply ξ _ _ _).symm
        _ = H x v w := by rw [hB]; exact dictionary_chart_recover H p x he v w
      calc
        _ = ∑ j, (χ x)^2 * (C (B x) j * ξ j (f v) * ξ j (f w)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hφ j v, hφ j w]
          change (χ x * Real.sqrt (C (B x) j))^2 * _ * _ = _
          rw [mul_pow, Real.sq_sqrt (hc x hx j).le]
          ring
        _ = _ := by rw [← Finset.mul_sum, hsum]
    · have hz : χ x = 0 := by
        by_contra h
        exact hx (hs (subset_closure (show x ∈ Function.support χ from h)))
      simp [a, hz]

/-- The chart centers, supported open sets, phase functions, and positive
radius are chosen for the given metric before the tensor to be decomposed. -/
theorem exists_fixed_positive_metric_dictionary [T2Space M] [CompactSpace M]
    (g : Draft.Metric n M) (V : M → Set M) (hV : ∀ p, V p ∈ 𝓝 p) :
    ∃ (m : ℕ) (c : Fin m → M) (U : Fin m → Set M) (φ : Fin m → M → ℝ) (ρ : ℝ),
      0 < ρ ∧ (∀ j, IsOpen (U j) ∧ U j ⊆ V (c j) ∩ (chartAt (E n) (c j)).source ∧
        ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (φ j) (chartAt (E n) (c j)).source) ∧
      ∀ H : CovariantTwoTensorField n M, IsSmoothSymmetricTensor H →
        (∀ x v, |H x v v - g.inner x v v| ≤ ρ * g.inner x v v) →
        ∃ a : Fin m → M → ℝ,
          (∀ j, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (a j) ∧ HasCompactSupport (a j) ∧
            tsupport (a j) ⊆ U j) ∧
          ∀ x v w, H x v w = ∑ j, (a j x)^2 * mvfderiv 𝓘(ℝ,E n) (φ j) x v *
            mvfderiv 𝓘(ℝ,E n) (φ j) x w := by
  classical
  choose U ξ C δ hU hpU hUV hδ hrec hpos using
    fun p : M => dictionary_near_point g p (V p) (hV p)
  obtain ⟨J, b, hsub⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ,E n)
    (isClosed_univ : IsClosed (Set.univ : Set M)) (fun x _ => (hU x).mem_nhds (hpU x))
  letI : Fintype J := b.fintype
  let raw := fun j : J => (b j : M → ℝ)
  let χ := squareNormalizedCutoff raw
  have hcover (x : M) : 1 ≤ squareCutoffSum raw x :=
    one_le_squareCutoffSum_of_plateau raw x ⟨b.ind x (mem_univ x), b.apply_ind x (mem_univ x)⟩
  have hχ (j : J) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (χ j) :=
    squareNormalizedCutoff_contMDiff raw (fun j => (b j).contMDiff) hcover j
  have hχs (j : J) : tsupport (χ j) ⊆ U (b.c j) :=
    (squareNormalizedCutoff_tsupport_subset raw j).trans (hsub j)
  have hsumχ (x : M) : ∑ j, (χ j x)^2 = 1 :=
    squareNormalizedCutoff_sum_sq raw x (lt_of_lt_of_le zero_lt_one (hcover x))
  have hsmall : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j : J, ρ ≤ δ (b.c j) := by
    have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ j : J, t < δ (b.c j) :=
      Filter.eventually_all.mpr (fun j => Iio_mem_nhds (hδ (b.c j)))
    obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
    have hh : s/2 ∈ Metric.ball (0:ℝ) s := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hs)]
        using half_lt_self hs
    exact ⟨s/2, half_pos hs, fun j => (hball _ hh j).le⟩
  obtain ⟨ρ, hρ, hmin⟩ := hsmall
  let K := J × DictRows n
  let e := Fintype.equivFin K
  let center (j : K) := b.c j.1
  let phase (j : K) (x : M) := ξ (center j) j.2 (chartAt (E n) (center j) x)
  refine ⟨Fintype.card K, fun i => center (e.symm i), fun i => U (center (e.symm i)),
    fun i => phase (e.symm i), ρ, hρ, ?_, ?_⟩
  · intro i
    let j := e.symm i
    refine ⟨hU _, hUV _, ?_⟩
    exact (dictionary_chart_phase (center j) (ξ (center j) j.2)).1
  · intro H hH hrel
    let amp (j : K) (x : M) := χ j.1 x *
      Real.sqrt (C (center j) (formToChart (E n) (center j) x (H x)) j.2)
    have hweight (j : J) : ∀ x ∈ U (b.c j), ∀ k,
        0 < C (b.c j) (formToChart (E n) (b.c j) x (H x)) k := by
      apply hpos (b.c j) H hH
      intro x v
      have hg : 0 ≤ g.inner x v v := by
        by_cases hv : v = 0
        · subst v
          simp
        · exact (g.pos x v hv).le
      exact (hrel x v).trans (mul_le_mul_of_nonneg_right (hmin j) hg)
    have hpatch (j : J) := dictionary_patch_terms (b.c j) (U (b.c j)) (hU _)
      (fun x hx => ((hUV (b.c j)) hx).2) (ξ _) (C _) (hrec _) H hH
      (hweight j) (χ j) (hχ j) (hχs j)
    refine ⟨fun i => amp (e.symm i), ?_, ?_⟩
    · intro i
      let j := e.symm i
      obtain ⟨ha, hs⟩ := (hpatch j.1).1 j.2
      exact ⟨ha, HasCompactSupport.of_compactSpace _, hs⟩
    · intro x v w
      let term (j : K) := (amp j x)^2 * mvfderiv 𝓘(ℝ,E n) (phase j) x v *
        mvfderiv 𝓘(ℝ,E n) (phase j) x w
      calc
        H x v w = ∑ j, (χ j x)^2 * H x v w := by rw [← Finset.sum_mul, hsumχ, one_mul]
        _ = ∑ j : K, term j := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro j _
          exact ((hpatch j).2 x v w).symm
        _ = _ := (e.symm.sum_comp term).symm

end CriticalEmbedding.Reference
