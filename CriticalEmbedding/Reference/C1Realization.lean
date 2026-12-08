import CriticalEmbedding.Reference.MetricReserve
import GlobalEmbedding.Offline.ChartSeriesLimit
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.Abel

noncomputable section

open Bundle Filter Manifold Set
open scoped Bundle ContDiff Topology BigOperators

namespace CriticalEmbedding.Reference

private theorem h1_coordinate_c1_limit {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {U : Set X} (hU : IsOpen U) (a : ℕ → X → V)
    (ha : ∀ j, ContDiffOn ℝ 1 (a j) U) (m : ℕ → ℝ) (hm : Summable m)
    (hv : ∀ z ∈ U, Summable (fun j ↦ a (j+1) z - a j z))
    (hd : ∀ j z, z ∈ U → ‖fderiv ℝ (fun w ↦ a (j+1) w - a j w) z‖ ≤ m j) :
    let f := fun z ↦ a 0 z + ∑' j, (a (j+1) z - a j z)
    ContDiffOn ℝ 1 f U ∧ ∀ z ∈ U,
      Tendsto (fun j ↦ fderiv ℝ (a j) z) atTop (𝓝 (fderiv ℝ f z)) := by
  classical
  intro f
  let w := fun (j : ℕ) (z : X) ↦ a (j+1) z - a j z
  let dw := fun j ↦ fderiv ℝ (w j)
  have hw (j : ℕ) : ContDiffOn ℝ 1 (w j) U := (ha (j+1)).sub (ha j)
  have hwa (j : ℕ) (z : X) (hz : z ∈ U) : HasFDerivAt (w j) (dw j z) z :=
    (((hw j).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hder (z : X) (hz : z ∈ U) :
      HasFDerivAt (fun x ↦ ∑' j, w j x) (∑' j, dw j z) z :=
    GlobalEmbedding.Offline.hasFDerivAt_tsum_on_of_eventually hU hm hwa
      (Filter.Eventually.of_forall hd) hv hz
  have hc : ContinuousOn (fun z ↦ ∑' j, dw j z) U :=
    continuousOn_tsum (fun j ↦ (hw j).continuousOn_fderiv_of_isOpen hU le_rfl) hm hd
  have hdif (j : ℕ) (z : X) (hz : z ∈ U) : DifferentiableAt ℝ (a j) z :=
    ((ha j).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  refine ⟨?_, ?_⟩
  · apply (ha 0).add
    intro z hz
    exact (contDiffAt_one_iff.mpr ⟨_, U, hU.mem_nhds hz, hc, hder⟩).contDiffWithinAt
  · intro z hz
    have ws : Summable (fun j ↦ dw j z) :=
      hm.of_norm_bounded (fun j ↦ hd j z hz)
    have telescope (j : ℕ) :
        fderiv ℝ (a 0) z + ∑ k ∈ Finset.range j, dw k z = fderiv ℝ (a j) z := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        change _ + fderiv ℝ (fun x ↦ a (j+1) x - a j x) z = _
        rw [fderiv_fun_sub (hdif (j+1) z hz) (hdif j z hz)]
        abel
    have hF : fderiv ℝ f z = fderiv ℝ (a 0) z + ∑' j, dw j z :=
      ((hdif 0 z hz).hasFDerivAt.add (hder z hz)).fderiv
    rw [hF]
    simpa only [telescope] using
      (tendsto_const_nhds.add ws.hasSum.tendsto_sum_nat :
        Tendsto (fun j ↦ fderiv ℝ (a 0) z + ∑ k ∈ Finset.range j, dw k z) atTop
          (𝓝 (fderiv ℝ (a 0) z + ∑' j, dw j z)))


section HOneFirstDerivativeLimit

local notation "HOneI" k:arg => 𝓘(ℝ, E k)
variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (HOneI n) ∞ M]
    [RiemannianBundle (TangentSpace (HOneI n) : M → Type _)]
    [IsContinuousRiemannianBundle (E n) (TangentSpace (HOneI n) : M → Type _)]

set_option backward.isDefEq.respectTransparency false in
private theorem h1_chart_read (x : M) (z : E n)
    (hz : z ∈ (extChartAt (HOneI n) x).target) (A : M → E N)
    (hA : MDifferentiableAt (HOneI n) (HOneI N) A ((extChartAt (HOneI n) x).symm z))
    (v : E n) :
    fderiv ℝ (A ∘ (extChartAt (HOneI n) x).symm) z v =
      mvfderiv (HOneI n) A ((extChartAt (HOneI n) x).symm z)
        ((trivializationAt (E n) (TangentSpace (HOneI n)) x).symmL ℝ
          ((extChartAt (HOneI n) x).symm z) v) := by
  let e := extChartAt (HOneI n) x
  have hsrc : e.symm z ∈ (chartAt (E n) x).source := by
    rw [← extChartAt_source (HOneI n) x]
    exact e.map_target hz
  have hinv : (trivializationAt (E n) (TangentSpace (HOneI n)) x).symmL ℝ (e.symm z) =
      mfderiv (HOneI n) (HOneI n) e.symm z := by
    have h := TangentBundle.symmL_trivializationAt (I := HOneI n) hsrc
    change _ = mfderivWithin (HOneI n) (HOneI n) e.symm (Set.range (HOneI n)) (e (e.symm z)) at h
    calc
      _ = mfderiv (HOneI n) (HOneI n) e.symm (e (e.symm z)) := by
        simpa only [(HOneI n).range_eq_univ, mfderivWithin_univ] using h
      _ = _ := congrArg (fun y : E n ↦
        (mfderiv (HOneI n) (HOneI n) e.symm y :
          E n →L[ℝ] TangentSpace (HOneI n) (e.symm z))) (e.right_inv hz)
  have he : MDifferentiableAt (HOneI n) (HOneI n) e.symm z :=
    ((contMDiffOn_extChartAt_symm (I := HOneI n) (n := ∞) x).mdifferentiableOn (by simp) z hz).mdifferentiableAt
      (extChartAt_target_mem_nhds' (I := HOneI n) hz)
  have hc := mvfderiv_comp z hA he
  rw [mvfderiv_eq_fderiv] at hc
  have h := DFunLike.congr_fun hc ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  change _ = mvfderiv (HOneI n) A (e.symm z)
    ((trivializationAt (E n) (TangentSpace (HOneI n)) x).symmL ℝ (e.symm z) v)
  rw [hinv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.trans (congrArg (fun t : TangentSpace (HOneI n) z ↦
    mvfderiv (HOneI n) A (e.symm z) (mfderiv (HOneI n) (HOneI n) e.symm z t))
    (show (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v = v from rfl))


set_option backward.isDefEq.respectTransparency false in
/-- Geometrically summable increments in value and in the Riemannian tangent norm
give one C¹ limit. The original maps and their derivatives converge to its
values and its actual manifold derivative, respectively. -/
theorem exists_c1_limit_of_geometric_steps (u : ℕ → M → E N)
    (hu : ∀ j, ContMDiff (HOneI n) (HOneI N) ∞ (u j)) (r C : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hv : ∀ j x, ‖u (j+1) x - u j x‖ ≤ r^j)
    (hd : ∀ j x (v : TangentSpace (HOneI n) x),
      ‖mvfderiv (HOneI n) (u (j+1) - u j) x v‖ ≤ C*r^j*‖v‖) :
    ∃ f : M → E N, ContMDiff (HOneI n) (HOneI N) 1 f ∧
      (∀ x, Tendsto (fun j ↦ u j x) atTop (𝓝 (f x))) ∧
      ∀ x (v : TangentSpace (HOneI n) x), Tendsto (fun j ↦ mvfderiv (HOneI n) (u j) x v)
        atTop (𝓝 (mvfderiv (HOneI n) f x v)) := by
  classical
  have hgeo := summable_geometric_of_lt_one hr.le hr1
  let f := fun x ↦ u 0 x + ∑' j, (u (j+1) x-u j x)
  have hsum (x : M) : Summable (fun j ↦ u (j+1) x-u j x) :=
    hgeo.of_norm_bounded (fun j ↦ hv j x)
  have hvalue (x : M) : Tendsto (fun j ↦ u j x) atTop (𝓝 (f x)) := by
    have tel (k : ℕ) : u 0 x + ∑ j ∈ Finset.range k, (u (j+1) x-u j x) = u k x := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; abel
    simpa only [tel] using
      (tendsto_const_nhds.add (hsum x).hasSum.tendsto_sum_nat :
        Tendsto (fun k ↦ u 0 x + ∑ j ∈ Finset.range k, (u (j+1) x-u j x)) atTop (𝓝 (f x)))
  have hlocal (x : M) : ContMDiffAt (HOneI n) (HOneI N) 1 f x ∧
      ∀ v : TangentSpace (HOneI n) x, Tendsto (fun j ↦ mvfderiv (HOneI n) (u j) x v)
        atTop (𝓝 (mvfderiv (HOneI n) f x v)) := by
    let e := extChartAt (HOneI n) x
    let tr := trivializationAt (E n) (TangentSpace (HOneI n)) x
    have hleft : e.symm (e x) = x := extChartAt_to_inv x
    obtain ⟨K, hK, hnear⟩ := eventually_norm_symmL_trivializationAt_lt
      (E n) (TangentSpace (HOneI n) : M → Type _) x
    have hback : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := HOneI n) x).tendsto
    have htarget : ∀ᶠ z in 𝓝 (e x), z ∈ e.target := extChartAt_target_mem_nhds (I := HOneI n) x
    have hbuf : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ ‖tr.symmL ℝ (e.symm z)‖ < K :=
      htarget.and (hback.eventually hnear)
    obtain ⟨U,hsub,hU,hx⟩ := mem_nhds_iff.mp hbuf
    have ht (z : E n) (hz : z ∈ U) : z ∈ e.target := (hsub hz).1
    let a := fun j ↦ u j ∘ e.symm
    have ha (j : ℕ) : ContDiffOn ℝ 1 (a j) U :=
      (((hu j).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (I := HOneI n) x)).contDiffOn.mono (fun z hz ↦ ht z hz)
    have hbd (j : ℕ) (z : E n) (hz : z ∈ U) :
        ‖fderiv ℝ (fun w ↦ a (j+1) w-a j w) z‖ ≤ (C*K)*r^j := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro t
      change ‖fderiv ℝ ((u (j+1)-u j) ∘ e.symm) z t‖ ≤ _
      rw [h1_chart_read x z (ht z hz) (u (j+1)-u j)
        (((hu (j+1)).sub (hu j)).mdifferentiableAt (by simp)) t]
      calc
        _ ≤ C*r^j*‖tr.symmL ℝ (e.symm z) t‖ := hd j (e.symm z) _
        _ ≤ C*r^j*(K*‖t‖) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact ((tr.symmL ℝ (e.symm z)).le_opNorm t).trans
            (mul_le_mul_of_nonneg_right (hsub hz).2.le (norm_nonneg t))
        _ = (C*K)*r^j*‖t‖ := by ring
    obtain ⟨hfc, hdc⟩ := h1_coordinate_c1_limit hU a ha
      (fun j ↦ (C*K)*r^j) (hgeo.mul_left _) (fun z _ ↦ hsum (e.symm z)) hbd
    have hfc' : ContDiffOn ℝ 1 (f ∘ e.symm) U := hfc
    have hfx := GlobalEmbedding.Offline.contMDiffAt_of_contDiffOn_extChartAt
      (I := HOneI n) (x := x) hU hx hfc'
    refine ⟨hfx, ?_⟩
    intro v
    let t := tr.continuousLinearMapAt ℝ x v
    have hb : x ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have hread (A : M → E N) (hA : MDifferentiableAt (HOneI n) (HOneI N) A x) :
        fderiv ℝ (A ∘ e.symm) (e x) t = mvfderiv (HOneI n) A x v := by
      have hh : MDifferentiableAt (HOneI n) (HOneI N) A (e.symm (e x)) := hleft.symm ▸ hA
      have h := h1_chart_read x (e x) (ht _ hx) A hh t
      change _ = mvfderiv (HOneI n) A (e.symm (e x)) (tr.symmL ℝ (e.symm (e x)) t) at h
      calc
        _ = mvfderiv (HOneI n) A (e.symm (e x)) (tr.symmL ℝ (e.symm (e x)) t) := h
        _ = mvfderiv (HOneI n) A x (tr.symmL ℝ x t) :=
          congrArg (fun y : M ↦ mvfderiv (HOneI n) A y (tr.symmL ℝ y t)) hleft
        _ = _ := congrArg (mvfderiv (HOneI n) A x) (tr.symmL_continuousLinearMapAt hb v)
    have hj (j : ℕ) : fderiv ℝ (a j) (e x) t = mvfderiv (HOneI n) (u j) x v :=
      hread _ ((hu j).mdifferentiableAt (by simp))
    have hop : Tendsto (fun j ↦ fderiv ℝ (a j) (e x)) atTop
        (𝓝 (fderiv ℝ (f ∘ e.symm) (e x))) := hdc _ hx
    have hev : Continuous (fun B : E n →L[ℝ] E N ↦ B t) := continuous_id.clm_apply continuous_const
    have heval : Tendsto (fun j ↦ fderiv ℝ (a j) (e x) t) atTop
        (𝓝 (fderiv ℝ (f ∘ e.symm) (e x) t)) := (hev.tendsto _).comp hop
    simpa only [hj, hread f (hfx.mdifferentiableAt one_ne_zero)] using heval
  exact ⟨f, fun x ↦ (hlocal x).1, hvalue, fun x ↦ (hlocal x).2⟩

end HOneFirstDerivativeLimit

/-- Diagonal defects tending to zero and convergence of the same differentials
determine the full limiting metric, including injectivity of the differential. -/
theorem c1Realizes_of_diagonal_limit {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : Draft.Metric n M) (u : ℕ → M → E (2*n-1)) (f : M → E (2*n-1))
    (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) 1 f)
    (hdf : ∀ x (v : TangentSpace 𝓘(ℝ, E n) x),
      Tendsto (fun j ↦ mvfderiv 𝓘(ℝ, E n) (u j) x v) atTop
        (𝓝 (mvfderiv 𝓘(ℝ, E n) f x v)))
    (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (herr : ∀ j x (v : TangentSpace 𝓘(ℝ, E n) x),
      |g.inner x v v - GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (u j) x v v| ≤
        d j * g.inner x v v) : Draft.c1Realizes g f := by
  let G := GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) f
  have hdiag (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) : G x v v = g.inner x v v := by
    have hmetric := GlobalEmbedding.Offline.inducedMetric_tendsto_of_mvfderiv u f hdf x v v
    have hconst : Tendsto (fun _ : ℕ ↦ g.inner x v v) atTop (𝓝 (g.inner x v v)) :=
      tendsto_const_nhds
    have habs := (hconst.sub hmetric).abs
    have hbound : Tendsto (fun j ↦ d j * g.inner x v v) atTop (𝓝 0) := by
      simpa only [zero_mul] using hd.mul_const (g.inner x v v)
    have hle : |g.inner x v v - G x v v| ≤ 0 :=
      le_of_tendsto_of_tendsto habs hbound (Eventually.of_forall fun j ↦ herr j x v)
    exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))).symm
  refine ⟨hf, ?_, ?_⟩
  · intro x
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hne
    have hz : G x v v = 0 := by
      simp [G, GlobalEmbedding.Paper.inducedMetric_apply, hv]
    exact (g.pos x v hne).ne' ((hdiag x v).symm.trans hz)
  · funext x
    ext v w
    change G x v w = g.inner x v w
    have hsum := hdiag x (v+w)
    have hG : G x w v = G x v w := by
      change inner ℝ (mvfderiv 𝓘(ℝ, E n) f x w) (mvfderiv 𝓘(ℝ, E n) f x v) =
        inner ℝ (mvfderiv 𝓘(ℝ, E n) f x v) (mvfderiv 𝓘(ℝ, E n) f x w)
      exact real_inner_comm _ _
    simp only [map_add, LinearMap.add_apply, ContinuousLinearMap.add_apply] at hsum
    rw [hG, g.symm x w v, hdiag x v, hdiag x w] at hsum
    linarith


section HOneRepair

open CriticalEmbedding.Phase1 GlobalEmbedding.Paper

local notation "HOneI" k:arg => 𝓘(ℝ, E k)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (HOneI n) ∞ M]

private theorem h1_initial_deficit [CompactSpace M] (g : Draft.Metric n M)
    (u : M → E (2*n-1)) (hu : ContMDiff (HOneI n) (HOneI (2*n-1)) ∞ u)
    (hi : ∀ x, Function.Injective (mfderiv (HOneI n) (HOneI (2*n-1)) u x)) :
    ∃ (P : M → E (2*n-1)) (G : Draft.Metric n M),
      ContMDiff (HOneI n) (HOneI (2*n-1)) ∞ P ∧
      (∀ x, Function.Injective (mfderiv (HOneI n) (HOneI (2*n-1)) P x)) ∧
      (∀ x v w, G.inner x v w = g.inner x v w - inducedMetric (I := HOneI n) P x v w) ∧
      ∀ x v, g.inner x v v / 2 ≤ G.inner x v v ∧ G.inner x v v ≤ g.inner x v v := by
  obtain ⟨t, _, hP, hPi, hreserve⟩ := exists_scaled_short_immersion g u hu hi
  let P := fun y ↦ t • u y
  obtain ⟨T, hT, hread⟩ := exists_smooth_height_gram P hP
  have hshort (x : M) (v : TangentSpace (HOneI n) x) :
      T x v v ≤ (1/2 : ℝ) * g.inner x v v := by
    rw [hread]
    linarith [hreserve x v]
  let G := subtractMetricDebit g T hT (by norm_num : (1/2 : ℝ) < 1) hshort
  have heq (x : M) (v w : TangentSpace (HOneI n) x) :
      G.inner x v w = g.inner x v w - inducedMetric (I := HOneI n) P x v w := by
    change g.inner x v w - T x v w = _
    rw [hread]
  refine ⟨P, G, hP, hPi, heq, ?_⟩
  intro x v
  rw [heq]
  have hnon : 0 ≤ inducedMetric (I := HOneI n) P x v v := by
    change 0 ≤ inner ℝ (mvfderiv (HOneI n) P x v) (mvfderiv (HOneI n) P x v)
    exact real_inner_self_nonneg
  exact ⟨by linarith [hreserve x v], sub_le_self _ hnon⟩

end HOneRepair

end CriticalEmbedding.Reference
