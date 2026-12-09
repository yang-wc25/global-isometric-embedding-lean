import CriticalEmbedding.Reference.MetricReserve
import CriticalEmbedding.Reference.H2Approximation
import GlobalEmbedding.Offline.ChartSeriesLimit
import CriticalEmbedding.NewBatch10.RelativeGlobalJetFamily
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
      _ = _ := by
        have transport (p q : E n) (hpq : p = q) :
            HEq (mfderiv (HOneI n) (HOneI n) e.symm p)
              (mfderiv (HOneI n) (HOneI n) e.symm q) := by
          cases hpq
          rfl
        exact eq_of_heq (transport _ _ (e.right_inv hz))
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

private theorem h1_step_target (g G : Draft.Metric n M)
    (P : M → E (2*n-1)) (hP : ContMDiff (HOneI n) (HOneI (2*n-1)) ∞ P)
    {d θ ρ : ℝ} (hd : 0 < d) (hθ : 4/3 * θ ≤ ρ)
    (hclose : ∀ x v,
      |g.inner x v v - inducedMetric (I := HOneI n) P x v v - d * G.inner x v v| ≤
        θ * d * G.inner x v v) :
    ∃ H : CovariantTwoTensorField n M, IsSmoothSymmetricTensor H ∧
      (∀ x v, |H x v v - G.inner x v v| ≤ ρ * G.inner x v v) ∧
      ∀ x v, (3*d/4) * H x v v =
        g.inner x v v - inducedMetric (I := HOneI n) P x v v - d/4 * G.inner x v v := by
  letI dualMod : (x : M) → Module ℝ (TangentSpace (HOneI n) x →L[ℝ] ℝ) :=
    fun _ ↦ ContinuousLinearMap.module
  letI bilMod : (x : M) → Module ℝ
      (TangentSpace (HOneI n) x →L[ℝ] TangentSpace (HOneI n) x →L[ℝ] ℝ) :=
    fun _ ↦ ContinuousLinearMap.module
  obtain ⟨T, hT, hval⟩ := exists_smooth_height_gram P hP
  let k : ℝ := 3*d/4
  have hk : 0 < k := by dsimp [k]; positivity
  let H : CovariantTwoTensorField n M := k⁻¹ • (g.inner - T - (d/4) • G.inner)
  have hread (x : M) (v w : TangentSpace (HOneI n) x) :
      H x v w = k⁻¹ * (g.inner x v w - T x v w - d/4 * G.inner x v w) := rfl
  have hs : IsSmoothSymmetricTensor H := by
    refine ⟨fun x ↦ ⟨fun v w ↦ ?_⟩, ?_⟩
    · change H x v w = H x w v
      have hswap : T x v w = T x w v := (hT.1 x).eq v w
      rw [hread, hread, g.symm x v w, hswap, G.symm x v w]
    · exact ((g.contMDiff.sub_section hT.2).sub_section G.contMDiff.const_smul_section).const_smul_section
  refine ⟨H, hs, ?_, ?_⟩
  · intro x v
    have hG : 0 ≤ G.inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (G.pos x v hv).le
    have heq : H x v v-G.inner x v v =
        k⁻¹*(g.inner x v v-inducedMetric (I := HOneI n) P x v v-d*G.inner x v v) := by
      rw [hread,hval]
      dsimp [k]
      field_simp [hd.ne']
      <;> ring
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hk)]
    calc
      _ ≤ k⁻¹*(θ*d*G.inner x v v) :=
        mul_le_mul_of_nonneg_left (hclose x v) (inv_nonneg.mpr hk.le)
      _ = (4/3*θ)*G.inner x v v := by
        dsimp [k]
        field_simp [hd.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hθ hG
  · intro x v
    rw [hread,hval]
    change k * (k⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

/-- A smooth immersion in the critical horizontal Euclidean dimension yields
a C¹ realization of the prescribed smooth metric on the same compact manifold. -/
theorem exists_c1_realization_of_smooth_immersion [T2Space M] [CompactSpace M]
    (hn : 3 ≤ n) (g : Draft.Metric n M) (u₀ : M → E (2*n-1))
    (hu₀ : ContMDiff (HOneI n) (HOneI (2*n-1)) ∞ u₀)
    (hi₀ : ∀ x, Function.Injective (mfderiv (HOneI n) (HOneI (2*n-1)) u₀ x)) :
    ∃ f : M → E (2*n-1), Draft.c1Realizes g f := by
  classical
  obtain ⟨P₀, G, hP₀, hiP₀, hG₀, hGle⟩ := h1_initial_deficit g u₀ hu₀ hi₀
  obtain ⟨ρ,C,hρ,hC,correct⟩ := exists_fixed_metric_correction_scheme hn G
  letI : RiemannianBundle (TangentSpace (HOneI n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (E n) (TangentSpace (HOneI n) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let b (j : ℕ) : ℝ := (1/2 : ℝ)^j
  let d (j : ℕ) : ℝ := (b j)^2
  have hb (j : ℕ) : 0 < b j := pow_pos (by norm_num) j
  have hd (j : ℕ) : 0 < d j := pow_pos (hb j) 2
  have hdnext (j : ℕ) : d (j+1) = d j/4 := by
    simp only [d,b,pow_succ _ j]
    ring
  let θ := min (ρ/2) (1/8)
  have hθ : 0 < θ := lt_min (half_pos hρ) (by norm_num)
  have hθρ : 4/3 * θ ≤ ρ := by
    have ht : θ ≤ ρ/2 := min_le_left _ _
    linarith
  let Good (j : ℕ) (P : M → E (2*n-1)) : Prop :=
    ContMDiff (HOneI n) (HOneI (2*n-1)) ∞ P ∧
    (∀ x, Function.Injective (mfderiv (HOneI n) (HOneI (2*n-1)) P x)) ∧
    ∀ x v, |g.inner x v v - inducedMetric (I := HOneI n) P x v v - d j * G.inner x v v| ≤
      θ * d j * G.inner x v v
  let S (j : ℕ) := {P : M → E (2*n-1) // Good j P}
  have hGn (x : M) (v : TangentSpace (HOneI n) x) : 0 ≤ G.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (G.pos x v hv).le
  have hinit : Good 0 P₀ := by
    refine ⟨hP₀,hiP₀,?_⟩
    intro x v
    rw [← hG₀ x v v]
    simpa only [d,b,pow_zero,one_pow,one_mul,mul_one,sub_self,abs_zero] using
      mul_nonneg hθ.le (hGn x v)
  have advance (j : ℕ) (P : S j) : ∃ Q : S (j+1),
      (∀ x, ‖Q.val x-P.val x‖ ≤ b j) ∧ ∀ x (v : TangentSpace (HOneI n) x),
        ‖mvfderiv (HOneI n) (Q.val-P.val) x v‖ ≤ (C+1)*b j*‖v‖ := by
    obtain ⟨hP,hiP,hclose⟩ := P.property
    obtain ⟨H,hsH,hnear,hread⟩ := h1_step_target g G P.val hP (hd j) hθρ hclose
    let σ := Real.sqrt (3*d j/4)
    have hk : 0 ≤ 3*d j/4 := div_nonneg (mul_nonneg (by norm_num) (hd j).le) (by norm_num)
    have hσ : 0 ≤ σ := Real.sqrt_nonneg _
    have hσ2 : σ^2 = 3*d j/4 := Real.sq_sqrt hk
    have hσb : σ ≤ b j := by
      refine le_of_sq_le_sq ?_ (hb j).le
      have he : σ^2 = 3*(b j)^2/4 := hσ2
      nlinarith only [he, sq_nonneg (b j)]
    let ε := min (b j) (θ * d (j+1))
    have hε : 0 < ε := lt_min (hb j) (mul_pos hθ (hd (j+1)))
    have hεb : ε ≤ b j := min_le_left _ _
    have hεd : ε ≤ θ * d (j+1) := min_le_right _ _
    obtain ⟨Q,hQ,hiQ,hpos,herr,hder⟩ := correct H hsH hnear P.val hP hiP σ hσ ε hε
    have hnext : Good (j+1) Q := by
      refine ⟨hQ,hiQ,?_⟩
      intro x v
      have he := herr x v
      rw [hσ2,hread] at he
      have heq : g.inner x v v-inducedMetric (I := HOneI n) Q x v v-d (j+1)*G.inner x v v =
          -(inducedMetric (I := HOneI n) Q x v v-inducedMetric (I := HOneI n) P.val x v v-
              (g.inner x v v-inducedMetric (I := HOneI n) P.val x v v-d j/4*G.inner x v v)) := by
        rw [hdnext]; ring
      rw [heq,abs_neg]
      exact he.trans (mul_le_mul_of_nonneg_right hεd (hGn x v))
    refine ⟨⟨Q,hnext⟩, fun x ↦ (hpos x).trans hεb, ?_⟩
    intro x v
    have hz := hder x v
    change inner ℝ (mvfderiv (HOneI n) (Q-P.val) x v)
      (mvfderiv (HOneI n) (Q-P.val) x v) ≤ _ at hz
    rw [real_inner_self_eq_norm_sq] at hz
    have hgg : G.inner x v v ≤ ‖v‖^2 := (hGle x v).2.trans_eq (real_inner_self_eq_norm_sq v)
    have hK : 0 ≤ C*σ+ε := add_nonneg (mul_nonneg hC.le hσ) hε.le
    have hm : C*σ+ε ≤ (C+1)*b j := by
      calc
        _ ≤ C*b j+b j := add_le_add (mul_le_mul_of_nonneg_left hσb hC.le) hεb
        _ = _ := by ring
    have hsq : ‖mvfderiv (HOneI n) (Q-P.val) x v‖^2 ≤ ((C*σ+ε)*‖v‖)^2 := by
      rw [mul_pow]
      exact hz.trans (mul_le_mul_of_nonneg_left hgg (sq_nonneg _))
    exact (le_of_sq_le_sq hsq (mul_nonneg hK (norm_nonneg v))).trans
      (mul_le_mul_of_nonneg_right hm (norm_nonneg v))
  let chain : (j : ℕ) → S j := fun j ↦
    Nat.rec (motive := S) ⟨P₀,hinit⟩ (fun j P ↦ (advance j P).choose) j
  let u := fun j ↦ (chain j).val
  have step (j : ℕ) : (∀ x, ‖u (j+1) x-u j x‖ ≤ b j) ∧
      ∀ x (v : TangentSpace (HOneI n) x),
        ‖mvfderiv (HOneI n) (u (j+1)-u j) x v‖ ≤ (C+1)*b j*‖v‖ :=
    (advance j (chain j)).choose_spec
  obtain ⟨f,hf,_,hdf⟩ := exists_c1_limit_of_geometric_steps u
    (fun j ↦ (chain j).property.1) (1/2) (C+1) (by norm_num) (by norm_num) (by linarith)
    (fun j ↦ (step j).1) (fun j ↦ (step j).2)
  refine ⟨f, c1Realizes_of_diagonal_limit g u f hf hdf (fun j ↦ (θ+1)*d j) ?_ ?_⟩
  · have hb0 : Tendsto b atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [d,zero_pow (by decide : 2 ≠ 0),mul_zero] using (hb0.pow 2).const_mul (θ+1)
  · intro j x v
    have ht := (chain j).property.2.2 x v
    have hval : g.inner x v v - inducedMetric (I := HOneI n) (u j) x v v =
        (g.inner x v v - inducedMetric (I := HOneI n) (u j) x v v - d j*G.inner x v v) +
          d j*G.inner x v v := by ring
    calc
      _ = _ := congrArg abs hval
      _ ≤ _ := abs_add_le _ _
      _ ≤ θ*d j*G.inner x v v + d j*G.inner x v v := by
        rw [abs_of_nonneg (mul_nonneg (hd j).le (hGn x v))]
        exact add_le_add ht le_rfl
      _ = (θ+1)*d j*G.inner x v v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hGle x v).2 (mul_nonneg (by linarith [hθ]) (hd j).le)

/-- One horizontal immersion yields a single C¹ realization to which the
smooth approximation contract applies for every target and tolerance. -/
theorem exists_c1_reference_of_horizontalStart [T2Space M] [CompactSpace M]
    (hn : 3 ≤ n) (g : Draft.Metric n M) (hstart : Draft.horizontalStart n M) :
    ∃ f : M → E (2*n-1), Draft.c1Realizes g f ∧ Draft.approximationContract g f := by
  obtain ⟨u, hu, hi⟩ := hstart
  obtain ⟨f, hf⟩ := exists_c1_realization_of_smooth_immersion hn g u hu hi
  exact ⟨f, hf, approximationContract_of_c1Realizes hn g hf⟩

end HOneRepair


section NormalZeroParity

open Function
open scoped Manifold

private theorem finite_even_zeros_on_clopen
    {E₀ F H X : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] {J : ModelWithCorners ℝ E₀ H}
    [J.Boundaryless] [TopologicalSpace X] [ChartedSpace H X]
    [T2Space X] [CompactSpace X] [IsManifold J ∞ X]
    (hdim : Module.finrank ℝ E₀ = Module.finrank ℝ F)
    (hF : 0 < Module.finrank ℝ F) (s : X → F)
    (hs : ContMDiff J 𝓘(ℝ, F) ∞ s)
    (hreg : ∀ x, s x = 0 → Surjective (mvfderiv J s x))
    (C : Set X) (hC : IsClopen C) :
    {x : X | x ∈ C ∧ s x = 0}.Finite ∧ Even {x : X | x ∈ C ∧ s x = 0}.ncard := by
  classical
  obtain ⟨v,hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := F)).mp hF
  let g (x : X) := if x ∈ C then s x else v
  have hgerm (x : X) (hx : x ∈ C) : g =ᶠ[𝓝 x] s := by
    filter_upwards [hC.isOpen.mem_nhds hx] with y hy
    exact if_pos hy
  have hg : ContMDiff J 𝓘(ℝ, F) ∞ g := by
    intro x
    by_cases hx : x ∈ C
    · exact (hs x).congr_of_eventuallyEq (hgerm x hx)
    · refine contMDiffAt_const.congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact if_neg hy
  have hset : {x : X | g x = 0} = {x : X | x ∈ C ∧ s x = 0} := by
    ext x
    constructor
    · intro hx
      by_cases hc : x ∈ C
      · exact ⟨hc, by simpa only [g, if_pos hc] using hx⟩
      · exact (hv (by simpa only [g, if_neg hc] using hx)).elim
    · rintro ⟨hc,hx⟩
      simpa only [g, if_pos hc] using hx
  have hr (x : X) (hx : g x = 0) : Surjective (mvfderiv J g x) := by
    have hxC : x ∈ C ∧ s x = 0 := by
      have hx' : x ∈ {x : X | g x = 0} := hx
      rw [hset] at hx'
      exact hx'
    have hd : mvfderiv J g x = mvfderiv J s x := by
      ext u
      exact congrArg
        (fun L : TangentSpace J x →L[ℝ] TangentSpace 𝓘(ℝ, F) (g x) ↦
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)) (L u))
        ((hgerm x hxC.1).mfderiv_eq (I := J) (I' := 𝓘(ℝ, F)))
    rw [hd]
    exact hreg x hxC.2
  simpa only [hset] using
    NewBatch10.finite_even_zero_set_of_compact_transverse_map (I := J) hdim hF g hg hr

/-- On each clopen part, the actual normal zeros of a self-transverse immersion have even cardinality.
The proof counts the zeros of one small normal push-off, whose off-diagonal
intersections continue the paired ordered double points of the same immersion. -/
theorem even_normal_zeros_on_clopen_of_selfTransverse_immersion
    {n : ℕ} (hn : 0 < n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (f s : M → E (2*n))
    (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) f x))
    (hself : ∀ x y, x ≠ y → f x = f y →
      Bijective (mvfderiv ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n))
        (fun z : M × M ↦ f z.1 - f z.2) (x,y)))
    (hs : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) ∞ s)
    (hnormal : ∀ x, s x ∈ GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x)
    (hzero : ∀ x, s x = 0 →
      (mvfderiv 𝓘(ℝ, E n) s x).toLinearMap.range =
        GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x)
    (hfinite : {x : M | s x = 0}.Finite) (C : Set M) (hC : IsClopen C) :
    Even {x : M | x ∈ C ∧ s x = 0}.ncard := by
  classical
  let I := 𝓘(ℝ, E n)
  have hreverse (x y : M) (hxy : x ≠ y) (he : f y = f x) :
      Surjective (mvfderiv (I.prod I) (fun z : M × M ↦ f z.2-f z.1) (x,y)) := by
    have eqn : (fun z : M × M ↦ f z.2-f z.1) =
        -(fun z : M × M ↦ f z.1-f z.2) := by funext z; simp only [Pi.neg_apply]; abel
    rw [eqn, mvfderiv_neg]
    intro w
    obtain ⟨v,hv⟩ := (hself x y hxy he.symm).2 (-w)
    refine ⟨v,?_⟩
    change -(mvfderiv (I.prod I) (fun z : M × M ↦ f z.1-f z.2) (x,y) v) = w
    rw [hv, neg_neg]
  obtain ⟨ε₁,hε₁,htrans⟩ :=
    exists_transverse_pushoff_scale f hf hi s hs hnormal hzero hreverse
  obtain ⟨U,hU,hdiag,_,hisolate⟩ := exists_open_diagonal_normal_intersection f hf hi
  have hsep (x y : M) (hxy : (x,y) ∈ U) (he : f x=f y) : x=y := by
    have same := (hisolate x y hxy 0 (Submodule.zero_mem _)).mp
      (by simpa only [add_zero] using he.symm)
    exact same.1.symm
  obtain ⟨V,hV,hdiagV,hVU,ε₂,hε₂,hoff⟩ :=
    exists_even_offDiagonal_pushOff_on_clopen f hf hi hself s hs C hC hU hdiag hsep
  let t := min ε₁ ε₂ / 2
  have ht : 0 < t := half_pos (lt_min hε₁ hε₂)
  have ht₁ : t < ε₁ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_left _ _)
  have ht₂ : t < ε₂ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_right _ _)
  let G (z : M × M) := f z.2-(f z.1+t • s z.1)
  have hG : ContMDiff (I.prod I) 𝓘(ℝ, E (2*n)) ∞ G :=
    (hf.comp contMDiff_snd).sub ((hf.add ((show ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M ↦ t) from contMDiff_const).smul hs)).comp contMDiff_fst)
  have hdim : Module.finrank ℝ (E n × E n) = Module.finrank ℝ (E (2*n)) := by
    simp [Module.finrank_prod, two_mul]
  have htarget : 0 < Module.finrank ℝ (E (2*n)) := by
    simpa using Nat.mul_pos (by decide : 0 < 2) hn
  have hCC : IsClopen (C ×ˢ C) :=
    ⟨hC.isClosed.prod hC.isClosed, hC.isOpen.prod hC.isOpen⟩
  have hcount := finite_even_zeros_on_clopen (J := I.prod I)
    hdim htarget G hG (htrans t ht ht₁) (C ×ˢ C) hCC
  have hAllFinite : {z : M × M | z.1 ∈ C ∧ z.2 ∈ C ∧ G z = 0}.Finite := by
    simpa only [Set.mem_prod, and_assoc] using hcount.1
  have hAllEven : Even {z : M × M | z.1 ∈ C ∧ z.2 ∈ C ∧ G z = 0}.ncard := by
    simpa only [Set.mem_prod, and_assoc] using hcount.2
  obtain ⟨hOutFinite,_,hOutEven⟩ := hoff t ht ht₂
  let Z := {x : M | x ∈ C ∧ s x=0}
  have hZfinite : Z.Finite := hfinite.subset (fun _ hx ↦ hx.2)
  let diag : M → M × M := fun x ↦ (x,x)
  let A := {z : M × M | z.1 ∈ C ∧ z.2 ∈ C ∧ z ∉ V ∧ f z.2-f z.1-t • s z.1=0}
  have hparts : {z : M × M | z.1 ∈ C ∧ z.2 ∈ C ∧ G z=0} = diag '' Z ∪ A := by
    ext z
    constructor
    · rintro ⟨hcx,hcy,hz⟩
      by_cases hv : z ∈ V
      · have hu : z ∈ U := hVU (subset_closure hv)
        have he : f z.2=f z.1+t • s z.1 := sub_eq_zero.mp hz
        obtain ⟨hyx,hsz⟩ := (hisolate z.1 z.2 hu (t • s z.1)
          ((GlobalEmbedding.Paper.normalSpace (I := I) f z.1).smul_mem t (hnormal z.1))).mp he
        have hs0 : s z.1=0 := (smul_eq_zero.mp hsz).resolve_left ht.ne'
        exact Or.inl ⟨z.1,⟨hcx,hs0⟩,by ext <;> simp only [diag,hyx]⟩
      · exact Or.inr ⟨hcx,hcy,hv,by simpa only [G,sub_add_eq_sub_sub] using hz⟩
    · rintro (⟨x,hx,rfl⟩ | hz)
      · refine ⟨hx.1,hx.1,?_⟩
        change f x-(f x+t • s x)=0
        rw [show s x=0 from hx.2,smul_zero,add_zero,sub_self]
      · exact ⟨hz.1,hz.2.1,by simpa only [G,sub_add_eq_sub_sub] using hz.2.2.2⟩
  have hdisjoint : Disjoint (diag '' Z) A := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ha
    exact ha.2.2.1 (hdiagV rfl)
  have hcard : {z : M × M | z.1 ∈ C ∧ z.2 ∈ C ∧ G z=0}.ncard = Z.ncard+A.ncard := by
    rw [hparts,Set.ncard_union_eq hdisjoint (hZfinite.image diag) hOutFinite,
      Set.ncard_image_of_injective Z (show Injective diag from fun _ _ h ↦ congrArg Prod.fst h)]
  change Even Z.ncard
  change Even A.ncard at hOutEven
  rcases hAllEven with ⟨a,ha⟩
  rcases hOutEven with ⟨b,hb⟩
  refine ⟨a-b,?_⟩
  omega

/-- The total normal-zero parity is the clopen statement for the whole manifold. -/
theorem even_normal_zeros_of_selfTransverse_immersion
    {n : ℕ} (hn : 0 < n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (f s : M → E (2*n))
    (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) f x))
    (hself : ∀ x y, x ≠ y → f x = f y →
      Bijective (mvfderiv ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n))
        (fun z : M × M ↦ f z.1 - f z.2) (x,y)))
    (hs : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) ∞ s)
    (hnormal : ∀ x, s x ∈ GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x)
    (hzero : ∀ x, s x = 0 →
      (mvfderiv 𝓘(ℝ, E n) s x).toLinearMap.range =
        GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x)
    (hfinite : {x : M | s x = 0}.Finite) :
    Even {x : M | s x = 0}.ncard := by
  simpa only [Set.mem_univ, true_and] using
    even_normal_zeros_on_clopen_of_selfTransverse_immersion hn f s hf hi hself hs hnormal
      hzero hfinite (Set.univ : Set M) isClopen_univ

/-- A closed manifold admits one self-transverse immersion in twice its dimension
and an actual transverse normal section with a finite even zero set. No immersion,
normal section, transversality or parity is supplied by the caller. -/
theorem exists_selfTransverse_immersion_with_even_normal_zeros
    {n : ℕ} (hn : 0 < n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] :
    ∃ f : M → E (2*n),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) ∞ f ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) f x)) ∧
      (∀ x y, x ≠ y → f x=f y →
        Bijective (mvfderiv ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n))
          (fun z : M × M ↦ f z.1-f z.2) (x,y))) ∧
      ∃ s : M → E (2*n),
        ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) ∞ s ∧
        (∀ x, s x ∈ GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x) ∧
        (∀ x, s x=0 → (mvfderiv 𝓘(ℝ, E n) s x).toLinearMap.range =
          GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x) ∧
        {x : M | s x=0}.Finite ∧ Even {x : M | s x=0}.ncard := by
  obtain ⟨f,hf,hi,hself⟩ := exists_selfTransverse_immersion_two_mul_of_compact (n := n) (M := M)
  obtain ⟨s,hs,hnormal,hzero,hfinite⟩ :=
    NewBatch10.exists_transverse_normal_section_finite_zero_set
      (I := 𝓘(ℝ, E n)) (by simp) f hf hi
  exact ⟨f,hf,hi,hself,s,hs,hnormal,hzero,hfinite,
    even_normal_zeros_of_selfTransverse_immersion hn f s hf hi hself hs hnormal hzero hfinite⟩

/-- One and the same immersion and transverse normal section have even zero
count on every connected component. Components are clopen in a manifold;
no separate immersion or separately chosen section is used on them. -/
theorem exists_selfTransverse_immersion_with_componentwise_even_normal_zeros
    {n : ℕ} (hn : 0 < n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] :
    ∃ f : M → E (2*n),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) ∞ f ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) f x)) ∧
      (∀ x y, x ≠ y → f x=f y →
        Bijective (mvfderiv ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n))
          (fun z : M × M ↦ f z.1-f z.2) (x,y))) ∧
      ∃ s : M → E (2*n),
        ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) ∞ s ∧
        (∀ x, s x ∈ GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x) ∧
        (∀ x, s x=0 → (mvfderiv 𝓘(ℝ, E n) s x).toLinearMap.range =
          GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x) ∧
        {x : M | s x=0}.Finite ∧
        ∀ x : M, Even {y : M | y ∈ connectedComponent x ∧ s y=0}.ncard := by
  letI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (E n) M
  obtain ⟨f,hf,hi,hself,s,hs,hnormal,hzero,hfinite,_⟩ :=
    exists_selfTransverse_immersion_with_even_normal_zeros (n := n) hn (M := M)
  refine ⟨f,hf,hi,hself,s,hs,hnormal,hzero,hfinite,?_⟩
  intro x
  exact even_normal_zeros_on_clopen_of_selfTransverse_immersion hn f s hf hi hself
    hs hnormal hzero hfinite (connectedComponent x) isClopen_connectedComponent

/-- The two material blocks use the same tangent basis. Changes of this
basis multiply the determinant by a square, also on a nonorientable manifold. -/
noncomputable def normalZeroIndex
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (f s : M → E (2*n)) (x : M) : ℤ :=
  NewBatch10.relativeZeroIndex
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
      (tangentSpaceCastModel 𝓘(ℝ, E n) x).symm.toLinearEquiv)
    (mvfderiv 𝓘(ℝ, E n) f x).toLinearMap (mvfderiv 𝓘(ℝ, E n) s x).toLinearMap

theorem normalZeroIndex_sign
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (f s : M → E (2*n)) (x : M)
    (hzero : (mvfderiv 𝓘(ℝ, E n) s x).toLinearMap.range =
      GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x) :
    normalZeroIndex f s x = 1 ∨ normalZeroIndex f s x = -1 := by
  apply (NewBatch10.relativeZeroIndex_properties
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
      (tangentSpaceCastModel 𝓘(ℝ, E n) x).symm.toLinearEquiv)
    (mvfderiv 𝓘(ℝ, E n) f x).toLinearMap (mvfderiv 𝓘(ℝ, E n) s x).toLinearMap ?_).2.1
  exact hzero

/-- The signed obstruction computed from this section's actual finite zero set. -/
noncomputable def normalEulerNumberOn
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (f s : M → E (2*n)) (C : Set M) (hfinite : {x : M | s x=0}.Finite) : ℤ :=
  let Z := {x : M | x ∈ C ∧ s x=0}
  let hZ : Z.Finite := hfinite.subset (fun _ hx ↦ hx.2)
  ∑ x ∈ hZ.toFinset, normalZeroIndex f s x

private theorem even_finset_sum_of_signs {X : Type*} (S : Finset X) (a : X → ℤ)
    (hsign : ∀ x ∈ S, a x=1 ∨ a x= -1) (heven : Even S.card) :
    Even (∑ x ∈ S, a x) := by
  classical
  have correction (T : Finset X) :
      (∀ x ∈ T, a x=1 ∨ a x= -1) →
        ∃ k : ℤ, (∑ x ∈ T, a x) = (T.card : ℤ)+2*k := by
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0,by simp⟩
    | @insert x T hx ih =>
      intro ht
      obtain ⟨k,hk⟩ := ih (fun y hy ↦ ht y (Finset.mem_insert_of_mem hy))
      rcases ht x (Finset.mem_insert_self x T) with h | h
      · refine ⟨k,?_⟩
        rw [Finset.sum_insert hx,Finset.card_insert_of_not_mem hx,h,hk]
        push_cast
        ring
      · refine ⟨k-1,?_⟩
        rw [Finset.sum_insert hx,Finset.card_insert_of_not_mem hx,h,hk]
        push_cast
        ring
  obtain ⟨k,hk⟩ := correction S hsign
  obtain ⟨j,hj⟩ := heven
  have hj' : (S.card : ℤ) = (j : ℤ)+(j : ℤ) := by exact_mod_cast hj
  refine ⟨(j : ℤ)+k,?_⟩
  rw [hk,hj']
  ring

/-- The integer signed normal-zero obstruction is even on every clopen
component of this immersion. The counted points and both derivative blocks
belong to the original chosen immersion and normal section. -/
theorem even_normalEulerNumberOn_of_selfTransverse_immersion
    {n : ℕ} (hn : 0 < n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (f s : M → E (2*n))
    (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) f x))
    (hself : ∀ x y, x ≠ y → f x = f y →
      Bijective (mvfderiv ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n))
        (fun z : M × M ↦ f z.1-f z.2) (x,y)))
    (hs : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n)) ∞ s)
    (hnormal : ∀ x, s x ∈ GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x)
    (hzero : ∀ x, s x=0 →
      (mvfderiv 𝓘(ℝ, E n) s x).toLinearMap.range =
        GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x)
    (hfinite : {x : M | s x=0}.Finite) (C : Set M) (hC : IsClopen C) :
    Even (normalEulerNumberOn f s C hfinite) := by
  let Z := {x : M | x ∈ C ∧ s x=0}
  have hZ : Z.Finite := hfinite.subset (fun _ hx ↦ hx.2)
  change Even (∑ x ∈ hZ.toFinset, normalZeroIndex f s x)
  refine even_finset_sum_of_signs hZ.toFinset (normalZeroIndex f s) ?_ ?_
  · intro x hx
    have hx' : x ∈ Z := by simpa only [Set.Finite.mem_toFinset] using hx
    exact normalZeroIndex_sign f s x (hzero x hx'.2)
  · rw [← Set.ncard_eq_toFinset_card Z hZ]
    exact even_normal_zeros_on_clopen_of_selfTransverse_immersion hn f s hf hi hself
      hs hnormal hzero hfinite C hC

end NormalZeroParity

end CriticalEmbedding.Reference
