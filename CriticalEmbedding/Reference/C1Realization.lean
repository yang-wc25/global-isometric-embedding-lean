import CriticalEmbedding.NewBatch02.NormalImmersionAdapter
import CriticalEmbedding.Reference.MetricReserve
import CriticalEmbedding.Reference.FiniteChartReserves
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


section HOneRiemannianNorm

/-- The limit estimates use the fiber norm of the prescribed metric. -/
local instance (priority := 2000) h1RiemannianTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [h : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace 𝓘(ℝ,E n) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)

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

end HOneRiemannianNorm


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
    · refine (show ContMDiffAt J 𝓘(ℝ, F) ∞ (fun _ : X ↦ v) x from
        contMDiffAt_const).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact if_neg hy
  have hset : {x : X | g x = 0} = {x : X | x ∈ C ∧ s x = 0} := by
    ext x
    constructor
    · intro hx
      by_cases hc : x ∈ C
      · exact ⟨hc, by simpa only [Set.mem_setOf_eq, g, if_pos hc] using hx⟩
      · exact (hv (by simpa only [Set.mem_setOf_eq, g, if_neg hc] using hx)).elim
    · rintro ⟨hc,hx⟩
      simpa only [Set.mem_setOf_eq, g, if_pos hc] using hx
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
        rw [Finset.sum_insert hx,Finset.card_insert_of_notMem hx,h,hk]
        push_cast
        ring
      · refine ⟨k-1,?_⟩
        rw [Finset.sum_insert hx,Finset.card_insert_of_notMem hx,h,hk]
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

namespace CriticalEmbedding.Reference

section NormalHomotopyOrientation

open Function

variable {n : ℕ} {M W : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [TopologicalSpace W] [ChartedSpace (E 1) W] [IsManifold 𝓘(ℝ, E 1) ∞ W]

local notation "IM" => 𝓘(ℝ, E n)
local notation "IW" => 𝓘(ℝ, E 1)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E n)

/-- Orient a tangent vector to the homotopy's regular zero curve using the actual
immersion derivative and the actual derivative of the homotopy. -/
noncomputable def normalHomotopyOrientation (f : M → E (2*n)) (G : ℝ × M → E (2*n))
    (j : W → ℝ × M) (p : TangentBundle IW W) : ℤ :=
  let x := (j p.1).2
  NewBatch10.relativeKernelOrientation
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
      (tangentSpaceCastModel IM x).symm.toLinearEquiv)
    (mvfderiv IM f x).toLinearMap (mvfderiv IT G (j p.1)).toLinearMap
    (mfderiv IW IT j p.1 p.2)

theorem normalHomotopyOrientation_sign_scale (f : M → E (2*n)) (G : ℝ × M → E (2*n))
    (j : W → ℝ × M) (hr : ∀ w, (mvfderiv IT G (j w)).toLinearMap.range =
      (mvfderiv IM f (j w).2).toLinearMap.rangeᗮ)
    (hj : ∀ w, Injective (mfderiv IW IT j w) ∧ (mfderiv IW IT j w).toLinearMap.range =
      (mvfderiv IT G (j w)).toLinearMap.ker) (w : W) (v : TangentSpace IW w) (hv : v ≠ 0) :
    (normalHomotopyOrientation f G j ⟨w,v⟩ = 1 ∨ normalHomotopyOrientation f G j ⟨w,v⟩ = -1) ∧
      ∀ a : ℝ, normalHomotopyOrientation f G j ⟨w,a • v⟩ =
        (SignType.sign a : ℤ) * normalHomotopyOrientation f G j ⟨w,v⟩ := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (tangentSpaceCastModel IM (j w).2).symm.toLinearEquiv
  have hk : mfderiv IW IT j w v ∈ (mvfderiv IT G (j w)).toLinearMap.ker :=
    by rw [← (hj w).2]; exact ⟨v,rfl⟩
  have hne : mfderiv IW IT j w v ≠ 0 := fun h ↦ hv ((hj w).1 (h.trans (map_zero _).symm))
  have h := NewBatch10.relativeKernelOrientation_properties b _ _ _ (hr w) hk hne
  refine ⟨h.1,fun a ↦ ?_⟩
  change NewBatch10.relativeKernelOrientation b (mvfderiv IM f (j w).2).toLinearMap
      (mvfderiv IT G (j w)).toLinearMap (mfderiv IW IT j w (a • v)) =
    (SignType.sign a : ℤ) * NewBatch10.relativeKernelOrientation b
      (mvfderiv IM f (j w).2).toLinearMap (mvfderiv IT G (j w)).toLinearMap (mfderiv IW IT j w v)
  have hmap : (mfderiv IW IT j w (a • v) : ℝ × TangentSpace IM (j w).2) =
      a • (mfderiv IW IT j w v : ℝ × TangentSpace IM (j w).2) :=
    (mfderiv IW IT j w).map_smul a v
  rw [hmap]
  exact h.2.2.1 a

private theorem continuous_mvfderiv_apply_tangentBundle
    {«D» H Y : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]
    [TopologicalSpace H] {I : ModelWithCorners ℝ «D» H}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : P → Y)
    (hg : ContMDiff I 𝓘(ℝ,Y) ∞ g) :
    Continuous (fun p : TangentBundle I P ↦ mvfderiv I g p.1 p.2) :=
  (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Y)).continuous).comp
    (hg.continuous_tangentMap (by simp))

/-- The two material bases follow the same local frame. Its changes have positive
squared determinant, so the fiberwise orientation is continuous on the punctured
tangent bundle even when the material manifold is nonorientable. -/
theorem continuousOn_normalHomotopyOrientation (f : M → E (2*n)) (G : ℝ × M → E (2*n))
    (j : W → ℝ × M) (hf : ContMDiff IM 𝓘(ℝ,E (2*n)) ∞ f)
    (hG : ContMDiff IT 𝓘(ℝ,E (2*n)) ∞ G) (hj : ContMDiff IW IT ∞ j)
    (hr : ∀ w, (mvfderiv IT G (j w)).toLinearMap.range =
      (mvfderiv IM f (j w).2).toLinearMap.rangeᗮ)
    (hk : ∀ w, Injective (mfderiv IW IT j w) ∧ (mfderiv IW IT j w).toLinearMap.range =
      (mvfderiv IT G (j w)).toLinearMap.ker) :
    ContinuousOn (normalHomotopyOrientation f G j) {p : TangentBundle IW W | p.2 ≠ 0} := by
  classical
  let S : Set (TangentBundle IW W) := {p | p.2 ≠ 0}
  let m (p : TangentBundle IW W) : M := (j p.1).2
  have hm : Continuous m := hj.continuous.snd.comp
    (FiberBundle.continuous_proj (E 1) (TangentSpace IW))
  intro p hp
  let e := trivializationAt (E n) (TangentSpace IM) (m p)
  let U := m ⁻¹' e.baseSet
  have hpU : p ∈ U := FiberBundle.mem_baseSet_trivializationAt (E n) (TangentSpace IM) (m p)
  have hU : IsOpen U := e.open_baseSet.preimage hm
  apply (continuousWithinAt_inter (s := S) (t := U) (hU.mem_nhds hpU)).mp
  suffices hloc : ContinuousOn (normalHomotopyOrientation f G j) (S ∩ U) from hloc p ⟨hp,hpU⟩
  rw [continuousOn_iff_continuous_restrict]
  let X := ↥(S ∩ U)
  let w (q : X) : W := q.val.1
  let x (q : X) : M := (j (w q)).2
  let t (q : X) : ℝ := (j (w q)).1
  have hW : Continuous w := (FiberBundle.continuous_proj (E 1) (TangentSpace IW)).comp
    continuous_subtype_val
  have hx : Continuous x := hm.comp continuous_subtype_val
  have ht : Continuous t := hj.continuous.fst.comp hW
  let C (q : X) := (e.continuousLinearEquivAt ℝ (x q) q.property.2).toLinearEquiv
  let P (q : X) := (LinearEquiv.refl ℝ ℝ).prodCongr (C q)
  let A (q : X) := (mvfderiv IM f (x q)).toLinearMap.comp (C q).symm.toLinearMap
  let L (q : X) := (mvfderiv IT G (j (w q))).toLinearMap.comp (P q).symm.toLinearMap
  let d (q : X) := mfderiv IW IT j (w q) q.val.2
  let τ (q : X) := P q (d q)
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have rangeA (q : X) : (A q).range = (mvfderiv IM f (x q)).toLinearMap.range := by
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨(C q).symm v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨C q v,congrArg (mvfderiv IM f (x q)) ((C q).symm_apply_apply v)⟩
  have rangeL (q : X) : (L q).range = (mvfderiv IT G (j (w q))).toLinearMap.range := by
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨(P q).symm v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨P q v,congrArg (mvfderiv IT G (j (w q))) ((P q).symm_apply_apply v)⟩
  have hR (q : X) : (L q).range = (A q).rangeᗮ := by rw [rangeL,rangeA,hr]
  have hK (q : X) : L q (τ q) = 0 := by
    change mvfderiv IT G (j (w q)) ((P q).symm (P q (d q))) = 0
    exact (congrArg (mvfderiv IT G (j (w q))) ((P q).symm_apply_apply (d q))).trans
      ((hk (w q)).2.le ⟨q.val.2,rfl⟩)
  have hne (q : X) : τ q ≠ 0 := by
    intro h
    have h' : d q = 0 := (P q).injective (h.trans (map_zero _).symm)
    exact q.property.1 ((hk (w q)).1 (h'.trans (map_zero _).symm))
  have hd : Continuous (fun q : X ↦ tangentMap IW IT j q.val) :=
    (hj.continuous_tangentMap (by simp)).comp continuous_subtype_val
  let R := equivTangentBundleProd 𝓘(ℝ,ℝ) ℝ IM M
  have hsplit : Continuous R :=
    (contMDiff_equivTangentBundleProd (I := 𝓘(ℝ,ℝ)) (I' := IM) (n := 0)).continuous
  have hjoin : Continuous R.symm :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ,ℝ)) (I' := IM) (n := 0)).continuous
  have hτt : Continuous (fun q : X ↦ (τ q).1) :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).continuous).comp
      (hsplit.comp hd).fst
  have hτu : Continuous (fun q : X ↦ (τ q).2) := by
    change Continuous (fun q : X ↦ (e (R (tangentMap IW IT j q.val)).2).2)
    exact continuous_snd.comp (e.continuousOn.comp_continuous (hsplit.comp hd).snd
      (fun q ↦ e.mem_source.mpr q.property.2))
  have hmaterial (v : E n) : Continuous (fun q : X ↦
      (⟨x q,(C q).symm v⟩ : TangentBundle IM M)) := by
    have h := e.continuousOn_symm.comp_continuous (hx.prodMk (continuous_const (y := v)))
      (fun q ↦ e.mem_target.mpr q.property.2)
    convert h using 1
    funext q
    rfl
  have htime (s : ℝ) : Continuous (fun q : X ↦
      (⟨t q,s⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.continuous.comp
      (ht.prodMk continuous_const)
  have hcol (s : ℝ) (v : E n) : Continuous (fun q : X ↦ L q (s,v)) :=
    (continuous_mvfderiv_apply_tangentBundle G hG).comp
      (hjoin.comp ((htime s).prodMk (hmaterial v)))
  have h := (NewBatch10.relativeKernelOrientation_continuous b A L τ hτt
    (fun k ↦ (b.coord k).continuous_of_finiteDimensional.comp hτu)
    (hcol 1 0) (fun k ↦ (continuous_mvfderiv_apply_tangentBundle f hf).comp (hmaterial (b k)))
    (fun k ↦ hcol 0 (b k)) hR hK hne).1
  convert h using 1
  funext q
  let b₀ := b.map (tangentSpaceCastModel IM (x q)).symm.toLinearEquiv
  have tr := NewBatch10.relativeKernelOrientation_reparametrize (C q) b₀
    (mvfderiv IM f (x q)).toLinearMap (mvfderiv IT G (j (w q))).toLinearMap (d q)
  exact tr.symm.trans ((NewBatch10.relativeKernelOrientation_properties b
    (A q) (L q) (τ q) (hR q) (hK q) (hne q)).2.1 (b₀.map (C q)))

/-- On a constant end collar the positive-time tangent direction carries precisely
the signed index of the spatial normal section. -/
theorem normalHomotopyOrientation_at_collar (f s : M → E (2*n)) (G : ℝ × M → E (2*n))
    (j : W → ℝ × M) (hs : ContMDiff IM 𝓘(ℝ,E (2*n)) ∞ s) (hj : ContMDiff IW IT ∞ j)
    (w : W) (v : TangentSpace IW w)
    (hnear : G =ᶠ[𝓝 (j w)] s ∘ Prod.snd)
    (hr : (mvfderiv IT G (j w)).toLinearMap.range =
      (mvfderiv IM f (j w).2).toLinearMap.rangeᗮ)
    (hk : (mfderiv IW IT j w).toLinearMap.range = (mvfderiv IT G (j w)).toLinearMap.ker)
    (hti : Injective (mvfderiv IW (Prod.fst ∘ j) w))
    (htv : mvfderiv IW (Prod.fst ∘ j) w v = 1) :
    normalHomotopyOrientation f G j ⟨w,v⟩ = normalZeroIndex f s (j w).2 := by
  let B := (mvfderiv IM s (j w).2).toLinearMap
  let L := (mvfderiv IT G (j w)).toLinearMap
  let «D» := mfderiv IW IT j w
  have hL (z : ℝ × TangentSpace IM (j w).2) : L z = B z.2 := by
    change mvfderiv IT G (j w) z = mvfderiv IM s (j w).2 z.2
    have heq : mvfderiv IT G (j w) = mvfderiv IT (s ∘ Prod.snd) (j w) := by
      apply ContinuousLinearMap.ext
      intro u
      exact congrArg
        (fun H : TangentSpace IT (j w) →L[ℝ] TangentSpace 𝓘(ℝ,E (2*n)) (G (j w)) ↦
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (G (j w))) (H u))
        (hnear.mfderiv_eq (I := IT) (I' := 𝓘(ℝ,E (2*n))))
    rw [heq]
    rw [mvfderiv_comp_apply (f := Prod.snd) (g := s) (j w)
      (hs.mdifferentiableAt (by simp)) mdifferentiableAt_snd z, mfderiv_snd] <;> rfl
  have ht (u : TangentSpace IW w) : mvfderiv IW (Prod.fst ∘ j) w u = («D» u).1 := by
    rw [mvfderiv_comp_apply (f := j) (g := Prod.fst) w mdifferentiableAt_fst
      (hj.mdifferentiableAt (by simp)) u]
    change mfderiv IT 𝓘(ℝ,ℝ) Prod.fst (j w) («D» u) = _
    rw [mfderiv_fst] <;> rfl
  have hx : (1,0) ∈ L.ker := (hL (1,0)).trans B.map_zero
  obtain ⟨u,hu⟩ := hk.ge hx
  have huv : u = v := hti ((ht u).trans ((congrArg Prod.fst hu).trans htv.symm))
  have hv : «D» v = (1,0) := huv ▸ hu
  have hne : «D» v ≠ 0 := by
    intro hz
    apply (one_ne_zero : (1:ℝ) ≠ 0)
    exact (htv.symm.trans (ht v)).trans (congrArg (fun z : TangentSpace IT (j w) ↦ z.1) hz)
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (tangentSpaceCastModel IM (j w).2).symm.toLinearEquiv
  have h := (NewBatch10.relativeKernelOrientation_properties b
    (mvfderiv IM f (j w).2).toLinearMap L («D» v) hr (hk.le ⟨v,rfl⟩) hne).2.2.2.2 B hL 1 hv
  change NewBatch10.relativeKernelOrientation b (mvfderiv IM f (j w).2).toLinearMap L («D» v) =
    NewBatch10.relativeZeroIndex b (mvfderiv IM f (j w).2).toLinearMap B
  simpa only [sign_one, SignType.coe_one, one_mul] using h

/-- Negating a transverse normal section multiplies its signed count by the
parity sign of the dimension on every chosen set. -/
theorem normalEulerNumberOn_neg (f s : M → E (2*n)) (hs : ContMDiff IM 𝓘(ℝ,E (2*n)) ∞ s)
    (hreg : ∀ x, s x = 0 → (mvfderiv IM s x).toLinearMap.range =
      (mvfderiv IM f x).toLinearMap.rangeᗮ)
    (C : Set M) (hfin : {x : M | s x = 0}.Finite)
    (hneg : {x : M | -s x = 0}.Finite) :
    normalEulerNumberOn f (fun x ↦ -s x) C hneg = (-1 : ℤ)^n * normalEulerNumberOn f s C hfin := by
  classical
  let Z := {x : M | x ∈ C ∧ s x = 0}
  have hz : {x : M | x ∈ C ∧ -s x = 0} = Z := by ext x; simp [Z]
  unfold normalEulerNumberOn
  simp only [hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have h₀ : x ∈ Z := by simpa only [Set.Finite.mem_toFinset] using hx
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (tangentSpaceCastModel IM x).symm.toLinearEquiv
  change NewBatch10.relativeZeroIndex b (mvfderiv IM f x).toLinearMap
    (mvfderiv IM (-s) x).toLinearMap = _
  rw [mvfderiv_neg]
  exact (NewBatch10.relativeZeroIndex_properties b _ _ (hreg x h₀.2)).2.2.2.2

open NewBatch10 GlobalEmbedding.Paper

/-- The signed count of the transverse zeros of two normal sections agrees on
every clopen part of the source. The homotopy, its zero curve, and the orientation
are constructed from the given immersion and its two end sections. -/
theorem normalEulerNumberOn_eq_of_transverse_normal_sections [T2Space M] [CompactSpace M]
    (f s₀ s₁ : M → E (2*n)) (hf : ContMDiff IM 𝓘(ℝ,E (2*n)) ∞ f)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,E (2*n)) f x))
    (hs₀ : ContMDiff IM 𝓘(ℝ,E (2*n)) ∞ s₀) (hs₁ : ContMDiff IM 𝓘(ℝ,E (2*n)) ∞ s₁)
    (hν₀ : ∀ x, s₀ x ∈ normalSpace (I := IM) f x)
    (hν₁ : ∀ x, s₁ x ∈ normalSpace (I := IM) f x)
    (hr₀ : ∀ x, s₀ x = 0 → (mvfderiv IM s₀ x).toLinearMap.range = normalSpace (I := IM) f x)
    (hr₁ : ∀ x, s₁ x = 0 → (mvfderiv IM s₁ x).toLinearMap.range = normalSpace (I := IM) f x)
    (h₀ : {x : M | s₀ x = 0}.Finite) (h₁ : {x : M | s₁ x = 0}.Finite)
    (C : Set M) (hC : IsClopen C) :
    normalEulerNumberOn f s₀ C h₀ = normalEulerNumberOn f s₁ C h₁ := by
  classical
  let Y := E (2*n)
  let K := Phase1.KernelAtlasModel Y (StrongDual ℝ (E n))
  let ν (x : M) := ↥(normalSpace (I := IM) f x)
  let p := Phase1.immersionNormalPrebundle (I := IM) f hf hi
  let _ := p.totalSpaceTopology
  let _ := p.toFiberBundle
  let _ := p.toVectorBundle
  let _ : p.IsContMDiff IM ∞ := Phase1.immersionNormalPrebundle_isContMDiff (I := IM) f hf hi
  let _ := p.contMDiffVectorBundle (n := ∞) IM
  obtain ⟨G,hG,hν,hleft,hright,hreg⟩ := exists_transverse_normal_homotopy (I := IM) f hf hi
    s₀ s₁ hs₀ hs₁ hν₀ hν₁ hr₀ hr₁
  let S (t : ℝ) (x : M) : ν x := ⟨G (t,x),hν t x⟩
  let σ (q : ℝ × M) : TotalSpace K ν := TotalSpace.mk' K q.2 (S q.1 q.2)
  have hσ : ContMDiff IT (ModelWithCorners.prod IM 𝓘(ℝ,K)) ∞ σ :=
    contMDiff_normalLift_of_contMDiff (n := n) (J := IT) f hf hi Prod.snd contMDiff_snd
      G hG (fun q ↦ hν q.1 q.2)
  have htInc := contMDiff_normalTotalInclusion (n := n) f hf hi
  have hinc : ContMDiff (ModelWithCorners.prod IM 𝓘(ℝ,K)) 𝓘(ℝ,Y) ∞ (fun z : TotalSpace K ν ↦ (z.2 : Y)) :=
    fun z ↦ (Bundle.contMDiffAt_totalSpace.mp (htInc z)).2
  have hrS (t : ℝ) (x : M) (hz : S t x = 0)
      (e : Trivialization K (TotalSpace.proj : TotalSpace K ν → M))
      [MemTrivializationAtlas e] (he : x ∈ e.baseSet) :
      Surjective ((e.symmL ℝ x).comp (mvfderiv IT (fun q ↦ (e (σ q)).2) (t,x))) := by
    let «D» := (e.symmL ℝ x).comp (mvfderiv IT (fun q ↦ (e (σ q)).2) (t,x))
    have hD : mvfderiv IT G (t,x) = (normalSpace (I := IM) f x).subtypeL.comp «D» :=
      mvfderiv_bundleMap_apply_at_param_zero (I := IM) (IY := IT) (F := K) (E := ν)
        (Z := Y) (y := (t,x)) e (fun y ↦ (normalSpace (I := IM) f y).subtypeL) σ he hz
        (hσ.mdifferentiableAt (by simp)) ((hinc (TotalSpace.mk' K x (0 : ν x))).mdifferentiableAt
          (by simp))
    intro z
    have hz' : G (t,x) = 0 := congrArg (fun u : ν x ↦ (u : Y)) hz
    have hv : (z : Y) ∈ (mvfderiv IT G (t,x)).toLinearMap.range :=
      (hreg t x hz').ge z.property
    obtain ⟨v,hv⟩ := hv
    exact ⟨v,Subtype.ext ((DFunLike.congr_fun hD v).symm.trans hv)⟩
  let Z : Set (ℝ × M) := {q | S q.1 q.2 = 0}
  let j : ↥Z → ℝ × M := Subtype.val
  let T : ↥Z → ℝ := Prod.fst ∘ j
  have hZ (q : ℝ × M) : q ∈ Z ↔ G q = 0 := by
    rcases q with ⟨t,x⟩
    change S t x = 0 ↔ G (t,x) = 0
    exact ⟨congrArg (fun u : ν x ↦ (u : Y)),fun h ↦ Subtype.ext h⟩
  have hZclosed : IsClosed Z := by
    have e : Z = G ⁻¹' ({0} : Set Y) := Set.ext hZ
    rw [e]
    exact isClosed_singleton.preimage hG.continuous
  obtain ⟨cs,hm,hj,hk,hT,hregT⟩ :=
    exists_normal_homotopy_zero_set_manifold_with_regular_time_ends f hf hi S hσ hrS
      (fun x ↦ ⟨s₀ x,hν₀ x⟩) (fun x ↦ ⟨s₁ x,hν₁ x⟩)
      (fun t ht ↦ funext fun x ↦ Subtype.ext (hleft t ht x))
      (fun t ht ↦ funext fun x ↦ Subtype.ext (hright t ht x))
  letI : ChartedSpace (E 1) ↥Z := cs
  letI : IsManifold IW ∞ ↥Z := hm
  let o := normalHomotopyOrientation f G j
  have hR (w : ↥Z) : (mvfderiv IT G (j w)).toLinearMap.range =
      (mvfderiv IM f (j w).2).toLinearMap.rangeᗮ := hreg _ _ ((hZ _).mp w.property)
  have ho := continuousOn_normalHomotopyOrientation f G j hf hG hj hR hk
  have hs := normalHomotopyOrientation_sign_scale f G j hR hk
  have hcompact : IsCompact (T ⁻¹' Icc (0:ℝ) 1) := by
    have he : T ⁻¹' Icc (0:ℝ) 1 = j ⁻¹' (Icc (0:ℝ) 1 ×ˢ (Set.univ : Set M)) := by
      ext w
      exact ⟨fun h ↦ ⟨h,mem_univ _⟩,And.left⟩
    rw [he]
    exact hZclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_Icc.prod isCompact_univ)
  have hne (w : ↥Z) (ht : T w=0 ∨ T w=1) : mvfderiv IW T w ≠ 0 := by
    obtain ⟨v,hv⟩ := (hregT w ht).2 1
    intro h
    change mvfderiv IW T w v = 1 at hv
    rw [h] at hv
    exact zero_ne_one hv
  let label (w : ↥Z) : Bool := if (j w).2 ∈ C then true else false
  have hlabel : Continuous label := by
    apply continuous_iff_continuousAt.mpr
    intro w
    have hmat : Continuous (fun b : ↥Z ↦ (j b).2) := hj.continuous.snd
    by_cases h : (j w).2 ∈ C
    · apply continuousAt_const.congr_of_eventuallyEq (f := fun _ ↦ true)
      filter_upwards [hmat.continuousAt.preimage_mem_nhds (hC.isOpen.mem_nhds h)] with u hu
      have hcu : (j u).2 ∈ C := hu
      simp [label,hcu]
    · apply continuousAt_const.congr_of_eventuallyEq (f := fun _ ↦ false)
      filter_upwards [hmat.continuousAt.preimage_mem_nhds (hC.isClosed.isOpen_compl.mem_nhds h)]
        with u hu
      simp [label,show (j u).2 ∉ C from hu]
  obtain ⟨hL,hRgt,hdir,hbalance⟩ := finite_signed_endpoint_levels_of_compact_regular_interval_by_label
    T hT hne hcompact o ho (fun w v hv ↦ (hs w v hv).1)
      (fun w a v _ hv ↦ (hs w v hv).2 a) label hlabel
  letI := hL.fintype
  letI := hRgt.fintype
  obtain ⟨u₀,u₁,hu₀,hu₁⟩ := hdir
  have endSum (t : ℝ) (s : M → Y) (hs' : ContMDiff IM 𝓘(ℝ,Y) ∞ s)
      (hfinite : {x : M | s x=0}.Finite) [Fintype ↥(T ⁻¹' ({t} : Set ℝ))]
      (u : ∀ z : ↥(T ⁻¹' ({t} : Set ℝ)), TangentSpace IW z.val)
      (hu : ∀ z, mvfderiv IW T z.val (u z) = 1) (ht : t=0 ∨ t=1)
      (hc : ∀ x, G (t,x)=s x)
      (hnear : ∀ w : ↥Z, T w=t → G =ᶠ[𝓝 (j w)] s ∘ Prod.snd) :
      (∑ z : ↥(T ⁻¹' ({t} : Set ℝ)), if label z.val = true then o ⟨z.val,u z⟩ else 0) =
        normalEulerNumberOn f s C hfinite := by
    rw [← Finset.sum_filter]
    unfold normalEulerNumberOn
    apply Finset.sum_bij (fun z _ ↦ (j z.val).2)
    · intro z hz
      have hlabel' := (Finset.mem_filter.mp hz).2
      have hmem : (j z.val).2 ∈ C := by simpa [label] using hlabel'
      have ht' : (j z.val).1 = t := z.property
      have hz' : G ((j z.val).1,(j z.val).2) = 0 := (hZ _).mp z.val.property
      rw [ht',hc] at hz'
      simpa only [Set.Finite.mem_toFinset,Set.mem_setOf_eq] using And.intro hmem hz'
    · intro a _ b _ hab
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext ((show T a.val = t from a.property).trans (show T b.val = t from b.property).symm) hab
    · intro x hx
      obtain ⟨hxC,hx0⟩ : x ∈ C ∧ s x = 0 := by
        simpa only [Set.Finite.mem_toFinset,Set.mem_setOf_eq] using hx
      let w : ↥Z := ⟨(t,x),(hZ _).mpr ((hc x).trans hx0)⟩
      let z : ↥(T ⁻¹' ({t} : Set ℝ)) := ⟨w,rfl⟩
      refine ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      change (if x ∈ C then true else false) = true
      simp [hxC]
    · intro z _
      have hzt : T z.val = t := z.property
      have hend : T z.val = 0 ∨ T z.val = 1 :=
        ht.elim (fun h ↦ Or.inl (hzt.trans h)) (fun h ↦ Or.inr (hzt.trans h))
      exact normalHomotopyOrientation_at_collar f s G j hs' hj z.val (u z)
        (hnear _ hzt) (hR _) (hk _).2 (hregT _ hend).1 (hu z)
  have hl := endSum 0 s₀ hs₀ h₀ u₀ hu₀ (Or.inl rfl) (hleft 0 (by norm_num)) (by
    intro w hw
    have h : (j w).1 < 1/6 := by change T w < 1/6; rw [hw]; norm_num
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with q hq
    exact hleft q.1 hq.le q.2)
  have hr := endSum 1 s₁ hs₁ h₁ u₁ hu₁ (Or.inr rfl) (hright 1 (by norm_num)) (by
    intro w hw
    have h : (5/6:ℝ) < (j w).1 := by change 5/6 < T w; rw [hw]; norm_num
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)] with q hq
    exact hright q.1 hq.le q.2)
  have decideSum (t : ℝ) [Fintype ↥(T ⁻¹' ({t} : Set ℝ))]
      (v : ↥(T ⁻¹' ({t} : Set ℝ)) → ℤ) :
      (∑ z : ↥(T ⁻¹' ({t} : Set ℝ)), @ite ℤ (label z.val = true)
        (instDecidableEqBool (label z.val) true) (v z) 0) =
      (∑ z : ↥(T ⁻¹' ({t} : Set ℝ)), @ite ℤ (label z.val = true)
        (Classical.propDecidable _) (v z) 0) := by
    apply Finset.sum_congr rfl
    intro z _
    exact congrArg (fun d : Decidable (label z.val = true) ↦ @ite ℤ (label z.val = true) d (v z) 0)
      (Subsingleton.elim _ _)
  rw [← hl,← hr]
  exact (decideSum 0 (fun z : ↥(T ⁻¹' ({0} : Set ℝ)) ↦ o ⟨z.val,u₀ z⟩)).trans
    ((hbalance u₀ u₁ hu₀ hu₁ true).trans (decideSum 1 (fun z : ↥(T ⁻¹' ({1} : Set ℝ)) ↦ o ⟨z.val,u₁ z⟩)).symm)

/-- In odd dimension every transverse section of the normal bundle of a compact
immersion has signed count zero on each clopen part, including each component. -/
theorem normalEulerNumberOn_eq_zero_of_odd [T2Space M] [CompactSpace M] (hn : Odd n)
    (f s : M → E (2*n)) (hf : ContMDiff IM 𝓘(ℝ,E (2*n)) ∞ f)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,E (2*n)) f x))
    (hs : ContMDiff IM 𝓘(ℝ,E (2*n)) ∞ s) (hν : ∀ x, s x ∈ normalSpace (I := IM) f x)
    (hr : ∀ x, s x = 0 → (mvfderiv IM s x).toLinearMap.range = normalSpace (I := IM) f x)
    (hfin : {x : M | s x=0}.Finite) (C : Set M) (hC : IsClopen C) :
    normalEulerNumberOn f s C hfin = 0 := by
  have hneg : {x : M | -s x = 0}.Finite := by simpa using hfin
  have hreg (x : M) (hx : -s x = 0) :
      (mvfderiv IM (fun y ↦ -s y) x).toLinearMap.range = normalSpace (I := IM) f x := by
    change (mvfderiv IM (-s) x).toLinearMap.range = _
    rw [← hr x (neg_eq_zero.mp hx), mvfderiv_neg]
    change (-(mvfderiv IM s x).toLinearMap).range = _
    exact LinearMap.range_neg _
  have eqn := normalEulerNumberOn_eq_of_transverse_normal_sections f s (fun y ↦ -s y) hf hi
    hs hs.neg hν (fun x ↦ (normalSpace (I := IM) f x).neg_mem (hν x)) hr hreg hfin hneg C hC
  rw [normalEulerNumberOn_neg f s hs hr C hfin hneg,hn.neg_one_pow,neg_one_mul] at eqn
  omega

/-- A vanishing signed count gives a pairing of the actual positive and negative
normal zeros in the chosen set. Restricting to one component keeps both
members of every pair in that component. -/
theorem normalZeroIndex_matching_of_zero_Euler (f s : M → E (2*n))
    (hr : ∀ x, s x = 0 → (mvfderiv IM s x).toLinearMap.range = normalSpace (I := IM) f x)
    (hfin : {x : M | s x=0}.Finite) (C : Set M) (h : normalEulerNumberOn f s C hfin = 0) :
    Nonempty (↥{x : M | (x ∈ C ∧ s x = 0) ∧ normalZeroIndex f s x = 1} ≃
      ↥{x : M | (x ∈ C ∧ s x = 0) ∧ normalZeroIndex f s x = -1}) := by
  classical
  let Z := {x : M | x ∈ C ∧ s x = 0}
  have hZ : Z.Finite := hfin.subset (fun _ hx ↦ hx.2)
  let I := normalZeroIndex f s
  let P := hZ.toFinset.filter (fun x ↦ I x = 1)
  let N := hZ.toFinset.filter (fun x ↦ ¬ I x = 1)
  have hp (x : M) : x ∈ P ↔ x ∈ Z ∧ I x = 1 := by
    simp only [P, Finset.mem_filter, Set.Finite.mem_toFinset]
  have hn (x : M) : x ∈ N ↔ x ∈ Z ∧ I x = -1 := by
    simp only [N, Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hx,hx'⟩
      exact ⟨hx,(normalZeroIndex_sign f s x (hr x hx.2)).resolve_left hx'⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨hx,by rw [hx']; decide⟩
  have hsplit : (∑ x ∈ P, I x) + ∑ x ∈ N, I x = 0 :=
    (Finset.sum_filter_add_sum_filter_not hZ.toFinset (fun x ↦ I x = 1) I).trans h
  have hP : (∑ x ∈ P, I x) = (P.card : ℤ) := by
    calc
      _ = ∑ _x ∈ P, (1:ℤ) := Finset.sum_congr rfl fun x hx ↦ ((hp x).mp hx).2
      _ = _ := by simp
  have hN : (∑ x ∈ N, I x) = -(N.card : ℤ) := by
    calc
      _ = ∑ _x ∈ N, (-1:ℤ) := Finset.sum_congr rfl fun x hx ↦ ((hn x).mp hx).2
      _ = _ := by simp
  rw [hP,hN] at hsplit
  have hcard : P.card = N.card := by omega
  exact ⟨(Set.equivOfEq (Set.ext hp)).symm.trans
    ((Finset.equivOfCardEq hcard).trans (Set.equivOfEq (Set.ext hn)))⟩

end NormalHomotopyOrientation

end CriticalEmbedding.Reference
namespace CriticalEmbedding.Reference

section StableIndexPairing

open Function

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "IM" => 𝓘(ℝ,E n)
local notation "Y" => E (2*n+1)

/-- Each zero in a component having even zero count has another actual zero
in the same component. -/
theorem exists_other_normal_zero_in_component {F : Type*} [Zero F]
    (s : M → F) (x : M) (hx : s x=0)
    (he : Even {y : M | y ∈ connectedComponent x ∧ s y=0}.ncard) :
    ∃ y ∈ connectedComponent x, s y=0 ∧ x≠y := by
  classical
  by_contra! h
  have H : {y : M | y ∈ connectedComponent x ∧ s y=0} = {x} := by
    ext y
    constructor
    · intro hy
      exact (h y hy.1 hy.2).symm
    · intro hy
      change y=x at hy
      subst y
      exact ⟨mem_connectedComponent,hx⟩
  rw [H,Set.ncard_singleton] at he
  obtain ⟨k,hk⟩ := he
  omega

/-- For two genuine zeros in even dimension, change the fields only if needed
so their actual augmented determinants have opposite signs. The germ at every
zero except the second remains fixed. -/
theorem exists_stable_normal_opposite_pair_of_even (hn : Even n)
    (b S N : M → Y) (P : M → Submodule ℝ Y)
    (hN : ContMDiff IM 𝓘(ℝ,Y) ∞ N) (hS : ContMDiff IM 𝓘(ℝ,Y) ∞ S)
    (hNP : ∀ z, N z ∈ P z) (hSP : ∀ z, S z ∈ P z)
    (hunit : ∀ z, ‖N z‖=1) (hperp : ∀ z, inner ℝ (N z) (S z)=0)
    (hfin : {z : M | S z=0}.Finite)
    (hd : ∀ z, S z=0 → stableNormalZeroDet b S N z ≠ 0)
    (x : M) (hx : S x=0) (he : Even {y : M | y ∈ connectedComponent x ∧ S y=0}.ncard) :
    ∃ (y : M) (F G : M → Y), y ∈ connectedComponent x ∧ S y=0 ∧ x≠y ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ F ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ G ∧
      (∀ z, F z ∈ P z ∧ G z ∈ P z ∧ ‖F z‖=1 ∧ inner ℝ (F z) (G z)=0 ∧ ‖G z‖=‖S z‖) ∧
      (∀ z, S z=0 → z≠y → F =ᶠ[𝓝 z] N ∧ G =ᶠ[𝓝 z] S) ∧
      ((F y=N y ∧ mvfderiv IM G y=mvfderiv IM S y) ∨
       (F y= -N y ∧ mvfderiv IM G y= -mvfderiv IM S y)) ∧
      stableNormalZeroDet b G F x * stableNormalZeroDet b G F y < 0 := by
  obtain ⟨y,hy,hsy,hxy⟩ := exists_other_normal_zero_in_component S x hx he
  by_cases hn₀ : stableNormalZeroDet b S N x * stableNormalZeroDet b S N y < 0
  · exact ⟨y,N,S,hy,hsy,hxy,hN,hS,fun z ↦ ⟨hNP z,hSP z,hunit z,hperp z,rfl⟩,
      fun _ _ _ ↦ ⟨Filter.EventuallyEq.rfl,Filter.EventuallyEq.rfl⟩,Or.inl ⟨rfl,rfl⟩,hn₀⟩
  have hpos : 0 < stableNormalZeroDet b S N x * stableNormalZeroDet b S N y :=
    lt_of_le_of_ne (le_of_not_gt hn₀) (Ne.symm (mul_ne_zero (hd x hx) (hd y hsy)))
  obtain ⟨F,G,_,_,_,hF,hG,hFG,_,hgerm,hFy,hGy⟩ := exists_normal_single_zero_flip P N S
    hN hS hNP hSP hunit hperp hfin y hsy Set.univ Filter.univ_mem
  obtain ⟨hfax,hgsx⟩ := hgerm x hx hxy
  have hdx : mvfderiv IM G x=mvfderiv IM S x := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun «D» : TangentSpace IM x →L[ℝ] TangentSpace 𝓘(ℝ,Y) (G x) ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (G x) («D» v)) (hgsx.mfderiv_eq (I := IM) (I' := 𝓘(ℝ,Y)))
  have hix : stableNormalZeroDet b G F x=stableNormalZeroDet b S N x := by
    simp only [stableNormalZeroDet,stableMaterialDerivative,hdx,hfax.self_of_nhds]
  have hiy : stableNormalZeroDet b G F y= -stableNormalZeroDet b S N y := by
    unfold stableNormalZeroDet stableMaterialDerivative
    rw [hGy,hFy]
    let T := (mvfderiv IM b y).toLinearMap.comp
      (tangentSpaceCastModel IM y).symm.toLinearMap
    let «D» := (mvfderiv IM S y).toLinearMap.comp
      (tangentSpaceCastModel IM y).symm.toLinearMap
    change stableNormalBlockDet T (-«D») (-N y) = -stableNormalBlockDet T «D» (N y)
    rw [stableNormalBlockDet_neg,pow_succ,hn.neg_one_pow,one_mul,neg_one_mul]
  exact ⟨y,F,G,hy,hsy,hxy,hF,hG,hFG,hgerm,Or.inr ⟨hFy,hGy⟩,by
    rw [hix,hiy,mul_neg]
    exact neg_neg_of_pos hpos⟩

open GlobalEmbedding.Paper

private theorem residual_regular_zero_stable_det_ne_zero (b S N : M → Y)
    (hb : ContMDiff IM 𝓘(ℝ,Y) ∞ b) (hi : ∀ z, Injective (mfderiv IM 𝓘(ℝ,Y) b z))
    (hN : ContMDiff IM 𝓘(ℝ,Y) ∞ N) (hn : ∀ z, N z ∈ normalSpace (I := IM) b z)
    (hunit : ∀ z, ‖N z‖=1) (x : M)
    (hr : (mvfderiv IM S x).toLinearMap.range=residualNormalSpace b N x) :
    stableNormalZeroDet b S N x ≠ 0 := by
  let e := (tangentSpaceCastModel IM x).symm
  let db := mvfderiv IM b x
  let ds := mvfderiv IM S x
  have dimR := (residualNormalSpace_smooth_rank b N hb hi hN hn hunit).2 x
  have dimT : Module.finrank ℝ (TangentSpace IM x)=n :=
    (tangentSpaceCastModel IM x).toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  have hdi : Injective ds := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h := ds.toLinearMap.finrank_range_add_finrank_ker
    change ds.toLinearMap.range = residualNormalSpace b N x at hr
    rw [hr,dimR,dimT] at h
    omega
  have hdB : Injective db := (NormedSpace.fromTangentSpace (b x)).injective.comp (hi x)
  have hm (v : E n) : ds (e v) ∈ residualNormalSpace b N x := hr.le ⟨e v,rfl⟩
  apply stableNormalBlockDet_frame_ne_zero _ _ _ (hdB.comp e.injective) (hdi.comp e.injective) (hunit x)
  · intro u v
    exact (hm v).1 (db (e u)) ⟨e u,rfl⟩
  · intro u
    exact hn x (db (e u)) ⟨e u,rfl⟩
  · intro v
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hm v).2

private theorem zero_count_removing_two {F : Type*} [Zero F] (S H : M → F)
    (hf : {p : M | S p=0}.Finite) {x y : M} (hx : S x=0) (hy : S y=0) (hne : x≠y)
    (heq : ∀ p, H p=0 ↔ S p=0 ∧ p≠x ∧ p≠y)
    («D» : Set M) (hxD : x∈«D») (hyD : y∈«D») :
    {p : M | p∈«D» ∧ S p=0}.ncard = {p : M | p∈«D» ∧ H p=0}.ncard + 2 := by
  classical
  let A := {p : M | p∈«D» ∧ H p=0}
  let B := {p : M | p∈«D» ∧ S p=0}
  have ha : A.Finite := hf.subset (fun p hp ↦ ((heq p).mp hp.2).1)
  have ax : x∉A := fun h ↦ ((heq x).mp h.2).2.1 rfl
  have ay : y∉A := fun h ↦ ((heq y).mp h.2).2.2 rfl
  have hBA : B = insert x (insert y A) := by
    ext p
    by_cases hp : p=x
    · subst p
      simp [B,hxD,hx]
    by_cases hp' : p=y
    · subst p
      simp [B,hyD,hy]
    simp [B,A,heq,hp,hp'] <;> tauto
  change B.ncard = A.ncard+2
  rw [hBA,Set.ncard_insert_of_notMem (by simpa [hne] using ax) (ha.insert y),
    Set.ncard_insert_of_notMem ay ha] <;> omega

/-- From even counts of the original regular zeros on each component, obtain
two actual everywhere independent normal columns. Each induction step uses
a sign reversal when necessary and a smooth relative cancellation in a tube. -/
theorem exists_nowhere_zero_residual_section_of_even_normal_counts (hn : 2<n) (he : Even n)
    (b S N : M → Y) (hb : ContMDiff IM 𝓘(ℝ,Y) ∞ b)
    (hi : ∀ z, Injective (mfderiv IM 𝓘(ℝ,Y) b z))
    (hN : ContMDiff IM 𝓘(ℝ,Y) ∞ N) (hnormal : ∀ z, N z ∈ normalSpace (I := IM) b z)
    (hunit : ∀ z, ‖N z‖=1) (hS : ContMDiff IM 𝓘(ℝ,Y) ∞ S)
    (hmem : ∀ z, S z ∈ residualNormalSpace b N z)
    (hreg : ∀ z, S z=0 → (mvfderiv IM S z).toLinearMap.range = residualNormalSpace b N z)
    (hfin : {z : M | S z=0}.Finite)
    (heven : ∀ p : M, Even {z : M | z∈connectedComponent p ∧ S z=0}.ncard) :
    ∃ F G : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ F ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ G ∧
      ∀ z, F z ∈ normalSpace (I := IM) b z ∧ ‖F z‖=1 ∧ G z∈residualNormalSpace b F z ∧ G z≠0 := by
  classical
  let Goal := ∃ F G : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ F ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ G ∧
    ∀ z, F z ∈ normalSpace (I := IM) b z ∧ ‖F z‖=1 ∧ G z∈residualNormalSpace b F z ∧ G z≠0
  have der {F G : M → Y} {z : M} (h : F =ᶠ[𝓝 z] G) : mvfderiv IM F z=mvfderiv IM G z := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun «D» : TangentSpace IM z →L[ℝ] TangentSpace 𝓘(ℝ,Y) (F z) ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z) («D» v)) (h.mfderiv_eq (I := IM) (I' := 𝓘(ℝ,Y)))
  have solve (k : ℕ) : ∀ S N : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ N →
      (∀ z, N z∈normalSpace (I := IM) b z) → (∀ z, ‖N z‖=1) → ContMDiff IM 𝓘(ℝ,Y) ∞ S →
      (∀ z, S z∈residualNormalSpace b N z) →
      (∀ z, S z=0 → (mvfderiv IM S z).toLinearMap.range = residualNormalSpace b N z) →
      {z : M | S z=0}.Finite → (∀ p : M, Even {z : M | z∈connectedComponent p ∧ S z=0}.ncard) →
      {z : M | S z=0}.ncard=k → Goal := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S N hN hnN hu hS hSN hreg hfin hpar hk
      by_cases h : ∃ x : M, S x=0
      · obtain ⟨x,hx⟩ := h
        obtain ⟨y,F,G,hxy,hy,hne,hF,hG,hFG,hgerm,hjet,hopp⟩ :=
          exists_stable_normal_opposite_pair_of_even he b S N (normalSpace (I := IM) b) hN hS
            hnN (fun z ↦ (hSN z).1) hu
            (fun z ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hSN z).2) hfin
            (fun z hz ↦ residual_regular_zero_stable_det_ne_zero b S N hb hi hN hnN hu z (hreg z hz))
            x hx (hpar x)
        have hsame (z : M) : G z=0 ↔ S z=0 := by
          calc
            G z=0 ↔ ‖G z‖=0 := norm_eq_zero.symm
            _ ↔ ‖S z‖=0 := by rw [(hFG z).2.2.2.2]
            _ ↔ S z=0 := norm_eq_zero
        have hgm (z : M) : G z ∈ residualNormalSpace b F z :=
          ⟨(hFG z).2.1,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hFG z).2.2.2.1⟩
        have hgr (z : M) (hz : G z=0) :
            (mvfderiv IM G z).toLinearMap.range=residualNormalSpace b F z := by
          have h0 := (hsame z).mp hz
          by_cases hzy : z=y
          · subst z
            rcases hjet with ⟨hfy,hgy⟩ | ⟨hfy,hgy⟩
            · simpa only [residualNormalSpace,hgy,hfy] using hreg y h0
            · have hR : residualNormalSpace b F y = residualNormalSpace b N y := by
                ext w
                simp only [residualNormalSpace,Submodule.mem_inf,
                  Submodule.mem_orthogonal_singleton_iff_inner_right,hfy,inner_neg_left,neg_eq_zero]
              rw [hR,← hreg y h0,hgy]
              change (-(mvfderiv IM S y).toLinearMap).range = _
              exact LinearMap.range_neg _
          · obtain ⟨hFN,hGS⟩ := hgerm z h0 hzy
            simpa only [residualNormalSpace,der hGS,hFN.self_of_nhds] using hreg z h0
        have hgf : {z : M | G z=0}.Finite := by simpa only [hsame] using hfin
        obtain ⟨H,hH,hmH,hzeros,hHlocal⟩ := cancel_residual_normal_zero_pair hn b G F hb hi hF
          (fun z ↦ (hFG z).1) (fun z ↦ (hFG z).2.2.1) hG hgm hgr hgf
          ((hsame x).mpr hx) ((hsame y).mpr hy) hne hxy hopp
        have hreplace (z : M) : H z=0 ↔ S z=0 ∧ z≠x ∧ z≠y := by rw [hzeros,hsame]
        have hfH : {z : M | H z=0}.Finite := hfin.subset (fun z hz ↦ ((hreplace z).mp hz).1)
        have hregH (z : M) (hz : H z=0) :
            (mvfderiv IM H z).toLinearMap.range=residualNormalSpace b F z := by
          rw [der (hHlocal z hz)]
          exact hgr z ((hzeros z).mp hz).1
        have hparH (p : M) : Even {z : M | z∈connectedComponent p ∧ H z=0}.ncard := by
          let «D» := connectedComponent p
          by_cases hxD : x∈«D»
          · have hyD : y∈«D» := by
              change y∈connectedComponent p
              rw [connectedComponent_eq hxD]
              exact hxy
            have hdrop := zero_count_removing_two S H hfin hx hy hne hreplace «D» hxD hyD
            obtain ⟨a,ha⟩ := hpar p
            change Even {z : M | z∈«D» ∧ H z=0}.ncard
            change {z : M | z∈«D» ∧ S z=0}.ncard = a+a at ha
            refine ⟨a-1,?_⟩
            omega
          · have hyD : y∉«D» := by
              intro h
              apply hxD
              rw [show «D» = connectedComponent y from connectedComponent_eq h,← connectedComponent_eq hxy]
              exact mem_connectedComponent
            have heq : {z : M | z∈«D» ∧ H z=0} = {z : M | z∈«D» ∧ S z=0} := by
              ext z
              change (z∈«D» ∧ H z=0) ↔ z∈«D» ∧ S z=0
              rw [hreplace]
              constructor
              · exact fun hz ↦ ⟨hz.1,hz.2.1⟩
              · exact fun hz ↦ ⟨hz.1,hz.2,fun e ↦ hxD (e ▸ hz.1),fun e ↦ hyD (e ▸ hz.1)⟩
            change Even {z : M | z∈«D» ∧ H z=0}.ncard
            rw [heq]
            exact hpar p
        have drop := zero_count_removing_two S H hfin hx hy hne hreplace Set.univ
          (Set.mem_univ x) (Set.mem_univ y)
        simp only [Set.mem_univ,true_and] at drop
        have hsmall : {z : M | H z=0}.ncard<k := by omega
        exact ih _ hsmall H F hF (fun z ↦ (hFG z).1) (fun z ↦ (hFG z).2.2.1)
          hH hmH hregH hfH hparH rfl
      · exact ⟨N,S,hN,hS,fun z ↦ ⟨hnN z,hu z,hSN z,fun hz ↦ h ⟨z,hz⟩⟩⟩
  exact solve _ S N hN hnormal hunit hS hmem hreg hfin heven rfl

end StableIndexPairing

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
section StableFiniteCancellation

open Function GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "IM" => 𝓘(ℝ,E n)
local notation "Y" => E (2*n+1)

private theorem opposite_sign_in_component {Z : Finset M} {a : M → ℤ}
    (sign : ∀ z ∈ Z, a z = 1 ∨ a z = -1)
    (balance : ∀ p : M, (∑ z ∈ Z.filter (fun w => w ∈ connectedComponent p), a z) = 0)
    {x : M} (hx : x ∈ Z) :
    ∃ y ∈ Z, y ∈ connectedComponent x ∧ x ≠ y ∧ a y = -a x := by
  classical
  let C := Z.filter (fun w => w ∈ connectedComponent x)
  have hxc : x ∈ C := Finset.mem_filter.mpr ⟨hx,mem_connectedComponent⟩
  have positive : 0 < (C.card : ℤ) := by exact_mod_cast (Finset.card_pos.mpr ⟨x,hxc⟩)
  by_contra! none
  have same (z : M) (hz : z ∈ C) : a z = a x := by
    obtain ⟨hZ,hc⟩ := Finset.mem_filter.mp hz
    by_cases eq : x = z
    · rw [eq]
    have ne := none z hZ hc eq
    rcases sign z hZ with h | h <;> rcases sign x hx with i | i <;> omega
  have sums : (∑ z ∈ C, a z) = (C.card : ℤ) * a x := by
    calc
      _ = ∑ _z ∈ C, a x := Finset.sum_congr rfl same
      _ = _ := by simp
  have zero : (∑ z ∈ C,a z) = 0 := balance x
  rw [sums] at zero
  rcases sign x hx with h | h <;> rw [h] at zero <;> omega

/-- Delete an opposite pair from the signed finite sum on every component.
The two points belong to exactly the same connected components. -/
private theorem component_sums_after_pair {Z : Finset M} {a : M → ℤ} {x y : M}
    (hx : x ∈ Z) (hy : y ∈ Z) (hne : x ≠ y) (hc : y ∈ connectedComponent x) (minus : a y = -a x)
    (balance : ∀ p : M, (∑ z ∈ Z.filter (fun w => w ∈ connectedComponent p), a z) = 0) :
    ∀ p : M, (∑ z ∈ ((Z.erase x).erase y).filter (fun w => w ∈ connectedComponent p), a z) = 0 := by
  classical
  let W := (Z.erase x).erase y
  have hW₁ : x ∉ W := by simp [W]
  have hW₂ : y ∉ W := by simp [W]
  have old : insert x (insert y W) = Z := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm,hy⟩),Finset.insert_erase hx]
  intro p
  have oldsum := balance p
  rw [← old,Finset.filter_insert,Finset.filter_insert] at oldsum
  have hsame : x ∈ connectedComponent p ↔ y ∈ connectedComponent p := by
    constructor
    · intro hp
      rwa [connectedComponent_eq hp]
    · intro hp
      rw [connectedComponent_eq hp,← connectedComponent_eq hc]
      exact mem_connectedComponent
  by_cases inC : x ∈ connectedComponent p
  · have inY := hsame.mp inC
    simp [inC,inY,Finset.sum_insert,hne,hW₁,hW₂,minus] at oldsum
    exact oldsum
  · have noY : y ∉ connectedComponent p := fun h => inC (hsame.mpr h)
    simpa only [if_neg inC,if_neg noY] using oldsum

/-- Successive local surgeries on the actual section. The signed labels of
all remaining zeros stay valid because each operation preserves their germs. -/
theorem exists_nowhere_zero_residual_of_signed_component_sums (hn : 2 < n)
    (b S N : M → Y) (hb : ContMDiff IM 𝓘(ℝ,Y) ∞ b)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Y) b x))
    (hN : ContMDiff IM 𝓘(ℝ,Y) ∞ N)
    (hν : ∀ x, N x ∈ normalSpace (I:=IM) b x) (hu : ∀ x, ‖N x‖ = 1)
    (hS : ContMDiff IM 𝓘(ℝ,Y) ∞ S) (hm : ∀ x, S x ∈ residualNormalSpace b N x)
    (hr : ∀ x, S x = 0 → (mvfderiv IM S x).toLinearMap.range = residualNormalSpace b N x)
    (hfin : {x : M | S x = 0}.Finite) (a : M → ℤ)
    (sign : ∀ x, S x = 0 → a x = 1 ∨ a x = -1)
    (balance : ∀ p : M, (∑ z ∈ hfin.toFinset.filter (fun w => w ∈ connectedComponent p), a z) = 0)
    (opposite : ∀ x y, S x = 0 → S y = 0 → a y = -a x →
      stableNormalZeroDet b S N x * stableNormalZeroDet b S N y < 0) :
    ∃ G : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ G ∧
      ∀ x, G x ∈ residualNormalSpace b N x ∧ G x ≠ 0 := by
  classical
  let goal := ∃ G : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ G ∧ ∀ x, G x ∈ residualNormalSpace b N x ∧ G x ≠ 0
  have loop (k : ℕ) : ∀ (Z : Finset M), Z.card = k → (∀ z ∈ Z, S z = 0) →
      (∀ p : M, (∑ z ∈ Z.filter (fun w => w ∈ connectedComponent p), a z) = 0) →
      ∀ (s : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ s → (∀ x, s x ∈ residualNormalSpace b N x) →
      (∀ x, s x = 0 → (mvfderiv IM s x).toLinearMap.range = residualNormalSpace b N x) →
      (∀ x, s x = 0 ↔ x ∈ Z) → (∀ x ∈ Z, s =ᶠ[𝓝 x] S) → goal := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro Z card orig sums s smooth mem regular zeros germs
      by_cases empty : Z = ∅
      · exact ⟨s,smooth,fun x => ⟨mem x,fun z => by simpa [empty] using (zeros x).mp z⟩⟩
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨y,hy,hc,hne,hyx⟩ := opposite_sign_in_component (fun z hz => sign z (orig z hz)) sums hx
      let W := (Z.erase x).erase y
      have sub (z : M) (hz : z ∈ W) : z ∈ Z := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      have fin : {x : M | s x=0}.Finite := Z.finite_toSet.subset (fun x h => (zeros x).mp h)
      have hops : stableNormalZeroDet b s N x * stableNormalZeroDet b s N y < 0 := by
        rw [stableNormalZeroDet_of_eventuallyEq b N (germs x hx),
          stableNormalZeroDet_of_eventuallyEq b N (germs y hy)]
        exact opposite x y (orig x hx) (orig y hy) hyx
      obtain ⟨g,hg,hm',zg,germ⟩ := cancel_residual_normal_zero_pair hn b s N hb hi hN hν hu smooth mem regular
        fin ((zeros x).mpr hx) ((zeros y).mpr hy) hne hc hops
      have count : W.card < k := by
        change ((Z.erase x).erase y).card < _
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,hy⟩),
          Finset.card_erase_of_mem hx]
        have hp := Finset.card_pos.mpr (show Z.Nonempty from ⟨x,hx⟩)
        omega
      have newRead (z : M) : g z = 0 ↔ z ∈ W := by
        rw [zg,zeros]
        simp only [W,Finset.mem_erase]
        tauto
      apply ih W.card count W rfl (fun z hz => orig z (sub z hz))
        (component_sums_after_pair hx hy hne hc hyx sums) g hg hm'
      · intro z hz
        rw [normal_section_jet_of_eventuallyEq (germ z hz)]
        exact regular z ((zg z).mp hz).1
      · exact newRead
      · intro z hz
        exact (germ z ((newRead z).mpr hz)).trans (germs z (sub z hz))
  have readZero (z : M) : z ∈ hfin.toFinset ↔ S z = 0 := by
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact loop hfin.toFinset.card hfin.toFinset rfl (fun z hz => (readZero z).mp hz) balance S
    hS hm hr (fun z => (readZero z).symm) (fun _ _ => Filter.EventuallyEq.rfl)

end StableFiniteCancellation
end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
section StableInitialFields

open Function GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "IM" => 𝓘(ℝ,E n)
local notation "Y" => E (2*n+1)
local notation "Z₀" => E (2*n)

private theorem sign_pair_product_negative {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (SignType.sign b : ℤ) = -(SignType.sign a : ℤ)) : a*b < 0 := by
  rcases lt_or_gt_of_ne ha with al | ap <;> rcases lt_or_gt_of_ne hb with bl | bp
  · simp only [sign_neg al,sign_neg bl,SignType.coe_neg_one] at h
    omega
  · exact mul_neg_of_neg_of_pos al bp
  · exact mul_neg_of_pos_of_neg ap bl
  · simp only [sign_pos ap,sign_pos bp,SignType.coe_one] at h
    omega

/-- Stabilization introduces the constant last unit normal. Its residual
bundle is exactly the embedded original normal bundle, including the full
derivative range of the transverse section at each zero. -/
private theorem initial_stable_normal_fields (f s : M → Z₀)
    (hf : ContMDiff IM 𝓘(ℝ,Z₀) ∞ f) (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Z₀) f x))
    (hs : ContMDiff IM 𝓘(ℝ,Z₀) ∞ s) (hν : ∀ x, s x ∈ normalSpace (I:=IM) f x)
    (hr : ∀ x, s x = 0 → (mvfderiv IM s x).toLinearMap.range = normalSpace (I:=IM) f x) :
    ∃ b S N : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ b ∧ (∀ x, Injective (mfderiv IM 𝓘(ℝ,Y) b x)) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ N ∧ (∀ x, N x ∈ normalSpace (I:=IM) b x) ∧ (∀ x, ‖N x‖=1) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ S ∧ (∀ x, S x ∈ residualNormalSpace b N x) ∧
      (∀ x, S x=0 → (mvfderiv IM S x).toLinearMap.range = residualNormalSpace b N x) ∧
      (∀ x, S x=0 ↔ s x=0) ∧
      (∀ x y, s x=0 → s y=0 → normalZeroIndex f s y = -normalZeroIndex f s x →
        stableNormalZeroDet b S N x * stableNormalZeroDet b S N y < 0) := by
  classical
  let L := (graphLeft (2*n) 1).toContinuousLinearMap
  let e : E 1 := EuclideanSpace.single 0 (1:ℝ)
  let v := graphRight (2*n) 1 e
  let b := L ∘ f
  let S := L ∘ s
  let N := fun _ : M => v
  have elen : ‖e‖ = 1 := by simp [e]
  have nz : e ≠ 0 := fun h => by rw [h,norm_zero] at elen; norm_num at elen
  have linj : Injective L := (graphLeft (2*n) 1).injective
  have db (x : M) : mvfderiv IM b x = L.comp (mvfderiv IM f x) :=
    mvfderiv_linear_postcomp L (hf.mdifferentiable (by simp) x)
  have ds (x : M) : mvfderiv IM S x = L.comp (mvfderiv IM s x) :=
    mvfderiv_linear_postcomp L (hs.mdifferentiable (by simp) x)
  have tangent (x : M) : Injective (mfderiv IM 𝓘(ℝ,Y) b x) := by
    have mon : Injective (mvfderiv IM b x) := by
      rw [db]
      exact linj.comp ((NormedSpace.fromTangentSpace (f x)).injective.comp (hi x))
    exact fun a c he => mon (congrArg (NormedSpace.fromTangentSpace (b x)) he)
  have vert (x : M) : v ∈ normalSpace (I:=IM) b x := by
    rintro _ ⟨w,rfl⟩
    change inner ℝ (mvfderiv IM b x w) v = 0
    rw [db]
    change inner ℝ (graphConcat (2*n) 1 (mvfderiv IM f x w,0)) (graphConcat (2*n) 1 (0,e)) = 0
    simp [graphConcat_inner]
  have residual (x : M) (z : Y) : z ∈ residualNormalSpace b N x ↔
      ∃ u ∈ normalSpace (I:=IM) f x, z = L u := by
    obtain ⟨⟨u,t⟩,rfl⟩ := (graphConcat (2*n) 1).surjective z
    constructor
    · intro hz
      have ht := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz.2
      change inner ℝ (graphConcat (2*n) 1 (0,e)) (graphConcat (2*n) 1 (u,t)) = 0 at ht
      have hh : inner ℝ e t = 0 := by simpa only [graphConcat_inner,inner_zero_left,zero_add] using ht
      have tz : t = 0 := by
        ext i
        have heq : i = 0 := Subsingleton.elim _ _
        simpa [e,heq,EuclideanSpace.inner_single_left] using hh
      refine ⟨u,?_,by rw [tz]; rfl⟩
      rintro _ ⟨w,rfl⟩
      change inner ℝ (mvfderiv IM f x w) u = 0
      have read := hz.1 (mvfderiv IM b x w) ⟨w,rfl⟩
      rw [db] at read
      change inner ℝ (graphConcat (2*n) 1 (mvfderiv IM f x w,0)) (graphConcat (2*n) 1 (u,t)) = 0 at read
      simpa only [graphConcat_inner,inner_zero_left,add_zero] using read
    · rintro ⟨u',hu,hz⟩
      rw [hz]
      constructor
      · rintro _ ⟨w,rfl⟩
        change inner ℝ (mvfderiv IM b x w) (L u') = 0
        rw [db]
        change inner ℝ (graphConcat (2*n) 1 (mvfderiv IM f x w,0)) (graphConcat (2*n) 1 (u',0)) = 0
        have hread : inner ℝ (mvfderiv IM f x w) u' = 0 := hu _ ⟨w,rfl⟩
        simpa only [graphConcat_inner,inner_zero_right,add_zero] using hread
      · apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        change inner ℝ (graphConcat (2*n) 1 (0,e)) (graphConcat (2*n) 1 (u',0)) = 0
        simp [graphConcat_inner]
  have same (x : M) : S x = 0 ↔ s x = 0 := by change L (s x) = 0 ↔ _; rw [← L.map_zero,linj.eq_iff]
  have reg (x : M) (hx : S x = 0) : (mvfderiv IM S x).toLinearMap.range = residualNormalSpace b N x := by
    ext w
    rw [residual,ds]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨mvfderiv IM s x a,(hr x ((same x).mp hx)).le ⟨a,rfl⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨u,hu⟩ := (hr x ((same x).mp hx)).ge ha
      exact ⟨u,congrArg L hu⟩
  refine ⟨b,S,N, L.contMDiff.comp hf,tangent,contMDiff_const,vert,fun _ => ((graphRight (2*n) 1).norm_map e).trans elen,
    L.contMDiff.comp hs,fun x => (residual x _).mpr ⟨s x,hν x,rfl⟩,reg,same,?_⟩
  obtain ⟨c,cnz,det⟩ := stableNormalBlockDet_stabilization (n:=n) e nz
  let basis := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let U := fun x : M => (tangentSpaceCastModel IM x).symm.toLinearEquiv
  let d := fun x : M => NewBatch10.relativeZeroDet (basis.map (U x))
    (mvfderiv IM f x).toLinearMap (mvfderiv IM s x).toLinearMap
  have actual (x : M) : stableNormalZeroDet b S N x = c*d x := by
    unfold stableNormalZeroDet stableMaterialDerivative
    rw [db,ds]
    change stableNormalBlockDet (L.toLinearMap.comp ((mvfderiv IM f x).toLinearMap.comp (U x).toLinearMap))
      (L.toLinearMap.comp ((mvfderiv IM s x).toLinearMap.comp (U x).toLinearMap)) (graphRight (2*n) 1 e) = _
    exact (det ((mvfderiv IM f x).toLinearMap.comp (U x).toLinearMap)
      ((mvfderiv IM s x).toLinearMap.comp (U x).toLinearMap)).trans
      (congrArg (c*·) (relativeZeroDet_push_basis (U x)
        (mvfderiv IM f x).toLinearMap (mvfderiv IM s x).toLinearMap).symm)
  have nonzero (x : M) (hx : s x=0) : d x ≠ 0 :=
    (NewBatch10.relativeZeroIndex_properties (basis.map (U x)) _ _ (hr x hx)).1
  intro x y hx hy neg
  have prod := sign_pair_product_negative (nonzero x hx) (nonzero y hy) neg
  rw [actual,actual]
  have strictly := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero cnz) prod
  linarith only [show c*d x*(c*d y) = c^2*(d x*d y) by ring,strictly]

end StableInitialFields
end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
section ActualHorizontalImmersion

open Function GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "IM" => 𝓘(ℝ,E n)
local notation "Y" => E (2*n+1)

/-- The same stabilized immersion admits two actual smooth orthonormal
normal sections. In odd dimension use the vanishing signed count. In even
dimension use component parity and a local sign correction before each
opposite-pair surgery. -/
theorem exists_immersion_with_two_actual_normal_fields (hn : 2 < n) :
    ∃ b : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ b ∧
      (∀ x, Injective (mfderiv IM 𝓘(ℝ,Y) b x)) ∧ ∃ k₁ k₂ : M → Y,
      ContMDiff IM 𝓘(ℝ,Y) ∞ k₁ ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ k₂ ∧
      (∀ x, ‖k₁ x‖=1) ∧ (∀ x, ‖k₂ x‖=1) ∧ (∀ x, inner ℝ (k₁ x) (k₂ x)=0) ∧
      ∀ x, k₁ x ∈ normalSpace (I:=IM) b x ∧ k₂ x ∈ normalSpace (I:=IM) b x := by
  classical
  obtain ⟨f,hf,hi,_,s,hs,hν,hr,hfin,even⟩ :=
    exists_selfTransverse_immersion_with_componentwise_even_normal_zeros (M:=M) (show 0<n by omega)
  obtain ⟨b,S,N,hb,hbi,hN,hnN,hunit,hS,hm,hreg,same,opposite⟩ :=
    initial_stable_normal_fields f s hf hi hs hν hr
  have fin : {x : M | S x=0}.Finite := hfin.subset fun x hx => (same x).mp hx
  have fields : ∃ F G : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ F ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ G ∧
      ∀ x, F x ∈ normalSpace (I:=IM) b x ∧ ‖F x‖ = 1 ∧ G x ∈ residualNormalSpace b F x ∧ G x ≠ 0 := by
    rcases Nat.even_or_odd n with evenN | oddN
    · apply exists_nowhere_zero_residual_section_of_even_normal_counts hn evenN b S N hb hbi hN hnN hunit
        hS hm hreg fin
      intro p
      have eq : {x : M | x ∈ connectedComponent p ∧ S x = 0} =
          {x : M | x ∈ connectedComponent p ∧ s x = 0} := by ext x; simp only [Set.mem_setOf_eq,same]
      rw [eq]
      exact even p
    · letI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (E n) M
      have balance (p : M) : (∑ z ∈ fin.toFinset.filter (fun w => w ∈ connectedComponent p),
          normalZeroIndex f s z) = 0 := by
        let C := connectedComponent p
        let Z := {x : M | x ∈ C ∧ s x=0}
        have hZ : Z.Finite := hfin.subset fun _ h => h.2
        have eq : fin.toFinset.filter (fun w => w ∈ connectedComponent p) = hZ.toFinset := by
          ext x
          simp only [Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_setOf_eq,same,Z,C]
          tauto
        rw [eq]
        exact normalEulerNumberOn_eq_zero_of_odd oddN f s hf hi hs hν hr hfin C isClopen_connectedComponent
      obtain ⟨G,hG,hGn⟩ := exists_nowhere_zero_residual_of_signed_component_sums hn b S N hb hbi hN hnN
        hunit hS hm hreg fin (normalZeroIndex f s)
        (fun x hx => normalZeroIndex_sign f s x (hr x ((same x).mp hx))) balance
        (fun x y hx hy h => opposite x y ((same x).mp hx) ((same y).mp hy) h)
      exact ⟨N,G,hN,hG,fun x => ⟨hnN x,hunit x,(hGn x).1,(hGn x).2⟩⟩
  obtain ⟨F,G,hF,hG,read⟩ := fields
  let k := fun x => NormedSpace.normalize (G x)
  have smooth (x : M) : ContMDiffAt IM 𝓘(ℝ,Y) ∞ k x := by
    have normC : ContMDiffAt IM 𝓘(ℝ,ℝ) ∞ (fun y => ‖G y‖) x :=
      (contDiffAt_norm ℝ (n:=∞) (read x).2.2.2).contMDiffAt.comp x (hG x)
    have invC : ContMDiffAt IM 𝓘(ℝ,ℝ) ∞ (fun y => (‖G y‖)⁻¹) x :=
      ((contDiffAt_id (𝕜:=ℝ) (n:=∞) (x:=‖G x‖)).inv
        (norm_ne_zero_iff.mpr (read x).2.2.2)).contMDiffAt.comp x normC
    exact invC.smul (hG x)
  refine ⟨b,hb,hbi,F,k,hF,smooth,fun x => (read x).2.1,fun x => NormedSpace.norm_normalize (read x).2.2.2,?_,?_⟩
  · intro x
    change inner ℝ (F x) (‖G x‖⁻¹ • G x) = 0
    rw [real_inner_smul_right,Submodule.mem_orthogonal_singleton_iff_inner_right.mp (read x).2.2.1.2,mul_zero]
  · intro x
    exact ⟨(read x).1,(normalSpace (I:=IM) b x).smul_mem _ (read x).2.2.1.1⟩

/-- The horizontal starting immersion for the reference construction, with
both required normal columns supplied by the finite surgeries above. -/
theorem horizontalStart_of_compact_manifold (hn : 2 < n) : Draft.horizontalStart n M := by
  obtain ⟨b,hb,hi,k₁,k₂,h₁,h₂,u₁,u₂,ortho,normal⟩ :=
    exists_immersion_with_two_actual_normal_fields (M:=M) hn
  exact NewBatch02.exists_horizontal_immersion_of_two_normal_fields (by omega) b hb hi k₁ k₂
    h₁ h₂ u₁ u₂ ortho normal

/-- A C¹ reference and its smooth approximation contract for the closed source. -/
theorem exists_c1_reference (hn : 3 ≤ n) (g : Draft.Metric n M) :
    ∃ f : M → E (2*n-1), Draft.c1Realizes g f ∧ Draft.approximationContract g f := by
  exact exists_c1_reference_of_horizontalStart hn g
    (horizontalStart_of_compact_manifold (by omega))

end ActualHorizontalImmersion
end CriticalEmbedding.Reference
