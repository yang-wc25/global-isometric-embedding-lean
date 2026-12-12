import CriticalEmbedding.Foundations.Phase1.TensorInterfaces
import CriticalEmbedding.Reference.InterfaceDraft
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Tactic.Linarith

/-!
# Positive metric reserves on the tangent bundle

For TeX 217–239 and H2 at 295–315, construct the actual smooth metric after
subtracting a smooth symmetric debit. All comparisons use the originally
supplied metric on each tangent fiber.
-/

noncomputable section

open Bundle Manifold Filter Set Topology ContinuousLinearMap
open scoped ContDiff

namespace CriticalEmbedding.Reference

open CriticalEmbedding.Phase1

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- A positive lower comparison gives the topology field required by Mathlib's
metric record. In the norm of the supplied metric the new unit ball is contained
in the ball of radius `sqrt (1 / c)`. -/
theorem bounded_metric_sublevel_of_lower
    (g : Draft.Metric n M) (B : CovariantTwoTensorField n M) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ x v, c * g.inner x v v ≤ B x v v) (x : M) :
    Bornology.IsVonNBounded ℝ {v | B x v v < 1} := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  refine (NormedSpace.isVonNBounded_ball ℝ (TangentSpace 𝓘(ℝ, E n) x) (Real.sqrt (1 / c))).subset ?_
  intro v hv
  rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg v), lt_div_iff₀ hc, mul_comm]
  have hnorm : g.inner x v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  rw [← hnorm]
  exact (hlower x v).trans_lt hv

/-- Construct a smooth positive metric from a smooth symmetric field with a
strictly positive comparison constant. Its bilinear field is definitionally
the one supplied as input. -/
def metricOfLowerComparison
    (g : Draft.Metric n M) (B : CovariantTwoTensorField n M)
    (hB : IsSmoothSymmetricTensor B) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ x v, c * g.inner x v v ≤ B x v v) : Draft.Metric n M where
  inner := B
  symm x := (hB.1 x).eq
  pos x v hv := (mul_pos hc (g.pos x v hv)).trans_le (hlower x v)
  isVonNBounded := bounded_metric_sublevel_of_lower g B hc hlower
  contMDiff := hB.2

/-- TeX 297–300. Produce the actual comparison metric for an upper debit
smaller than the given metric. A one-sided bound suffices for positivity. -/
def subtractMetricDebit
    (g : Draft.Metric n M) (H : CovariantTwoTensorField n M)
    (hH : IsSmoothSymmetricTensor H) {θ : ℝ} (hθ : θ < 1)
    (hupper : ∀ x v, H x v v ≤ θ * g.inner x v v) : Draft.Metric n M :=
  metricOfLowerComparison g (g.inner - H)
    ⟨fun x => ⟨fun v w => by
      change g.inner x v w - H x v w = g.inner x w v - H x w v
      have hsymm : H x v w = H x w v := (hH.1 x).eq v w
      rw [g.symm x v w, hsymm]⟩,
     g.contMDiff.sub_section hH.2⟩ (sub_pos.mpr hθ) (by
      intro x v
      change (1 - θ) * g.inner x v v ≤ g.inner x v v - H x v v
      linarith [hupper x v])

/-- H5's two-sided tensor bound gives both the exact field and the diagonal
estimate consumed by the H2 approximation contract. -/
theorem exists_metric_for_debit
    (g : Draft.Metric n M) (H : CovariantTwoTensorField n M)
    (hH : IsSmoothSymmetricTensor H) {θ : ℝ} (hθ : θ < 1)
    (hsize : ∀ x v, |H x v v| ≤ θ * g.inner x v v) :
    ∃ t : Draft.Metric n M, t.inner = g.inner - H ∧
      ∀ x v, |g.inner x v v - t.inner x v v| ≤ θ * g.inner x v v := by
  let t := subtractMetricDebit g H hH hθ (fun x v => (le_abs_self _).trans (hsize x v))
  refine ⟨t, rfl, ?_⟩
  intro x v
  change |g.inner x v v - (g.inner x v v - H x v v)| ≤ θ * g.inner x v v
  simpa only [sub_sub_cancel] using hsize x v

/-- TeX 217–219. Choose a single positive scale for the entire smooth tensor
field, from one uniform upper bound in the prescribed metric. The output is
the exact scaled subtraction on all tangent pairs. -/
theorem exists_scaled_debit_metric
    (g : Draft.Metric n M) (B : CovariantTwoTensorField n M)
    (hB : IsSmoothSymmetricTensor B) {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ x v, B x v v ≤ C * g.inner x v v) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ g' : Draft.Metric n M,
      g'.inner = g.inner - δ ^ 2 • B ∧
      ∀ x v, (1 / 2 : ℝ) * g.inner x v v ≤ g'.inner x v v := by
  let δ := Real.sqrt (1 / (2 * (C + 1)))
  have hp : 0 < 2 * (C + 1) := by linarith
  have hδ : 0 < δ := Real.sqrt_pos.2 (one_div_pos.2 hp)
  have hδsq : δ ^ 2 = 1 / (2 * (C + 1)) := Real.sq_sqrt (one_div_pos.2 hp).le
  have hsmall : δ ^ 2 * C ≤ 1 / 2 := by
    rw [hδsq, one_div_mul_eq_div, div_le_iff₀ hp]
    linarith
  have hscaled : IsSmoothSymmetricTensor (δ ^ 2 • B) :=
    ⟨fun x => ⟨fun v w => by
      change δ ^ 2 * B x v w = δ ^ 2 * B x w v
      exact congrArg (δ ^ 2 * ·) (show B x v w = B x w v from (hB.1 x).eq v w)⟩, hB.2.const_smul_section⟩
  have hupper' : ∀ x v, (δ ^ 2 • B) x v v ≤ (1 / 2 : ℝ) * g.inner x v v := by
    intro x v
    change δ ^ 2 * B x v v ≤ _
    have hgv : 0 ≤ g.inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (g.pos x v hv).le
    calc
      _ ≤ δ ^ 2 * (C * g.inner x v v) := mul_le_mul_of_nonneg_left (hupper x v) (sq_nonneg _)
      _ = (δ ^ 2 * C) * g.inner x v v := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hgv
  refine ⟨δ, hδ, subtractMetricDebit g _ hscaled (by norm_num : (1 / 2 : ℝ) < 1) hupper', rfl, ?_⟩
  intro x v
  change (1 / 2 : ℝ) * g.inner x v v ≤ g.inner x v v - (δ ^ 2 • B) x v v
  linarith [hupper' x v]

set_option backward.isDefEq.respectTransparency false in
/-- On a compact base, a smooth symmetric covariant tensor has a uniform
quadratic upper bound relative to the given metric. Local trivializations may
distort norms; their operator norm is bounded on a neighborhood of each center.

The recovery of a bilinear form in local coordinates below adapts the argument
in Mathlib `Topology/VectorBundle/Riemannian.lean` (Apache-2.0). -/
theorem exists_uniform_tensor_upper [CompactSpace M] (g : Draft.Metric n M)
    (B : CovariantTwoTensorField n M) (hB : IsSmoothSymmetricTensor B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v, B x v v ≤ C * g.inner x v v := by
  classical
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let T := TangentSpace 𝓘(ℝ, E n) (M := M)
  have hlocal (x : M) :
      ∃ K : ℝ, ∀ᶠ y in 𝓝 x, ∀ v, B y v v ≤ K * g.inner y v v := by
    let e := trivializationAt (E n) T x
    let b (y : M) := inCoordinates (E n) T (E n →L[ℝ] ℝ) (fun z => T z →L[ℝ] ℝ)
      x y x y (B y)
    have hc : ContinuousAt b x := by
      have hh := hB.2.continuous.continuousAt (x := x)
      simp only [continuousAt_hom_bundle] at hh
      exact hh.2
    obtain ⟨L, hL, hbound⟩ := eventually_norm_trivializationAt_lt (E n) T x
    refine ⟨(‖b x‖ + 1) * L ^ 2, ?_⟩
    have hbnd : ∀ᶠ y in 𝓝 x, ‖b y‖ < ‖b x‖ + 1 :=
      hc.norm.eventually_lt_const (by linarith)
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    filter_upwards [e.open_baseSet.mem_nhds hx, hbnd, hbound] with y hy hb he
    intro v
    let w := e.continuousLinearMapAt ℝ y v
    have heq : B y v v = b y w w := by
      dsimp only [b]
      rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
      have hback : e.symm y (e.linearMapAt ℝ y v) = v := by
        convert! (e.continuousLinearEquivAt ℝ y hy).symm_apply_apply v
        simp [Trivialization.coe_continuousLinearEquivAt_eq _ hy]
      simp [w]
      exact (congrArg (fun t => B y t t) hback).symm
    have hw : ‖w‖ ≤ L * ‖v‖ := (e.continuousLinearMapAt ℝ y).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))
    have hnorm : g.inner y v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    rw [heq, hnorm]
    calc
      _ ≤ ‖b y w w‖ := Real.le_norm_self _
      _ ≤ ‖b y‖ * ‖w‖ * ‖w‖ := (b y).le_opNorm₂ w w
      _ ≤ (‖b x‖ + 1) * (L * ‖v‖) * (L * ‖v‖) := by gcongr
      _ = _ := by ring
  choose K hK using hlocal
  obtain ⟨t, ht⟩ := finite_cover_nhds (U := fun x => {y | ∀ v, B y v v ≤ K x * g.inner y v v}) hK
  refine ⟨∑ i ∈ t, |K i|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro x v
  have hx : x ∈ ⋃ p ∈ t, {y | ∀ w, B y w w ≤ K p * g.inner y w w} := ht.symm ▸ Set.mem_univ _
  obtain ⟨p, hp, hbound⟩ := Set.mem_iUnion₂.mp hx
  have hKp : K p ≤ ∑ i ∈ t, |K i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (K i)) hp)
  have hnorm : g.inner x v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  exact (hbound v).trans (mul_le_mul_of_nonneg_right hKp (hnorm ▸ sq_nonneg _))

/-- TeX 217–219 for any smooth symmetric debit on a compact manifold. The
positive scale is chosen before any evaluation point and retains half of g. -/
theorem exists_compact_scaled_debit_metric [CompactSpace M] (g : Draft.Metric n M)
    (B : CovariantTwoTensorField n M) (hB : IsSmoothSymmetricTensor B) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ g' : Draft.Metric n M, g'.inner = g.inner - δ ^ 2 • B ∧
      ∀ x v, (1 / 2 : ℝ) * g.inner x v v ≤ g'.inner x v v := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_tensor_upper g B hB
  exact exists_scaled_debit_metric g B hB hC hbound

set_option backward.isDefEq.respectTransparency false in
/-- The smooth height has its actual differential Gram tensor in the shared
iterated Hom bundle. The same Euclidean map appears on both derivative slots. -/
theorem exists_smooth_height_gram {a : ℕ} (b : M → E a)
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) ∞ b) :
    ∃ B : CovariantTwoTensorField n M, IsSmoothSymmetricTensor B ∧
      ∀ x v w, B x v w = GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) b x v w := by
  let I := 𝓘(ℝ, E n)
  let J := 𝓘(ℝ, E a)
  let T := TangentSpace I (M := M)
  let G : E a →L[ℝ] E a →L[ℝ] ℝ := innerSL ℝ
  let B : CovariantTwoTensorField n M := fun x =>
    G.bilinearComp (mvfderiv I b x) (mvfderiv I b x)
  refine ⟨B, ⟨fun x => ⟨fun v w => ?_⟩, ?_⟩, fun _ _ _ => rfl⟩
  · change inner ℝ (mvfderiv I b x v) (mvfderiv I b x w) = _
    exact real_inner_comm (mvfderiv I b x w) (mvfderiv I b x v)
  intro x
  apply (contMDiffAt_hom_bundle _).2
  refine ⟨contMDiffAt_id, ?_⟩
  let A := inTangentCoordinates I J id b (mfderiv I J b) x
  have hA : ContMDiffAt I 𝓘(ℝ, E n →L[ℝ] E a) ∞ A x :=
    (hb x).mfderiv_const (by simp)
  let Q := (precompR (E n) G).flip
  have hgram := (Q.contDiff.comp_contMDiffAt hA).clm_comp hA
  apply hgram.congr_of_eventuallyEq
  let e := trivializationAt (E n) T x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  ext v w
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  simp [B, A, Q, G, inTangentCoordinates, inCoordinates, I, J, mvfderiv]
  change inner ℝ (mvfderiv I b y (e.symm y v)) (mvfderiv I b y (e.symm y w)) =
    inner ℝ (mvfderiv I b y (e.symmL ℝ y v)) (mvfderiv I b y (e.symmL ℝ y w))
  simp only [e.symmL_apply hy]

/-- TeX 217–219. For every smooth height on the compact source, one scale
produces an actual smooth metric equal to the prescribed metric minus the
height Gram, uniformly retaining at least half of the prescribed metric. -/
theorem exists_reserved_height_metric [CompactSpace M] (g : Draft.Metric n M)
    {a : ℕ} (b : M → E a) (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) ∞ b) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ g' : Draft.Metric n M,
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ ^ 2 * GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
      ∀ x v, (1 / 2 : ℝ) * g.inner x v v ≤ g'.inner x v v := by
  obtain ⟨B, hB, heq⟩ := exists_smooth_height_gram b hb
  obtain ⟨δ, hδ, g', hg', hreserve⟩ := exists_compact_scaled_debit_metric g B hB
  refine ⟨δ, hδ, g', ?_, hreserve⟩
  intro x v w
  rw [hg', ← heq]
  rfl

/-- The C¹ error in H2 controls the differential of the very same horizontal
witness from below. For `ε < 1` the retained fraction is strictly positive. -/
theorem differential_lower_of_reference_gram_error
    (g : Draft.Metric n M) {f u : M → E (2*n-1)} (hf : Draft.c1Realizes g f)
    (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ u) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ x v, GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n))
      (u - f) x v v ≤ ε ^ 2 * g.inner x v v) (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
    (1 - ε) * ‖mvfderiv 𝓘(ℝ, E n) f x v‖ ≤ ‖mvfderiv 𝓘(ℝ, E n) u x v‖ := by
  have heq := congrArg (fun b : Draft.Form n M => b x v v) hf.2.2
  change inner ℝ (mvfderiv 𝓘(ℝ, E n) f x v) (mvfderiv 𝓘(ℝ, E n) f x v) =
    g.inner x v v at heq
  rw [real_inner_self_eq_norm_sq] at heq
  have hs := herr x v
  change inner ℝ (mvfderiv 𝓘(ℝ, E n) (u - f) x v)
    (mvfderiv 𝓘(ℝ, E n) (u - f) x v) ≤ ε ^ 2 * g.inner x v v at hs
  rw [real_inner_self_eq_norm_sq, mvfderiv_sub
    (hu.mdifferentiableAt (by simp)) (hf.1.mdifferentiableAt (by simp)),
    sub_apply, ← heq, ← mul_pow] at hs
  have hdiff := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp hs
  have htri := norm_sub_norm_le (mvfderiv 𝓘(ℝ, E n) f x v) (mvfderiv 𝓘(ℝ, E n) u x v)
  rw [norm_sub_rev] at htri
  linarith only [htri.trans hdiff]

/-- Apply the H2 approximation contract to a supplied smooth debit in H5.
Choose the smallness threshold before the debit and the requested accuracy.
The horizontal map realizing the final inequalities retains half the
reference differential, in addition to the stated position and C¹ bounds. -/
theorem h2_witness_for_smooth_debit
    (g : Draft.Metric n M) {f : M → E (2*n-1)} (hf : Draft.c1Realizes g f)
    (happrox : Draft.approximationContract g f) {L : ℝ} (hL : 0 ≤ L) :
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
      ∀ A : ℝ, 0 < A → A < A₀ → ∀ H : CovariantTwoTensorField n M,
      IsSmoothSymmetricTensor H →
      (∀ x v, |H x v v| ≤ L * A^2 * g.inner x v v) →
      ∀ η : ℝ, 0 < η → ∃ u : M → E (2*n-1),
        ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ u ∧
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) u x)) ∧
        (∀ x v, v ≠ 0 →
          let e := g.inner x v v - H x v v -
            GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) u x v v
          0 < e ∧ e < η * g.inner x v v) ∧
        (∀ x, ‖u x - f x‖ ≤ C * A) ∧
        (∀ x v, GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n))
          (u-f) x v v ≤ (C * A)^2 * g.inner x v v) ∧
        ∀ x v, (1 / 2 : ℝ) * ‖mvfderiv 𝓘(ℝ, E n) f x v‖ ≤
          ‖mvfderiv 𝓘(ℝ, E n) u x v‖ := by
  obtain ⟨r, C, hr, hC, chooseMap⟩ := happrox L hL
  have h₁ : ContinuousAt (fun a : ℝ => L * a^2) 0 := by fun_prop
  have h₂ : ContinuousAt (fun a : ℝ => C * a) 0 := by fun_prop
  have hsmall : ∀ᶠ a in 𝓝 (0 : ℝ), a < r ∧ L * a^2 < 1 ∧ C * a < 1/2 :=
    (gt_mem_nhds hr).and ((h₁.eventually_lt_const (by simp)).and
      (h₂.eventually_lt_const (by norm_num)))
  obtain ⟨A₀, hA₀, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro A hA hAr H hH hsize η hη
  have hmem : A ∈ Metric.ball 0 A₀ := by simpa [Metric.mem_ball, abs_of_pos hA] using hAr
  obtain ⟨hAorig, hdebit, hcost⟩ := hball hmem
  obtain ⟨t, hfield, hbound⟩ := exists_metric_for_debit g H hH hdebit hsize
  obtain ⟨u, hu, huinj, hdefect, hpos, hdiff⟩ := chooseMap A hA hAorig t hbound η hη
  refine ⟨u, hu, huinj, ?_, hpos, hdiff, ?_⟩
  · intro x v hv
    have h := hdefect x v hv
    rw [hfield] at h
    exact h
  · intro x v
    apply le_trans _ (differential_lower_of_reference_gram_error g hf hu (mul_pos hC hA).le hdiff x v)
    exact mul_le_mul_of_nonneg_right (by linarith only [hcost]) (norm_nonneg _)

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
/-- A constant ambient scaling acts by the same scalar on the actual
Euclidean differential. -/
theorem mvfderiv_const_scale {a : ℕ} (u : M → E a) (t : ℝ)
    (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) ∞ u) (x : M) :
    mvfderiv 𝓘(ℝ, E n) (fun y => t • u y) x = t • mvfderiv 𝓘(ℝ, E n) u x := by
  have h := mvfderiv_smul (I := 𝓘(ℝ, E n)) (a := fun _ : M => t) (g := u)
    (x := x) mdifferentiableAt_const (hu.mdifferentiableAt (by simp))
  have heq : (fun _ : M => t) • u = fun y => t • u y := by funext y; rfl
  simpa [heq, mvfderiv_const] using h

/-- TeX 219 and 237–238. Scale the actual horizontal immersion, preserving
its injective differential, and retain half of the specified positive metric
as a lower bound for the unpaid defect. -/
theorem exists_scaled_short_immersion [CompactSpace M] (g : Draft.Metric n M)
    {a : ℕ} (u : M → E a) (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) ∞ u)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) u x)) :
    ∃ t : ℝ, 0 < t ∧
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) ∞ (fun x => t • u x) ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) (fun y => t • u y) x)) ∧
      ∀ x v, (1 / 2 : ℝ) * g.inner x v v ≤
        g.inner x v v - GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n))
          (fun y => t • u y) x v v := by
  obtain ⟨t, ht, g', heq, hreserve⟩ := exists_reserved_height_metric g u hu
  have hsmooth := ((t • ContinuousLinearMap.id ℝ (E a)).contMDiff (n := ∞)).comp hu
  refine ⟨t, ht, hsmooth, ?_, ?_⟩
  · intro x v w hvw
    change mvfderiv 𝓘(ℝ, E n) (fun y => t • u y) x v =
      mvfderiv 𝓘(ℝ, E n) (fun y => t • u y) x w at hvw
    rw [mvfderiv_const_scale u t hu x] at hvw
    exact hinj x ((smul_right_inj ht.ne').mp hvw)
  · intro x v
    have hraw := hreserve x v
    rw [heq x v v] at hraw
    change (1 / 2 : ℝ) * g.inner x v v ≤ g.inner x v v -
      inner ℝ (mvfderiv 𝓘(ℝ, E n) (fun y => t • u y) x v)
        (mvfderiv 𝓘(ℝ, E n) (fun y => t • u y) x v)
    rw [mvfderiv_const_scale u t hu x, smul_apply, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← sq]
    exact hraw

/-- The actual Gram tensor of a smooth immersion is a smooth metric.
The unit sublevel is bounded in each fiber by injectivity of the
finite-dimensional differential. -/
theorem exists_immersion_gram_metric (g : Draft.Metric n M) {a : ℕ} (u : M → E a)
    (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) ∞ u)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) u x)) :
    ∃ G : Draft.Metric n M, ∀ x v w,
      G.inner x v w = GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) u x v w := by
  obtain ⟨B, hB, hGram⟩ := exists_smooth_height_gram u hu
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine ⟨{ inner := B, symm := fun x => (hB.1 x).eq, pos := ?_,
            isVonNBounded := ?_, contMDiff := hB.2 }, hGram⟩
  · intro x v hv
    rw [hGram]
    change 0 < inner ℝ (mvfderiv 𝓘(ℝ, E n) u x v) (mvfderiv 𝓘(ℝ, E n) u x v)
    rw [real_inner_self_eq_norm_sq]
    have hi : Function.Injective (mvfderiv 𝓘(ℝ, E n) u x) := hinj x
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hv (hi (h.trans (map_zero _).symm))))
  · intro x
    let D := mvfderiv 𝓘(ℝ, E n) u x
    obtain ⟨K, hK, hanti⟩ := D.toLinearMap.injective_iff_antilipschitz.mp (hinj x)
    refine (NormedSpace.isVonNBounded_ball ℝ (TangentSpace 𝓘(ℝ, E n) x) (K : ℝ)).subset ?_
    intro v hv
    have hsq : ‖D v‖ ^ 2 < 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change B x v v < 1 at hv
      rw [hGram x v v] at hv
      exact hv
    have hsmall : ‖D v‖ < 1 := by nlinarith [norm_nonneg (D v)]
    rw [Metric.mem_ball, dist_zero_right]
    have hl : ‖v‖ ≤ (K : ℝ) * ‖D v‖ := by
      have hz := hanti.le_mul_dist v 0
      change dist v 0 ≤ (K : ℝ) * dist (D v) (D 0) at hz
      simpa only [map_zero, dist_zero_right] using hz
    exact hl.trans_lt (by simpa only [mul_one] using
      mul_lt_mul_of_pos_left hsmall (NNReal.coe_pos.mpr hK))

/-- TeX 282–288. For each *selected* smooth immersion on the compact
source, the smallest eigenvalue of its physical Gram relative to the
prescribed metric has a positive uniform lower bound. -/
theorem exists_uniform_immersion_gram_lower [CompactSpace M] (g : Draft.Metric n M)
    {a : ℕ} (u : M → E a) (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) ∞ u)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) u x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x v, c * g.inner x v v ≤
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) u x v v := by
  obtain ⟨G, hG⟩ := exists_immersion_gram_metric g u hu hinj
  have hg : IsSmoothSymmetricTensor g.inner := ⟨fun x => ⟨g.symm x⟩, g.contMDiff⟩
  obtain ⟨C, hC, hbound⟩ := exists_uniform_tensor_upper G g.inner hg
  have hpos : 0 < C + 1 := by linarith
  refine ⟨(C+1)⁻¹, inv_pos.mpr hpos, ?_⟩
  intro x v
  rw [← hG x v v, inv_mul_le_iff₀ hpos]
  have hnonneg : 0 ≤ G.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (G.pos x v hv).le
  linarith [hbound x v]

end CriticalEmbedding.Reference
