import GlobalEmbedding.Paper.AvoidanceCountableLocalNull
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.Jacobian

import GlobalEmbedding.Offline.TaylorAlongLine
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Order.Disjointed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Operator.Prod
import GlobalEmbedding.Paper.RegularLevelLocalGraph

open Set Metric Filter MeasureTheory
open scoped Topology MeasureTheory NNReal ENNReal BigOperators Function

namespace CriticalEmbedding.NewBatch10

private theorem small_holder_on_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → (Fin 1 → ℝ)}
    (hf : ∀ a ∈ s, ContDiffAt ℝ 2 f a)
    (h₁ : ∀ a ∈ s, fderiv ℝ f a = 0)
    (h₂ : ∀ a ∈ s, iteratedFDeriv ℝ 2 f a = 0)
    (ε : ℝ≥0) (hε : 0 < ε) {a : E} (ha : a ∈ s) :
    ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ HolderOnWith ε 2 f (s ∩ V) := by
  have hreg : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ 2 f y :=
    (hf a ha).eventually (by simp)
  have hcont := (hf a ha).continuousAt_iteratedFDeriv (k := 2) (by norm_num)
  have hlim : Tendsto (fun y ↦ ‖iteratedFDeriv ℝ 2 f y‖) (𝓝 a) (𝓝 (0 : ℝ)) := by
    simpa only [h₂ a ha, norm_zero] using hcont.norm.tendsto
  have hbound : ∀ᶠ y in 𝓝 a, ‖iteratedFDeriv ℝ 2 f y‖ < (ε : ℝ) :=
    hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε from hε))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hreg.and hbound)
  refine ⟨Metric.ball a r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  intro v hv u hu
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      u + t • (v - u) ∈ Metric.ball a r :=
    (convex_ball a r).add_smul_sub_mem hu.2 hv.2 ht
  have hT : GlobalEmbedding.Offline.frechetTaylor f 1 u (v - u) = f u := by
    simp [GlobalEmbedding.Offline.frechetTaylor, Finset.sum_range_succ, h₁ u hu.1]
  have hvu : u + (v - u) = v := by abel
  have hb := GlobalEmbedding.Offline.norm_sub_frechetTaylor_le_of_contDiffAt
    (u := f) (n := 1) u (v - u) (ε : ℝ)
    (fun t ht ↦ (hball (hseg t ht)).1)
    (fun t ht ↦ (hball (hseg t ht)).2.le)
  have hd : dist (f v) (f u) ≤ (ε : ℝ) * dist v u ^ 2 := by
    simpa [hvu, hT, dist_eq_norm] using hb
  change edist (f v) (f u) ≤ (ε : ℝ≥0∞) * edist v u ^ (2 : ℝ)
  rw [ENNReal.rpow_two, edist_dist, edist_dist]
  simpa only [ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_pow dist_nonneg,
    ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hd

private theorem eq_zero_of_arbitrarily_small_factor
    {A M : ℝ≥0∞} (hM : M ≠ ∞)
    (h : ∀ ε : ℝ≥0, 0 < ε → A ≤ (ε : ℝ≥0∞) * M) : A = 0 := by
  have hAM : A ≤ M := by simpa using h 1 zero_lt_one
  have hAfin : A ≠ ∞ := ne_top_of_le_ne_top hM hAM
  by_contra hAz
  have hApos := ENNReal.toReal_pos hAz hAfin
  have hMp := ENNReal.toReal_nonneg (a := M)
  let ε : ℝ≥0 := ⟨A.toReal / (2 * (M.toReal + 1)), by positivity⟩
  have hε : 0 < (ε : ℝ) := by
    change 0 < A.toReal / (2 * (M.toReal + 1))
    positivity
  have hε' : 0 < ε := hε
  have hreal : A.toReal ≤ (ε : ℝ) * M.toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hM) (h ε hε')
  have hid : (ε : ℝ) * (2 * (M.toReal + 1)) = A.toReal := by
    exact div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_nonneg hε.le hMp]

private theorem compact_small_holder_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s K : Set E} {f : E → (Fin 1 → ℝ)}
    (hK : IsCompact K) (ε : ℝ≥0)
    (hlocal : ∀ a ∈ s, ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ HolderOnWith ε 2 f (s ∩ V)) :
    volume (f '' (s ∩ K)) ≤ (ε : ℝ≥0∞) * (μH[2] : Measure E) K := by
  classical
  rcases Set.eq_empty_or_nonempty (s ∩ K) with h0 | hne
  · simp [h0]
  choose U hU hxU hHU using fun a : ↥(s ∩ K : Set E) ↦ hlocal a a.property.1
  have hcover : s ∩ K ⊆ ⋃ i : ↥(s ∩ K : Set E), U i := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩
  obtain ⟨t, ht, hct⟩ :=
    (HereditarilyLindelofSpace.isLindelof (s ∩ K)).elim_countable_subcover U hU hcover
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj, _⟩ := mem_iUnion₂.mp (hct hx)
  obtain ⟨a, ha⟩ := ht.exists_eq_range ⟨j, hj⟩
  let C : ℕ → Set E := fun n ↦ K ∩ U (a n)
  let D : ℕ → Set E := disjointed C
  have hms (n : ℕ) : MeasurableSet (C n) := hK.measurableSet.inter (hU (a n)).measurableSet
  have hDms (n : ℕ) : MeasurableSet (D n) := by
    change MeasurableSet (disjointed C n)
    rw [disjointed_eq_inter_compl]
    exact (hms n).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hms j).compl)
  have hDC (n : ℕ) : D n ⊆ C n := disjointed_subset C n
  have hcovered : s ∩ K ⊆ ⋃ n, D n := by
    change s ∩ K ⊆ ⋃ n, disjointed C n
    rw [iUnion_disjointed]
    intro y hy
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (hct hy)
    have hj' : j ∈ Set.range a := ha ▸ hj
    obtain ⟨n, rfl⟩ := hj'
    exact mem_iUnion.mpr ⟨n, hy.2, hyj⟩
  have hsub : f '' (s ∩ K) ⊆ ⋃ n, f '' (s ∩ D n) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hyD⟩ := mem_iUnion.mp (hcovered hy)
    exact mem_iUnion.mpr ⟨n, y, ⟨hy.1, hyD⟩, rfl⟩
  have htarget : (μH[1] : Measure (Fin 1 → ℝ)) = volume := by
    simpa only [Fintype.card_fin, Nat.cast_one] using
      (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 1))
  let ν : Measure E := μH[2]
  have hpiece (n : ℕ) : volume (f '' (s ∩ D n)) ≤ (ε : ℝ≥0∞) * ν (D n) := by
    have hhold : HolderOnWith ε 2 f (s ∩ D n) :=
      (hHU (a n)).mono (fun _ hy ↦ ⟨hy.1, (hDC n hy.2).2⟩)
    have hh : volume (f '' (s ∩ D n)) ≤ (ε : ℝ≥0∞) * ν (s ∩ D n) := by
      rw [← htarget]
      simpa [ν] using hhold.hausdorffMeasure_image_le (by norm_num) (d := 1) (by norm_num)
    exact hh.trans (mul_le_mul_right (measure_mono inter_subset_right) _)
  have hsum : (∑' n, ν (D n)) ≤ ν K := by
    rw [← measure_iUnion (disjoint_disjointed C) hDms]
    exact measure_mono (iUnion_subset fun n ↦ (hDC n).trans inter_subset_left)
  calc
    volume (f '' (s ∩ K)) ≤ volume (⋃ n, f '' (s ∩ D n)) := measure_mono hsub
    _ ≤ ∑' n, volume (f '' (s ∩ D n)) := measure_iUnion_le _
    _ ≤ ∑' n, (ε : ℝ≥0∞) * ν (D n) := ENNReal.tsum_le_tsum hpiece
    _ = (ε : ℝ≥0∞) * ∑' n, ν (D n) := ENNReal.tsum_mul_left
    _ ≤ (ε : ℝ≥0∞) * ν K := mul_le_mul_right hsum _

private theorem plane_scalar_twice_flat_endpoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {s : Set E} {f : E → (Fin 1 → ℝ)}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (h₁ : ∀ x ∈ s, fderiv ℝ f x = 0)
    (h₂ : ∀ x ∈ s, iteratedFDeriv ℝ 2 f x = 0) :
    volume (f '' s) = 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hcompact (K : Set E) (hK : IsCompact K) : volume (f '' (s ∩ K)) = 0 := by
    have hfin : (μH[2] : Measure E) K ≠ ∞ := by
      simpa [hdim] using
        (hK.measure_ne_top (μ := (μH[(Module.finrank ℝ E : ℝ)] : Measure E)))
    apply eq_zero_of_arbitrarily_small_factor hfin
    intro ε hε
    exact compact_small_holder_bound hK ε
      (fun _ ha ↦ small_holder_on_ball hf h₁ h₂ ε hε ha)
  calc
    volume (f '' s) = volume (⋃ n : ℕ, f '' (s ∩ Metric.closedBall (0 : E) n)) := by
      rw [← Set.image_iUnion, Metric.iUnion_inter_closedBall_nat]
    _ = 0 := MeasureTheory.measure_iUnion_null fun n ↦
      hcompact (Metric.closedBall (0 : E) n) (isCompact_closedBall _ _)

end CriticalEmbedding.NewBatch10

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch10

local notation "ScalarLine" => (Fin 1 -> Real)
local notation "RCLM" => ContinuousLinearMap (RingHom.id Real)

private theorem nonflatCurveLocalNull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
    (hdim : Module.finrank Real E = 2) (s : Set E) (f h : E -> ScalarLine)
    (x : E) (hh : ContDiffAt Real 1 h x)
    (hsur : Function.Surjective (fderiv Real h x))
    (hlevel : forall y, s y -> h y = h x)
    (hzero : forall y, s y -> HasFDerivAt f (0 : RCLM E ScalarLine) y) :
    Exists (fun V : Set E =>
      And (IsOpen V) (And (V x) (volume (Set.image f (Set.inter s V)) = 0))) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete Real E
  let d := fderiv Real h x
  have hrange : d.range = Top.top := LinearMap.range_eq_top.mpr hsur
  have hF : Module.finrank Real ScalarLine = 1 := Module.finrank_fin_fun Real
  have hFK : Module.finrank Real ScalarLine = Module.finrank Real d.ker := by
    have ht := d.toLinearMap.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, hdim] at ht
    omega
  let hk := d.ker_closedComplemented_of_finiteDimensional_range
  have hs : HasStrictFDerivAt h d x := hh.hasStrictFDerivAt (by simp)
  let phi := hs.implicitFunctionDataOfComplemented h d hrange hk
  let e := phi.toOpenPartialHomeomorph
  have hsrc : e.source x := phi.pt_mem_toOpenPartialHomeomorph_source
  have htarg : e.target (e x) := e.map_source hsrc
  have hleft : e.symm (e x) = x := e.left_inv hsrc
  have hT : ContDiffAt Real 1 e x := by
    change ContDiffAt Real 1 (fun y : E => (h y, (Classical.choose hk) (y - x))) x
    exact hh.prodMk (((Classical.choose hk).contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffAt)
  let B := phi.leftDeriv.equivProdOfSurjectiveOfIsCompl phi.rightDeriv
    phi.range_leftDeriv phi.range_rightDeriv phi.isCompl_ker
  have hD : HasFDerivAt e (B : RCLM E (Prod ScalarLine d.ker)) (e.symm (e x)) := by
    rw [hleft]
    exact phi.hasStrictFDerivAt.hasFDerivAt
  have hT' : ContDiffAt Real 1 e (e.symm (e x)) := by
    rw [hleft]
    exact hT
  have hinv : ContDiffAt Real 1 e.symm (e x) := e.contDiffAt_symm htarg hD hT'
  let k0 : d.ker := phi.rightFun x
  let g : d.ker -> E := phi.implicitFunction (h x)
  have hslice : ContDiffAt Real 1 (fun k : d.ker => (h x, k)) k0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hg0 : ContDiffAt Real 1 g k0 := hinv.comp k0 hslice
  let W : Set d.ker := fun k => ContDiffAt Real 1 g k
  let A : Set d.ker := Set.inter (Set.preimage g s) W
  have hW : Membership.mem (nhds k0) W := hg0.eventually (by simp)
  have hA : Membership.mem (nhdsWithin k0 (Set.preimage g s)) A :=
    inter_mem_nhdsWithin _ hW
  have hsame : Set.inter s (Set.preimage h {h x}) = s :=
    Set.inter_eq_left.mpr (fun {y} hy => hlevel y hy)
  have hmap : Filter.map g (nhdsWithin k0 (Set.preimage g s)) = nhdsWithin x s := by
    have hm := phi.map_implicitFunction_nhdsWithin_preimage s
    change Filter.map g (nhdsWithin k0 (Set.preimage g s)) =
      nhdsWithin x (Set.inter s (Set.preimage h {h x})) at hm
    rw [hsame] at hm
    exact hm
  have himage := Filter.image_mem_map (m := g) hA
  rw [hmap] at himage
  let V := Classical.choose (mem_nhdsWithin.mp himage)
  have hV := Classical.choose_spec (mem_nhdsWithin.mp himage)
  let b := ContinuousLinearEquiv.ofFinrankEq hFK
  let domain : Set ScalarLine := Set.preimage b A
  let q : ScalarLine -> ScalarLine := fun t => f (g (b t))
  have hdet : (0 : RCLM ScalarLine ScalarLine).det = 0 := by
    change LinearMap.det (0 : LinearMap (RingHom.id Real) ScalarLine ScalarLine) = 0
    rw [LinearMap.det_zero, hF, pow_one]
  have hn : volume (Set.image q domain) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (s := domain) (f := q) (f' := fun _ => 0) volume ?_ (fun _ _ => hdet)
    intro t ht
    change A (b t) at ht
    have hgt : ContDiffAt Real 1 g (b t) := ht.2
    have hgb : HasFDerivAt (fun z : ScalarLine => g (b z))
        ((fderiv Real g (b t)).comp b.toContinuousLinearMap) t :=
      hgt.differentiableAt_one.hasFDerivAt.comp (f := fun z : ScalarLine => b z)
        t b.toContinuousLinearMap.hasFDerivAt
    have hc := (hzero _ ht.1).comp (f := fun z : ScalarLine => g (b z)) t hgb
    simpa only [q, Function.comp_def, ContinuousLinearMap.zero_comp] using
      (hc.hasFDerivWithinAt (s := domain))
  refine Exists.intro V (And.intro hV.1 (And.intro hV.2.1 (measure_mono_null ?_ hn)))
  intro z hz
  cases hz with
  | intro y hy =>
    have hmem : Set.image g A y := hV.2.2 (And.intro hy.1.2 hy.1.1)
    cases hmem with
    | intro k hk' =>
      have hbt : domain (b.symm k) := by
        change A (b (b.symm k))
        rw [b.apply_symm_apply]
        exact hk'.1
      have hqt : q (b.symm k) = z := by
        change f (g (b (b.symm k))) = z
        rw [b.apply_symm_apply, hk'.2, hy.2]
      exact Exists.intro (b.symm k) (And.intro hbt hqt)

private theorem plane_scalar_nonflat_critical_image {E : Type*}
    [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
    (hdim : Module.finrank Real E = 2) (s : Set E) (f : E -> ScalarLine)
    (hf : forall x, s x -> ContDiffAt Real 2 f x)
    (hcrit : forall x, s x -> fderiv Real f x = 0)
    (hhess : forall x, s x -> Ne (iteratedFDeriv Real 2 f x) 0) :
    volume (Set.image f s) = 0 := by
  classical
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume s f
  intro x hx
  let a := Classical.choose (DFunLike.ne_iff.mp (hhess x hx))
  have ha : Ne (iteratedFDeriv Real 2 f x a) 0 :=
    Classical.choose_spec (DFunLike.ne_iff.mp (hhess x hx))
  let h : E -> ScalarLine := fun y => fderiv Real f y (a 1)
  have hdC : ContDiffAt Real 1 (fderiv Real f) x :=
    (hf x hx).fderiv_right (by norm_num)
  have haC : ContDiffAt Real 1 (fun _ : E => a 1) x := contDiffAt_const
  have hhC : ContDiffAt Real 1 h x := hdC.clm_apply haC
  have hav : HasFDerivAt (fun _ : E => a 1) (0 : RCLM E E) x :=
    hasFDerivAt_const _ _
  have hdh : HasFDerivAt h ((fderiv Real (fderiv Real f) x).flip (a 1)) x := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      (hdC.differentiableAt_one.hasFDerivAt.clm_apply hav)
  have hnon : Ne (fderiv Real h x).toLinearMap 0 := by
    intro he
    apply ha
    rw [iteratedFDeriv_two_apply]
    have hv := DFunLike.congr_fun he (a 0)
    change (fderiv Real h x) (a 0) = 0 at hv
    rw [hdh.fderiv] at hv
    exact hv
  have hF : Module.finrank Real ScalarLine = 1 := Module.finrank_fin_fun Real
  have hsur : Function.Surjective (fderiv Real h x) :=
    surjective_of_nonzero_of_finrank_eq_one hF hnon
  have hz (y : E) (hy : s y) : h y = 0 := by
    change (fderiv Real f y) (a 1) = 0
    exact congrArg (fun A : RCLM E ScalarLine => A (a 1)) (hcrit y hy)
  have hlevel (y : E) (hy : s y) : h y = h x := (hz y hy).trans (hz x hx).symm
  have hzero (y : E) (hy : s y) : HasFDerivAt f (0 : RCLM E ScalarLine) y := by
    have ht := ((hf y hy).differentiableAt (by norm_num)).hasFDerivAt
    rw [hcrit y hy] at ht
    exact ht
  exact nonflatCurveLocalNull hdim s f h x hhC hsur hlevel hzero


end CriticalEmbedding.NewBatch10

namespace CriticalEmbedding.NewBatch10

theorem plane_scalar_critical_endpoint {E : Type*}
    [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
    (hdim : Module.finrank Real E = 2) {s : Set E} {f : E -> (Fin 1 -> Real)}
    (hf : forall x, s x -> ContDiffAt Real 2 f x)
    (hcrit : forall x, s x -> fderiv Real f x = 0) :
    volume (Set.image f s) = 0 := by
  classical
  let A : Set E := fun x => And (s x) (iteratedFDeriv Real 2 f x = 0)
  let B : Set E := fun x => And (s x) (Ne (iteratedFDeriv Real 2 f x) 0)
  have hA : volume (Set.image f A) = 0 :=
    plane_scalar_twice_flat_endpoint hdim (s := A) (f := f)
      (fun x hx => hf x hx.1) (fun x hx => hcrit x hx.1) (fun _ hx => hx.2)
  have hB : volume (Set.image f B) = 0 :=
    CriticalEmbedding.NewBatch10.plane_scalar_nonflat_critical_image hdim B f
      (fun x hx => hf x hx.1) (fun x hx => hcrit x hx.1) (fun _ hx => hx.2)
  have hu : s = Set.union A B := by
    apply Set.ext
    intro x
    change Iff (s x) (Or (A x) (B x))
    have hsplit (hx : s x) : Or (A x) (B x) :=
      (Classical.em (iteratedFDeriv Real 2 f x = 0)).elim
        (fun h => Or.inl (And.intro hx h)) (fun h => Or.inr (And.intro hx h))
    exact Iff.intro hsplit (fun h => h.elim (fun ha => ha.1) (fun hb => hb.1))
  have hi := (congrArg (Set.image f) hu).trans (Set.image_union f A B)
  rw [hi]
  exact MeasureTheory.measure_union_null hA hB


end CriticalEmbedding.NewBatch10

private theorem not_surjective_fst_comp_of_not_surjective_slice
    {P : Type*} {X : Type*} {K : Type*} {F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : K →L[ℝ] P × X) (L : P × X →L[ℝ] F)
    (hzero : L.comp T = 0) (hL : Function.Surjective L)
    (hbad : ¬ Function.Surjective (L.comp (ContinuousLinearMap.inr ℝ P X))) :
    ¬ Function.Surjective ((ContinuousLinearMap.fst ℝ P X).comp T)
  := by
  intro hproj
  apply hbad
  intro y
  obtain ⟨u, hu⟩ := hL y
  obtain ⟨k, hk⟩ := hproj u.1
  change (T k).1 = u.1 at hk
  have hker : L (T k) = 0 :=
    congrArg (fun A : K →L[ℝ] F ↦ A k) hzero
  have hdiff : ((0 : P), u.2 - (T k).2) = u - T k := by
    apply Prod.ext
    · change 0 = u.1 - (T k).1
      rw [hk, sub_self]
    · rfl
  refine ⟨u.2 - (T k).2, ?_⟩
  change L (0, u.2 - (T k).2) = y
  rw [hdiff, L.map_sub, hker, sub_zero, hu]

namespace CriticalEmbedding.NewBatch10

theorem ae_surjective_slice_fderiv_at_zero_one_parameter_excess_one
    {X : Type*} {F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ X = Module.finrank ℝ F + 1)
    (S : Set ((Fin 1 → ℝ) × X)) (hS : IsOpen S)
    (f : (Fin 1 → ℝ) × X → F) (hf : ContDiffOn ℝ ∞ f S)
    (hsur : ∀ z ∈ S, f z = 0 →
      ¬ Function.Surjective (fderiv ℝ (fun y : X ↦ f (z.1, y)) z.2) →
      Function.Surjective (fderiv ℝ f z)) :
    ∀ᵐ a : (Fin 1 → ℝ) ∂MeasureTheory.volume,
      ∀ x : X, (a, x) ∈ S → f (a, x) = 0 →
        Function.Surjective (fderiv ℝ (fun y : X ↦ f (a, y)) x)
  := by
  classical
  let P := Fin 1 → ℝ
  let R : Set (P × X) := {z | z ∈ S ∧ f z = 0 ∧
    ¬ Function.Surjective (fderiv ℝ (fun y : X ↦ f (z.1, y)) z.2)}
  have hnull : volume ((Prod.fst : P × X → P) '' R) = 0 := by
    apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
    intro z₀ hz₀
    let K := (fderiv ℝ f z₀).ker
    obtain ⟨hd, V, W, g, hV, hzV, _, hW, _, hg, hgraph⟩ :=
      GlobalEmbedding.Paper.regular_level_local_graph hS hf hz₀.1 hz₀.2.1
        (hsur z₀ hz₀.1 hz₀.2.1 hz₀.2.2)
    have hP : Module.finrank ℝ P = 1 := Module.finrank_fin_fun ℝ
    have hK : Module.finrank ℝ K = 2 := by
      have heq : Module.finrank ℝ K + Module.finrank ℝ F =
          Module.finrank ℝ P + Module.finrank ℝ X := by
        simpa only [Module.finrank_prod] using hd
      omega
    let q : K → P := fun u ↦ (g u).1
    let B : Set K := W ∩ g ⁻¹' R
    have hlevel (u : K) (hu : u ∈ W) : g u ∈ V ∩ f ⁻¹' {0} := by
      rw [← hgraph]
      exact ⟨u, hu, rfl⟩
    have himage : q '' B = (Prod.fst : P × X → P) '' (R ∩ V) := by
      apply le_antisymm
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨g u, ⟨hu.2, (hlevel u hu.1).1⟩, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        have him : z ∈ g '' W := by
          rw [hgraph]
          exact ⟨hz.2, hz.1.2.1⟩
        obtain ⟨k, hkW, hkz⟩ := him
        refine ⟨k, ⟨hkW, ?_⟩, congrArg Prod.fst hkz⟩
        change g k ∈ R
        exact hkz.symm ▸ hz.1
    have hq : ContDiffOn ℝ ∞ q W := hg.fst
    have hq2 (u : K) (hu : u ∈ B) : ContDiffAt ℝ 2 q u :=
      contDiffAt_infty.mp (hq.contDiffAt (hW.mem_nhds hu.1)) 2
    have hcrit (u : K) (hu : u ∈ B) : fderiv ℝ q u = 0 := by
      let z := g u
      let L := fderiv ℝ f z
      let T := fderiv ℝ g u
      have hz : z ∈ R := hu.2
      have hL : HasFDerivAt f L z :=
        ((hf.contDiffAt (hS.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
      have hT : HasFDerivAt g T u :=
        ((hg.contDiffAt (hW.mem_nhds hu.1)).differentiableAt (by simp)).hasFDerivAt
      have hgerm : (f ∘ g) =ᶠ[𝓝 u] (fun _ : K ↦ (0 : F)) := by
        filter_upwards [hW.mem_nhds hu.1] with v hv
        exact (hlevel v hv).2
      have hzero : L.comp T = 0 :=
        (hL.comp (f := g) u hT).fderiv.symm.trans
          ((hgerm.fderiv_eq (𝕜 := ℝ)).trans (fderiv_const_apply (𝕜 := ℝ) (x := u) (0 : F)))
      have hproj : fderiv ℝ q u = (ContinuousLinearMap.fst ℝ P X).comp T := hT.fst.fderiv
      have hslice : fderiv ℝ (fun y : X ↦ f (z.1, y)) z.2 =
          L.comp (ContinuousLinearMap.inr ℝ P X) :=
        (hL.comp (f := fun y : X ↦ (z.1, y)) z.2
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv
      have hbad : ¬ Function.Surjective (L.comp (ContinuousLinearMap.inr ℝ P X)) := by
        rw [← hslice]
        exact hz.2.2
      have hn : ¬ Function.Surjective (fderiv ℝ q u) := by
        rw [hproj]
        exact not_surjective_fst_comp_of_not_surjective_slice T L hzero
          (hsur z hz.1 hz.2.1 hz.2.2) hbad
      apply ContinuousLinearMap.coe_inj.mp
      change (fderiv ℝ q u).toLinearMap = 0
      by_contra hne
      exact hn (surjective_of_nonzero_of_finrank_eq_one
        (f := (fderiv ℝ q u).toLinearMap) hP hne)
    have hqnull : volume (q '' B) = 0 :=
      CriticalEmbedding.NewBatch10.plane_scalar_critical_endpoint hK (s := B) (f := q) hq2 hcrit
    refine ⟨V, hV, hzV, ?_⟩
    rw [← himage]
    exact hqnull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with a ha
  intro x hx hzero
  by_contra hn
  exact ha ⟨(a, x), ⟨hx, hzero, hn⟩, rfl⟩

end CriticalEmbedding.NewBatch10
