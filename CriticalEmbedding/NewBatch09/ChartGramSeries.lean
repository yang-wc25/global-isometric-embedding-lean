import CriticalEmbedding.Convergence.Smoothing.PhysicalTransport
import GlobalEmbedding.Offline.SmoothSeries
import CriticalEmbedding.NewBatch09.BilinearSeries
import CriticalEmbedding.Convergence.Smoothing.RealGramSmooth
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Pairing

/-! Derivatives of the complete ordered Gram series on a physical chart.
The finite early operations are priced on a compact sub-buffer of the original chart.
The same buffer works at all derivative orders. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch09

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The two entries use the two indicated operations, including the diagonal. -/
def chartGramPair (u : ℕ → X → H) (v w : X) (p : ℕ × ℕ) (x : X) : ℝ :=
  inner ℝ (fderiv ℝ (u p.1) x v) (fderiv ℝ (u p.2) x w)

/-- Smooth early terms and the eventual uniform cost give an absolutely summable
uniform majorant on a compact subset for every order of the actual increments. -/
theorem compactJetMajorant {O K : Set X} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O)
    (t : ℕ → ℝ) (ht : Summable t) (ht0 : 0 ≤ t)
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ j ≥ N, ∀ y ∈ O,
      ‖iteratedFDerivWithin ℝ k (u j) O y‖ ≤ C * t j) (k : ℕ) :
    ∃ a : ℕ → ℝ, Summable a ∧ 0 ≤ a ∧ ∀ j y, y ∈ K → ‖iteratedFDeriv ℝ k (u j) y‖ ≤ a j := by
  obtain ⟨C, N, hN⟩ := hbound k
  have price (j : ℕ) : ∃ c : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ k (u j) y‖ ≤ c := by
    apply hK.exists_bound_of_continuousOn
    intro y hy
    exact (((hu j).contDiffAt (hO.mem_nhds (hKO hy))).iteratedFDeriv_right
      (m := 0) (by simp)).continuousAt.continuousWithinAt
  choose c hc using price
  let a := fun j => if N ≤ j then max C 0 * t j else max (c j) 0
  refine ⟨a, (ht.mul_left (max C 0)).congr_atTop ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop N] with j hj
    simp [a, hj]
  · intro j
    dsimp only [a]
    split_ifs
    · exact mul_nonneg (le_max_right ..) (ht0 j)
    · exact le_max_right ..
  · intro j y hy
    by_cases hj : N ≤ j
    · have h := hN j hj y (hKO hy)
      rw [iteratedFDerivWithin_of_isOpen _ hO (hKO hy)] at h
      exact (h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (ht0 j))).trans_eq
        (ite_eq_left hj).symm
    · exact ((hc j y hy).trans (le_max_left ..)).trans_eq (ite_eq_right hj).symm

/-- The binomial product estimate produces a majorant on the entire product index.
In particular the infinitely long early/late strips are retained. -/
theorem orderedGramJetMajorant {O K : Set X} (hO : IsOpen O) (hKO : K ⊆ O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O) (v w : X)
    (a : ℕ → ℕ → ℝ) (ha : ∀ k, Summable (a k)) (ha0 : ∀ k, 0 ≤ a k)
    (hcost : ∀ k j y, y ∈ K → ‖iteratedFDeriv ℝ k (u j) y‖ ≤ a k j) (k : ℕ) :
    ∃ b : ℕ × ℕ → ℝ, Summable b ∧ ∀ p y, y ∈ K →
      ‖iteratedFDeriv ℝ k (chartGramPair u v w p) y‖ ≤ b p := by
  let b (p : ℕ × ℕ) := (‖v‖ * ‖w‖) * ∑ d ∈ Finset.range (k+1),
    (k.choose d : ℝ) * (a (d+1) p.1 * a (k-d+1) p.2)
  have hs : Summable fun p : ℕ × ℕ => ∑ d ∈ Finset.range (k+1),
      (k.choose d : ℝ) * (a (d+1) p.1 * a (k-d+1) p.2) := by
    apply summable_sum
    intro d _
    exact ((ha (d+1)).mul_of_nonneg (ha (k-d+1)) (ha0 _) (ha0 _)).mul_left _
  refine ⟨b, hs.mul_left _, ?_⟩
  intro p y hy
  apply (Convergence.Smoothing.gramPair_jet_le hO (hKO hy) (u p.1) (u p.2)
    (hu p.1) (hu p.2) v w k).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  apply Finset.sum_le_sum
  intro d _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hcost _ _ _ hy) (hcost _ _ _ hy) (norm_nonneg _) (ha0 _ _))
    (Nat.cast_nonneg _)

/-- The coordinate differential of the series map is the absolutely convergent
series of the true derivatives, at every point of its open buffer. -/
theorem chartDerivativeSeries [CompleteSpace H] {O : Set X} (hO : IsOpen O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O) (t : ℕ → ℝ) (ht : Summable t)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ y ∈ O,
      ‖iteratedFDerivWithin ℝ k (u j) O y‖ ≤ C * t j) {y : X} (hy : y ∈ O) :
    (Summable fun j => ‖fderiv ℝ (u j) y‖) ∧
      fderiv ℝ (fun z => ∑' j, u j z) y = ∑' j, fderiv ℝ (u j) y := by
  obtain ⟨C, J, hJ⟩ := hb 1
  have hD (j : ℕ) (hj : J ≤ j) (z : X) (hz : z ∈ O) :
      ‖fderiv ℝ (u j) z‖ ≤ C * t j := by
    have h := hJ j hj z hz
    rw [norm_iteratedFDerivWithin_one _ (hO.uniqueDiffOn _ hz),
      fderivWithin_of_mem_nhds (hO.mem_nhds hz)] at h
    exact h
  constructor
  · apply Summable.of_norm_bounded_eventually_nat (ht.mul_left C)
    filter_upwards [eventually_ge_atTop J] with j hj
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hD j hj y hy
  · have hs0 (z : X) (hz : z ∈ O) : Summable fun j => u j z := by
      obtain ⟨C0, J0, h0⟩ := hb 0
      apply Summable.of_norm_bounded_eventually_nat (ht.mul_left C0)
      filter_upwards [eventually_ge_atTop J0] with j hj
      simpa only [norm_iteratedFDerivWithin_zero] using h0 j hj z hz
    exact (GlobalEmbedding.Offline.hasFDerivAt_tsum_on_of_eventually hO (f := u)
      (f' := fun j z => fderiv ℝ (u j) z) (ht.mul_left C)
      (fun j z hz => ((hu j).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt)
      ((eventually_ge_atTop J).mono fun j hj z hz => hD j hj z hz) hs0 hy).fderiv

/-- The sum of the ordered chart pairs is exactly the quadratic part of the
Gram of the same correction sum, at every physical chart observation. -/
theorem chartGramSeries_eq [CompleteSpace H] {O : Set X} (hO : IsOpen O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O) (t : ℕ → ℝ) (ht : Summable t)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ y ∈ O,
      ‖iteratedFDerivWithin ℝ k (u j) O y‖ ≤ C * t j) {y : X} (hy : y ∈ O) (v w : X) :
    (∑' p, chartGramPair u v w p y) = inner ℝ (fderiv ℝ (fun z => ∑' j, u j z) y v)
      (fderiv ℝ (fun z => ∑' j, u j z) y w) := by
  obtain ⟨hs, heq⟩ := chartDerivativeSeries hO u hu t ht hb hy
  let d j := fderiv ℝ (u j) y
  have hv (z : X) : Summable fun j => ‖d j z‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (d j).le_opNorm z) (hs.mul_right ‖z‖)
  have he (z : X) : (∑' j, d j z) = (∑' j, d j) z :=
    ((ContinuousLinearMap.apply ℝ H z).map_tsum hs.of_norm).symm
  have h := bilinear_tsum (Convergence.Smoothing.nativeRealInner H) (fun j => d j v)
    (fun j => d j w) (hv v) (hv w)
  rw [he v, he w] at h
  rw [heq]
  exact h

/-- Inserting the physical reference once keeps its true derivative prices separate
from the summable tail, while allowing all three Gram families on the same buffer. -/
def withReference {Y : Type*} (ref : Y) (u : ℕ → Y) : ℕ → Y
  | 0 => ref
  | j+1 => u j

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- Every injective subseries retains its complete-target derivative convergence. -/
theorem smooth_productSubseries {O : Set X} (hO : IsOpen O) (f : ℕ × ℕ → X → Z)
    (smooth : ∀ p, ContDiffOn ℝ ∞ (f p) O)
    (hb : ∀ k : ℕ, ∃ b : ℕ × ℕ → ℝ, Summable b ∧ ∀ p y, y ∈ O →
      ‖iteratedFDeriv ℝ k (f p) y‖ ≤ b p) (row : ℕ → ℕ × ℕ) (hinj : Function.Injective row) :
    ContDiffOn ℝ ∞ (fun y => ∑' j, f (row j) y) O ∧ ∀ k : ℕ,
      TendstoUniformlyOn (fun l => iteratedFDerivWithin ℝ k
        (fun y => ∑ j ∈ Finset.range l, f (row j) y) O)
        (iteratedFDerivWithin ℝ k (fun y => ∑' j, f (row j) y) O) atTop O := by
  choose b hs hbound using hb
  have h := GlobalEmbedding.Offline.smooth_series_on_of_eventually hO
    (fun j => f (row j)) (fun k j => b k (row j)) (fun j => smooth _)
    (fun k => (hs k).comp_injective hinj) (fun k => .of_forall fun j y hy => by
      rw [iteratedFDerivWithin_of_isOpen _ hO hy]
      exact hbound k _ _ hy)
  exact ⟨h.1, h.2.2⟩

/-- Uniform convergence over arbitrary finite subsets of the ordered index set,
including every rectangle, for the derivatives of a complete-target series. -/
theorem smooth_productSeries {O : Set X} (hO : IsOpen O) (f : ℕ × ℕ → X → Z)
    (smooth : ∀ p, ContDiffOn ℝ ∞ (f p) O)
    (hb : ∀ k : ℕ, ∃ b : ℕ × ℕ → ℝ, Summable b ∧ ∀ p y, y ∈ O →
      ‖iteratedFDeriv ℝ k (f p) y‖ ≤ b p) :
    ContDiffOn ℝ ∞ (fun y => ∑' p, f p y) O ∧
      ∀ k : ℕ, TendstoUniformlyOn (fun (s : Finset (ℕ × ℕ)) =>
        iteratedFDerivWithin ℝ k (fun y => ∑ p ∈ s, f p y) O)
        (iteratedFDerivWithin ℝ k (fun y => ∑' p, f p y) O) atTop O := by
  classical
  choose b hbs hbc using hb
  have hbw (k : ℕ) (p : ℕ × ℕ) (y : X) (hy : y ∈ O) :
      ‖iteratedFDerivWithin ℝ k (f p) O y‖ ≤ b k p := by
    rw [iteratedFDerivWithin_of_isOpen _ hO hy]
    exact hbc k p y hy
  let e := Nat.pairEquiv.symm
  have h := GlobalEmbedding.Offline.smooth_series_on_of_eventually hO (fun j => f (e j))
    (fun k j => b k (e j)) (fun j => smooth _) (fun k => e.summable_iff.mpr (hbs k))
    (fun k => .of_forall fun j y hy => hbw k _ y hy)
  have reindex : (fun y => ∑' j, f (e j) y) = (fun y => ∑' p, f p y) :=
    funext fun y => e.tsum_eq (fun p => f p y)
  rw [reindex] at h
  refine ⟨h.1, ?_⟩
  intro k
  have hlim := tendstoUniformlyOn_tsum (hbs k) (hbw k)
  refine (hlim.congr ?_).congr_right ?_
  · exact .of_forall fun s y hy =>
      (iteratedFDerivWithin_fun_sum_apply hO.uniqueDiffOn hy
        (fun p _ => ((smooth p) y hy).of_le (by simp))).symm
  · intro y hy
    exact (e.tsum_eq (fun p => iteratedFDerivWithin ℝ k (f p) O y)).symm.trans (h.2.1 k y hy).symm



private theorem chartGramPair_contDiffOn {O : Set X} (hO : IsOpen O) (u : ℕ → X → H)
    (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O) (v w : X) (p : ℕ × ℕ) :
    ContDiffOn ℝ ∞ (chartGramPair u v w p) O :=
  (((hu p.1).fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := v))).inner ℝ
    (((hu p.2).fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := w)))

/-- The left and right mixed series may be read separately by fixing one index. -/
theorem smooth_gramSubseries {O : Set X} (hO : IsOpen O) (u : ℕ → X → H)
    (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O) (v w : X)
    (hb : ∀ k : ℕ, ∃ b : ℕ × ℕ → ℝ, Summable b ∧ ∀ p y, y ∈ O →
      ‖iteratedFDeriv ℝ k (chartGramPair u v w p) y‖ ≤ b p)
    (row : ℕ → ℕ × ℕ) (hinj : Function.Injective row) :
    let f := fun j => chartGramPair u v w (row j)
    ContDiffOn ℝ ∞ (fun y => ∑' j, f j y) O ∧ ∀ k : ℕ,
      TendstoUniformlyOn (fun l => iteratedFDerivWithin ℝ k
        (fun y => ∑ j ∈ Finset.range l, f j y) O)
        (iteratedFDerivWithin ℝ k (fun y => ∑' j, f j y) O) atTop O :=
  smooth_productSubseries hO _ (chartGramPair_contDiffOn hO u hu v w) hb row hinj

/-- All finite partial sums have their derivatives converge uniformly to the
corresponding derivative of the same pointwise sum over ordered Gram pairs. -/
theorem smooth_orderedGramSeries {O : Set X} (hO : IsOpen O) (u : ℕ → X → H)
    (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O) (v w : X)
    (hb : ∀ k : ℕ, ∃ b : ℕ × ℕ → ℝ, Summable b ∧ ∀ p y, y ∈ O →
      ‖iteratedFDeriv ℝ k (chartGramPair u v w p) y‖ ≤ b p) :
    ContDiffOn ℝ ∞ (fun y => ∑' p, chartGramPair u v w p y) O ∧
      ∀ k : ℕ, TendstoUniformlyOn (fun (s : Finset (ℕ × ℕ)) =>
        iteratedFDerivWithin ℝ k (fun y => ∑ p ∈ s, chartGramPair u v w p y) O)
        (iteratedFDerivWithin ℝ k (fun y => ∑' p, chartGramPair u v w p y) O) atTop O :=
  smooth_productSeries hO _ (chartGramPair_contDiffOn hO u hu v w) hb

end CriticalEmbedding.NewBatch09
