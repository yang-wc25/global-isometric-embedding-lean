import CriticalEmbedding.NewBatch08.GuardedSqrt
import CriticalEmbedding.NewBatch08.FiniteCorrectionTail
import CriticalEmbedding.NewBatch08.FiniteCorrectionTailJets
import CriticalEmbedding.NewBatch08.GuardedSqrtJets
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! # Canonical square roots of actual finite corrected intensities

The same finite signed coefficients determine the displayed correction,
its surviving margin and the resulting nonnegative amplitude. The baseline
coefficient need only be smooth and quantitatively positive on the broad
guard's closed support. No smooth positive extension outside it is needed.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Manifold
open scoped BigOperators ContDiff Topology

namespace CriticalEmbedding.NewBatch08

variable {X ι : Type*}

/-- The actual base correction plus every specified higher coefficient. -/
def finiteInnerCorrection (I : Finset ι) (degree : ι → ℕ) (d : ℝ)
    (e0 : X → ℝ) (r : ι → X → ℝ) (x : X) : ℝ :=
  e0 x + ∑ a ∈ I, d ^ degree a * r a x

/-- A common unit plateau for the input coefficients is retained by their
actual finite signed combination, irrespective of cancellation. -/
theorem finiteInnerCorrection_plateau (I : Finset ι) (degree : ι → ℕ) (d : ℝ)
    {S : Set X} {ζ e0 : X → ℝ} {r : ι → X → ℝ}
    (h0 : ∀ x ∈ S, e0 x ≠ 0 → ζ x = 1)
    (hr : ∀ a ∈ I, ∀ x ∈ S, r a x ≠ 0 → ζ x = 1) :
    ∀ x ∈ S, finiteInnerCorrection I degree d e0 r x ≠ 0 → ζ x = 1 := by
  intro x hx he
  by_contra hz
  have h0x : e0 x = 0 := by
    by_contra hn
    exact hz (h0 x hx hn)
  have hrx (a : ι) (ha : a ∈ I) : r a x = 0 := by
    by_contra hn
    exact hz (hr a ha x hx hn)
  have hsum : (∑ a ∈ I, d ^ degree a * r a x) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [hrx a ha, mul_zero]
  apply he
  simp only [finiteInnerCorrection, h0x, hsum, add_zero]

/-- The corrected positive coefficient has an explicit surviving floor,
derived from the input prices of all actual higher terms. -/
theorem finiteInnerCorrection_floor (I : Finset ι) (degree : ι → ℕ)
    (Q e0 : X → ℝ) (r : ι → X → ℝ) (C : ι → ℝ) {S : Set X}
    {d ell m : ℝ} (hell : 0 < ell) (hd : 0 ≤ d) (hsmall : d / ell ≤ 1)
    (hdegree : ∀ a ∈ I, 1 ≤ degree a)
    (hbase : ∀ x ∈ S, m ≤ Q x + e0 x)
    (hprice : ∀ a ∈ I, ∀ x ∈ S, ell ^ degree a * |r a x| ≤ C a)
    (hbudget : (d / ell) * ∑ a ∈ I, C a ≤ m / 2) :
    ∀ x ∈ S, m / 2 ≤ Q x + finiteInnerCorrection I degree d e0 r x := by
  intro x hx
  simpa only [finiteInnerCorrection, add_assoc] using
    finite_correction_preserves_margin I degree (fun a ↦ r a x) C
      hell hd hsmall hdegree (fun a ha ↦ hprice a ha x hx) (hbase x hx) hbudget

/-- The same actual finite intensity is recovered by squaring its canonical
root, and the funded half-margin holds on its unit plateau. -/
theorem finite_guarded_sqrt_recoverOn [TopologicalSpace X]
    (I : Finset ι) (degree : ι → ℕ) (ζ Q e0 : X → ℝ) (r : ι → X → ℝ)
    (C : ι → ℝ) {S : Set X} {d ell m : ℝ}
    (hell : 0 < ell) (hd : 0 ≤ d) (hsmall : d / ell ≤ 1)
    (hm : 0 < m) (hdegree : ∀ a ∈ I, 1 ≤ degree a)
    (hplateau0 : ∀ x ∈ S, e0 x ≠ 0 → ζ x = 1)
    (hplateauR : ∀ a ∈ I, ∀ x ∈ S, r a x ≠ 0 → ζ x = 1)
    (hbase : ∀ x ∈ S ∩ tsupport ζ, m ≤ Q x + e0 x)
    (hprice : ∀ a ∈ I, ∀ x ∈ S ∩ tsupport ζ, ell ^ degree a * |r a x| ≤ C a)
    (hbudget : (d / ell) * ∑ a ∈ I, C a ≤ m / 2) :
    ∀ x ∈ S,
      0 ≤ Real.sqrt (guardedIntensity ζ Q (finiteInnerCorrection I degree d e0 r) x) ∧
      Real.sqrt (guardedIntensity ζ Q (finiteInnerCorrection I degree d e0 r) x) ^ 2 =
        guardedIntensity ζ Q (finiteInnerCorrection I degree d e0 r) x ∧
      (ζ x = 1 → m / 2 ≤ guardedIntensity ζ Q (finiteInnerCorrection I degree d e0 r) x) := by
  have hplateau := finiteInnerCorrection_plateau I degree d hplateau0 hplateauR
  have hfactor := guardedIntensity_eqOn_plateau (Q := Q) hplateau
  have hfloor := finiteInnerCorrection_floor I degree Q e0 r C hell hd hsmall hdegree hbase hprice hbudget
  intro x hx
  refine ⟨Real.sqrt_nonneg _, Real.sq_sqrt ?_, ?_⟩
  · rw [hfactor hx]
    by_cases hxζ : x ∈ tsupport ζ
    · exact mul_nonneg (sq_nonneg _) ((half_pos hm).le.trans (hfloor x ⟨hx, hxζ⟩))
    · simpa only [image_eq_zero_of_notMem_tsupport hxζ, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
        using (le_rfl : (0 : ℝ) ≤ 0)
  · intro hxone
    by_cases hxζ : x ∈ tsupport ζ
    · simpa only [guardedIntensity, hxone, one_pow, one_mul] using hfloor x ⟨hx, hxζ⟩
    · exact False.elim (one_ne_zero (hxone.symm.trans (image_eq_zero_of_notMem_tsupport hxζ)))

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] {k : ℕ∞ω} {S : Set M}

/-- Smoothness of the actual finite inner correction. -/
theorem finiteInnerCorrection_contMDiffOn (I : Finset ι) (degree : ι → ℕ) (d : ℝ)
    {e0 : M → ℝ} {r : ι → M → ℝ}
    (h0 : ContMDiffOn J 𝓘(ℝ, ℝ) k e0 S)
    (hr : ∀ a ∈ I, ContMDiffOn J 𝓘(ℝ, ℝ) k (r a) S) :
    ContMDiffOn J 𝓘(ℝ, ℝ) k (finiteInnerCorrection I degree d e0 r) S := by
  exact h0.add (contMDiffOn_finsetSum fun a ha ↦ contMDiffOn_const.mul (hr a ha))

/-- Smooth canonical amplitude from the actual finite higher corrections.
There is no regularity or positivity assumption on Q off the guard support.
The input smallness and baseline floor produce the needed positive reserve. -/
theorem finite_guarded_sqrt_contMDiffOn (I : Finset ι) (degree : ι → ℕ)
    (ζ Q e0 : M → ℝ) (r : ι → M → ℝ) (C : ι → ℝ)
    {d ell m : ℝ} (hell : 0 < ell) (hd : 0 ≤ d) (hsmall : d / ell ≤ 1)
    (hm : 0 < m) (hdegree : ∀ a ∈ I, 1 ≤ degree a)
    (hζ : ContMDiffOn J 𝓘(ℝ, ℝ) k ζ S)
    (h0 : ContMDiffOn J 𝓘(ℝ, ℝ) k e0 S)
    (hr : ∀ a ∈ I, ContMDiffOn J 𝓘(ℝ, ℝ) k (r a) S)
    (hQ : ∀ x ∈ S, x ∈ tsupport ζ → ContMDiffWithinAt J 𝓘(ℝ, ℝ) k Q S x)
    (hζpos : ∀ x ∈ S, 0 ≤ ζ x)
    (hplateau0 : ∀ x ∈ S, e0 x ≠ 0 → ζ x = 1)
    (hplateauR : ∀ a ∈ I, ∀ x ∈ S, r a x ≠ 0 → ζ x = 1)
    (hbase : ∀ x ∈ S ∩ tsupport ζ, m ≤ Q x + e0 x)
    (hprice : ∀ a ∈ I, ∀ x ∈ S ∩ tsupport ζ, ell ^ degree a * |r a x| ≤ C a)
    (hbudget : (d / ell) * ∑ a ∈ I, C a ≤ m / 2) :
    ContMDiffOn J 𝓘(ℝ, ℝ) k
      (fun x ↦ Real.sqrt (guardedIntensity ζ Q (finiteInnerCorrection I degree d e0 r) x)) S := by
  let e := finiteInnerCorrection I degree d e0 r
  have he : ContMDiffOn J 𝓘(ℝ, ℝ) k e S :=
    finiteInnerCorrection_contMDiffOn I degree d h0 hr
  have hplateau := finiteInnerCorrection_plateau I degree d hplateau0 hplateauR
  have hfactor := guardedSqrt_eqOn_plateau (Q := Q) hζpos hplateau
  have hfloor := finiteInnerCorrection_floor I degree Q e0 r C hell hd hsmall hdegree hbase hprice hbudget
  intro x hx
  by_cases hxζ : x ∈ tsupport ζ
  · have hpositive : 0 < Q x + e x := (half_pos hm).trans_le (hfloor x ⟨hx, hxζ⟩)
    have hroot : ContMDiffWithinAt J 𝓘(ℝ, ℝ) k (fun y ↦ Real.sqrt (Q y + e y)) S x :=
      (Real.contDiffAt_sqrt hpositive.ne').comp_contMDiffWithinAt
        (f := fun y ↦ Q y + e y) ((hQ x hx hxζ).add (he x hx))
    have heq : (fun y ↦ Real.sqrt (guardedIntensity ζ Q e y)) =ᶠ[𝓝[S] x]
        (fun y ↦ ζ y * Real.sqrt (Q y + e y)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hfactor hy
    exact ((hζ x hx).mul hroot).congr_of_eventuallyEq_of_mem heq hx
  · have hz : ζ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxζ
    have heq : (fun y ↦ Real.sqrt (guardedIntensity ζ Q e y)) =ᶠ[𝓝[S] x]
        (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hz.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyS
      calc
        Real.sqrt (guardedIntensity ζ Q e y) = ζ y * Real.sqrt (Q y + e y) := hfactor hyS
        _ = 0 := by rw [show ζ y = 0 from hy, zero_mul]
    exact contMDiffWithinAt_const.congr_of_eventuallyEq_of_mem heq hx

end Manifold

/-- Uniform finite derivatives of the canonical amplitude of the actual
finite corrected intensity. Both the positive reserve and the derivative
budget of the assembled correction are derived from its input coefficients.
The output constant precedes all domains, scales and actual functions. -/
theorem finite_guarded_sqrt_scaled_jets (j : ℕ) (m Z A B : ℝ)
    (hm : 0 < m) (hZ : 0 ≤ Z) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ {D ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
        (I : Finset ι) (degree : ι → ℕ) (C : ι → ℝ)
        (_hdegree : ∀ a ∈ I, 1 ≤ degree a)
        (O S : Set D) (_hO : IsOpen O) (_hSO : S ⊆ O)
        (ζ Q e0 : D → ℝ) (r : ι → D → ℝ)
        (_hζ : ContDiffOn ℝ ∞ ζ O) (_hQ : ContDiffOn ℝ ∞ Q O)
        (_h0 : ContDiffOn ℝ ∞ e0 O) (_hr : ∀ a ∈ I, ContDiffOn ℝ ∞ (r a) O)
        (_hζpos : ∀ x ∈ O, 0 ≤ ζ x)
        (_hplateau0 : ∀ x ∈ O, e0 x ≠ 0 → ζ x = 1)
        (_hplateauR : ∀ a ∈ I, ∀ x ∈ O, r a x ≠ 0 → ζ x = 1)
        (ell d : ℝ) (_hell : 0 < ell) (_hd : 0 ≤ d) (_hsmall : d / ell ≤ 1)
        (_hbudget : (d / ell) * ∑ a ∈ I, C a ≤ m / 2)
        (_hbase : ∀ x ∈ S ∩ tsupport ζ, m ≤ Q x + e0 x)
        (_hζb : ∀ i ≤ j, ∀ x ∈ S, ell ^ i * ‖iteratedFDeriv ℝ i ζ x‖ ≤ Z)
        (_hQb : ∀ i ≤ j, ∀ x ∈ S, ell ^ i * ‖iteratedFDeriv ℝ i Q x‖ ≤ A)
        (_h0b : ∀ i ≤ j, ∀ x ∈ S, ell ^ i * ‖iteratedFDeriv ℝ i e0 x‖ ≤ B)
        (_hrb : ∀ a ∈ I, ∀ i ≤ j, ∀ x ∈ S,
          ell ^ degree a * (ell ^ i * ‖iteratedFDeriv ℝ i (r a) x‖) ≤ C a),
        ∀ k ≤ j, ∀ x ∈ S,
          ell ^ k * ‖iteratedFDeriv ℝ k
            (fun y ↦ Real.sqrt (guardedIntensity ζ Q (finiteInnerCorrection I degree d e0 r) y)) x‖ ≤ R := by
  obtain ⟨R, hR, hroot⟩ := guardedSqrt_scaled_jets j (m / 2) Z A (B + m / 2)
    (half_pos hm) hZ
  refine ⟨R, hR, ?_⟩
  intro D ι _ _ I degree C hdegree O S hO hSO ζ Q e0 r hζ hQ h0 hr hζpos hplateau0 hplateauR
    ell d hell hd hsmall hbudget hbase hζb hQb h0b hrb
  let tail : D → ℝ := fun y ↦ ∑ a ∈ I, d ^ degree a * r a y
  let e : D → ℝ := finiteInnerCorrection I degree d e0 r
  have htail : ContDiffOn ℝ ∞ tail O :=
    ContDiffOn.sum (fun a ha ↦ contDiffOn_const.mul (hr a ha))
  have he : ContDiffOn ℝ ∞ e O := h0.add htail
  have hplateau := finiteInnerCorrection_plateau I degree d hplateau0 hplateauR
  have hvalue (a : ι) (ha : a ∈ I) (x : D) (hx : x ∈ S ∩ tsupport ζ) :
      ell ^ degree a * |r a x| ≤ C a := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      hrb a ha 0 (Nat.zero_le j) x hx.1
  have hfloor := finiteInnerCorrection_floor I degree Q e0 r C hell hd hsmall hdegree
    hbase hvalue hbudget
  have heb (i : ℕ) (hi : i ≤ j) (x : D) (hx : x ∈ S) :
      ell ^ i * ‖iteratedFDeriv ℝ i e x‖ ≤ B + m / 2 := by
    have hxO := hSO hx
    have h0at : ContDiffAt ℝ i e0 x := (h0.contDiffAt (hO.mem_nhds hxO)).of_le (by simp)
    have htat : ContDiffAt ℝ i tail x := (htail.contDiffAt (hO.mem_nhds hxO)).of_le (by simp)
    have htbound := finite_correction_tail_jet_le I degree r C hO hxO hell hd hsmall hdegree
      (fun a ha ↦ (hr a ha).of_le (by simp)) (fun a ha ↦ hrb a ha i hi x hx)
    change ell ^ i * ‖iteratedFDeriv ℝ i (e0 + tail) x‖ ≤ _
    rw [iteratedFDeriv_add_apply h0at htat]
    calc
      _ ≤ ell ^ i * (‖iteratedFDeriv ℝ i e0 x‖ + ‖iteratedFDeriv ℝ i tail x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hell.le _)
      _ ≤ B + (d / ell) * ∑ a ∈ I, C a := by
        rw [mul_add]
        exact add_le_add (h0b i hi x hx) htbound
      _ ≤ _ := add_le_add le_rfl hbudget
  exact hroot O S hO hSO ζ Q e hζ hQ he hζpos hplateau ell hell hfloor hζb hQb heb

#print axioms finiteInnerCorrection
#print axioms finiteInnerCorrection_plateau
#print axioms finiteInnerCorrection_floor
#print axioms finite_guarded_sqrt_recoverOn
#print axioms finiteInnerCorrection_contMDiffOn
#print axioms finite_guarded_sqrt_contMDiffOn
#print axioms finite_guarded_sqrt_scaled_jets

end CriticalEmbedding.NewBatch08
