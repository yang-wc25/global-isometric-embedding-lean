import CriticalEmbedding.NewBatch06.TransverseSpectralCurve
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.Real.Irrational

/-! Explicit quadratic irrational brackets for the same actual spectral ratio.
The integer quadratic and the endpoint margins are produced, not assumed. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff ComplexOrder

namespace CriticalEmbedding.NewBatch06

def quadraticSurd (q : ℚ) : ℝ := (q : ℝ) + Real.sqrt 2

theorem quadraticSurd_irrational (q : ℚ) : Irrational (quadraticSurd q) :=
  irrational_sqrt_two.ratCast_add q

/-- The chosen number is a root of an actual integral quadratic with positive
leading coefficient, even when the rational translate is not integral. -/
theorem quadraticSurd_integral_equation (q : ℚ) :
    ∃ A B C : ℤ, 0 < A ∧
      (A : ℝ) * quadraticSurd q ^ 2 + (B : ℝ) * quadraticSurd q + (C : ℝ) = 0 := by
  have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp
  have hs : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : (q.den : ℝ) * quadraticSurd q - (q.num : ℝ) =
      (q.den : ℝ) * Real.sqrt 2 := by
    unfold quadraticSurd
    rw [mul_add, hq]
    ring
  have hp : ((q.den : ℝ) * quadraticSurd q - (q.num : ℝ)) ^ 2 -
      2 * (q.den : ℝ) ^ 2 = 0 := by
    rw [he, mul_pow, hs]
    ring
  refine ⟨(q.den : ℤ) ^ 2, -2 * q.num * (q.den : ℤ),
    q.num ^ 2 - 2 * (q.den : ℤ) ^ 2, ?_, ?_⟩
  · exact pow_pos (by exact_mod_cast q.den_pos) _
  · push_cast
    nlinarith only [hp]

theorem exists_quadraticSurd_between {a b : ℝ} (hab : a < b) :
    ∃ q : ℚ, a < quadraticSurd q ∧ quadraticSurd q < b := by
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (sub_lt_sub_right hab (Real.sqrt 2))
  refine ⟨q, ?_, ?_⟩
  · exact sub_lt_iff_lt_add.mp hqa
  · exact lt_sub_iff_add_lt.mp hqb

/-- A positive derivative supplies an actual bracket away from the zero
parameter. No uniform derivative lower bound is inferred from this hypothesis. -/
theorem exists_deriv_positive_quadratic_bracket {f : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hf : ∀ t : ℝ, 0 < t → t < ε → 0 < f t ∧ 0 < deriv f t) :
    ∃ l r : ℝ, ∃ q : ℚ, ∃ η : ℝ,
      0 < l ∧ l < r ∧ r < ε ∧ 0 < η ∧ 0 < quadraticSurd q ∧
      f l + η < quadraticSurd q ∧ quadraticSurd q + η < f r := by
  have hcont : ContinuousOn f (Ioo 0 ε) := by
    intro t ht
    exact (differentiableAt_of_deriv_ne_zero
      (hf t ht.1 ht.2).2.ne').continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Ioo 0 ε) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 ε) hcont
      (fun t ht => (hf t (interior_subset ht).1 (interior_subset ht).2).2)
  let l := ε / 3
  let r := 2 * ε / 3
  have hl : 0 < l := by dsimp [l]; linarith
  have hlr : l < r := by dsimp [l, r]; linarith
  have hr : r < ε := by dsimp [r]; linarith
  have hflr : f l < f r := hmono ⟨hl, hlr.trans hr⟩ ⟨hl.trans hlr, hr⟩ hlr
  obtain ⟨q, hql, hqr⟩ := exists_quadraticSurd_between hflr
  let η := min (quadraticSurd q - f l) (f r - quadraticSurd q) / 2
  have hm : 0 < min (quadraticSurd q - f l) (f r - quadraticSurd q) :=
    lt_min (sub_pos.mpr hql) (sub_pos.mpr hqr)
  have hη : 0 < η := half_pos hm
  have hηl : η < quadraticSurd q - f l :=
    (half_lt_self hm).trans_le (min_le_left _ _)
  have hηr : η < f r - quadraticSurd q :=
    (half_lt_self hm).trans_le (min_le_right _ _)
  exact ⟨l, r, q, η, hl, hlr, hr, hη,
    (hf l hl (hlr.trans hr)).1.trans hql, by linarith, by linarith⟩

/-- C1 regularity at the actual zero crossing supplies a quantitative derivative
floor, not merely a pointwise nonzero derivative. -/
theorem spectralRatio_affine_crossing_floor {d : ℝ → ℝ}
    (hd : ContDiffAt ℝ 1 d 0) (hd0 : 0 < d 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      0 < d t ∧ 1 / Real.sqrt (d 0) <
        deriv (fun s => spectralRatio s (d s)) t := by
  have hR := contDiffAt_spectralRatio contDiffAt_id hd hd0
  have hc : ContinuousAt (deriv (fun s => spectralRatio s (d s))) 0 :=
    (hR.derivWithin (m := 0) (by norm_num)).continuousAt
  have hder0 : deriv (fun s => spectralRatio s (d s)) 0 = 2 / Real.sqrt (d 0) := by
    simpa only [mul_one, id_eq] using
      (hasDerivAt_spectralRatio_at_zero_cross (hasDerivAt_id (0 : ℝ))
        (hd.differentiableAt (by norm_num)).hasDerivAt rfl hd0).deriv
  have hs : 0 < Real.sqrt (d 0) := Real.sqrt_pos.mpr hd0
  have hfloor : 1 / Real.sqrt (d 0) <
      deriv (fun s => spectralRatio s (d s)) 0 := by
    rw [hder0]
    exact div_lt_div_of_pos_right (by norm_num) hs
  have he : ∀ᶠ t : ℝ in 𝓝 0, 0 < d t ∧ 1 / Real.sqrt (d 0) <
      deriv (fun s => spectralRatio s (d s)) t := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hd0),
      continuousAt_const.eventually_lt hc hfloor] with t ht hder
    exact ⟨ht, hder⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨ε, hε, fun t ht => hball (by simpa [Real.dist_eq] using ht)⟩

/-- The actual affine Gram crossing produces a positive quadratic irrational
bracket, a positive margin, and one derivative floor on the entire closed
noncentral parameter interval, inside any prescribed positive radius. -/
theorem spectralRatio_affine_quadratic_bracket {d : ℝ → ℝ}
    (hd : ContDiffAt ℝ 1 d 0) (hd0 : 0 < d 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l r : ℝ, ∃ q : ℚ, ∃ η : ℝ,
      0 < l ∧ l < r ∧ r < δ ∧ 0 < η ∧ 0 < quadraticSurd q ∧
      spectralRatio l (d l) + η < quadraticSurd q ∧
      quadraticSurd q + η < spectralRatio r (d r) ∧
      ∀ t ∈ Icc l r, 0 < d t ∧
        1 / Real.sqrt (d 0) < deriv (fun s => spectralRatio s (d s)) t := by
  obtain ⟨ε, hε, hwin⟩ := spectralRatio_affine_crossing_floor hd hd0
  have hfloor : 0 < 1 / Real.sqrt (d 0) :=
    div_pos zero_lt_one (Real.sqrt_pos.mpr hd0)
  have hf : ∀ t : ℝ, 0 < t → t < min ε δ →
      0 < spectralRatio t (d t) ∧
        0 < deriv (fun s => spectralRatio s (d s)) t := by
    intro t ht htmin
    have hte : |t| < ε := by
      rw [abs_of_pos ht]
      exact htmin.trans_le (min_le_left _ _)
    obtain ⟨hdt, hder⟩ := hwin t hte
    exact ⟨spectralRatio_pos hdt, hfloor.trans hder⟩
  obtain ⟨l, r, q, η, hl, hlr, hr, hη, hq, hleft, hright⟩ :=
    exists_deriv_positive_quadratic_bracket (lt_min hε hδ) hf
  refine ⟨l, r, q, η, hl, hlr, hr.trans_le (min_le_right _ _),
    hη, hq, hleft, hright, ?_⟩
  intro t ht
  apply hwin t
  rw [abs_of_pos (hl.trans_le ht.1)]
  exact (ht.2.trans_lt hr).trans_le (min_le_left _ _)

/-- The bracket and the derivative floor belong to the SAME elected real
two-plane. Every point of the closed interval retains the actual whole-plane
compatibility and Hermitian positivity. -/
theorem planeSpectralRatio_quadratic_bracket
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A B J S : LinearMap.BilinForm ℝ X) (hA : A.IsAlt) (hB : B.IsAlt)
    (hJ : J.IsAlt) (hS : S.IsSymm) {a c₀ c₁ : X}
    (ha : 0 < S a a) (hc : 0 < S c₀ c₀) (hS₀ : S a c₀ = 0)
    (hread : ∀ t : ℝ, A a (c₀ + t • c₁) = 0 ∧ B a (c₀ + t • c₁) = 0 ∧
      J a (c₀ + t • c₁) = t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l r : ℝ, ∃ q : ℚ, ∃ η : ℝ,
      0 < l ∧ l < r ∧ r < δ ∧ 0 < η ∧ 0 < quadraticSurd q ∧
      planeSpectralRatio S J a c₀ c₁ l + η < quadraticSurd q ∧
      quadraticSurd q + η < planeSpectralRatio S J a c₀ c₁ r ∧
      ∀ t ∈ Icc l r,
        let c := c₀ + t • c₁
        let P := orderedPairPlane a c
        LinearIndependent ℝ ![a,c] ∧ A.domRestrict₁₂ P P = 0 ∧
          B.domRestrict₁₂ P P = 0 ∧ (restrictedHermitianBlock S J a c).PosDef ∧
          ((restrictedHermitianBlock S J a c) 0 1).im = t ∧
          1 / Real.sqrt (planeDiscriminant S J a c₀) <
            deriv (planeSpectralRatio S J a c₀ c₁) t := by
  let d : ℝ → ℝ := fun t => planeDiscriminant S J a (c₀ + t • c₁)
  have hline : ∀ t : ℝ, J a (c₀ + t • c₁) = t := fun t => (hread t).2.2
  have hd0 : 0 < d 0 := by
    simpa only [d, zero_smul, add_zero] using
      (planeDiscriminant_window_of_readings S J ha hc hS₀ hline).1
  have hfun : planeSpectralRatio S J a c₀ c₁ =
      fun t => spectralRatio t (d t) := funext (planeSpectralRatio_eq S J hS hJ hline)
  obtain ⟨ε, hε, hwin⟩ := transverse_spectral_window_of_readings
    A B J S hA hB hJ hS ha hc hS₀ hread
  obtain ⟨l, r, q, η, hl, hlr, hr, hη, hq, hleft, hright, hfloor⟩ :=
    spectralRatio_affine_quadratic_bracket
      (contDiff_planeDiscriminant_line (n := 1) S J a c₀ c₁).contDiffAt
      hd0 (lt_min hε hδ)
  refine ⟨l, r, q, η, hl, hlr, hr.trans_le (min_le_right _ _), hη, hq,
    ?_, ?_, ?_⟩
  · simpa only [hfun] using hleft
  · simpa only [hfun] using hright
  · intro t ht
    have hte : |t| < ε := by
      rw [abs_of_pos (hl.trans_le ht.1)]
      exact (ht.2.trans_lt hr).trans_le (min_le_left _ _)
    obtain ⟨hind, hleftPlane, hrightPlane, hpos, him, _⟩ := hwin t hte
    refine ⟨hind, hleftPlane, hrightPlane, hpos, him, ?_⟩
    rw [hfun]
    simpa only [d, zero_smul, add_zero] using (hfloor t ht).2

end CriticalEmbedding.NewBatch06

