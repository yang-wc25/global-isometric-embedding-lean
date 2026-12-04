module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Int.ModEq
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Integral realization in a full residue lattice at a common positive scale,
used in manuscript lines 1140–1165. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set Metric

variable {ι : Type*}

noncomputable def residueRound (m : ℤ) (r : ι → ℤ) (v : ι → ℝ) (N : ℕ) : ι → ℤ :=
  fun i => r i + m * ⌊((N : ℝ) * v i - r i) / m⌋

noncomputable def scaledIntegerVector (a : ι → ℤ) (N : ℕ) : ι → ℝ :=
  fun i => (a i : ℝ) / N

/-- Each coordinate has the prescribed residue, with an unscaled one-sided error
in the half-open interval from zero to the positive modulus. -/
theorem residueRoundCoordinate (m : ℤ) (hm : 0 < m) (r : ι → ℤ) (v : ι → ℝ)
    (N : ℕ) (i : ι) :
    (residueRound m r v N i ≡ r i [ZMOD m]) ∧
      (residueRound m r v N i : ℝ) ≤ (N : ℝ) * v i ∧
      (N : ℝ) * v i < (residueRound m r v N i : ℝ) + m := by
  let t : ℝ := ((N : ℝ) * v i - r i) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : (⌊t⌋ : ℝ) * m ≤ (N : ℝ) * v i - r i :=
    (le_div_iff₀ hm').mp (Int.floor_le t)
  have hh : (N : ℝ) * v i - r i < ((⌊t⌋ : ℝ) + 1) * m :=
    (div_lt_iff₀ hm').mp (Int.lt_floor_add_one t)
  have hcast : (residueRound m r v N i : ℝ) = (r i : ℝ) + (m : ℝ) * (⌊t⌋ : ℝ) := by
    simp only [residueRound, t, Int.cast_add, Int.cast_mul]
  constructor
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-⌊t⌋, ?_⟩
    change r i - (r i + m * ⌊t⌋) = m * -⌊t⌋
    ring
  · rw [hcast]
    constructor <;> linarith only [hl, hh]

/-- All coordinates share one scale; the strict sup-norm estimate also covers
the empty coordinate type. -/
theorem residueRoundNormError [Fintype ι] (m : ℤ) (hm : 0 < m)
    (r : ι → ℤ) (v : ι → ℝ) (N : ℕ) (hN : 0 < N) :
    ‖scaledIntegerVector (residueRound m r v N) N - v‖ < (m : ℝ) / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply (pi_norm_lt_iff (div_pos hm' hn)).mpr
  intro i
  let a : ℝ := residueRound m r v N i
  obtain ⟨_, hlo, hhi⟩ := residueRoundCoordinate m hm r v N i
  have hneg : a / (N : ℝ) - v i ≤ 0 := sub_nonpos.mpr
    ((div_le_iff₀ hn).mpr (by simpa only [mul_comm (v i)] using hlo))
  change ‖a / (N : ℝ) - v i‖ < (m : ℝ) / N
  rw [Real.norm_eq_abs, abs_of_nonpos hneg, neg_sub]
  calc
    v i - a / (N : ℝ) = ((N : ℝ) * v i - a) / N := by
      field_simp [hn.ne']
    _ < (m : ℝ) / N := (div_lt_div_iff_of_pos_right hn).mpr (by
      change (N : ℝ) * v i - (residueRound m r v N i : ℝ) < m
      linarith only [hhi])

/-- Every sufficiently large integer scale realizes the residue array within any
prescribed positive tolerance of the given real vector. -/
theorem residueLatticeAtAllLargeScales [Fintype ι] (m : ℤ) (hm : 0 < m)
    (r : ι → ℤ) (v : ι → ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N ∧
      (∀ i, residueRound m r v N i ≡ r i [ZMOD m]) ∧
      ‖scaledIntegerVector (residueRound m r v N) N - v‖ < η := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨N₀, h₀⟩ := exists_nat_gt ((m : ℝ) / η)
  refine ⟨N₀, ?_⟩
  intro N hN
  have ht : (m : ℝ) / η < N := h₀.trans_le (by exact_mod_cast hN)
  have hn : (0 : ℝ) < N := (div_pos hm' hη).trans ht
  have hn' : 0 < N := by exact_mod_cast hn
  refine ⟨hn', fun i => (residueRoundCoordinate m hm r v N i).1, ?_⟩
  apply (residueRoundNormError m hm r v N hn').trans
  apply (div_lt_iff₀ hn).mpr
  simpa only [mul_comm η] using (div_lt_iff₀ hη).mp ht

/-- A full coordinate residue lattice meets an open cone with its rescaled vector
in any prescribed open neighborhood of the target direction. The common scale
can exceed an arbitrary lower bound. -/
theorem residueLatticeInOpenCone [Fintype ι] (m : ℤ) (hm : 0 < m)
    (r : ι → ℤ) (v : ι → ℝ) (U V : Set (ι → ℝ))
    (hU : IsOpen U) (hvU : v ∈ U) (hV : IsOpen V) (hvV : v ∈ V)
    (hcone : ∀ t : ℝ, 0 < t → ∀ w ∈ U, t • w ∈ U) (Nmin : ℕ) :
    ∃ N > Nmin, ∃ a : ι → ℤ, (∀ i, a i ≡ r i [ZMOD m]) ∧
      scaledIntegerVector a N ∈ V ∧ (fun i => (a i : ℝ)) ∈ U := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp (hU.inter hV) v ⟨hvU, hvV⟩
  obtain ⟨N₀, hs⟩ := residueLatticeAtAllLargeScales m hm r v η hη
  let N := max (Nmin + 1) N₀
  let a := residueRound m r v N
  obtain ⟨hn, hmod, herr⟩ := hs N (le_max_right _ _)
  have hhit : scaledIntegerVector a N ∈ U ∩ V := hball (mem_ball_iff_norm.mpr herr)
  have hnR : 0 < (N : ℝ) := by exact_mod_cast hn
  have hrescale : (N : ℝ) • scaledIntegerVector a N = fun i => (a i : ℝ) := by
    funext i
    change (N : ℝ) * ((a i : ℝ) / N) = (a i : ℝ)
    field_simp [hnR.ne']
  refine ⟨N, (Nat.lt_succ_self Nmin).trans_le (le_max_left _ _), a, hmod, hhit.2, ?_⟩
  rw [← hrescale]
  exact hcone _ hnR _ hhit.1

#print axioms residueRoundCoordinate
#print axioms residueRoundNormError
#print axioms residueLatticeAtAllLargeScales
#print axioms residueLatticeInOpenCone

end CriticalEmbedding.Coefficients.Continuation
