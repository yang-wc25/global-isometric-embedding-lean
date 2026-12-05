import CriticalEmbedding.Convergence.Smoothing.NativeGridOverlap
import CriticalEmbedding.NewBatch08.PacketShellSum
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Counts and normalized packet sums on one actual translated grid

The grid is the original `nativeGridCenter`. Its spacing `a` has spatial
cell mass `(a/d)^n` relative to the packet width `d`, as in TeX 2801,
2984 and 3086. Finite sets contain distinct integer grid indices; multiple
windows at the same point require their own multiplicity accounting.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Convergence.Smoothing

private theorem int_interval_card_le {l u : ℝ} (hlu : l ≤ u) :
    ((Finset.Icc ⌈l⌉ ⌊u⌋).card : ℝ) ≤ u-l+1 := by
  have hends : ⌈l⌉ ≤ ⌊u⌋ + 1 := by
    have := Int.floor_le_floor hlu
    have := Int.ceil_le_floor_add_one l
    omega
  have hc : ((Finset.Icc ⌈l⌉ ⌊u⌋).card : ℝ) = (⌊u⌋ : ℝ) + 1 - (⌈l⌉ : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈l⌉ ⌊u⌋ hends
  rw [hc]
  linarith [Int.floor_le u, Int.le_ceil l]

/-- Actual integer labels in a Euclidean ball fit in the product of the
coordinate integer intervals, uniformly in the finite truncation. -/
theorem nativeGrid_ball_card_le {n : ℕ}
    (o x : EuclideanSpace ℝ (Fin n)) (a : {s : ℝ // 0 < s})
    (S : Finset (Fin n → ℤ)) {R : ℝ} (hR : 0 ≤ R) :
    ((S.filter (fun m ↦ ‖x - nativeGridCenter o a m‖ ≤ R)).card : ℝ) ≤
      (2*R/(a:ℝ) + 1)^n := by
  classical
  let lower (j : Fin n) : ℝ := (x j-o j-R)/(a:ℝ)
  let upper (j : Fin n) : ℝ := (x j-o j+R)/(a:ℝ)
  let box := Fintype.piFinset (fun j : Fin n ↦ Finset.Icc ⌈lower j⌉ ⌊upper j⌋)
  have hsub : S.filter (fun m ↦ ‖x - nativeGridCenter o a m‖ ≤ R) ⊆ box := by
    intro m hm
    apply Fintype.mem_piFinset.mpr
    intro j
    have hc := (PiLp.norm_apply_le (x - nativeGridCenter o a m) j).trans
      (Finset.mem_filter.mp hm).2
    have hcoord : |x j - (o j + (a:ℝ) * (m j : ℝ))| ≤ R := by
      simpa only [nativeGridCenter, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs] using hc
    obtain ⟨hlo, hhi⟩ := abs_le.mp hcoord
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      change (x j-o j-R)/(a:ℝ) ≤ (m j : ℝ)
      apply (div_le_iff₀ a.property).mpr
      linarith
    · apply Int.le_floor.mpr
      change (m j : ℝ) ≤ (x j-o j+R)/(a:ℝ)
      apply (le_div_iff₀ a.property).mpr
      linarith
  have hinterval (j : Fin n) :
      ((Finset.Icc ⌈lower j⌉ ⌊upper j⌋).card : ℝ) ≤ 2*R/(a:ℝ)+1 := by
    have hlu : lower j ≤ upper j :=
      div_le_div_of_nonneg_right (by dsimp; linarith) a.property.le
    calc
      _ ≤ upper j - lower j + 1 := int_interval_card_le hlu
      _ = _ := by dsimp [upper, lower]; ring
  calc
    _ ≤ (box.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = ∏ j : Fin n, ((Finset.Icc ⌈lower j⌉ ⌊upper j⌋).card : ℝ) := by
      simp only [box, Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ _j : Fin n, (2*R/(a:ℝ)+1) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun j _ ↦ hinterval j)
    _ = _ := by simp

/-- The dyadic labels and their population estimate are produced from
the actual centers. The same chosen shell is used for both weight bounds
and the count, with no radius bound on the finite selected set. -/
theorem nativeGrid_packet_shell_count {n : ℕ}
    (o x : EuclideanSpace ℝ (Fin n)) (a : {s : ℝ // 0 < s})
    {d : ℝ} (hd : 0 < d) (had : (a:ℝ) ≤ d)
    (S : Finset (Fin n → ℤ)) :
    ∃ shell : (Fin n → ℤ) → ℕ,
      (∀ m, (2:ℝ)^shell m ≤ packetWeight d x (nativeGridCenter o a m) ∧
        packetWeight d x (nativeGridCenter o a m) < (2:ℝ)^(shell m+1)) ∧
      ∀ j : ℕ, ((a:ℝ)/d)^n * ((S.filter (fun m ↦ shell m = j)).card : ℝ) ≤
        (5:ℝ)^n * ((2:ℝ)^n)^j := by
  classical
  have hex (m : Fin n → ℤ) : ∃ j : ℕ,
      (2:ℝ)^j ≤ packetWeight d x (nativeGridCenter o a m) ∧
        packetWeight d x (nativeGridCenter o a m) < (2:ℝ)^(j+1) :=
    exists_nat_pow_near (one_le_packetWeight hd x (nativeGridCenter o a m)) (by norm_num)
  choose shell hs using hex
  refine ⟨shell, hs, ?_⟩
  intro j
  let T := S.filter (fun m ↦ shell m = j)
  have hsub : T ⊆ S.filter (fun m ↦ ‖x - nativeGridCenter o a m‖ ≤ d*(2:ℝ)^(j+1)) := by
    intro m hm
    obtain ⟨hmS, hmj⟩ := Finset.mem_filter.mp hm
    apply Finset.mem_filter.mpr
    refine ⟨hmS, ?_⟩
    have hu := (hs m).2
    rw [hmj] at hu
    have hq : ‖x - nativeGridCenter o a m‖ / d ≤ (2:ℝ)^(j+1) := by
      change 1 + ‖x - nativeGridCenter o a m‖ / d < (2:ℝ)^(j+1) at hu
      linarith
    simpa only [mul_comm] using (div_le_iff₀ hd).mp hq
  have hcount : (T.card : ℝ) ≤ (2*(d*(2:ℝ)^(j+1))/(a:ℝ)+1)^n := by
    exact (show (T.card : ℝ) ≤
      ((S.filter (fun m ↦ ‖x - nativeGridCenter o a m‖ ≤ d*(2:ℝ)^(j+1))).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans
      (nativeGrid_ball_card_le o x a S (mul_nonneg hd.le (by positivity)))
  have ha : 0 < (a:ℝ) := a.property
  have hratio : 0 ≤ (a:ℝ)/d := div_nonneg ha.le hd.le
  have hratio_one : (a:ℝ)/d ≤ 1 := (div_le_iff₀ hd).mpr (by simpa using had)
  have htwo : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hfactor : ((a:ℝ)/d) * (2*(d*(2:ℝ)^(j+1))/(a:ℝ)+1) ≤ 5*(2:ℝ)^j := by
    have heq : ((a:ℝ)/d) * (2*(d*(2:ℝ)^(j+1))/(a:ℝ)+1) =
        2*(2:ℝ)^(j+1)+(a:ℝ)/d := by
      field_simp [ha.ne', hd.ne']
    rw [heq, pow_succ]
    linarith
  change ((a:ℝ)/d)^n * (T.card : ℝ) ≤ _
  calc
    _ ≤ ((a:ℝ)/d)^n * (2*(d*(2:ℝ)^(j+1))/(a:ℝ)+1)^n :=
      mul_le_mul_of_nonneg_left hcount (pow_nonneg hratio n)
    _ = (((a:ℝ)/d) * (2*(d*(2:ℝ)^(j+1))/(a:ℝ)+1))^n := (mul_pow _ _ _).symm
    _ ≤ (5*(2:ℝ)^j)^n :=
      pow_le_pow_left₀ (mul_nonneg hratio (by positivity)) hfactor n
    _ = (5:ℝ)^n * ((2:ℝ)^n)^j := by
      rw [mul_pow]
      congr 1
      simp only [← pow_mul, Nat.mul_comm j n]

/-- The original finite shell sum now receives a genuine local lattice
count, with the actual spatial cell mass and dimension-only constant. -/
theorem nativeGrid_packet_sum_le {n : ℕ}
    (o x : EuclideanSpace ℝ (Fin n)) (a : {s : ℝ // 0 < s})
    {d : ℝ} (hd : 0 < d) (had : (a:ℝ) ≤ d)
    (S : Finset (Fin n → ℤ)) (K : ℕ) (hnK : n < K) :
    ((a:ℝ)/d)^n * (∑ m ∈ S, 1 / packetWeight d x (nativeGridCenter o a m)^K) ≤
      2 * (5:ℝ)^n := by
  obtain ⟨shell, hs, hcount⟩ := nativeGrid_packet_shell_count o x a hd had S
  exact packetWeight_shell_sum_le_twice hd x (nativeGridCenter o a) S shell n K hnK
    (pow_nonneg (div_nonneg a.property.le hd.le) n) (by positivity)
    (fun m _ ↦ (hs m).1) hcount

#print axioms nativeGrid_ball_card_le
#print axioms nativeGrid_packet_shell_count
#print axioms nativeGrid_packet_sum_le

end CriticalEmbedding.NewBatch08
