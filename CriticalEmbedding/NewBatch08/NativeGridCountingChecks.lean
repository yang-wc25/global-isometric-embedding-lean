import CriticalEmbedding.NewBatch08.NativeGridCounting
import CriticalEmbedding.NewBatch08.FiniteGuardedGridDiagonal
import Mathlib.Tactic.NormNum

/-! Checks for the actual translated grid, including empty families and dimension zero. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators SchwartzMap

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1

-- Dimension zero has one lattice index and spatial cell mass one.
-- With any translation its singleton ball has cardinal at most one
-- and the actual normalized summand at its center is exactly one.
example (o : EuclideanSpace ℝ (Fin 0)) (a : {s : ℝ // 0 < s})
    {d : ℝ} (hd : 0 < d) (had : (a : ℝ) ≤ d) :
    let m : Fin 0 → ℤ := fun i ↦ Fin.elim0 i
    let S : Finset (Fin 0 → ℤ) := {m}
    let x := nativeGridCenter o a m
    ((S.filter (fun t ↦ ‖x - nativeGridCenter o a t‖ ≤ 0)).card : ℝ) ≤ 1 ∧
      ((a : ℝ)/d)^0 * (∑ t ∈ S, 1 / packetWeight d x (nativeGridCenter o a t)^1) = 1 ∧
      ((a : ℝ)/d)^0 * (∑ t ∈ S, 1 / packetWeight d x (nativeGridCenter o a t)^1) ≤ 2 := by
  intro m S x
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_zero] using (nativeGrid_ball_card_le o x a S (R := 0) le_rfl)
  · simp [S, x, packetWeight]
  · simpa only [pow_zero, mul_one] using
      (nativeGrid_packet_sum_le o x a hd had S 1 (by decide))

-- Even for an empty selected set, G2 classifies all actual indices.
-- At the observer's own grid center the half-open shell is uniquely zero.
example {n : ℕ} (o : EuclideanSpace ℝ (Fin n)) (a : {s : ℝ // 0 < s})
    {d : ℝ} (hd : 0 < d) (had : (a : ℝ) ≤ d) (m : Fin n → ℤ) :
    let x := nativeGridCenter o a m
    ∃ s : (Fin n → ℤ) → ℕ, s m = 0 ∧
      ∀ t, (2 : ℝ)^s t ≤ packetWeight d x (nativeGridCenter o a t) ∧
        packetWeight d x (nativeGridCenter o a t) < (2 : ℝ)^(s t + 1) := by
  intro x
  obtain ⟨s, hs, _⟩ := nativeGrid_packet_shell_count o x a hd had ∅
  refine ⟨s, ?_, hs⟩
  have hupper : (2 : ℝ)^s m ≤ 1 := by simpa [x, packetWeight] using (hs m).1
  by_contra hn
  have hpos : 1 ≤ s m := by omega
  have hmin : (2 : ℝ)^1 ≤ 2^s m := pow_le_pow_right₀ (by norm_num) hpos
  norm_num at hmin
  linarith

-- At spacing 11 and width 1 the only selected point contributes mass 11.
-- This exceeds the dimension-one bound 10 if a ≤ d were dropped.
example (o : EuclideanSpace ℝ (Fin 1)) :
    let a : {s : ℝ // 0 < s} := ⟨11, by norm_num⟩
    let m : Fin 1 → ℤ := fun _ ↦ 0
    let x := nativeGridCenter o a m
    2 * (5 : ℝ)^1 < ((a : ℝ)/1)^1 *
      (∑ t ∈ ({m} : Finset (Fin 1 → ℤ)), 1 / packetWeight 1 x (nativeGridCenter o a t)^2) := by
  intro a m x
  norm_num [a, x, packetWeight]

-- A selected site and an unused site belong to the very same translated
-- grid. Only the selected one has to belong to its pricing set. The
-- theorem still bounds the actual one-packet metric with mass (a/d)^n.
example {n : ℕ} (o x u v : EuclideanSpace ℝ (Fin n))
    (a : {s : ℝ // 0 < s}) {d : ℝ} (hd : 0 < d) (had : (a : ℝ) ≤ d)
    (site other : Fin n → ℤ) (hother : other ≠ site)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (K k : ℕ) (hnK : n < K)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfK : schwartzPacketPrice K (k+1) f ≤ A)
    (hf0 : schwartzPacketPrice 0 (k+1) f ≤ B) :
    let S := fun b : Fin n → ℤ ↦
      if b = site then (Set.univ : Set (EuclideanSpace ℝ (Fin n))) else ∅
    let P := sampledPacketCoefficient (((a : ℝ)/d)^n) 1 1 •
      centeredPosition d (nativeGridCenter o a site) f
    nativeGridCenter o a other ∉ S other ∧
      d^k * ‖iteratedFDeriv ℝ k (nativeMetricPairOn Set.univ P P u v) x‖ ≤
        (2*(5 : ℝ)^n) * 2^k * (1 + (1 : ℝ)/2) * (A*B) * (‖u‖*‖v‖) := by
  classical
  intro S P
  refine ⟨by simp [S, hother], ?_⟩
  have h := finite_guarded_nativeGrid_metric_diagonal_jet_le
    (m := 1) (Z := 1) (Aq := 1) (B0 := 0)
    hd hd (by simp [hd.ne']) zero_lt_one zero_le_one zero_le_one le_rfl
    o x u v a had ({()} : Finset Unit) {site, other} (fun _ ↦ site)
    (by simp) (fun _ ↦ f) (∅ : Finset Unit) (fun _ ↦ 1) S
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0)
    (by simp) (by simp [S]) (by simp) (by simp)
    (by intro b hb y hy; norm_num) (by simp) (by norm_num)
    (by intro b hb y hy; norm_num) (by intro b hb y hy; norm_num)
    (by intro b hb y hy; norm_num)
    (fun _ ↦ 1) (by simp)
    (by intro b hb; by_cases hsite : site = b <;> simp [hsite])
    K k hnK hA hB (fun _ _ ↦ hfK) (fun _ _ ↦ hf0)
  simpa [P, guardedIntensity, finiteInnerCorrection] using h

#check @nativeGrid_ball_card_le
#check @nativeGrid_packet_shell_count
#check @nativeGrid_packet_sum_le
#check @finite_guarded_nativeGrid_metric_diagonal_jet_le

#print axioms nativeGrid_ball_card_le
#print axioms nativeGrid_packet_shell_count
#print axioms nativeGrid_packet_sum_le
#print axioms finite_guarded_nativeGrid_metric_diagonal_jet_le

end CriticalEmbedding.NewBatch08
