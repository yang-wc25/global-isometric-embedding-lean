import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Fin.Basic

/-!
# Higher Rolle and interpolation on real intervals

The derivative at some point of a real interval is the top derivative of the
Lagrange polynomial through the given nodes. The regularity assumptions are
local to the interval. These lemmas supply the finite-node part of the
directional sublevel estimate in the signed-pencil argument.
-/

open Set
open scoped BigOperators

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- A finite family of distinct real nodes can be reordered for the Rolle argument. -/
theorem exists_perm_strictMono_nodes {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∃ e : Equiv.Perm (Fin n), StrictMono (x ∘ e) :=
  ⟨Tuple.sort x, (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)⟩

private theorem exists_interlaced_deriv_zeros
    {a : ℕ} {lo hi : ℝ} {f : ℝ → ℝ}
    (x : Fin (a + 1 + 1) → ℝ) (hx : StrictMono x)
    (hxI : ∀ i, x i ∈ Icc lo hi) (hf : ContinuousOn f (Icc lo hi))
    (hzero : ∀ i, f (x i) = 0) :
    ∃ y : Fin (a + 1) → ℝ, StrictMono y ∧ (∀ i, y i ∈ Ioo lo hi) ∧
      ∀ i, deriv f (y i) = 0 := by
  have hbetween (i : Fin (a + 1)) :
      ∃ z ∈ Ioo (x i.castSucc) (x i.succ), deriv f z = 0 := by
    apply exists_deriv_eq_zero (hx i.castSucc_lt_succ)
    · exact hf.mono (Icc_subset_Icc (hxI i.castSucc).1 (hxI i.succ).2)
    · rw [hzero, hzero]
  choose y hy hyd using hbetween
  refine ⟨y, ?_, ?_, hyd⟩
  · intro i j hij
    exact (hy i).2.trans_le ((hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hy j).1.le)
  · exact fun i => ⟨(hxI i.castSucc).1.trans_lt (hy i).1, (hy i).2.trans_le (hxI i.succ).2⟩

/-- A real function with `a + 1` ordered zeros has a zero of its `a`th
derivative in the same interval. For order zero the single supplied node
is itself the witness. -/
theorem exists_iteratedDeriv_eq_zero_of_nodes
    {a : ℕ} {lo hi : ℝ} {f : ℝ → ℝ}
    (x : Fin (a + 1) → ℝ) (hx : StrictMono x)
    (hxI : ∀ i, x i ∈ Icc lo hi)
    (hf : ∀ z ∈ Icc lo hi, ContDiffAt ℝ a f z)
    (hzero : ∀ i, f (x i) = 0) :
    ∃ z ∈ Icc lo hi, iteratedDeriv a f z = 0 := by
  induction a generalizing f with
  | zero =>
    exact ⟨x 0, hxI 0, by simpa using hzero 0⟩
  | succ a ih =>
    obtain ⟨y, hy, hyI, hyd⟩ := exists_interlaced_deriv_zeros x hx hxI
      (fun z hz => (hf z hz).continuousAt.continuousWithinAt) hzero
    rw [iteratedDeriv_succ']
    exact ih y hy (fun i => Ioo_subset_Icc_self (hyI i))
      (fun z hz => (hf z hz).derivWithin (by simp)) hyd

/-- At positive order the Rolle witness is strictly inside the interval.
One-sided smoothness on the original closed interval suffices. -/
theorem exists_iteratedDeriv_eq_zero_interior
    {a : ℕ} {lo hi : ℝ} {f : ℝ → ℝ}
    (x : Fin (a + 1 + 1) → ℝ) (hx : StrictMono x)
    (hxI : ∀ i, x i ∈ Icc lo hi) (hf : ContDiffOn ℝ (a + 1) f (Icc lo hi))
    (hzero : ∀ i, f (x i) = 0) :
    ∃ z ∈ Ioo lo hi, iteratedDeriv (a + 1) f z = 0 := by
  obtain ⟨y, hy, hyI, hyd⟩ := exists_interlaced_deriv_zeros x hx hxI hf.continuousOn hzero
  have hsub : Icc (y 0) (y (Fin.last a)) ⊆ Ioo lo hi :=
    fun z hz => ⟨(hyI 0).1.trans_le hz.1, hz.2.trans_lt (hyI (Fin.last a)).2⟩
  have hnodes (i) : y i ∈ Icc (y 0) (y (Fin.last a)) :=
    ⟨hy.monotone (Fin.zero_le i), hy.monotone (Fin.le_last i)⟩
  obtain ⟨z, hz, h⟩ := exists_iteratedDeriv_eq_zero_of_nodes y hy hnodes
    (fun w hw => (hf.contDiffAt (Icc_mem_nhds (hsub hw).1 (hsub hw).2)).derivWithin (by simp))
    hyd
  exact ⟨z, hsub hz, by rwa [iteratedDeriv_succ']⟩

private theorem iteratedDeriv_eval_polynomial (a : ℕ) (p : Polynomial ℝ) :
    iteratedDeriv a (fun z => p.eval z) =
      fun z => (Polynomial.derivative^[a] p).eval z := by
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
      funext fun _ => p.deriv
    rw [hd, ih]

/-- The order-`a + 1` divided difference is an interior derivative divided by
`(a + 1)!`. The function needs to be smooth only on the original interval. -/
theorem exists_iteratedDeriv_eq_factorial_sum_interior
    {a : ℕ} {lo hi : ℝ} {f : ℝ → ℝ}
    (x : Fin (a + 1 + 1) → ℝ) (hx : StrictMono x)
    (hxI : ∀ i, x i ∈ Icc lo hi)
    (hf : ContDiffOn ℝ (a + 1) f (Icc lo hi)) :
    ∃ z ∈ Ioo lo hi, iteratedDeriv (a + 1) f z =
      ((a + 1).factorial : ℝ) * ∑ i, f (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  classical
  let p := Lagrange.interpolate Finset.univ x (fun i => f (x i))
  have hpnode (i) : p.eval (x i) = f (x i) :=
    Lagrange.eval_interpolate_at_node (fun i => f (x i)) hx.injective.injOn (Finset.mem_univ i)
  have hp : ContDiff ℝ (a + 1) (fun z => p.eval z) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using (p.contDiff_aeval (𝕜 := ℝ) (a + 1))
  obtain ⟨z, hz, hzero⟩ := exists_iteratedDeriv_eq_zero_interior
    (f := fun w => f w - p.eval w) x hx hxI
    (hf.sub hp.contDiffOn) (fun i => sub_eq_zero.mpr (hpnode i).symm)
  refine ⟨z, hz, ?_⟩
  rw [iteratedDeriv_fun_sub (hf.contDiffAt (Icc_mem_nhds hz.1 hz.2)) hp.contDiffAt, sub_eq_zero,
    iteratedDeriv_eval_polynomial] at hzero
  rw [hzero]
  have hdegree := Lagrange.degree_interpolate_lt (r := fun i => f (x i)) hx.injective.injOn
    (s := Finset.univ)
  have hsum := Lagrange.eval_iterate_derivative_eq_sum hx.injective.injOn
    (P := p) hdegree (k := a + 1) (by simp) z
  change (Polynomial.derivative^[a + 1] p).eval z = _
  simpa [hpnode, Finset.powersetCard_zero, Function.iterate_succ_apply] using hsum

/-- The order-`a` derivative somewhere on the interval equals `a!` times
the order-`a` divided difference of the values at `a + 1` ordered nodes.
This version also covers a single node. -/
theorem exists_iteratedDeriv_eq_factorial_sum
    {a : ℕ} {lo hi : ℝ} {f : ℝ → ℝ}
    (x : Fin (a + 1) → ℝ) (hx : StrictMono x)
    (hxI : ∀ i, x i ∈ Icc lo hi)
    (hf : ∀ z ∈ Icc lo hi, ContDiffAt ℝ a f z) :
    ∃ z ∈ Icc lo hi, iteratedDeriv a f z =
      (a.factorial : ℝ) * ∑ i, f (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  cases a with
  | zero =>
    exact ⟨x 0, hxI 0, by simp⟩
  | succ a =>
    obtain ⟨z, hz, h⟩ := exists_iteratedDeriv_eq_factorial_sum_interior x hx hxI
      (fun w hw => (hf w hw).contDiffWithinAt)
    exact ⟨z, Ioo_subset_Icc_self hz, h⟩

end CriticalEmbedding.NewBatch07.Sublevel
