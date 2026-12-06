module

import CriticalEmbedding.ThirdBatch01.MovingRegisterAnalyticPivot
import Mathlib.Analysis.Calculus.ContDiff.Defs

open CriticalEmbedding.ThirdBatch01 Matrix Set
open scoped ContDiff Matrix.Norms.Frobenius

example {M N : Type*}
    [Fintype M] [Fintype N] [DecidableEq M] {r : ℕ}
    (i : Fin r ↪ M) (j : Fin r ↪ N) :
    let Aspace := Matrix M N ℂ
    let S := selfAdjointMatricesSubmodule (1 : Matrix M M ℂ)
    let T := selfAdjointMatricesSubmodule (1 : Matrix (Fin r) (Fin r) ℂ)
    let E := (1 : Matrix M M ℂ).submatrix (Equiv.refl M) i
    let Z := LinearMap.ker ((registerFormPullback E).domRestrict S)
    let C := fun A : Aspace => A.submatrix id j
    let L := fun A : Aspace => (A.submatrix i j)⁻¹ * E.transpose
    let U := {x : Aspace × S | (x.1.submatrix i j).det ≠ 0}
    let V := {w : Aspace × Z × T | (w.1.submatrix i j).det ≠ 0}
    ∃ e : OpenPartialHomeomorph (Aspace × S) (Aspace × Z × T),
      e.source = U ∧ e.target = V ∧
      ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x : Aspace × S,
        (e x).1 = x.1 ∧
        ((e x).2.1.val : Matrix M M ℂ) =
          x.2.val - registerFormPullback E.transpose (registerFormPullback E x.2.val) ∧
        (e x).2.2.val = registerFormPullback (C x.1) x.2.val) ∧
      (∀ w ∈ V,
        (e.symm w).1 = w.1 ∧
        (e.symm w).2.val = w.2.1.val.val +
          registerFormPullback (L w.1)
            (w.2.2.val - registerFormPullback (C w.1) w.2.1.val.val)) ∧
      ∀ k : ℕ, e '' {x : Aspace × S | x ∈ U ∧ x.1.rank = r ∧
        (registerFormPullback x.1 x.2.val).rank ≤ k} =
        {w : Aspace × Z × T | w ∈ V ∧ w.1.rank = r ∧ w.2.2.val.rank ≤ k}
  := by
  obtain ⟨e, hs, ht, hf, hi, hforward, hinverse, hrank⟩ :=
    registerRestrictionAnalyticPivotChart (𝕜 := ℂ) i j
  have hfReal : AnalyticOnNhd ℝ e Set.univ :=
    hf.restrictScalars (𝕜 := ℝ)
  have hiReal : AnalyticOnNhd ℝ e.symm e.target := by
    rw [ht]
    exact hi.restrictScalars (𝕜 := ℝ)
  have smoothOnOpen {X Y : Type _}
      [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {s : Set X} {g : X → Y} (h : AnalyticOnNhd ℝ g s) (hs : IsOpen s) :
      ContDiffOn ℝ ∞ g s := h.contDiffOn hs.uniqueDiffOn
  exact ⟨e, hs, ht, hfReal.contDiff (n := ∞),
    smoothOnOpen hiReal e.open_target, hforward, hinverse, hrank⟩
