import CriticalEmbedding.ThirdBatch04.GramRegularity.Differential
import CriticalEmbedding.Coefficients.Continuation.AncillaryIncidenceNull

namespace CriticalEmbedding.ThirdBatch04.GramRegularity

open Set MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise

private abbrev Rect (a v : ℕ) := Matrix (Fin a) (Fin v) ℝ
private abbrev Anc (a v : ℕ) := Rect v v × Rect a a

private noncomputable def equation {a v : ℕ} (w : Anc a v × Rect a v) : Rect a a :=
  w.2 * w.1.1 * w.2.transpose - w.1.2

private theorem equation_smooth {a v : ℕ} :
    ContDiff ℝ ∞ (equation (a := a) (v := v)) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  simp only [equation, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
  fun_prop

/-- The kernel restricted to the matrix variable has the Gram codimension. -/
private theorem equation_vertical_codim {a v : ℕ} (A : Anc a v) (W : Rect a v)
    (hs : A.1.IsSymm) (hd : A.2.det ≠ 0) (he : W * A.1 * W.transpose = A.2) :
    a * (a + 1) / 2 + Module.finrank ℝ
      ((fderiv ℝ equation (A,W)).ker.comap (LinearMap.inr ℝ (Anc a v) (Rect a v))) ≤
      Module.finrank ℝ (Rect a v) := by
  let L := fderiv ℝ (fun Z : Rect a v => Z * A.1 * Z.transpose) W
  have hdiff := (equation_smooth (a := a) (v := v)).differentiable (by simp) (A,W)
  have hcomp := (hdiff.hasFDerivAt.comp W (hasFDerivAt_prodMk_right (𝕜 := ℝ) A W)).fderiv
  have hv : L = (fderiv ℝ equation (A,W)).comp (ContinuousLinearMap.inr ℝ (Anc a v) (Rect a v)) := by
    exact (fderiv_sub_const (𝕜 := ℝ) (f := fun Z : Rect a v => Z * A.1 * Z.transpose)
      (x := W) A.2).symm.trans hcomp
  have hk : (fderiv ℝ equation (A,W)).ker.comap (LinearMap.inr ℝ (Anc a v) (Rect a v)) =
      L.ker := by
    ext Z
    change fderiv ℝ equation (A,W) (0,Z) = 0 ↔ L Z = 0
    rw [hv]
    rfl
  rw [hk, ← gramFDeriv_finrank W A.1 A.2 he hd hs]
  exact L.toLinearMap.finrank_range_add_finrank_ker.le

/-- Under the stated parameter lift, a nondegenerate affine Gram level has
null parameter projection once its vertical codimension exceeds the marked dimension. -/
theorem gramAffineBadProjectionNull {p a v : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (anc : (Fin p → ℝ) × X →
      Matrix (Fin v) (Fin v) ℝ × Matrix (Fin a) (Fin a) ℝ)
    (Y : (Fin p → ℝ) × X → Matrix (Fin a) (Fin v) ℝ)
    (ha : ContDiffOn ℝ ∞ anc U) (hY : ContDiffOn ℝ ∞ Y U)
    (hlift : ∀ z ∈ U, (anc z).1.IsSymm → (anc z).2.det ≠ 0 →
      Y z * (anc z).1 * (Y z).transpose = (anc z).2 →
      ∀ Z : Matrix (Fin a) (Fin v) ℝ, ∃ δ : Fin p → ℝ,
        fderiv ℝ anc z (δ, 0) = 0 ∧ fderiv ℝ Y z (δ, 0) = Z)
    (hfee : Module.finrank ℝ X < a * (a + 1) / 2) :
    volume (Prod.fst '' {z : (Fin p → ℝ) × X | z ∈ U ∧
      (anc z).1.IsSymm ∧ (anc z).2.det ≠ 0 ∧
      Y z * (anc z).1 * (Y z).transpose = (anc z).2}) = 0 := by
  let T (z : (Fin p → ℝ) × X) := (fderiv ℝ equation (anc z, Y z)).ker
  apply CriticalEmbedding.Coefficients.Continuation.ancillaryIncidenceProjectionNull
    U hU univ isOpen_univ anc Y equation ha hY equation_smooth.contDiffOn _ _ T
    (fun _ _ => rfl) _ _ hfee
  · intro z hz
    exact ⟨hz.1, Set.mem_univ _, sub_eq_zero.mpr hz.2.2.2⟩
  · intro z hz
    exact equation_vertical_codim (anc z) (Y z) hz.2.1 hz.2.2.1 hz.2.2.2
  · intro z hz
    exact hlift z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2

end CriticalEmbedding.ThirdBatch04.GramRegularity
