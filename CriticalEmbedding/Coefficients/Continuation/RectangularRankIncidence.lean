import CriticalEmbedding.Coefficients.Continuation.RectangularSchurNormal
import CriticalEmbedding.Coefficients.Continuation.ActualJetIncidence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A supplied full rectangular parameter submersion has a null projected
rank-loss incidence on each genuine minor chart. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set MeasureTheory
open scoped ContDiff

abbrev RectangularData (r m n : ℕ) := RectPivotData r m n × RectBlock m n

noncomputable def regroupRectangular (r m n : ℕ) :
    ((Fin r ⊕ Fin m) → (Fin r ⊕ Fin n) → ℝ) →L[ℝ] RectangularData r m n := by
  let entry (i : Fin r ⊕ Fin m) (j : Fin r ⊕ Fin n) :
      ((Fin r ⊕ Fin m) → (Fin r ⊕ Fin n) → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : ((Fin r ⊕ Fin n) → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)
  let A := ContinuousLinearMap.pi fun i : Fin r => ContinuousLinearMap.pi fun j : Fin r => entry (.inl i) (.inl j)
  let B := ContinuousLinearMap.pi fun i : Fin r => ContinuousLinearMap.pi fun j : Fin n => entry (.inl i) (.inr j)
  let C := ContinuousLinearMap.pi fun i : Fin m => ContinuousLinearMap.pi fun j : Fin r => entry (.inr i) (.inl j)
  let D := ContinuousLinearMap.pi fun i : Fin m => ContinuousLinearMap.pi fun j : Fin n => entry (.inr i) (.inr j)
  exact (A.prod (B.prod C)).prod D

theorem regroupRectangular_surjective (r m n : ℕ) : Function.Surjective (regroupRectangular r m n) := by
  rintro ⟨⟨a, b, c⟩, d⟩
  refine ⟨fun i j => Matrix.fromBlocks (Matrix.of a) (Matrix.of b) (Matrix.of c) (Matrix.of d) i j, rfl⟩

def rectangularRankBadMarks {p r m n : ℕ} {X : Type*} (U : Set X)
    (read : (Fin p → ℝ) × X → RectangularData r m n) : Set ((Fin p → ℝ) × X) :=
  {z | z.2 ∈ U ∧ read z ∈ rectangularPivotOpen r m n ∧
    (Matrix.fromBlocks (Matrix.of (read z).1.1) (Matrix.of (read z).1.2.1)
      (Matrix.of (read z).1.2.2) (Matrix.of (read z).2)).rank ≤ r}

/-- The marked bad set is the actual rectangular rank condition at the named
pivot. Its defining equation, fiber codimension and tangent certificate all
come from the Schur calculation. -/
theorem rectangularRankBadProjectionNull {p r m n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : Set X) (hU : IsOpen U) (read : (Fin p → ℝ) × X → RectangularData r m n)
    (hread : ContDiffOn ℝ ∞ read (univ ×ˢ U))
    (hsub : ∀ z ∈ rectangularRankBadMarks U read, Function.Surjective (fderiv ℝ (fun q => read (q,z.2)) z.1))
    (hdim : Module.finrank ℝ X < m*n) :
    volume (Prod.fst '' rectangularRankBadMarks U read) = 0 := by
  let J := RectangularData r m n
  let S := rectangularPivotOpen r m n
  let R := rectangularRankBadMarks U read
  let eqn (w : ℝ × J) := rectangularNormal w.2
  let T (z : (Fin p → ℝ) × X) := (fderiv ℝ eqn (0, read z)).ker
  have hN := contDiffOn_rectangularNormal r m n
  have hS := isOpen_rectangularPivot r m n
  have he : ContDiffOn ℝ ∞ eqn (univ ×ˢ S) := hN.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  let C : NormalJetChart p X ℝ J (RectBlock m n) read := {
    host := U, hostOpen := hU, ancillary := fun _ => 0, ancillarySmooth := contDiffOn_const
    window := univ ×ˢ S, windowOpen := isOpen_univ.prod hS, equation := eqn, equationSmooth := he
    incidence := R
    relevant := by
      intro z hz
      exact ⟨hz.1, ⟨mem_univ _, hz.2.1⟩, ((rectangularNormalChartSpec (read z) hz.2.1).1).mp hz.2.2⟩
    tangent := T, tangent_eq := fun _ _ => rfl, codim := m*n, hostDim := hdim
    verticalCodim := by
      intro z hz
      let a := read z
      let D := fderiv ℝ (rectangularNormal (r := r) (m := m) (n := n)) a
      have hD := (hN.contDiffAt (hS.mem_nhds hz.2.1)).differentiableAt (by simp)
      have hsnd : HasFDerivAt (@Prod.snd ℝ J) (ContinuousLinearMap.snd ℝ ℝ J) (0,a) := hasFDerivAt_snd
      have hnormal : HasFDerivAt (rectangularNormal (r := r) (m := m) (n := n)) D a := hD.hasFDerivAt
      have hchain : fderiv ℝ eqn (0,a) = D.comp (ContinuousLinearMap.snd ℝ ℝ J) := by
        change fderiv ℝ (rectangularNormal ∘ (@Prod.snd ℝ J)) (0,a) = _
        exact (hnormal.comp (0,a) hsnd).fderiv
      have hk : (T z).comap (LinearMap.inr ℝ ℝ J) = D.ker := by
        ext v
        change fderiv ℝ eqn (0,a) (0,v) = 0 ↔ D v = 0
        rw [hchain]
        rfl
      rw [hk, ← (rectangularNormalChartSpec a hz.2.1).2.2]
      exact D.toLinearMap.finrank_range_add_finrank_ker.le }
  exact fixedMarkJetIncidenceProjectionNull C hread hsub

#print axioms regroupRectangular_surjective
#print axioms rectangularRankBadProjectionNull

end CriticalEmbedding.Coefficients.Continuation
