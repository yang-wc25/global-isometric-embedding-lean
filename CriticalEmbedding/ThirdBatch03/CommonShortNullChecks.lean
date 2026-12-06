import CriticalEmbedding.ThirdBatch03.CommonShortNull
namespace CriticalEmbedding.ThirdBatch03
open Set MeasureTheory CriticalEmbedding.Incidence
open scoped ContDiff
example
    {p n d : ℕ} {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : Module.finrank ℝ X = n) (hd : 4 * d < n + 4)
    (U : Set X) (hU : IsOpen U)
    (P : (Fin p → ℝ) × X → (Fin n → ι → ℝ))
    (hP : ContDiffOn ℝ ∞ P (univ ×ˢ U))
    (hsub : ∀ (S : Finset ι), 2 ≤ S.card → S.card ≤ 2 * d →
      ∀ (z : (Fin p → ℝ) × X), z.2 ∈ U →
      ((Matrix.of (P z)).submatrix id (fun k : S => (k : ι))).rank + 2 ≤ S.card →
      Function.Surjective
        (fderiv ℝ (fun q (i : Fin n) (k : S) => P (q, z.2) i (k : ι)) z.1)) :
    ∀ᵐ (q : Fin p → ℝ) ∂volume,
      ∀ x ∈ U, UniqueShortNull (Matrix.of (P (q, x))) d :=
  ae_uniqueShortNull_on_chart hX hd U hU P hP hsub

example {p n : ℕ} {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : Module.finrank ℝ X = n) (U : Set X) (hU : IsOpen U)
    (P : (Fin p → ℝ) × X → (Fin n → ι → ℝ))
    (hP : ContDiffOn ℝ ∞ P (univ ×ˢ U)) :
    ∀ᵐ (q : Fin p → ℝ) ∂volume, ∀ x ∈ U, UniqueShortNull (Matrix.of (P (q, x))) 0 :=
  ae_uniqueShortNull_on_chart hX (by omega) U hU P hP (fun S h₂ h₀ => by omega)

example
    {p n d : ℕ} {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : Module.finrank ℝ X = n) (hd : 4 * d < n + 4)
    (U : Set X) (hU : IsOpen U)
    (P : (Fin p → ℝ) × X → (Fin n → ι → ℝ))
    (hP : ContDiffOn ℝ ∞ P (univ ×ˢ U))
    (hsub : ∀ (S : Finset ι), 2 ≤ S.card → S.card ≤ 2 * d →
      ∀ (z : (Fin p → ℝ) × X), z.2 ∈ U →
      ((Matrix.of (P z)).submatrix id (fun k : S => (k : ι))).rank + 2 ≤ S.card →
      Function.Surjective
        (fderiv ℝ (fun q (i : Fin n) (k : S) => P (q, z.2) i (k : ι)) z.1))
    (V : Set (Fin p → ℝ)) (hV : volume V ≠ 0) :
    ∃ q ∈ V, ∀ x ∈ U, UniqueShortNull (Matrix.of (P (q, x))) d :=
  ((frequently_ae_mem_iff.mpr hV).and_eventually
    (ae_uniqueShortNull_on_chart hX hd U hU P hP hsub)).exists

#print sig CriticalEmbedding.ThirdBatch03.ae_uniqueShortNull_on_chart
#print axioms CriticalEmbedding.ThirdBatch03.ae_uniqueShortNull_on_chart
end CriticalEmbedding.ThirdBatch03
