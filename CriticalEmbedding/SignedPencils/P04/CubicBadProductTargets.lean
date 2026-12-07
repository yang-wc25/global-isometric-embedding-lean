import CriticalEmbedding.SignedPencils.P04.CubicBadRankCharts

/-! # Independent coordinates and bad product charts for the physical cubic

An alternating matrix is read in its strict triangular entries. A nonzero
coefficient of the three alternating forms is the projective pivot. The
other two coefficients and the other two full alternating matrices are
free, and the rank-two combination supplies the remaining matrix.
-/
noncomputable section
open Module Matrix CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff Matrix.Norms.Elementwise BigOperators

namespace CriticalEmbedding.SignedPencils.P04

abbrev CubicAlternatingCoordinates := (j : Fin 96) → Fin j.val → ℝ
abbrev CubicSymmetricCoordinates := (j : Fin 96) → Fin (j.val+1) → ℝ
abbrev CubicStructuredTarget := CubicSymmetricCoordinates × (Fin 3 → CubicAlternatingCoordinates)

def alternatingCubicEntries (M : CubicRankMatrix) : CubicAlternatingCoordinates :=
  fun j k => M ⟨k.val,k.isLt.trans j.isLt⟩ j

def symmetricCubicEntries (M : CubicRankMatrix) : CubicSymmetricCoordinates :=
  fun j k => M ⟨k.val,lt_of_lt_of_le k.isLt j.isLt⟩ j

theorem cubicAlternatingCoordinates_dimension : finrank ℝ CubicAlternatingCoordinates = 4560 := by
  calc
    _ = ∑ j : Fin 96, j.val := by simp [CubicAlternatingCoordinates,Module.finrank_pi_fintype]
    _ = 4560 := by rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => k) 96]; decide

theorem cubicSymmetricCoordinates_dimension : finrank ℝ CubicSymmetricCoordinates = 4656 := by
  calc
    _ = ∑ j : Fin 96, (j.val+1) := by simp [CubicSymmetricCoordinates,Module.finrank_pi_fintype]
    _ = 4656 := by rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => k+1) 96]; decide

abbrev CubicCombinationParameters :=
  (Fin 2 → ℝ) × (Fin 2 → CubicAlternatingCoordinates) × CubicPairParameters

def cubicCombinationChart (i : Fin 3) (e : CubicPairPivot) (w : CubicCombinationParameters) :
    Fin 3 → CubicAlternatingCoordinates :=
  i.insertNth (alternatingCubicEntries (cubicAlternatingRankChart e w.2.2) - ∑ k : Fin 2, w.1 k • w.2.1 k) w.2.1

theorem cubicCombinationChart_covers (A : Fin 3 → CubicRankMatrix) (hA : ∀ i, (A i).transpose = -(A i))
    (c : Fin 3 → ℝ) (hc : c ≠ 0) (hr : (∑ i, c i • A i).rank ≤ 2) :
    ∃ i : Fin 3, ∃ e : CubicPairPivot, ∃ w : CubicCombinationParameters,
      cubicCombinationChart i e w = fun k => alternatingCubicEntries (A k) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by simpa only [Ne,funext_iff,Pi.zero_apply,not_forall] using hc
  let M := ∑ k, c k • A k
  have hm : M.transpose = -M := by
    ext a b
    change (∑ k, c k • A k) b a = - ((∑ k, c k • A k) a b)
    have h (k) : A k b a = -(A k a b) := congrFun (congrFun (hA k) a) b
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,h,mul_neg,Finset.sum_neg_distrib]
  obtain ⟨e,p,he⟩ := cubicAlternatingRankChart_covers M hm hr
  let v := fun k => (c i)⁻¹ * c (i.succAbove k)
  let z := fun k => alternatingCubicEntries (A (i.succAbove k))
  let p' : CubicPairParameters := ((c i)⁻¹*p.1,p.2)
  have hp' (a b : Fin 96) : cubicAlternatingRankChart e p' a b = (c i)⁻¹ * M a b := by
    rw [← he]
    change ((c i)⁻¹ * p.1) * _ = (c i)⁻¹ * (p.1 * _)
    ring
  refine ⟨i,e,(v,z,p'),?_⟩
  apply Fin.insertNth_eq_iff.mpr
  refine ⟨?_,rfl⟩
  funext b k
  let a : Fin 96 := ⟨k.val,k.isLt.trans b.isLt⟩
  change cubicAlternatingRankChart e p' a b - (∑ t : Fin 2, v t • z t) b k = A i a b
  have hM : M a b = c i * A i a b + ∑ t : Fin 2, c (i.succAbove t) * A (i.succAbove t) a b := by
    unfold M
    rw [Fin.sum_univ_succAbove (fun s => c s • A s) i]
    simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [hp',hM]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (c i)⁻¹ * (c i * A i a b + ∑ t : Fin 2, c (i.succAbove t) * A (i.succAbove t) a b) -
    ∑ t : Fin 2, ((c i)⁻¹ * c (i.succAbove t)) * A (i.succAbove t) a b = A i a b
  rw [mul_add,← mul_assoc,inv_mul_cancel₀ hi,one_mul,Finset.mul_sum]
  simp only [mul_assoc]
  abel

theorem cubicCombinationChart_smooth (i : Fin 3) (e : CubicPairPivot) :
    ContDiff ℝ ∞ (cubicCombinationChart i e) := by
  apply contDiff_pi.mpr
  intro s
  refine Fin.succAboveCases i ?_ (fun t => ?_) s
  · apply contDiff_pi.mpr
    intro b
    apply contDiff_pi.mpr
    intro k
    let a : Fin 96 := ⟨k.val,k.isLt.trans b.isLt⟩
    have h (w : CubicCombinationParameters) : cubicCombinationChart i e w i b k =
        cubicAlternatingRankChart e w.2.2 a b - ∑ t : Fin 2, w.1 t * w.2.1 t b k := by
      simp [cubicCombinationChart,alternatingCubicEntries,Finset.sum_apply,a]
    simp only [h]
    exact ((contDiff_pi.mp (contDiff_pi.mp (cubicAlternatingRankChart_smooth e) a) b).comp contDiff_snd.snd).sub
      (ContDiff.sum fun t _ =>
        ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) t).comp contDiff_fst).mul
          ((contDiff_apply ℝ (fun _ : Fin b.val => ℝ) k).comp
            ((contDiff_apply ℝ (fun j : Fin 96 => Fin j.val → ℝ) b).comp
              ((contDiff_apply ℝ (fun _ : Fin 2 => CubicAlternatingCoordinates) t).comp contDiff_snd.fst))))
  · simp only [cubicCombinationChart,Fin.insertNth_apply_succAbove]
    exact (contDiff_apply ℝ (fun _ : Fin 2 => CubicAlternatingCoordinates) t).comp contDiff_snd.fst

theorem cubicCombinationChart_codimension :
    finrank ℝ CubicCombinationParameters + 4369 = finrank ℝ (Fin 3 → CubicAlternatingCoordinates) := by
  have coords (n : ℕ) : finrank ℝ (Fin n → CubicAlternatingCoordinates) = n * 4560 := by
    rw [Module.finrank_pi_fintype]
    change (∑ _i : Fin n, finrank ℝ CubicAlternatingCoordinates) = n * 4560
    simp only [cubicAlternatingCoordinates_dimension,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have hsrc : finrank ℝ CubicCombinationParameters =
      finrank ℝ (Fin 2 → ℝ) + (finrank ℝ (Fin 2 → CubicAlternatingCoordinates) + finrank ℝ CubicPairParameters) := by
    change finrank ℝ ((Fin 2 → ℝ) × ((Fin 2 → CubicAlternatingCoordinates) × CubicPairParameters)) = _
    calc
      _ = finrank ℝ (Fin 2 → ℝ) + finrank ℝ ((Fin 2 → CubicAlternatingCoordinates) × CubicPairParameters) := by rw [Module.finrank_prod]
      _ = _ := congrArg (finrank ℝ (Fin 2 → ℝ) + ·) (by rw [Module.finrank_prod])
  rw [hsrc,coords,coords,Module.finrank_fin_fun,cubicAlternatingRankChart_dimension] <;> norm_num

/-- The unused three alternating matrices are the free factors in the
symmetric failure, and the unused symmetric matrix is the free factor in
the projective-combination failure. -/
def cubicSymmetricFailureTarget {r : ℕ} (e : (Fin r ⊕ Fin (96-r)) ≃ Fin 96)
    (i : Sym2 (Fin r)) (w : (ℝ × StressRankParameters i (96-r)) × (Fin 3 → CubicAlternatingCoordinates)) :
    CubicStructuredTarget := (symmetricCubicEntries (cubicSymmetricRankChart e i w.1),w.2)

def cubicCombinationFailureTarget (i : Fin 3) (e : CubicPairPivot)
    (w : CubicSymmetricCoordinates × CubicCombinationParameters) : CubicStructuredTarget :=
  (w.1,cubicCombinationChart i e w.2)

theorem cubicSymmetricFailureTarget_codimension {r : ℕ} (hr : r ≤ 8) (i : Sym2 (Fin r)) :
    finrank ℝ ((ℝ × StressRankParameters i (96-r)) × (Fin 3 → CubicAlternatingCoordinates)) + 3916 ≤
      finrank ℝ CubicStructuredTarget := by
  have h := cubicSymmetricRankChart_dimension hr i
  change _ ≤ finrank ℝ (CubicSymmetricCoordinates × (Fin 3 → CubicAlternatingCoordinates))
  simp only [Module.finrank_prod,cubicSymmetricCoordinates_dimension] at h ⊢
  omega

theorem cubicCombinationFailureTarget_codimension :
    finrank ℝ (CubicSymmetricCoordinates × CubicCombinationParameters) + 4369 = finrank ℝ CubicStructuredTarget := by
  change _ = finrank ℝ (CubicSymmetricCoordinates × (Fin 3 → CubicAlternatingCoordinates))
  calc
    _ = (finrank ℝ CubicSymmetricCoordinates + finrank ℝ CubicCombinationParameters) + 4369 :=
      congrArg (· + 4369) (by rw [Module.finrank_prod])
    _ = finrank ℝ CubicSymmetricCoordinates + finrank ℝ (Fin 3 → CubicAlternatingCoordinates) := by
      rw [Nat.add_assoc,cubicCombinationChart_codimension]
    _ = _ := by symm; rw [Module.finrank_prod]

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.cubicCombinationChart_covers
#print axioms CriticalEmbedding.SignedPencils.P04.cubicCombinationChart_codimension
