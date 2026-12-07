import CriticalEmbedding.SignedPencils.P02.HardyCompactCommutator

/-! # Comparing a normalized Koszul edge with the actual Hardy shift

Contraction from a nonempty face of size `q` has the radial correction
`sqrt((m+k)/(q+k))` in holomorphic degree `k`. Its difference from one
is the eigenvalue of a compact operator on the true Hardy monomial basis.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

private def polynomialDegree {m : ℕ} (a : Fin m → ℕ) : ℝ := ∑ i, (a i : ℝ)

private theorem polynomialDegree_nonneg {m : ℕ} (a : Fin m → ℕ) : 0 ≤ polynomialDegree a :=
  Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

def koszulRadialWeight {m : ℕ} (q : ℕ) (a : Fin m → ℕ) : ℝ :=
  Real.sqrt (((m : ℝ) + polynomialDegree a) / ((q : ℝ) + polynomialDegree a))

private def radialDifference {m : ℕ} (q : ℕ) (a : Fin m → ℕ) : ℝ := (koszulRadialWeight q a - 1) / m

private theorem radialDifference_bounds {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) (a : Fin m → ℕ) :
    0 ≤ radialDifference q a ∧ radialDifference q a ≤ 1 / (1 + polynomialDegree a) := by
  let k := polynomialDegree a
  let w := koszulRadialWeight q a
  have hk : 0 ≤ k := polynomialDegree_nonneg a
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hq.trans_le hqm
  have hmq : (q : ℝ) ≤ m := by exact_mod_cast hqm
  have hd : 0 < (q : ℝ) + k := by linarith
  have hnum : 0 ≤ (m : ℝ) + k := by linarith
  have hs : w^2 * (q+k) = m+k := by
    rw [show w^2 = ((m : ℝ)+k)/(q+k) from Real.sq_sqrt (div_nonneg hnum hd.le),
      div_mul_cancel₀ _ hd.ne']
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw : 1 ≤ w := by
    have hsq : 1 ≤ w^2 := by
      by_contra! hbad
      have he := mul_lt_mul_of_pos_right hbad hd
      rw [hs,one_mul] at he
      linarith
    nlinarith
  have hprod : (w-1) * (1+k) ≤ m := calc
    _ ≤ (w-1) * (q+k) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hw)
    _ ≤ (w-1) * (q+k) * (w+1) := le_mul_of_one_le_right (mul_nonneg (sub_nonneg.mpr hw) hd.le) (by linarith)
    _ = m-q := by linear_combination hs
    _ ≤ m := by linarith
  change 0 ≤ (w-1)/(m : ℝ) ∧ (w-1)/(m : ℝ) ≤ 1/(1+k)
  refine ⟨div_nonneg (sub_nonneg.mpr hw) hm'.le, (div_le_div_iff₀ hm' (by linarith)).mpr ?_⟩
  simpa only [one_mul] using hprod

private theorem radialDifference_bound {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) (a : Fin m → ℕ) :
    |radialDifference q a| ≤ 1 := by
  obtain ⟨hn,hu⟩ := radialDifference_bounds hq hqm a
  rw [abs_of_nonneg hn]
  apply hu.trans
  apply (div_le_iff₀ (show 0 < 1 + polynomialDegree a by linarith [polynomialDegree_nonneg a])).mpr
  linarith [polynomialDegree_nonneg a]

private theorem radialDifference_finite {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m)
    (δ : ℝ) (hδ : 0 < δ) : {a : Fin m → ℕ | δ ≤ |radialDifference q a|}.Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  let box (u : Fin m → Fin (n+1)) : Fin m → ℕ := fun i => (u i).val
  apply (Set.finite_range box).subset
  intro a ha
  obtain ⟨h0,hu⟩ := radialDifference_bounds hq hqm a
  change δ ≤ |radialDifference q a| at ha
  rw [abs_of_nonneg h0] at ha
  have hk : 1 + polynomialDegree a ≤ 1 / δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (by linarith [polynomialDegree_nonneg a])).mp (ha.trans hu)
  have hbound (i : Fin m) : a i < n := by
    have hi : (a i : ℝ) ≤ polynomialDegree a :=
      Finset.single_le_sum (fun j _ => Nat.cast_nonneg (a j)) (Finset.mem_univ i)
    exact_mod_cast (show (a i : ℝ) < (n : ℝ) by linarith)
  exact ⟨fun i => ⟨a i,Nat.lt_succ_of_lt (hbound i)⟩,rfl⟩

def hardyKoszulRadialCorrection {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) :
    sphereHardySpace m →L[ℂ] sphereHardySpace m :=
  (m : ℂ) • hilbertDiagonal (hardyMonomialBasis (hq.trans_le hqm)) (radialDifference q)
    (radialDifference_bound hq hqm)

theorem hardyKoszulRadialCorrection_compact {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) :
    IsCompactOperator (hardyKoszulRadialCorrection hq hqm) :=
  (hilbertDiagonal_compact _ _ _ (radialDifference_finite hq hqm)).smul (m : ℂ)

theorem hardyKoszulRadialCorrection_basis {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) (a : Fin m → ℕ) :
    hardyKoszulRadialCorrection hq hqm (hardyMonomialBasis (hq.trans_le hqm) a) =
      ((koszulRadialWeight q a : ℂ) - 1) • hardyMonomialBasis (hq.trans_le hqm) a := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (hq.trans_le hqm).ne'
  have hcancel (z : ℂ) : (m : ℂ) * (z / m) = z := by field_simp [hm]
  simp [hardyKoszulRadialCorrection,hilbertDiagonal_basis,radialDifference,smul_smul,hcancel,hm]

def normalizedHardyKoszulEdge {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) (j : Fin m) :
    sphereHardySpace m →L[ℂ] sphereHardySpace m :=
  hardyCoordinateShift j + (hardyCoordinateShift j).comp (hardyKoszulRadialCorrection hq hqm)

theorem normalizedHardyKoszulEdge_compact_sub {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) (j : Fin m) :
    IsCompactOperator (normalizedHardyKoszulEdge hq hqm j - hardyCoordinateShift j) := by
  have he : normalizedHardyKoszulEdge hq hqm j - hardyCoordinateShift j =
      (hardyCoordinateShift j).comp (hardyKoszulRadialCorrection hq hqm) := by
    apply ContinuousLinearMap.ext
    intro x
    change hardyCoordinateShift j x + hardyCoordinateShift j (hardyKoszulRadialCorrection hq hqm x) -
      hardyCoordinateShift j x = hardyCoordinateShift j (hardyKoszulRadialCorrection hq hqm x)
    exact add_sub_cancel_left _ _
  rw [he]
  exact (hardyKoszulRadialCorrection_compact hq hqm).clm_comp (hardyCoordinateShift j)

theorem normalizedHardyKoszulEdge_basis {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) (j : Fin m) (a : Fin m → ℕ) :
    normalizedHardyKoszulEdge hq hqm j (hardyMonomialBasis (hq.trans_le hqm) a) =
      (Real.sqrt ((a j + 1 : ℝ) / ((q : ℝ) + polynomialDegree a)) : ℂ) •
        hardyMonomialBasis (hq.trans_le hqm) (monomialUnitIndex j+a) := by
  let k := polynomialDegree a
  have hd : 0 < (m : ℝ) + k := add_pos_of_pos_of_nonneg (by exact_mod_cast hq.trans_le hqm)
    (polynomialDegree_nonneg a)
  have hqk : 0 < (q : ℝ) + k := add_pos_of_pos_of_nonneg (by exact_mod_cast hq) (polynomialDegree_nonneg a)
  have hnum : 0 ≤ (a j + 1 : ℝ) := by positivity
  have hprod : koszulRadialWeight q a * Real.sqrt ((a j + 1 : ℝ) / (m+k)) =
      Real.sqrt ((a j + 1 : ℝ) / (q+k)) := by
    rw [koszulRadialWeight,← Real.sqrt_mul (div_nonneg hd.le hqk.le)]
    congr 1
    change ((m : ℝ)+k)/(q+k) * ((a j + 1 : ℝ)/(m+k)) = _
    field_simp [hd.ne',hqk.ne'] <;> ring
  let b := hardyMonomialBasis (hq.trans_le hqm)
  let v := b (monomialUnitIndex j+a)
  let c : ℂ := Real.sqrt ((a j + 1 : ℝ) / (m+k))
  have hS : hardyCoordinateShift j (b a) = c • v := coordinateShift_basis_explicit _ _ _
  change (hardyCoordinateShift j (b a) + hardyCoordinateShift j (hardyKoszulRadialCorrection hq hqm (b a))) = _
  rw [hardyKoszulRadialCorrection_basis,map_smul,hS,smul_smul,← add_smul]
  apply congrArg (fun scalar : ℂ => scalar • v)
  calc
    c + ((koszulRadialWeight q a : ℂ) - 1) * c = (koszulRadialWeight q a : ℂ) * c := by ring
    _ = _ := by simpa only [c, k, Complex.ofReal_mul] using congrArg Complex.ofReal hprod

end CriticalEmbedding.SignedPencils.P02
