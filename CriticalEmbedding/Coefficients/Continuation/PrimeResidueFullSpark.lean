module

public import CriticalEmbedding.Coefficients.Continuation.FiniteResidueCRT
public import CriticalEmbedding.Coefficients.Continuation.FullSparkDensity

/-! Joint prime congruences and full spark in a prescribed open set of
normalized real row arrays, manuscript lines 1140–1148. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set

/-- One integer matrix meets all specified prime residues, has every named
maximal minor nonzero, and falls in the given real open set after dividing the
whole matrix by one sufficiently large positive integer. -/
theorem primeResidueFullSparkInOpen {J : Type*} [Fintype J] {p : ℕ}
    (S : Finset ℕ) (hprime : ∀ m ∈ S, m.Prime)
    (residue : (m : S) → Matrix J (Fin p) (ZMod m.val))
    (V : Set (Matrix J (Fin p) ℝ)) (hV : IsOpen V) (hVne : V.Nonempty) (Nmin : ℕ) :
    ∃ N > Nmin, ∃ A : Matrix J (Fin p) ℤ,
      (∀ (m : S) i j, (A i j : ZMod m.val) = residue m i j) ∧
      (fun i j => (A i j : ℝ) / N) ∈ V ∧
      ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0 := by
  classical
  let good := {A : Matrix J (Fin p) ℝ | ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0}
  obtain ⟨hgopen, hgdense⟩ : IsOpen good ∧ Dense good := fullSparkRowsOpenDense
  obtain ⟨M, hMV, hM⟩ := hgdense.inter_open_nonempty V hV hVne
  let unpack (w : J × Fin p → ℝ) : Matrix J (Fin p) ℝ := fun i j => w (i, j)
  have hc : Continuous unpack := continuous_matrix fun i j => continuous_apply (i, j)
  let v : J × Fin p → ℝ := fun ij => M ij.1 ij.2
  have hcone (t : ℝ) (ht : 0 < t) (w : J × Fin p → ℝ) (hw : w ∈ unpack ⁻¹' good) :
      t • w ∈ unpack ⁻¹' good := by
    intro e
    change (t • (unpack w).submatrix e id).det ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ht.ne') (hw e)
  obtain ⟨N, hN, a, ha, hscaled, hspark⟩ := finitePrimeResiduesInOpenCone S hprime
    (fun m ij => residue m ij.1 ij.2) v (unpack ⁻¹' good) (unpack ⁻¹' V)
    (hgopen.preimage hc) hM (hV.preimage hc) hMV hcone Nmin
  let A : Matrix J (Fin p) ℤ := fun i j => a (i, j)
  refine ⟨N, hN, A, fun m i j => ha m (i, j), hscaled, ?_⟩
  intro e
  have hreal : ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0 := hspark e
  intro hz
  apply hreal
  rw [← Int.cast_det, hz, Int.cast_zero]

#print axioms primeResidueFullSparkInOpen

end CriticalEmbedding.Coefficients.Continuation
