import CriticalEmbedding.SignedPencils.P02.AnnihilatorBound
import CriticalEmbedding.SignedPencils.P02.BundleCoverProduct
import CriticalEmbedding.SignedPencils.P02.ProjectiveOddRestriction

/-!
# The integer and odd-sphere obstruction forced by a pencil without a rank drop

The test plane is arbitrary and only its prescribed dimension is used.
Under the no-drop assumption the closed-gap determinants give one
positive integer annihilating the actual sign line. Its restriction to
the manuscript's odd sphere is smaller than the required power of two.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module Set Metric FiniteProjectorBundle
open SignedPencilScratch (pencilTestDim)

/-- Convert the paper's integer to the multiplicities of actual direct
sums. Every determinant in this product is positive in its stated range. -/
theorem gapAnnihilator_toNat_product {n c : ℕ} (hcn : c ≤ n) :
    (gapAnnihilator n c).toNat =
      2^(c-1) * ∏ j : Fin c, (gapDeterminant n j).toNat := by
  have hc (j : Fin c) : ((gapDeterminant n j).toNat : ℤ) = gapDeterminant n j :=
    Int.toNat_of_nonneg (gapDeterminant_pos n j (j.isLt.trans_le hcn)).le
  have he : ((2^(c-1) * ∏ j : Fin c, (gapDeterminant n j).toNat : ℕ) : ℤ) =
      gapAnnihilator n c := by
    push_cast
    simp only [hc]
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => gapDeterminant n j)] <;> rfl
  exact (congrArg Int.toNat he).symm

theorem pencilOddDimension_positive (n c : ℕ) :
    1 ≤ (pencilTestDim c n + 1) / 2 := by
  unfold pencilTestDim
  omega

/-- The numerical contradiction in the same natural multiplicity used
for the direct sum of sign lines on the sphere. -/
theorem oddDivisor_excludes_gapMultiplicity {n c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) :
    let m := (pencilTestDim c n + 1) / 2
    let N := (gapAnnihilator n c).toNat
    0 < N ∧ N < 2^(m-1) ∧ ¬ (2:ℕ)^(m-1) ∣ N := by
  let m := (pencilTestDim c n + 1) / 2
  let N := (gapAnnihilator n c).toNat
  have hN : (N : ℤ) = gapAnnihilator n c := Int.toNat_of_nonneg (gapAnnihilator_pos n c hcn).le
  have hposInt : (0 : ℤ) < (N : ℤ) := by
    rw [hN]
    exact gapAnnihilator_pos n c hcn
  have hpos : 0 < N := by exact_mod_cast hposInt
  have hbound : (N : ℤ) < (2:ℤ)^(m-1) := by
    rw [hN]
    exact gapAnnihilator_lt_torsionPower n c hc hcn
  have hlt : N < (2:ℕ)^(m-1) := by exact_mod_cast hbound
  exact ⟨hpos,hlt,fun hd => hlt.not_ge (Nat.le_of_dvd hpos hd)⟩

section TestPlane

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {n c : ℕ}
  (hc : 1 ≤ c) (hcn : c ≤ n)
  (A : W →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (D : Submodule ℝ W)
  (hD : finrank ℝ D = pencilTestDim c n + 1)
  (hNo : ¬ ∃ v : D, v ≠ 0 ∧ (A (v : W)).rank + c ≤ n)

include hc hcn hD hNo in
/-- Combine exactly the closed pieces supplied by this matrix pencil.
The even power of minus two is handled integrally before any comparison
with the sphere divisor. -/
theorem noDrop_projective_annihilator :
    let V := PencilCoordinates (pencilTestDim c n + 1)
    let X := ProjectiveTestPlane V
    let L := complexSignLineOver (id : X → X) continuous_id
    (gapAnnihilator n c).toNat • (kClass L - 1) = 0 := by
  let V := PencilCoordinates (pencilTestDim c n + 1)
  let X := ProjectiveTestPlane V
  let L := complexSignLineOver (id : X → X) continuous_id
  let ell := kClass L
  let a (j : Fin c) := (gapDeterminant n j).toNat
  obtain ⟨_, Y, hcov, hcl, hloc⟩ := testPlane_local_annihilators hcn A D hD hNo
  have hrestr (j : Fin c) : kRestrict (Y j) (a j • (ell - 1)) = 0 := by
    change kRestrict (Y j) (a j • (kClass L - 1)) = 0
    rw [map_nsmul, map_sub, map_one, kRestrict_kClass]
    exact (hloc j).2.2
  have hprod := finite_closed_cover_product_eq_zero Y (fun j => (hcl j).1) hcov
    (fun j => a j • (ell - 1)) hrestr
  have hP : ((∏ j, a j : ℕ) : KZero X) * (ell - 1)^c = 0 := by
    simpa only [nsmul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_prod] using hprod
  have hsq : ell^2 = 1 := projectiveSign_square (id : X → X) continuous_id
  have hsucc : c-1+1 = c := by omega
  have hP' : ((∏ j, a j : ℕ) : KZero X) * (ell - 1)^(c-1+1) = 0 := by
    rwa [hsucc]
  have hI := positive_line_annihilator ell ((∏ j, a j : ℕ) : KZero X) hsq (c-1) hP'
  change (gapAnnihilator n c).toNat • (ell - 1) = 0
  rw [gapAnnihilator_toNat_product hcn, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact hI

include hc hcn hD hNo in
/-- The output of the geometric and numerical parts of the contradiction
on the exact odd-sphere model of the Toeplitz index calculation. -/
theorem noDrop_oddSphere_obstruction :
    let m := (pencilTestDim c n + 1) / 2
    let H := EuclideanSpace ℂ (Fin m)
    let N := (gapAnnihilator n c).toNat
    1 ≤ m ∧ 0 < N ∧ N < 2^(m-1) ∧ (¬ (2:ℕ)^(m-1) ∣ N) ∧
      N • (kClass (complexTautologicalLine H) -
        kClass (trivial (B := ProjectiveTestPlane H) ℂ)) = 0 := by
  have ht := oddDivisor_excludes_gapMultiplicity hc hcn
  refine ⟨pencilOddDimension_positive n c, ht.1, ht.2.1, ht.2.2, ?_⟩
  exact pencil_annihilator_on_odd_sphere
    (noDrop_projective_annihilator hc hcn A D hD hNo)

include hc hcn hD hNo in
/-- The very same excluded integer occurs as the sign multiplicity of
the continuous invertible sphere symbol. All terms in the inverse and
equivariance identities come from its actual stable bundle isomorphism. -/
theorem noDrop_forces_oddSymbol :
    let m := (pencilTestDim c n + 1) / 2
    let H := EuclideanSpace ℂ (Fin m)
    let N := (gapAnnihilator n c).toNat
    ∃ T : FiniteProjectorBundle.{0,0} (ProjectiveTestPlane H),
    ∃ U V : sphere (0 : H) 1 →
      (((Fin N → ℂ) × T.space) →L[ℂ] ((Fin N → ℂ) × T.space)),
      Continuous U ∧ Continuous V ∧
      (∀ z, (V z).comp (U z) = 1) ∧ (∀ z, (U z).comp (V z) = 1) ∧
      ∀ z a w, U (-z) (-a,w) = U z (a,w) :=
  exists_stableSignSymbol _ (noDrop_oddSphere_obstruction hc hcn A D hD hNo).2.2.2.2

end TestPlane

#print axioms gapAnnihilator_toNat_product
#print axioms noDrop_projective_annihilator
#print axioms noDrop_oddSphere_obstruction
#print axioms noDrop_forces_oddSymbol

end CriticalEmbedding.SignedPencils.P02
