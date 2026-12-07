import CriticalEmbedding.SignedPencils.P02.ExteriorDirectSum
import CriticalEmbedding.SignedPencils.P02.GapExteriorTruncation
import CriticalEmbedding.SignedPencils.P02.ProjectiveSignSquare
import CriticalEmbedding.SignedPencils.P02.ProjectorKRing
import CriticalEmbedding.SignedPencils.P02.AnnihilatorDeterminant

/-!
# The exterior series and the determinant annihilator of the actual gap

The two rank polynomials and their factorization are derived from the
small spectral projections, the continuous complementary isomorphism and
the tautological source decomposition on the same projective parameter.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module PowerSeries FiniteProjectorBundle

universe u

section Series

variable {B : Type u} [TopologicalSpace B]

/-- Coordinate-free degree one, compared on its actual ambient model. -/
def exteriorDegreeOneIso (P : FiniteProjectorBundle.{u,0} B) : Iso (P.exterior 1) P := by
  let e := (exteriorCoordinatesEquiv 1 P.space).symm.trans (exteriorPower.oneEquiv ℂ P.space)
  apply Iso.ofAmbientEquiv e.toContinuousLinearEquiv
  intro b x
  obtain ⟨v,rfl⟩ := (exteriorCoordinatesEquiv 1 P.space).surjective x
  change e (exteriorOperator 1 (P.projection b) (exteriorCoordinatesEquiv 1 P.space v)) =
    P.projection b (e (exteriorCoordinatesEquiv 1 P.space v))
  rw [exteriorOperator_apply]
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (exteriorPower.oneEquiv_naturality (P.projection b).toLinearMap) v

def exteriorSeries (P : FiniteProjectorBundle.{u,0} B) : PowerSeries (KZero.{u,0} B) :=
  mk fun i => kClass (P.exterior i)

@[simp] theorem coeff_exteriorSeries (P : FiniteProjectorBundle.{u,0} B) (q : ℕ) :
    coeff q (exteriorSeries P) = kClass (P.exterior q) := coeff_mk _ _

@[simp] theorem coeff_zero_exteriorSeries (P : FiniteProjectorBundle.{u,0} B) :
    coeff 0 (exteriorSeries P) = 1 :=
  (coeff_exteriorSeries P 0).trans ((kClass_iso (exteriorZeroIso P)).trans kClass_trivial_complex)

@[simp] theorem coeff_one_exteriorSeries (P : FiniteProjectorBundle.{u,0} B) :
    coeff 1 (exteriorSeries P) = kClass P :=
  (coeff_exteriorSeries P 1).trans (kClass_iso (exteriorDegreeOneIso P))

theorem exteriorSeries_iso {P Q : FiniteProjectorBundle.{u,0} B} (e : Iso P Q) :
    exteriorSeries P = exteriorSeries Q := by
  ext q
  exact (coeff_exteriorSeries P q).trans
    ((kClass_iso (e.exterior q)).trans (coeff_exteriorSeries Q q).symm)

theorem exteriorSeries_sum (P Q : FiniteProjectorBundle.{u,0} B) :
    exteriorSeries (P.directSum Q) = exteriorSeries P * exteriorSeries Q := by
  ext q
  rw [coeff_exteriorSeries, kClass_exteriorDirectSum, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      coeff i (exteriorSeries P) * coeff j (exteriorSeries Q)) q]
  simp only [coeff_exteriorSeries, kClass_tensor]
  exact Fin.sum_univ_eq_sum_range
    (fun i : ℕ => kClass (P.exterior i) * kClass (Q.exterior (q-i))) (q+1)

theorem exteriorSeries_of_line (P : FiniteProjectorBundle.{u,0} B)
    (h : ∀ b, finrank ℂ (P.projection b).range ≤ 1) :
    exteriorSeries P = 1 + C (kClass P) * X := by
  ext q
  rcases q with _ | q
  · rw [coeff_zero_exteriorSeries] <;> simp
  rcases q with _ | q
  · rw [coeff_one_exteriorSeries] <;> simp
  · rw [coeff_exteriorSeries, exterior_class_eq_zero P h (by omega)]
    simp [coeff_C_mul, coeff_X]

theorem exteriorSeries_copies (P : FiniteProjectorBundle.{u,0} B) (n : ℕ) :
    exteriorSeries (P.copies n) = exteriorSeries P ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    ext q
    cases q with
    | zero => rw [coeff_zero_exteriorSeries] <;> simp
    | succ q =>
      rw [coeff_exteriorSeries, exterior_class_eq_zero (P.copies 0) (j := 0)
        (by
          intro b
          simp
          apply eq_bot_iff.mpr
          intro x _
          exact @Subsingleton.elim (Fin 0 → P.space) inferInstance x 0) (by omega)]
      simp
  | succ n ih =>
    have e : Iso (P.copies (n+1)) (P.directSum (P.copies n)) :=
      Iso.ofAmbientEquiv (Fin.consEquivL ℂ (fun _ : Fin (n+1) => P.space)).symm (fun _ _ => rfl)
    rw [exteriorSeries_iso e, exteriorSeries_sum, ih, pow_succ']
 
theorem exteriorSeries_trivial_coordinates {F : Type*} [AddCommGroup F] [Module ℝ F]
    {n : ℕ} (hF : finrank ℝ F = n) :
    exteriorSeries (trivial (B := B) (ComplexCoordinates F)) = (1 + X) ^ n := by
  subst n
  let I : FiniteProjectorBundle.{u,0} B := trivial ℂ
  have e : Iso (trivial (B := B) (ComplexCoordinates F)) (I.copies (finrank ℝ F)) :=
    Iso.ofAmbientEquiv (ContinuousLinearEquiv.refl ℂ _) (fun _ _ => rfl)
  have hI (b : B) : finrank ℂ (I.projection b).range ≤ 1 := by
    change finrank ℂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).range ≤ 1
    rw [LinearMap.range_eq_top.mpr Function.surjective_id,finrank_top,Module.finrank_self]
  rw [exteriorSeries_iso e, exteriorSeries_copies, exteriorSeries_of_line I hI]
  change (1 + C (kClass (trivial (B := B) ℂ)) * X) ^ _ = _
  rw [kClass_trivial_complex, map_one, one_mul]

end Series

section Gap

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem projectiveSign_square {B : Type u} [TopologicalSpace B] (t : B → ProjectiveTestPlane V)
    (ht : Continuous t) : kClass (complexSignLineOver t ht) ^ 2 = 1 := by
  rw [pow_two, ← kClass_tensor]
  exact (kClass_iso (signLineSquareIso t ht)).trans kClass_trivial_complex

theorem projectiveGap_exterior_factor {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (A : V →L[ℝ] (E →L[ℝ] F)) (k : Fin n) :
    let t : projectiveCut A k → ProjectiveTestPlane V := Subtype.val
    let ell := kClass (complexSignLineOver t continuous_subtype_val)
    exteriorSeries (leftSmallBundle A hE hF k) =
      exteriorSeries (rightSmallBundle A hE k) * lineRatio ell ^ n := by
  let t : projectiveCut A k → ProjectiveTestPlane V := Subtype.val
  let L := complexSignLineOver t continuous_subtype_val
  let ell := kClass L
  let D : PowerSeries (KZero (projectiveCut A k)) := 1 + C ell * X
  let K := exteriorSeries (rightSmallBundle A hE k)
  let Cj := exteriorSeries (leftSmallBundle A hE hF k)
  let G := exteriorSeries (rightLargeBundle A hE k)
  have hR : K * G = D^n := by
    have h := exteriorSeries_iso (rightGapSplitIso A hE k)
    rw [exteriorSeries_sum] at h
    change K * G = exteriorSeries (tautologicalCoefficientBundle E t continuous_subtype_val) at h
    rw [exteriorSeries_iso (tautologicalMultiplicityIso hE t continuous_subtype_val), exteriorSeries_copies,
      exteriorSeries_of_line L (fun b => (signLineOver_rank t continuous_subtype_val b).le)] at h
    exact h
  have hL : Cj * G = (1 + X)^n := by
    have h := exteriorSeries_iso (leftGapSplitIso A hE hF k)
    rw [exteriorSeries_sum, exteriorSeries_trivial_coordinates hF,
      ← exteriorSeries_iso (projectiveGapComplementIso A hE hF k)] at h
    exact h
  have hcross : Cj * D^n = K * (1 + X)^n := by
    rw [← hR, ← hL]
    ac_rfl
  have hsq : ell^2 = 1 := projectiveSign_square t continuous_subtype_val
  have he : Cj * D^n = (K * lineRatio ell ^ n) * D^n := by
    rw [mul_assoc, lineRatio_pow_mul_denominator ell hsq n]
    exact hcross
  let J := invOfUnit D 1
  have hJ : D^n * J^n = 1 := by
    rw [← mul_pow, show D * J = 1 from mul_invOfUnit _ _ (by simp [D]), one_pow]
  change Cj = K * lineRatio ell ^ n
  calc
    Cj = (Cj * D^n) * J^n := by rw [mul_assoc, hJ, mul_one]
    _ = (K * lineRatio ell ^ n) := by rw [he, mul_assoc, hJ, mul_one]

/-- The determinant integer on the actual positive gap annihilates
the reduced sign line, with no series or cutoff premises. -/
theorem projectiveGap_determinant_annihilator {n : ℕ} (hE : finrank ℝ E = n)
    (hF : finrank ℝ F = n) (A : V →L[ℝ] (E →L[ℝ] F)) (k : Fin n) :
    let t : projectiveCut A k → ProjectiveTestPlane V := Subtype.val
    let ell := kClass (complexSignLineOver t continuous_subtype_val)
    (gapDeterminant n (n-k.val) : KZero (projectiveCut A k)) * (ell - 1) = 0 := by
  let t : projectiveCut A k → ProjectiveTestPlane V := Subtype.val
  apply gapDeterminant_annihilates _ (projectiveSign_square t continuous_subtype_val)
    n (n-k.val) (exteriorSeries (rightSmallBundle A hE k)) (exteriorSeries (leftSmallBundle A hE hF k))
  · exact projectiveGap_exterior_factor hE hF A k
  · intro q hq
    rw [coeff_exteriorSeries]
    exact (projectiveGap_exterior_truncation hE hF A k hq).1
  · intro q hq
    rw [coeff_exteriorSeries]
    exact (projectiveGap_exterior_truncation hE hF A k hq).2
  · exact coeff_zero_exteriorSeries _

end Gap

#print axioms exteriorSeries_sum
#print axioms projectiveGap_exterior_factor
#print axioms projectiveGap_determinant_annihilator

end CriticalEmbedding.SignedPencils.P02
