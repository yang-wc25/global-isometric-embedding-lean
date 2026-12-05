module

public import CriticalEmbedding.NewBatch04.SphereAntipodalPullback
public import CriticalEmbedding.NewBatch04.SphereHardyUnitary
public import CriticalEmbedding.NewBatch04.HardyDegreeInvolution

/-! The restriction of antipodal pullback equals the normalized Hardy degree sign. -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

private theorem monomial_neg (a : HardyIndex m) (x : EuclideanSpace ℂ (Fin m)) :
    complexMonomial a (-x) = (-1 : ℂ) ^ degree a * complexMonomial a x := by
  have h : coordinateRotation (fun _ : Fin m => (-1 : Circle)) x = -x := by
    apply PiLp.ext
    intro i
    change ((-1 : Circle) : ℂ) * x i = -(x i)
    simp
  rw [← h, complexMonomial_rotate]
  simp only [Circle.coe_neg, Circle.coe_one, Finset.prod_pow_eq_pow_sum, degree]

private theorem pullback_monomial (hm : 0 < m) (α : Fin m →₀ ℕ) (c : ℂ) :
    sphereAntipodalLp hm (spherePolynomialLp hm (MvPolynomial.monomial α c)) =
      (-1 : ℂ) ^ degree (hardyExponentEquiv m α) • spherePolynomialLp hm (MvPolynomial.monomial α c) := by
  let p := MvPolynomial.monomial α c
  let s := (-1 : ℂ) ^ degree (hardyExponentEquiv m α)
  apply Lp.ext
  filter_upwards [sphereAntipodalLp_coeFn hm (spherePolynomialLp hm p),
    (sphereNeg_measurePreserving hm).quasiMeasurePreserving.ae_eq_comp (spherePolynomialLp_coeFn hm p),
    spherePolynomialLp_coeFn hm p, Lp.coeFn_smul s (spherePolynomialLp hm p)] with u hR hneg hpos hs
  calc
    _ = spherePolynomialLp hm p (-u) := hR
    _ = spherePolynomialContinuous m p (-u) := hneg
    _ = s * spherePolynomialContinuous m p u := by
      dsimp only [p]
      rw [spherePolynomialContinuous_monomial, spherePolynomialContinuous_monomial, coe_neg_sphere, monomial_neg]
      dsimp only [s]
      ac_rfl
    _ = s * spherePolynomialLp hm p u := congrArg (s * ·) hpos.symm
    _ = _ := hs.symm

private theorem antipodal_inverse_coefficients (hm : 0 < m) (x : HardySpace m) :
    sphereAntipodalLp hm ((sphereHardyCoefficientUnitary hm).symm x).val =
      ((sphereHardyCoefficientUnitary hm).symm (hardyDegreeInvolution m x)).val := by
  let U := sphereHardyCoefficientUnitary hm
  let incl := (sphereHardySubmodule hm).subtypeL
  let L := (sphereAntipodalLp hm).toContinuousLinearMap.comp (incl.comp U.symm.toLinearIsometry.toContinuousLinearMap)
  let R := (incl.comp U.symm.toLinearIsometry.toContinuousLinearMap).comp (hardyDegreeInvolution m)
  have h : L = R := by
    apply lp.ext_continuousLinearMap (by norm_num)
    intro a
    apply ContinuousLinearMap.ext
    intro z
    let α := (hardyExponentEquiv m).symm a
    let c := z / (hardyMonomialNorm a : ℂ)
    let p := MvPolynomial.monomial α c
    let s := (-1 : ℂ) ^ degree a
    have hp : polynomialHardy m p = lp.single 2 a z := polynomialHardy_single a z
    have hinv : U.symm (lp.single 2 a z) = sphereHardyPolynomialMap hm p := by
      rw [← hp]
      exact sphereHardyCoefficientUnitary_symm_polynomial hm p
    have hτ : hardyDegreeInvolution m (lp.single 2 a z) = s • lp.single 2 a z := by
      rw [hardyDegreeInvolution_single]
      exact lp.single_smul (E := fun _ : HardyIndex m => ℂ) 2 a s z
    change sphereAntipodalLp hm (U.symm (lp.single 2 a z)).val =
      (U.symm (hardyDegreeInvolution m (lp.single 2 a z))).val
    rw [hτ, map_smul, hinv]
    change sphereAntipodalLp hm (spherePolynomialLp hm p) = s • spherePolynomialLp hm p
    have he : hardyExponentEquiv m α = a := (hardyExponentEquiv m).apply_symm_apply a
    simpa only [he] using pullback_monomial hm α c
  exact congrArg (fun B : HardySpace m →L[ℂ] Lp ℂ 2 (complexSphereProbability hm) => B x) h

theorem sphereAntipodalLp_mem (hm : 0 < m) (v : SphereHardySpace hm) :
    sphereAntipodalLp hm v.val ∈ sphereHardySubmodule hm := by
  have h := antipodal_inverse_coefficients hm (sphereHardyCoefficientUnitary hm v)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  rw [h]
  exact Subtype.property _

/-- The complex-linear isometry induced by the actual pullback on the closed Hardy space. -/
def sphereHardyAntipodal (hm : 0 < m) : SphereHardySpace hm →ₗᵢ[ℂ] SphereHardySpace hm where
  toFun v := ⟨sphereAntipodalLp hm v.val, sphereAntipodalLp_mem hm v⟩
  map_add' v w := Subtype.ext (map_add (sphereAntipodalLp hm) v.val w.val)
  map_smul' c v := Subtype.ext (map_smul (sphereAntipodalLp hm) c v.val)
  norm_map' v := (sphereAntipodalLp hm).norm_map v.val

theorem sphereHardyAntipodal_intertwines (hm : 0 < m) (v : SphereHardySpace hm) :
    sphereHardyCoefficientUnitary hm (sphereHardyAntipodal hm v) =
      hardyDegreeInvolution m (sphereHardyCoefficientUnitary hm v) := by
  apply (sphereHardyCoefficientUnitary hm).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply Subtype.ext
  have h := antipodal_inverse_coefficients hm (sphereHardyCoefficientUnitary hm v)
  change sphereAntipodalLp hm v.val = _
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h

end CriticalEmbedding.NewBatch04
