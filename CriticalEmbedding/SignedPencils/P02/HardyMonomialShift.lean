import CriticalEmbedding.SignedPencils.P02.HardySphereSymmetry
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The genuine Hardy monomial basis and its coordinate shifts

The coordinate polynomials are exactly the linear span of the monomials.
Every monomial is nonzero in surface `L²`, since all coordinates are
nonzero at a common point and the surface measure is positive on opens.
Normalizing gives a Hilbert basis. On that basis multiplication by the
coordinate has weight equal to the ratio of the two actual monomial norms.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Metric MeasureTheory Set Submodule

abbrev hardySurfaceMeasure (m : ℕ) : Measure (HardySphere m) :=
  (Measure.addHaar : Measure (EuclideanSpace ℂ (Fin m))).toSphere

def monomialUnitIndex {m : ℕ} (j i : Fin m) : ℕ := if i = j then 1 else 0

theorem sphereMonomial_unitIndex {m : ℕ} (j : Fin m) :
    sphereMonomial (monomialUnitIndex j) = hardySphereCoordinate m j := by
  unfold sphereMonomial
  rw [Finset.prod_eq_single j]
  · simp [monomialUnitIndex]
  · intro i _ hi
    simp [monomialUnitIndex,hi]
  · simp

theorem sphereMonomial_add {m : ℕ} (a b : Fin m → ℕ) :
    sphereMonomial (a+b) = sphereMonomial a * sphereMonomial b := by
  simp [sphereMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem spherePolynomial_span (m : ℕ) :
    (sphereHolomorphicPolynomials m).toSubmodule =
      span ℂ (range (sphereMonomial (m := m))) := by
  apply le_antisymm
  · rw [sphereHolomorphicPolynomials, Algebra.adjoin_eq_span]
    apply span_mono
    intro f hf
    induction hf using Submonoid.closure_induction with
    | mem f h =>
      obtain ⟨j,rfl⟩ := h
      exact ⟨_, sphereMonomial_unitIndex j⟩
    | one => exact ⟨0, by simp [sphereMonomial]⟩
    | mul f g _ _ hf hg =>
      obtain ⟨a,rfl⟩ := hf
      obtain ⟨b,rfl⟩ := hg
      exact ⟨_, sphereMonomial_add a b⟩
  · apply span_le.mpr
    rintro f ⟨a,rfl⟩
    exact sphereMonomial_mem_polynomials a

def hardyMonomial {m : ℕ} (a : Fin m → ℕ) : sphereHardySpace m :=
  ⟨ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ (sphereMonomial a),
    Submodule.le_topologicalClosure _ ⟨sphereMonomial a, sphereMonomial_mem_polynomials a, rfl⟩⟩

theorem hardyMonomial_total (m : ℕ) :
    ⊤ ≤ (span ℂ (range (hardyMonomial (m := m)))).topologicalClosure := by
  let V := span ℂ (range (hardyMonomial (m := m)))
  let L := (ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ :
    C(HardySphere m, ℂ) →L[ℂ] Lp ℂ 2 (hardySurfaceMeasure m)).toLinearMap
  have hV : V.map (sphereHardySpace m).subtype = (sphereHolomorphicPolynomials m).toSubmodule.map L := by
    dsimp only [V]
    rw [spherePolynomial_span, Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] <;> rfl
  intro x _
  apply closure_subtype.mpr
  change x.val ∈ closure ((V.map (sphereHardySpace m).subtype : Submodule _ _) : Set _)
  rw [hV]
  exact x.property

theorem hardyMonomial_ne_zero {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) :
    hardyMonomial a ≠ 0 := by
  let v : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun _ => (1 : ℂ))
  have hv : v ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg (fun w : EuclideanSpace ℂ (Fin m) => w ⟨0,hm⟩) h : (1:ℂ) = 0)
  let z : HardySphere m := ⟨‖v‖⁻¹ • v, by simp [mem_sphere_zero_iff_norm, norm_smul, hv]⟩
  have hz (j : Fin m) : z.val j ≠ 0 := by
    change ‖v‖⁻¹ • (1 : ℂ) ≠ 0
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv)) one_ne_zero
  have hf : sphereMonomial a ≠ 0 := by
    intro h
    have he := congrArg (fun f : C(HardySphere m, ℂ) => f z) h
    simp only [sphereMonomial, ContinuousMap.prod_apply, ContinuousMap.pow_apply] at he
    exact (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero (a j) (hz j))) he
  intro h
  have hL := congrArg Subtype.val h
  change ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ (sphereMonomial a) = 0 at hL
  rw [← map_zero (ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ)] at hL
  exact hf ((ContinuousMap.toLp_injective (hardySurfaceMeasure m)) hL)

def normalizedHardyMonomial {m : ℕ} (a : Fin m → ℕ) : sphereHardySpace m :=
  ((‖hardyMonomial a‖ : ℂ)⁻¹) • hardyMonomial a

theorem normalizedHardyMonomial_orthonormal {m : ℕ} (hm : 0 < m) :
    Orthonormal ℂ (normalizedHardyMonomial (m := m)) := by
  constructor
  · intro a
    simp [normalizedHardyMonomial, norm_smul, hardyMonomial_ne_zero hm]
  · intro a b hab
    change inner ℂ (((‖hardyMonomial a‖ : ℂ)⁻¹) • hardyMonomial a)
      (((‖hardyMonomial b‖ : ℂ)⁻¹) • hardyMonomial b) = 0
    let c : (Fin m → ℕ) → ℂ := fun p => (‖hardyMonomial p‖ : ℂ)⁻¹
    have hbase : inner ℂ (hardyMonomial a) (hardyMonomial b) = 0 := sphereMonomial_orthogonal hab
    calc
      _ = (starRingEnd ℂ) (c a) * inner ℂ (hardyMonomial a) (c b • hardyMonomial b) :=
        inner_smul_left (𝕜 := ℂ) (hardyMonomial a) (c b • hardyMonomial b) (c a)
      _ = 0 := by
        rw [inner_smul_right (𝕜 := ℂ) (hardyMonomial a) (hardyMonomial b) (c b),
          hbase,mul_zero,mul_zero]

theorem normalizedHardyMonomial_total {m : ℕ} (hm : 0 < m) :
    ⊤ ≤ (span ℂ (range (normalizedHardyMonomial (m := m)))).topologicalClosure := by
  apply (hardyMonomial_total m).trans
  apply Submodule.topologicalClosure_mono
  apply span_le.mpr
  rintro _ ⟨a,rfl⟩
  have h := (span ℂ (range (normalizedHardyMonomial (m := m)))).smul_mem
    (‖hardyMonomial a‖ : ℂ) (subset_span (mem_range_self a))
  simpa [normalizedHardyMonomial, smul_smul, hardyMonomial_ne_zero hm] using h

def hardyMonomialBasis {m : ℕ} (hm : 0 < m) :
    HilbertBasis (Fin m → ℕ) ℂ (sphereHardySpace m) :=
  HilbertBasis.mk (normalizedHardyMonomial_orthonormal hm) (normalizedHardyMonomial_total hm)

theorem coordinateShift_monomial {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    hardyToeplitz (hardySurfaceMeasure m) (sphereHolomorphicPolynomials m)
      (hardySphereCoordinate m j) (hardyMonomial a) = hardyMonomial (monomialUnitIndex j + a) := by
  apply Subtype.ext
  have hcoord : hardySphereCoordinate m j ∈ sphereHolomorphicPolynomials m :=
    Algebra.subset_adjoin (show hardySphereCoordinate m j ∈ Set.range (hardySphereCoordinate m) from ⟨j,rfl⟩)
  calc
    _ = lTwoMultiplier (hardySurfaceMeasure m) (hardySphereCoordinate m j)
        (ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ (sphereMonomial a)) :=
      hardyToeplitz_polynomial (hardySurfaceMeasure m) (sphereHolomorphicPolynomials m) hcoord (hardyMonomial a)
    _ = ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ (hardySphereCoordinate m j * sphereMonomial a) :=
      lTwoMultiplier_continuous_function _ _ _
    _ = _ := by
      change _ = ContinuousMap.toLp 2 _ ℂ (sphereMonomial (monomialUnitIndex j+a))
      rw [sphereMonomial_add,sphereMonomial_unitIndex]

/-- Matrix of the actual coordinate shift on the Hilbert basis. -/
theorem coordinateShift_basis {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (j : Fin m) :
    hardyToeplitz (hardySurfaceMeasure m) (sphereHolomorphicPolynomials m)
      (hardySphereCoordinate m j) (hardyMonomialBasis hm a) =
      ((‖hardyMonomial (monomialUnitIndex j + a)‖ : ℂ) / (‖hardyMonomial a‖ : ℂ)) •
        hardyMonomialBasis hm (monomialUnitIndex j + a) := by
  simp only [hardyMonomialBasis, HilbertBasis.coe_mk, normalizedHardyMonomial, map_smul,
    coordinateShift_monomial, smul_smul]
  congr 1
  let A : ℂ := ‖hardyMonomial a‖
  let B : ℂ := ‖hardyMonomial (monomialUnitIndex j+a)‖
  have hB : B ≠ 0 := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (hardyMonomial_ne_zero hm (monomialUnitIndex j+a)))
  change A⁻¹ = (B / A) * B⁻¹
  rw [div_eq_mul_inv]
  calc
    A⁻¹ = (B * B⁻¹) * A⁻¹ := by rw [mul_inv_cancel₀ hB,one_mul]
    _ = (B * A⁻¹) * B⁻¹ := mul_right_comm _ _ _

end CriticalEmbedding.SignedPencils.P02
