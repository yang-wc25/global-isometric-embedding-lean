module

public import CriticalEmbedding.CompactParametrix.ExteriorHilbert
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! The actual exterior powers form orthogonal subspaces of the complex blade-coordinate
Hilbert space, through explicit isometric coordinate inclusions. -/

@[expose] public noncomputable section

namespace CriticalEmbedding.CompactParametrix

/-- Euclidean coordinates indexed by the blades of one exterior degree. -/
abbrev ExteriorDegreeHilbert (m q : ℕ) :=
  EuclideanSpace ℂ (Set.powersetCard (Fin m) q)

/-- Coordinates of the actual exterior power in its genuine blade basis. -/
def exteriorDegreeEquiv (m q : ℕ) :
    (⋀[ℂ]^q (Fin m → ℂ)) ≃ₗ[ℂ] ExteriorDegreeHilbert m q :=
  ((Pi.basisFun ℂ (Fin m)).exteriorPower q).equivFun.trans
    (WithLp.linearEquiv 2 ℂ _).symm

@[simp] theorem exteriorDegreeEquiv_basis (m q : ℕ) (s : Set.powersetCard (Fin m) q) :
    exteriorDegreeEquiv m q ((Pi.basisFun ℂ (Fin m)).exteriorPower q s) =
      EuclideanSpace.single s 1 := by
  apply (WithLp.linearEquiv 2 ℂ (Set.powersetCard (Fin m) q → ℂ)).injective
  change ((Pi.basisFun ℂ (Fin m)).exteriorPower q).equivFun
    ((Pi.basisFun ℂ (Fin m)).exteriorPower q s) = Pi.single s 1
  funext t
  rw [Module.Basis.equivFun_self]
  simp only [Pi.single_apply, eq_comm]

/-- Include the coordinates of q-blades among all exterior-algebra coordinates. -/
def exteriorDegreeInclusion (m q : ℕ) :
    ExteriorDegreeHilbert m q →ₗᵢ[ℂ] ExteriorHilbert m :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ
    (Function.Embedding.subtype (Set.powersetCard (Fin m) q))

@[simp] theorem exteriorDegreeInclusion_basis (m q : ℕ)
    (s : Set.powersetCard (Fin m) q) :
    exteriorDegreeInclusion m q (EuclideanSpace.basisFun (Set.powersetCard (Fin m) q) ℂ s) =
      EuclideanSpace.basisFun (Finset (Fin m)) ℂ (s : Finset (Fin m)) := by
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
  unfold exteriorDegreeInclusion
  apply LinearIsometry.piLpExtendByZero_apply_single

@[simp] theorem exteriorDegreeInclusion_single (m q : ℕ)
    (s : Set.powersetCard (Fin m) q) :
    exteriorDegreeInclusion m q (EuclideanSpace.single s 1) =
      EuclideanSpace.single (s : Finset (Fin m)) 1 := by
  simpa only [EuclideanSpace.basisFun_apply] using exteriorDegreeInclusion_basis m q s

/-- The coordinate inclusion is exactly the original exterior-power submodule inclusion. -/
theorem exteriorDegreeInclusion_comp (m q : ℕ) :
    (exteriorDegreeInclusion m q).toLinearMap.comp (exteriorDegreeEquiv m q).toLinearMap =
      (exteriorHilbertEquiv m).toLinearMap.comp (⋀[ℂ]^q (Fin m → ℂ)).subtype := by
  apply ((Pi.basisFun ℂ (Fin m)).exteriorPower q).ext
  intro s
  change exteriorDegreeInclusion m q
      (exteriorDegreeEquiv m q ((Pi.basisFun ℂ (Fin m)).exteriorPower q s)) =
    exteriorHilbertEquiv m
      (((Pi.basisFun ℂ (Fin m)).exteriorPower q s) : ExteriorAlgebra ℂ (Fin m → ℂ))
  rw [exteriorDegreeEquiv_basis, exteriorDegreeInclusion_single]
  rw [← ExteriorAlgebra.basis_eq_coe_basis]
  exact (exteriorHilbertEquiv_basis m (s : Finset (Fin m))).symm

theorem exteriorDegreeInclusion_apply_equiv (m q : ℕ) (x : ⋀[ℂ]^q (Fin m → ℂ)) :
    exteriorDegreeInclusion m q (exteriorDegreeEquiv m q x) =
      exteriorHilbertEquiv m (x : ExteriorAlgebra ℂ (Fin m → ℂ)) :=
  DFunLike.congr_fun (exteriorDegreeInclusion_comp m q) x

/-- The Hilbert-coordinate sector is precisely the image of the actual exterior power. -/
theorem exteriorDegreeInclusion_range (m q : ℕ) :
    (exteriorDegreeInclusion m q).toLinearMap.range =
      (⋀[ℂ]^q (Fin m → ℂ)).map (exteriorHilbertEquiv m).toLinearMap := by
  have h := congrArg LinearMap.range (exteriorDegreeInclusion_comp m q)
  simpa only [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    Submodule.range_subtype] using h

private theorem exteriorDegreeInclusion_apply_eq_zero {m q : ℕ}
    {s : Finset (Fin m)} (hs : s.card ≠ q) (x : ExteriorDegreeHilbert m q) :
    exteriorDegreeInclusion m q x s = 0 := by
  apply LinearIsometry.piLpExtendByZero_apply_eq_zero
  rintro ⟨t, ht⟩
  exact hs ((congrArg Finset.card ht).symm.trans t.property)

/-- Distinct genuine exterior degrees are orthogonal in the complex Hilbert model. -/
theorem inner_exteriorDegreeInclusion_eq_zero {m q r : ℕ} (hqr : q ≠ r)
    (x : ExteriorDegreeHilbert m q) (y : ExteriorDegreeHilbert m r) :
    inner ℂ (exteriorDegreeInclusion m q x) (exteriorDegreeInclusion m r y) = 0 := by
  classical
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hsq : s.card = q
  · have hsr : s.card ≠ r := fun hsr ↦ hqr (hsq.symm.trans hsr)
    rw [exteriorDegreeInclusion_apply_eq_zero hsr, inner_zero_right]
  · rw [exteriorDegreeInclusion_apply_eq_zero hsq, inner_zero_left]

end CriticalEmbedding.CompactParametrix
