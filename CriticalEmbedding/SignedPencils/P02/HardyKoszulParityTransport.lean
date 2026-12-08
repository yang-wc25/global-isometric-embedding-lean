import CriticalEmbedding.SignedPencils.P02.HardyKoszulMatrixSquare
import CriticalEmbedding.SignedPencils.P02.HardyAntipodalSymbol

/-! # Exterior grading and antipodal symmetry in Hardy coordinates

The same monomial coordinate isometry transports both involutions. The
first sign depends on the exterior face alone. The second is the genuine
antipodal pullback on the Hardy space times that exterior sign.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

abbrev HardyParityFace (m : ℕ) (c : ℂ) := {s : KoszulFaces (Fin m) // (koszulFaceParity s : ℂ) = c}

def hardyFaceDiagonal {m : ℕ} (T : sphereHardySpace m →L[ℂ] sphereHardySpace m) :
    HardyExteriorHilbert m →L[ℂ] HardyExteriorHilbert m :=
  matrixAmplification (Matrix.diagonal (fun s : KoszulFaces (Fin m) => (koszulFaceParity s : ℂ) • T))

@[simp] theorem hardyFaceDiagonal_apply {m : ℕ} (T : sphereHardySpace m →L[ℂ] sphereHardySpace m)
    (x : HardyExteriorHilbert m) (s : KoszulFaces (Fin m)) :
    hardyFaceDiagonal T x s = (koszulFaceParity s : ℂ) • T (x s) := by
  classical
  simp only [hardyFaceDiagonal,matrixAmplification_apply,Matrix.diagonal_apply]
  rw [Finset.sum_eq_single s (fun t _ ht => by simp [Ne.symm ht]) (by simp)] <;> simp

abbrev hardyGeometricParity (m : ℕ) := hardyFaceDiagonal (1 : sphereHardySpace m →L[ℂ] sphereHardySpace m)
abbrev hardyGeometricAntipodal (m : ℕ) := hardyFaceDiagonal (hardyAntipodal m)

private theorem supportParity {m : ℕ} {γ : Fin m → ℕ} (s : KoszulFaces (KoszulSupport γ)) :
    (koszulFaceParity s : ℂ) = (koszulFaceParity (koszulExtendFace s) : ℂ) := by
  let S := Finset.univ.filter (fun i : Fin m => 0 < γ i)
  have hs (i : Fin m) : i ∈ S ↔ 0 < γ i := by simp [S]
  let f (i : Fin m) : ℕ := if koszulExtendFace s i then 1 else 0
  rw [koszulFaceParity_pow,koszulFaceParity_pow]
  apply congrArg (fun n : ℕ => (-1 : ℂ)^n)
  change _ = ∑ i, f i
  calc
    _ = ∑ i : KoszulSupport γ, f i.val := by
      apply Finset.sum_congr rfl
      intro i _
      simp [f,koszulExtendFace,i.property]
    _ = ∑ i ∈ S, f i := (Finset.sum_subtype S hs f).symm
    _ = ∑ i, f i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬ 0 < γ i := fun h => hi ((hs i).mpr h)
      simp [f,koszulExtendFace,hn]

private theorem blockParity_unit {m : ℕ} (k : KoszulMultidegreeIndex m) :
    hardyKoszulParity m (koszulBlockUnit k) = (koszulFaceParity k.2 : ℂ) • koszulBlockUnit k := by
  obtain ⟨γ,s⟩ := k
  apply lp.ext
  funext η
  change koszulBlockParity (lp.single (E := KoszulBlock (m := m)) 2 γ (EuclideanSpace.single s (1 : ℂ)) η) =
    (koszulFaceParity s : ℂ) • lp.single (E := KoszulBlock (m := m)) 2 γ (EuclideanSpace.single s (1 : ℂ)) η
  by_cases h : η = γ
  · subst η
    rw [lp.single_apply_self]
    apply (WithLp.ext_iff 2).mpr
    funext t
    change (koszulFaceParity t : ℂ) * EuclideanSpace.single s (1 : ℂ) t =
      (koszulFaceParity s : ℂ) * EuclideanSpace.single s (1 : ℂ) t
    by_cases ht : t = s <;> simp [PiLp.single_apply,ht]
  · rw [lp.single_apply_ne (E := KoszulBlock (m := m)) 2 γ (EuclideanSpace.single s (1 : ℂ)) h,map_zero,smul_zero]

private theorem blockAntipodal_unit {m : ℕ} (k : KoszulMultidegreeIndex m) :
    hardyKoszulAntipodal m (koszulBlockUnit k) = ((-1 : ℂ)^(∑ i, k.1 i)) • koszulBlockUnit k := by
  obtain ⟨γ,s⟩ := k
  apply lp.ext
  funext η
  change ((-1 : ℂ)^(∑ i, η i)) • lp.single (E := KoszulBlock (m := m)) 2 γ (EuclideanSpace.single s (1 : ℂ)) η =
    ((-1 : ℂ)^(∑ i, γ i)) • lp.single (E := KoszulBlock (m := m)) 2 γ (EuclideanSpace.single s (1 : ℂ)) η
  by_cases h : η = γ
  · subst η
    rfl
  · have off : lp.single (E := KoszulBlock (m := m)) 2 γ
          (EuclideanSpace.single s (1 : ℂ)) η = 0 :=
        lp.single_apply_ne (E := KoszulBlock (m := m)) 2 γ _ h
    simp only [off, smul_zero]

private theorem geometricDiagonal_unit {m : ℕ} (hm : 0 < m) (k : HardyExteriorIndex m)
    (T : sphereHardySpace m →L[ℂ] sphereHardySpace m) (c : ℂ)
    (h : T (hardyMonomialBasis hm k.2) = c • hardyMonomialBasis hm k.2) :
    hardyFaceDiagonal T (hardyExteriorMonomial hm k) =
      ((koszulFaceParity k.1 : ℂ) * c) • hardyExteriorMonomial hm k := by
  apply (WithLp.ext_iff 2).mpr
  funext t
  change hardyFaceDiagonal T (hardyExteriorMonomial hm k) t =
    ((koszulFaceParity k.1 : ℂ) * c) • hardyExteriorMonomial hm k t
  rw [hardyFaceDiagonal_apply]
  by_cases ht : t = k.1
  · subst t
    simp [hardyExteriorMonomial,h,smul_smul]
  · simp [hardyExteriorMonomial,PiLp.single_apply,ht]

theorem hardyExterior_map_ext {m : ℕ} (hm : 0 < m) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {F G : HardyExteriorHilbert m →L[ℂ] Y}
    (h : ∀ k, F (hardyExteriorMonomial hm k) = G (hardyExteriorMonomial hm k)) : F = G := by
  let b := hardyExteriorBasis hm
  have hs : Submodule.span ℂ (Set.range b) ≤ (F-G).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply sub_eq_zero.mpr
    simpa [b,hardyExteriorBasis,HilbertBasis.coe_mkOfOrthogonalEqBot] using h k
  have ht := (Submodule.span ℂ (Set.range b)).topologicalClosure_minimal hs (F-G).isClosed_ker
  rw [b.dense_span] at ht
  ext x
  exact sub_eq_zero.mp (show (F-G) x = 0 from ht (show x ∈ (⊤ : Submodule ℂ _) from trivial))

theorem hardyKoszulCoordinates_parity {m : ℕ} (hm : 0 < m) (x : HardyExteriorHilbert m) :
    hardyKoszulParity m (hardyKoszulCoordinates hm x) = hardyKoszulCoordinates hm (hardyGeometricParity m x) := by
  let e := (hardyKoszulCoordinates hm).toContinuousLinearEquiv.toContinuousLinearMap
  have he : (hardyKoszulParity m).comp e = e.comp (hardyGeometricParity m) := by
    apply hardyExterior_map_ext hm
    intro k
    change hardyKoszulParity m (hardyKoszulCoordinates hm (hardyExteriorMonomial hm k)) =
      hardyKoszulCoordinates hm (hardyFaceDiagonal 1 (hardyExteriorMonomial hm k))
    rw [hardyKoszulCoordinates_monomial,blockParity_unit,geometricDiagonal_unit hm k 1 1 (by simp),
      map_smul,hardyKoszulCoordinates_monomial,mul_one,supportParity,recover_hardyExterior_face]
  exact DFunLike.congr_fun he x

theorem hardyKoszulCoordinates_antipodal {m : ℕ} (hm : 0 < m) (x : HardyExteriorHilbert m) :
    hardyKoszulAntipodal m (hardyKoszulCoordinates hm x) = hardyKoszulCoordinates hm (hardyGeometricAntipodal m x) := by
  let e := (hardyKoszulCoordinates hm).toContinuousLinearEquiv.toContinuousLinearMap
  have he : (hardyKoszulAntipodal m).comp e = e.comp (hardyGeometricAntipodal m) := by
    apply hardyExterior_map_ext hm
    intro k
    change hardyKoszulAntipodal m (hardyKoszulCoordinates hm (hardyExteriorMonomial hm k)) =
      hardyKoszulCoordinates hm (hardyFaceDiagonal _ (hardyExteriorMonomial hm k))
    rw [hardyKoszulCoordinates_monomial,blockAntipodal_unit,geometricDiagonal_unit hm k _ _
      (hardyAntipodal_monomialBasis hm k.2),map_smul,hardyKoszulCoordinates_monomial,koszulFaceParity_pow]
    change ((-1 : ℂ)^(∑ i, (k.2 i + (if k.1 i then 1 else 0)))) • _ = _
    rw [Finset.sum_add_distrib,pow_add,mul_comm]
  exact DFunLike.congr_fun he x

end CriticalEmbedding.SignedPencils.P02
