import CriticalEmbedding.SignedPencils.P02.HardyKoszulParityTransport

/-! # Index one on the actual even and odd finite Hardy sums

Inserting and reading the exterior coordinates identifies each finite
face sum with the corresponding closed graded sector of the multidegree
model. Under these explicit equivalences the rectangular Koszul map is
the index-one operator and the action is the signed antipodal Hardy action.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

def hardyFaceInsert (m : ℕ) (c : ℂ) :
    HardyVectorSpace m (HardyParityFace m c) →L[ℂ] HardyExteriorHilbert m :=
  ∑ s : HardyParityFace m c, (hilbertCopyInsert s.val).comp
    (PiLp.proj 2 (fun _ : HardyParityFace m c => sphereHardySpace m) s)

def hardyFaceRead (m : ℕ) (c : ℂ) :
    HardyExteriorHilbert m →L[ℂ] HardyVectorSpace m (HardyParityFace m c) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : HardyParityFace m c => sphereHardySpace m)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun s : HardyParityFace m c =>
      PiLp.proj 2 (fun _ : KoszulFaces (Fin m) => sphereHardySpace m) s.val))

@[simp] theorem hardyFaceRead_apply (m : ℕ) (c : ℂ) (x : HardyExteriorHilbert m) (s : HardyParityFace m c) :
    hardyFaceRead m c x s = x s.val := rfl

theorem hardyFaceInsert_expand (m : ℕ) (c : ℂ) (x : HardyVectorSpace m (HardyParityFace m c)) :
    hardyFaceInsert m c x = ∑ s : HardyParityFace m c, hilbertCopyInsert s.val (x s) := by
  simp [hardyFaceInsert]

@[simp] theorem hardyFaceInsert_mem (m : ℕ) (c : ℂ) (x : HardyVectorSpace m (HardyParityFace m c))
    (s : HardyParityFace m c) : hardyFaceInsert m c x s.val = x s := by
  rw [hardyFaceInsert_expand]
  change (PiLp.proj (𝕜:=ℂ) 2 (fun _ : KoszulFaces (Fin m) => sphereHardySpace m) s.val) (∑ i : HardyParityFace m c, hilbertCopyInsert i.val (x i)) = x s
  rw [map_sum,Finset.sum_eq_single s]
  · simp
  · intro i _ hi
    have h : s.val ≠ i.val := fun he => hi (Subtype.ext he.symm)
    simp [hilbertCopyInsert_apply,Pi.single_apply,h]
  · simp

@[simp] theorem hardyFaceInsert_off (m : ℕ) (c : ℂ) (x : HardyVectorSpace m (HardyParityFace m c))
    (s : KoszulFaces (Fin m)) (hs : (koszulFaceParity s : ℂ) ≠ c) : hardyFaceInsert m c x s = 0 := by
  rw [hardyFaceInsert_expand]
  change (PiLp.proj (𝕜:=ℂ) 2 (fun _ : KoszulFaces (Fin m) => sphereHardySpace m) s) (∑ i : HardyParityFace m c, hilbertCopyInsert i.val (x i)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have h : s ≠ i.val := fun he => hs (he ▸ i.property)
  simp [hilbertCopyInsert_apply,Pi.single_apply,h]

private theorem geometricParity_insert (m : ℕ) (c : ℂ) (x : HardyVectorSpace m (HardyParityFace m c)) :
    hardyGeometricParity m (hardyFaceInsert m c x) = c • hardyFaceInsert m c x := by
  apply (WithLp.ext_iff 2).mpr
  funext s
  change hardyFaceDiagonal 1 (hardyFaceInsert m c x) s = c • hardyFaceInsert m c x s
  rw [hardyFaceDiagonal_apply,ContinuousLinearMap.one_apply]
  by_cases hs : (koszulFaceParity s : ℂ) = c
  · rw [hs]
  · rw [hardyFaceInsert_off m c x s hs,smul_zero,smul_zero]

private theorem faceRead_insert (m : ℕ) (c : ℂ) (x : HardyVectorSpace m (HardyParityFace m c)) :
    hardyFaceRead m c (hardyFaceInsert m c x) = x :=
  (WithLp.ext_iff 2).mpr (funext (hardyFaceInsert_mem m c x))

private theorem faceInsert_read {m : ℕ} {c : ℂ} (x : HardyExteriorHilbert m)
    (h : hardyGeometricParity m x = c • x) : hardyFaceInsert m c (hardyFaceRead m c x) = x := by
  apply (WithLp.ext_iff 2).mpr
  funext s
  by_cases hs : (koszulFaceParity s : ℂ) = c
  · exact hardyFaceInsert_mem m c _ ⟨s,hs⟩
  · rw [hardyFaceInsert_off m c _ s hs]
    have he := congrArg (fun z : HardyExteriorHilbert m => z s) h
    change hardyFaceDiagonal 1 x s = c • x s at he
    rw [hardyFaceDiagonal_apply,ContinuousLinearMap.one_apply] at he
    have hz : ((koszulFaceParity s : ℂ) - c) • x s = 0 :=
      (sub_smul (koszulFaceParity s : ℂ) c (x.ofLp s : sphereHardySpace m)).trans (sub_eq_zero.mpr he)
    exact ((smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs)).symm

private theorem blockSector_insert {m : ℕ} (hm : 0 < m) (c : ℂ)
    (x : HardyVectorSpace m (HardyParityFace m c)) :
    hardyKoszulCoordinates hm (hardyFaceInsert m c x) ∈ signSector (hardyKoszulParity m) c := by
  rw [mem_signSector,hardyKoszulCoordinates_parity,geometricParity_insert,map_smul]

private theorem sector_geometric {m : ℕ} (hm : 0 < m) (c : ℂ)
    (x : signSector (hardyKoszulParity m) c) :
    hardyGeometricParity m ((hardyKoszulCoordinates hm).symm x.val) =
      c • (hardyKoszulCoordinates hm).symm x.val := by
  apply (hardyKoszulCoordinates hm).injective
  rw [← hardyKoszulCoordinates_parity,map_smul,LinearIsometryEquiv.apply_symm_apply,mem_signSector.mp x.property]

def hardyFaceSectorEquiv {m : ℕ} (hm : 0 < m) (c : ℂ) :
    HardyVectorSpace m (HardyParityFace m c) ≃L[ℂ] signSector (hardyKoszulParity m) c where
  toFun x := ⟨hardyKoszulCoordinates hm (hardyFaceInsert m c x),blockSector_insert hm c x⟩
  invFun x := hardyFaceRead m c ((hardyKoszulCoordinates hm).symm x.val)
  left_inv x := by simp only [LinearIsometryEquiv.symm_apply_apply,faceRead_insert]
  right_inv x := by
    apply Subtype.ext
    change hardyKoszulCoordinates hm (hardyFaceInsert m c (hardyFaceRead m c
      ((hardyKoszulCoordinates hm).symm x.val)))=x.val
    exact (congrArg (hardyKoszulCoordinates hm) (faceInsert_read _ (sector_geometric hm c x))).trans
      ((hardyKoszulCoordinates hm).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (by simp)
  map_smul' a x := Subtype.ext (by simp)
  continuous_toFun := ((hardyKoszulCoordinates hm).continuous.comp (hardyFaceInsert m c).continuous).subtype_mk _
  continuous_invFun := (hardyFaceRead m c).continuous.comp
    ((hardyKoszulCoordinates hm).symm.continuous.comp continuous_subtype_val)

abbrev hardyPhysicalPlus {m : ℕ} (hm : 0 < m) :=
  hardyKoszulFaceMap hm (fun i : HardyParityFace m (-1) => i.val) (fun i : HardyParityFace m 1 => i.val)

abbrev hardyPhysicalSectorAction (m : ℕ) (c : ℂ) :=
  c • copiesOperator (ι := HardyParityFace m c) (hardyAntipodal m)

private theorem physicalSector_coordinate (m : ℕ) (c : ℂ)
    (x : HardyVectorSpace m (HardyParityFace m c)) (i : HardyParityFace m c) :
    hardyPhysicalSectorAction m c x i = c • hardyAntipodal m (x i) := rfl

private theorem diagonal_insert_coordinate (m : ℕ) (c : ℂ)
    (x : HardyVectorSpace m (HardyParityFace m c)) (s : KoszulFaces (Fin m)) :
    hardyFaceDiagonal (hardyAntipodal m) (hardyFaceInsert m c x) s =
      hardyFaceInsert m c (hardyPhysicalSectorAction m c x) s := by
  rw [hardyFaceDiagonal_apply]
  by_cases hs : (koszulFaceParity s : ℂ) = c
  · let j : HardyParityFace m c := ⟨s,hs⟩
    have input : hardyFaceInsert m c x s=x j := hardyFaceInsert_mem m c x j
    have output : hardyFaceInsert m c (hardyPhysicalSectorAction m c x) s=c • hardyAntipodal m (x j) :=
      (hardyFaceInsert_mem m c (hardyPhysicalSectorAction m c x) j).trans
        (physicalSector_coordinate m c x j)
    exact (congrArg₂ (fun (a : ℂ) (v : sphereHardySpace m) => a • hardyAntipodal m v) hs input).trans output.symm
  · have input := hardyFaceInsert_off m c x s hs
    have output := hardyFaceInsert_off m c (hardyPhysicalSectorAction m c x) s hs
    have zero : (koszulFaceParity s : ℂ) • hardyAntipodal m (0 : sphereHardySpace m)=0 := by
      rw [map_zero,smul_zero]
    exact ((congrArg (fun z : sphereHardySpace m => (koszulFaceParity s : ℂ) • hardyAntipodal m z) input).trans
      zero).trans output.symm

theorem hardyFaceSectorEquiv_action {m : ℕ} (hm : 0 < m) (c : ℂ)
    (x : HardyVectorSpace m (HardyParityFace m c)) :
    hardyKoszulSectorAction m c (hardyFaceSectorEquiv hm c x) =
      hardyFaceSectorEquiv hm c (hardyPhysicalSectorAction m c x) := by
  apply Subtype.ext
  change hardyKoszulAntipodal m (hardyKoszulCoordinates hm (hardyFaceInsert m c x)) =
    hardyKoszulCoordinates hm (hardyFaceInsert m c (hardyPhysicalSectorAction m c x))
  rw [hardyKoszulCoordinates_antipodal]
  apply congrArg (hardyKoszulCoordinates hm)
  exact (WithLp.ext_iff 2).mpr (funext (diagonal_insert_coordinate m c x))

private theorem physicalPlus_read {m : ℕ} (hm : 0 < m) (x : HardyVectorSpace m (HardyParityFace m 1)) :
    hardyPhysicalPlus hm x = hardyFaceRead m (-1) (hardyPhysicalKoszul hm (hardyFaceInsert m 1 x)) := by
  apply (WithLp.ext_iff 2).mpr
  funext t
  change rectangularHilbertMap _ x t = (PiLp.proj (𝕜:=ℂ) 2 (fun _ : KoszulFaces (Fin m) => sphereHardySpace m) t.val) (hardyPhysicalKoszul hm (hardyFaceInsert m 1 x))
  rw [rectangularHilbertMap_apply,hardyFaceInsert_expand,map_sum,map_sum]
  rfl

theorem hardyFaceSectorEquiv_plus {m : ℕ} (hm : 0 < m) (x : HardyVectorSpace m (HardyParityFace m 1)) :
    hardyKoszulPlus m (hardyFaceSectorEquiv hm 1 x) = hardyFaceSectorEquiv hm (-1) (hardyPhysicalPlus hm x) := by
  apply (hardyFaceSectorEquiv hm (-1)).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply,physicalPlus_read]
  rfl

theorem hardyPhysicalPlus_fredholm {m : ℕ} (hm : 0 < m) : (hardyPhysicalPlus hm).IsFredholm := by
  let e := hardyFaceSectorEquiv hm 1
  let f := hardyFaceSectorEquiv hm (-1)
  have he : hardyPhysicalPlus hm = f.symm.toContinuousLinearMap.comp ((hardyKoszulPlus m).comp e.toContinuousLinearMap) := by
    ext x : 1
    exact (f.symm_apply_eq.mpr (hardyFaceSectorEquiv_plus hm x)).symm
  rw [he]
  exact f.symm.isFredholm.comp ((hardyKoszulPlus_fredholm m).comp e.isFredholm)

theorem hardyPhysicalPlus_intertwines {m : ℕ} (hm : 0 < m) (x : HardyVectorSpace m (HardyParityFace m 1)) :
    hardyPhysicalPlus hm (hardyPhysicalSectorAction m 1 x) =
      hardyPhysicalSectorAction m (-1) (hardyPhysicalPlus hm x) := by
  apply (hardyFaceSectorEquiv hm (-1)).injective
  rw [← hardyFaceSectorEquiv_plus,← hardyFaceSectorEquiv_action,← hardyFaceSectorEquiv_action,
    hardyKoszulPlus_intertwines,hardyFaceSectorEquiv_plus]

theorem hardyPhysicalPlus_indexTrace {m : ℕ} (hm : 0 < m) :
    fredholmIndexTrace (hardyPhysicalPlus hm) (hardyPhysicalSectorAction m 1).toLinearMap
      (hardyPhysicalSectorAction m (-1)).toLinearMap (hardyPhysicalPlus_intertwines hm) = 1 := by
  have he := linearIndexTrace_transport (hardyPhysicalPlus hm).toLinearMap (hardyKoszulPlus m).toLinearMap
    (hardyFaceSectorEquiv hm 1).toLinearEquiv (hardyFaceSectorEquiv hm (-1)).toLinearEquiv
    (hardyFaceSectorEquiv_plus hm) _ _ _ _ (hardyPhysicalPlus_intertwines hm)
    (hardyKoszulPlus_intertwines m) (hardyFaceSectorEquiv_action hm 1) (hardyFaceSectorEquiv_action hm (-1))
  exact he.symm.trans (hardyKoszulPlus_indexTrace m)

end CriticalEmbedding.SignedPencils.P02
