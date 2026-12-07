import CriticalEmbedding.SignedPencils.P02.HardyKoszulCoordinates
import CriticalEmbedding.SignedPencils.P02.HardyKoszulWeights
import CriticalEmbedding.SignedPencils.P02.HardyMatrixSymbol

/-! # Matrix entries after the genuine Hardy exterior change of coordinates

On a nonempty face the downward matrix entry of the normalized Dirac
is exactly the corrected Hardy shift, with the ordinary exterior sign.
Each block row contains only the flips of its input face. These formulas
compare the multidegree model with the concrete tensor factors.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

def hardyExteriorSize {m : ℕ} (s : KoszulFaces (Fin m)) : ℕ :=
  ∑ i, if s i then 1 else 0

theorem hardyExteriorSize_le {m : ℕ} (s : KoszulFaces (Fin m)) : hardyExteriorSize s ≤ m := by
  calc
    _ ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum (fun i _ => by cases h : s i <;> simp [h])
    _ = _ := by simp

theorem hardyExteriorSize_pos {m : ℕ} {s : KoszulFaces (Fin m)} {j : Fin m} (hj : s j = true) :
    0 < hardyExteriorSize s := by
  change 1 ≤ ∑ i, if s i then 1 else 0
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => if s i then 1 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  simpa [hj] using h

theorem koszulBlockDegree_eq_sum {m : ℕ} (γ : Fin m → ℕ) :
    koszulBlockDegree γ = ∑ i, (γ i : ℝ) := by
  let S := Finset.univ.filter (fun i : Fin m => 0 < γ i)
  have hs (i : Fin m) : i ∈ S ↔ 0 < γ i := by simp [S]
  rw [koszulBlockDegree,← Finset.sum_subtype S hs (fun i => (γ i : ℝ))]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have : γ i = 0 := Nat.eq_zero_of_not_pos (fun h => hi ((hs i).mpr h))
  simp [this]

theorem koszulBlockDegree_physical {m : ℕ} (s : KoszulFaces (Fin m)) (a : Fin m → ℕ) :
    koszulBlockDegree (hardyExteriorMultidegree (s,a)) =
      (hardyExteriorSize s : ℝ) + ∑ i, (a i : ℝ) := by
  rw [koszulBlockDegree_eq_sum,hardyExteriorSize,Nat.cast_sum]
  simp only [hardyExteriorMultidegree,Nat.cast_add,Finset.sum_add_distrib]
  rw [add_comm]

theorem koszulSupport_sign {m : ℕ} (γ : Fin m → ℕ) (s : KoszulFaces (KoszulSupport γ))
    (j : KoszulSupport γ) : koszulFaceSign j s = koszulFaceSign j.val (koszulExtendFace s) := by
  let S := Finset.univ.filter (fun i : Fin m => 0 < γ i)
  have hs (i : Fin m) : i ∈ S ↔ 0 < γ i := by simp [S]
  let f (i : Fin m) : ℝ := if i < j.val ∧ koszulExtendFace s i = true then -1 else 1
  rw [koszulFaceSign_eq_prod,koszulFaceSign_eq_prod]
  change _ = ∏ i, f i
  calc
    _ = ∏ i : KoszulSupport γ, f i.val := by
      apply Finset.prod_congr rfl
      intro i _
      simp [f,koszulExtendFace,i.property]
    _ = ∏ i ∈ S, f i := (Finset.prod_subtype S hs f).symm
    _ = ∏ i, f i := by
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬0 < γ i := fun h => hi ((hs i).mpr h)
      simp [f,koszulExtendFace,hn]

private theorem flip_injective_index {ι : Type*} [LinearOrder ι] (s : KoszulFaces ι) :
    Function.Injective (fun i : ι => koszulFlip i s) := by
  intro i j h
  by_contra hij
  have he := congrFun h i
  cases hs : s i <;> simp [koszulFlip,hij,hs] at he

theorem koszulDirac_blockUnit_apply {m : ℕ} (γ : Fin m → ℕ) (s t : KoszulFaces (KoszulSupport γ)) :
    hardyKoszulDirac m (koszulBlockUnit ⟨γ,s⟩) γ t =
      ∑ j, if koszulFlip j t = s then (koszulBlockWeight γ j : ℂ) * koszulFaceSign j t else 0 := by
  classical
  change koszulCliffordVector (koszulBlockWeight γ) ((lp.single 2 γ (EuclideanSpace.single s 1)) γ) t = _
  rw [lp.single_apply_self]
  change (∑ j, (koszulBlockWeight γ j : ℂ) • koszulClifford j) (EuclideanSpace.single s 1) t = _
  rw [LinearMap.sum_apply]
  change (∑ j, (koszulBlockWeight γ j : ℂ) • koszulClifford j (EuclideanSpace.single s 1)) t = _
  change (PiLp.proj 2 (fun _ : KoszulFaces (KoszulSupport γ) => ℂ) t)
    (∑ j, (koszulBlockWeight γ j : ℂ) • koszulClifford j (EuclideanSpace.single s 1)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (koszulBlockWeight γ j : ℂ) * ((koszulFaceSign j t : ℂ) *
    (EuclideanSpace.single s (1 : ℂ) (koszulFlip j t))) = _
  by_cases h : koszulFlip j t = s <;> simp [PiLp.single_apply,h]

theorem koszulDirac_blockUnit_other {m : ℕ} (γ η : Fin m → ℕ) (h : η ≠ γ)
    (s : KoszulFaces (KoszulSupport γ)) : hardyKoszulDirac m (koszulBlockUnit ⟨γ,s⟩) η = 0 := by
  change hardyKoszulBlock η (lp.single 2 γ (EuclideanSpace.single s 1) η) = 0
  rw [lp.single_apply_ne _ _ _ h,map_zero]

theorem koszulDirac_blockUnit_flip {m : ℕ} (γ : Fin m → ℕ) (s : KoszulFaces (KoszulSupport γ))
    (j : KoszulSupport γ) : hardyKoszulDirac m (koszulBlockUnit ⟨γ,s⟩) γ (koszulFlip j s) =
      (koszulBlockWeight γ j : ℂ) * koszulFaceSign j s := by
  classical
  rw [koszulDirac_blockUnit_apply,Finset.sum_eq_single j]
  · simp [koszulFlip_self,koszulFaceSign_flip]
  · intro i _ hij
    have hn : koszulFlip i (koszulFlip j s) ≠ s := by
      intro h
      exact hij (flip_injective_index (koszulFlip j s) (h.trans (koszulFlip_self j s).symm))
    simp [hn]
  · simp

theorem koszulDirac_blockUnit_nonedge {m : ℕ} (γ : Fin m → ℕ) (s t : KoszulFaces (KoszulSupport γ))
    (h : ∀ j, koszulFlip j t ≠ s) : hardyKoszulDirac m (koszulBlockUnit ⟨γ,s⟩) γ t = 0 := by
  simp [koszulDirac_blockUnit_apply,h]

private theorem contract_degree_eq {m : ℕ} (s : KoszulFaces (Fin m)) (a : Fin m → ℕ)
    (j : Fin m) (h : s j = true) :
    hardyExteriorMultidegree (koszulFlip j s,monomialUnitIndex j+a) = hardyExteriorMultidegree (s,a) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [hardyExteriorMultidegree,koszulFlip,monomialUnitIndex,h,add_comm]
  · simp [hardyExteriorMultidegree,koszulFlip,monomialUnitIndex,hi]

private theorem contract_block_eq {m : ℕ} (s : KoszulFaces (Fin m)) (a : Fin m → ℕ)
    (j : Fin m) (h : s j = true) :
    let γ := hardyExteriorMultidegree (s,a)
    let u : KoszulFaces (KoszulSupport γ) := fun i => s i.val
    let v : KoszulSupport γ := ⟨j,by simp [γ,hardyExteriorMultidegree,h]⟩
    hardyKoszulIndexEquiv m (koszulFlip j s,monomialUnitIndex j+a) = ⟨γ,koszulFlip v u⟩ := by
  dsimp only
  apply Sigma.ext (contract_degree_eq s a j h)
  apply koszulFace_heq (contract_degree_eq s a j h)
  intro i hi hi'
  change koszulFlip j s i = koszulFlip _ (fun i => s i.val) ⟨i,hi'⟩
  by_cases e : i = j <;> simp [koszulFlip,Subtype.ext_iff,e]

def hardyPhysicalKoszul {m : ℕ} (hm : 0 < m) : HardyExteriorHilbert m →L[ℂ] HardyExteriorHilbert m :=
  let e := (hardyKoszulCoordinates hm).toContinuousLinearEquiv
  e.symm.toContinuousLinearMap.comp ((hardyKoszulDirac m).comp e.toContinuousLinearMap)

theorem hardyPhysicalKoszul_down_entry {m : ℕ} (hm : 0 < m) (s : KoszulFaces (Fin m))
    (a : Fin m → ℕ) (j : Fin m) (h : s j = true) :
    inner ℂ (hardyExteriorMonomial hm (koszulFlip j s,monomialUnitIndex j+a))
      (hardyPhysicalKoszul hm (hardyExteriorMonomial hm (s,a))) =
      (Real.sqrt ((a j + 1 : ℝ) / ((hardyExteriorSize s : ℝ) + ∑ i, (a i : ℝ))) : ℂ) *
        koszulFaceSign j s := by
  let γ := hardyExteriorMultidegree (s,a)
  let u : KoszulFaces (KoszulSupport γ) := fun i => s i.val
  let v : KoszulSupport γ := ⟨j,by simp [γ,hardyExteriorMultidegree,h]⟩
  have hU : koszulExtendFace u = s := recover_hardyExterior_face (s,a)
  let e := hardyKoszulCoordinates hm
  rw [← e.inner_map_map]
  change inner ℂ (e (hardyExteriorMonomial hm (koszulFlip j s,monomialUnitIndex j+a)))
    (e (e.symm (hardyKoszulDirac m (e (hardyExteriorMonomial hm (s,a)))))) = _
  rw [e.apply_symm_apply,hardyKoszulCoordinates_monomial,hardyKoszulCoordinates_monomial,
    contract_block_eq s a j h]
  change inner ℂ (koszulBlockUnit ⟨γ,koszulFlip v u⟩)
    (hardyKoszulDirac m (koszulBlockUnit ⟨γ,u⟩)) = _
  rw [koszulBlockUnit_inner,koszulDirac_blockUnit_flip,koszulSupport_sign,hU]
  simp [koszulBlockWeight,γ,v,koszulBlockDegree_physical,hardyExteriorMultidegree,h]

theorem koszulExtendFace_flip {m : ℕ} (γ : Fin m → ℕ) (s : KoszulFaces (KoszulSupport γ))
    (j : KoszulSupport γ) : koszulExtendFace (koszulFlip j s) = koszulFlip j.val (koszulExtendFace s) := by
  funext i
  by_cases hi : 0 < γ i
  · by_cases e : i = j.val <;> simp [koszulExtendFace,koszulFlip,hi,Subtype.ext_iff,e]
  · have hj : i ≠ j.val := by intro e; subst i; exact hi j.property
    simp [koszulExtendFace,koszulFlip,hi,hj]

private theorem block_inner_nonedge {m : ℕ} (k l : KoszulMultidegreeIndex m)
    (hn : ∀ j, koszulFlip j (koszulExtendFace l.2) ≠ koszulExtendFace k.2) :
    inner ℂ (koszulBlockUnit l) (hardyKoszulDirac m (koszulBlockUnit k)) = 0 := by
  obtain ⟨γ,s⟩ := k
  obtain ⟨η,t⟩ := l
  rw [koszulBlockUnit_inner]
  by_cases he : η = γ
  · subst η
    apply koszulDirac_blockUnit_nonedge
    intro j h
    exact hn j.val ((koszulExtendFace_flip γ t j).symm.trans (congrArg koszulExtendFace h))
  · change hardyKoszulDirac m (koszulBlockUnit ⟨γ,s⟩) η t = 0
    rw [koszulDirac_blockUnit_other γ η he]
    rfl

private theorem physical_block_inner {m : ℕ} (hm : 0 < m) (k l : HardyExteriorIndex m) :
    inner ℂ (hardyExteriorMonomial hm l) (hardyPhysicalKoszul hm (hardyExteriorMonomial hm k)) =
      inner ℂ (koszulBlockUnit (hardyKoszulIndexEquiv m l))
        (hardyKoszulDirac m (koszulBlockUnit (hardyKoszulIndexEquiv m k))) := by
  let e := hardyKoszulCoordinates hm
  rw [← e.inner_map_map (hardyExteriorMonomial hm l) (hardyPhysicalKoszul hm _)]
  change inner ℂ (e (hardyExteriorMonomial hm l)) (e (e.symm (hardyKoszulDirac m
    (e (hardyExteriorMonomial hm k))))) = _
  rw [e.apply_symm_apply,hardyKoszulCoordinates_monomial,hardyKoszulCoordinates_monomial]

def hardyPhysicalKoszulEntry {m : ℕ} (hm : 0 < m) (t s : KoszulFaces (Fin m)) :
    sphereHardySpace m →L[ℂ] sphereHardySpace m :=
  (PiLp.proj 2 (fun _ : KoszulFaces (Fin m) => sphereHardySpace m) t).comp
    ((hardyPhysicalKoszul hm).comp (hilbertCopyInsert s))

private theorem physicalEntry_coeff {m : ℕ} (hm : 0 < m) (t s : KoszulFaces (Fin m))
    (b a : Fin m → ℕ) :
    inner ℂ (hardyMonomialBasis hm b) (hardyPhysicalKoszulEntry hm t s (hardyMonomialBasis hm a)) =
      inner ℂ (hardyExteriorMonomial hm (t,b)) (hardyPhysicalKoszul hm (hardyExteriorMonomial hm (s,a))) := by
  rw [exteriorMonomial_inner]
  rfl

private theorem coeff_ext {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {F G : H →L[ℂ] H}
    (h : ∀ i j, inner ℂ (b i) (F (b j)) = inner ℂ (b i) (G (b j))) : F = G := by
  have hs : Submodule.span ℂ (Set.range b) ≤ (F-G).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply sub_eq_zero.mpr
    apply b.repr.injective
    apply lp.ext
    funext i
    simpa only [HilbertBasis.repr_apply_apply] using h i j
  have ht := (Submodule.span ℂ (Set.range b)).topologicalClosure_minimal hs (F-G).isClosed_ker
  rw [b.dense_span] at ht
  ext x
  exact sub_eq_zero.mp (show (F-G) x = 0 from ht (show x ∈ (⊤ : Submodule ℂ H) from trivial))

theorem hardyPhysicalKoszulEntry_nonedge {m : ℕ} (hm : 0 < m) (t s : KoszulFaces (Fin m))
    (h : ∀ j, koszulFlip j t ≠ s) : hardyPhysicalKoszulEntry hm t s = 0 := by
  apply coeff_ext (hardyMonomialBasis hm)
  intro b a
  rw [physicalEntry_coeff,physical_block_inner]
  change _ = inner ℂ _ 0
  rw [inner_zero_right]
  apply block_inner_nonedge
  simpa only [recover_hardyExterior_face] using h

/-- The full downward operator entry on the Hardy space, including all
off-diagonal polynomial coefficients. -/
theorem hardyPhysicalKoszulEntry_down {m : ℕ} (hm : 0 < m) (s : KoszulFaces (Fin m))
    (j : Fin m) (h : s j = true) :
    hardyPhysicalKoszulEntry hm (koszulFlip j s) s =
      (koszulFaceSign j s : ℂ) • normalizedHardyKoszulEdge (hardyExteriorSize_pos h) (hardyExteriorSize_le s) j := by
  apply coeff_ext (hardyMonomialBasis hm)
  intro b a
  rw [physicalEntry_coeff,ContinuousLinearMap.smul_apply,normalizedHardyKoszulEdge_basis,
    inner_smul_right,inner_smul_right]
  by_cases he : b = monomialUnitIndex j + a
  · subst b
    rw [hardyPhysicalKoszul_down_entry hm s a j h]
    have hnorm := (hardyMonomialBasis hm).orthonormal.1 (monomialUnitIndex j+a)
    rw [inner_self_eq_norm_sq_to_K,hnorm]
    simp [mul_comm]
  · rw [physical_block_inner,koszulBlockUnit_inner,
      (hardyMonomialBasis hm).orthonormal.2 he,mul_zero,mul_zero]
    have hγ : hardyExteriorMultidegree (koszulFlip j s,b) ≠ hardyExteriorMultidegree (s,a) := by
      intro hγ
      rw [← contract_degree_eq s a j h] at hγ
      apply he
      funext i
      exact Nat.add_right_cancel (congrFun hγ i)
    change hardyKoszulDirac m (koszulBlockUnit (hardyKoszulIndexEquiv m (s,a)))
      (hardyExteriorMultidegree (koszulFlip j s,b)) _ = 0
    rw [koszulDirac_blockUnit_other _ _ hγ]
    rfl

theorem hardyPhysicalKoszul_symmetric {m : ℕ} (hm : 0 < m) (x y : HardyExteriorHilbert m) :
    inner ℂ (hardyPhysicalKoszul hm x) y = inner ℂ x (hardyPhysicalKoszul hm y) := by
  let e := hardyKoszulCoordinates hm
  rw [← e.inner_map_map (hardyPhysicalKoszul hm x) y,← e.inner_map_map x (hardyPhysicalKoszul hm y)]
  change inner ℂ (e (e.symm (hardyKoszulDirac m (e x)))) (e y) =
    inner ℂ (e x) (e (e.symm (hardyKoszulDirac m (e y))))
  rw [e.apply_symm_apply,e.apply_symm_apply,lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr (fun γ => hardyKoszulBlock_symmetric γ _ _)

theorem hardyPhysicalKoszulEntry_adjoint {m : ℕ} (hm : 0 < m) (t s : KoszulFaces (Fin m)) :
    hardyPhysicalKoszulEntry hm t s = (hardyPhysicalKoszulEntry hm s t).adjoint := by
  apply coeff_ext (hardyMonomialBasis hm)
  intro b a
  rw [physicalEntry_coeff,← hardyPhysicalKoszul_symmetric,ContinuousLinearMap.adjoint_inner_right]
  have h := congrArg (starRingEnd ℂ) (physicalEntry_coeff hm s t a b)
  simpa only [inner_conj_symm] using h.symm

private theorem radialCorrection_selfAdjoint {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) :
    (hardyKoszulRadialCorrection hq hqm).adjoint = hardyKoszulRadialCorrection hq hqm := by
  let b := hardyMonomialBasis (hq.trans_le hqm)
  apply coeff_ext b
  intro i j
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (hardyKoszulRadialCorrection hq hqm (hardyMonomialBasis _ i)) (hardyMonomialBasis _ j) =
    inner ℂ (hardyMonomialBasis _ i) (hardyKoszulRadialCorrection hq hqm (hardyMonomialBasis _ j))
  rw [hardyKoszulRadialCorrection_basis,hardyKoszulRadialCorrection_basis,inner_smul_left,inner_smul_right]
  by_cases h : i = j
  · subst j
    simp
  · rw [b.orthonormal.2 h,mul_zero,mul_zero]

private theorem compactCommutes_compact {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A K : H →L[ℂ] H) (hK : IsCompactOperator K) : CompactCommutes A K :=
  (hK.clm_comp A).sub (hK.comp_clm A)

private theorem edge_compactCommutes {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) (j : Fin m)
    (f : C(HardySphere m,ℂ)) : CompactCommutes (sphereToeplitz m f) (normalizedHardyKoszulEdge hq hqm j) := by
  apply CompactCommutes.add_right
  · exact sphereToeplitz_compactCommutes (hq.trans_le hqm) f (hardySphereCoordinate m j)
  · exact compactCommutes_compact _ _ ((hardyKoszulRadialCorrection_compact hq hqm).clm_comp _)

private theorem edgeAdjoint_compactCommutes {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) (j : Fin m)
    (f : C(HardySphere m,ℂ)) : CompactCommutes (sphereToeplitz m f) (normalizedHardyKoszulEdge hq hqm j).adjoint := by
  rw [normalizedHardyKoszulEdge,map_add,ContinuousLinearMap.adjoint_comp,radialCorrection_selfAdjoint]
  apply CompactCommutes.add_right
  · have h := sphereToeplitz_compactCommutes (hq.trans_le hqm) f (star (hardySphereCoordinate m j))
    rwa [sphereToeplitz_star] at h
  · exact compactCommutes_compact _ _ ((hardyKoszulRadialCorrection_compact hq hqm).comp_clm _)

/-- Every scalar continuous Toeplitz symbol commutes modulo compacts with
every true face-to-face entry of the index-one operator. -/
theorem hardyPhysicalKoszulEntry_compactCommutes {m : ℕ} (hm : 0 < m)
    (t s : KoszulFaces (Fin m)) (f : C(HardySphere m,ℂ)) :
    CompactCommutes (sphereToeplitz m f) (hardyPhysicalKoszulEntry hm t s) := by
  classical
  by_cases he : ∃ j, koszulFlip j t = s
  · obtain ⟨j,ht⟩ := he
    subst s
    cases h : t j with
    | true =>
      rw [hardyPhysicalKoszulEntry_adjoint,hardyPhysicalKoszulEntry_down hm t j h]
      rw [map_smulₛₗ]
      exact (edgeAdjoint_compactCommutes _ _ _ _).smul_right _
    | false =>
      have hj : koszulFlip j t j = true := by simp [koszulFlip,h]
      have hd := hardyPhysicalKoszulEntry_down hm (koszulFlip j t) j hj
      rw [koszulFlip_self] at hd
      rw [hd]
      exact (edge_compactCommutes _ _ _ _).smul_right _
  · rw [hardyPhysicalKoszulEntry_nonedge hm t s (not_exists.mp he)]
    exact compactCommutes_zero _

end CriticalEmbedding.SignedPencils.P02
