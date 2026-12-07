import CriticalEmbedding.SignedPencils.P02.HardyMonomialMoments
import CriticalEmbedding.SignedPencils.P02.CompactCommutators
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! # Compact commutators of the genuine Hardy coordinate shifts

On polynomials of total degree `k`, the commutator is
`(δᵢⱼ - Sⱼ Sᵢ*)/(m+k)`. The scalar factor is a compact diagonal operator
on the Hilbert basis. This proves the compactness required in TeX 1686–1705.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Metric MeasureTheory Set
open scoped lp ENNReal

private def boundedDiagonal {ι : Type*} (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  lp.mapCLM 2 (fun i => (w i : ℂ) • (1 : ℂ →L[ℂ] ℂ)) zero_le_one
    (fun i => by simpa [norm_smul,Real.norm_eq_abs] using hw i)

private theorem boundedDiagonal_apply {ι : Type*} (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (x : ℓ²(ι,ℂ)) (i : ι) : boundedDiagonal w hw x i = (w i : ℂ) * x i := rfl

private theorem boundedDiagonal_compact {ι : Type*} (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (hfin : ∀ δ : ℝ, 0 < δ → {i | δ ≤ |w i|}.Finite) :
    IsCompactOperator (boundedDiagonal w hw) := by
  classical
  apply (isClosed_setOfPred_isCompactOperator :
    IsClosed {f : ℓ²(ι,ℂ) →L[ℂ] ℓ²(ι,ℂ) | IsCompactOperator f}).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  let s := (hfin δ hδ).toFinset
  let v (i : ι) := if i ∈ s then w i else 0
  have hv (i : ι) : |v i| ≤ 1 := by by_cases h : i ∈ s <;> simp [v,h,hw]
  let F := boundedDiagonal v hv
  let ev : F.range →ₗ[ℂ] (s → ℂ) :=
    LinearMap.pi fun i => (lp.evalₗ (𝕜 := ℂ) (fun _ : ι => ℂ) 2 i.val).comp F.range.subtype
  have hev : Function.Injective ev := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
    apply Subtype.ext
    apply lp.ext
    funext i
    by_cases hi : i ∈ s
    · exact congrFun h ⟨i,hi⟩
    · simp [F,boundedDiagonal_apply,v,hi]
  letI : FiniteDimensional ℂ F.range := FiniteDimensional.of_injective ev hev
  letI : LocallyCompactSpace F.range := .of_finiteDimensional_of_complete ℂ F.range
  refine ⟨F, (isCompactOperator_of_locallyCompactSpace_dom F.rangeRestrict).clm_comp F.range.subtypeL, ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (b := δ) _ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_bound _ hδ.le
  intro x
  calc
    ‖(boundedDiagonal w hw - F) x‖ ≤ ‖(δ : ℂ) • x‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      change ‖(w i : ℂ) * x i - (v i : ℂ) * x i‖ ≤ ‖(δ : ℂ) * x i‖
      by_cases hi : i ∈ s
      · simp only [v,if_pos hi,sub_self,norm_zero]
        exact norm_nonneg _
      · have hi' : |w i| < δ := by
          simpa [s,not_le] using hi
        simp only [v,if_neg hi,Complex.ofReal_zero,zero_mul,sub_zero,norm_mul,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        exact mul_le_mul_of_nonneg_right hi'.le (norm_nonneg _)
    _ = δ * ‖x‖ := by
      rw [norm_smul (δ : ℂ) x,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]

section HilbertDiagonal

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A real diagonal multiplier expressed in a specified genuine Hilbert basis. -/
def hilbertDiagonal (b : HilbertBasis ι ℂ H) (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) : H →L[ℂ] H :=
  let e := b.repr.toContinuousLinearEquiv
  e.symm.toContinuousLinearMap.comp ((boundedDiagonal w hw).comp e.toContinuousLinearMap)

theorem hilbertDiagonal_compact (b : HilbertBasis ι ℂ H) (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (hfin : ∀ δ : ℝ, 0 < δ → {i | δ ≤ |w i|}.Finite) : IsCompactOperator (hilbertDiagonal b w hw) :=
  ((boundedDiagonal_compact w hw hfin).comp_clm b.repr.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem hilbertDiagonal_basis (b : HilbertBasis ι ℂ H) (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) (a : ι) :
    hilbertDiagonal b w hw (b a) = (w a : ℂ) • b a := by
  classical
  apply b.repr.injective
  change b.repr (b.repr.symm (boundedDiagonal w hw (b.repr (b a)))) = b.repr ((w a : ℂ) • b a)
  rw [b.repr.apply_symm_apply,map_smul,b.repr_self]
  apply lp.ext
  funext i
  by_cases hi : i = a
  · subst i
    simp [boundedDiagonal_apply]
  · simp [boundedDiagonal_apply,lp.single_apply_ne _ _ _ hi,hi]

end HilbertDiagonal

private def hardyDegree {m : ℕ} (a : Fin m → ℕ) : ℝ := m + ∑ i, (a i : ℝ)

private theorem hardyDegree_pos {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) : 0 < hardyDegree a :=
  add_pos_of_pos_of_nonneg (by exact_mod_cast hm) (Finset.sum_nonneg (by intros; positivity))

private theorem hardyDegree_add_unit {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    hardyDegree (monomialUnitIndex j + a) = hardyDegree a + 1 := by
  simp [hardyDegree,monomialUnitIndex,Finset.sum_add_distrib,add_assoc,add_left_comm,add_comm]

private def hardyReciprocal {m : ℕ} (a : Fin m → ℕ) : ℝ := 1/hardyDegree a

private theorem hardyReciprocal_bound {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) :
    |hardyReciprocal a| ≤ 1 := by
  rw [hardyReciprocal,abs_of_pos (one_div_pos.mpr (hardyDegree_pos hm a))]
  apply (div_le_iff₀ (hardyDegree_pos hm a)).mpr
  rw [one_mul]
  exact (by exact_mod_cast (show 1 ≤ m from hm) : (1:ℝ) ≤ m).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))

private theorem hardyReciprocal_finite {m : ℕ} (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    {a : Fin m → ℕ | δ ≤ |hardyReciprocal a|}.Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  let box (u : Fin m → Fin (n+1)) : Fin m → ℕ := fun i => (u i).val
  apply (Set.finite_range box).subset
  intro a ha
  change δ ≤ |1/hardyDegree a| at ha
  rw [abs_of_pos (one_div_pos.mpr (hardyDegree_pos hm a))] at ha
  have hD : hardyDegree a ≤ 1/δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa only [mul_comm] using (le_div_iff₀ (hardyDegree_pos hm a)).mp ha
  have hbound (i : Fin m) : a i < n := by
    have hle : (a i : ℝ) ≤ ∑ j, (a j : ℝ) :=
      Finset.single_le_sum (fun j _ => Nat.cast_nonneg (a j)) (Finset.mem_univ i)
    have hle' : (a i : ℝ) ≤ hardyDegree a := hle.trans (le_add_of_nonneg_left (Nat.cast_nonneg m))
    exact_mod_cast (hle'.trans hD).trans_lt hn
  exact ⟨fun i => ⟨a i, Nat.lt_succ_of_lt (hbound i)⟩, rfl⟩

def hardyInverseDegree {m : ℕ} (hm : 0 < m) : sphereHardySpace m →L[ℂ] sphereHardySpace m :=
  hilbertDiagonal (hardyMonomialBasis hm) hardyReciprocal (hardyReciprocal_bound hm)

theorem hardyInverseDegree_compact {m : ℕ} (hm : 0 < m) : IsCompactOperator (hardyInverseDegree hm) :=
  hilbertDiagonal_compact _ _ _ (hardyReciprocal_finite hm)

private theorem hardyInverseDegree_basis {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) :
    hardyInverseDegree hm (hardyMonomialBasis hm a) =
      (hardyReciprocal a : ℂ) • hardyMonomialBasis hm a :=
  hilbertDiagonal_basis _ _ _ _

private theorem hardyInverseDegree_monomial {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) :
    hardyInverseDegree hm (hardyMonomial a) = (hardyReciprocal a : ℂ) • hardyMonomial a := by
  have hn : (‖hardyMonomial a‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hardyMonomial_ne_zero hm a))
  have he : (‖hardyMonomial a‖ : ℂ) • hardyMonomialBasis hm a = hardyMonomial a := by
    simp only [hardyMonomialBasis,HilbertBasis.coe_mk,normalizedHardyMonomial,smul_smul,
      mul_inv_cancel₀ hn,one_smul]
  calc
    _ = hardyInverseDegree hm ((‖hardyMonomial a‖ : ℂ) • hardyMonomialBasis hm a) := by rw [he]
    _ = _ := by rw [map_smul,hardyInverseDegree_basis,smul_comm,he]

abbrev hardyCoordinateShift {m : ℕ} (i : Fin m) : sphereHardySpace m →L[ℂ] sphereHardySpace m :=
  hardyToeplitz (hardySurfaceMeasure m) (sphereHolomorphicPolynomials m) (hardySphereCoordinate m i)

private theorem hardy_ext_inner {m : ℕ} (hm : 0 < m) {x y : sphereHardySpace m}
    (h : ∀ b, inner ℂ (hardyMonomial b) x = inner ℂ (hardyMonomial b) y) : x = y := by
  apply (hardyMonomialBasis hm).repr.injective
  apply lp.ext
  funext b
  simp only [HilbertBasis.repr_apply_apply,hardyMonomialBasis,HilbertBasis.coe_mk,
    normalizedHardyMonomial]
  rw [inner_smul_left (𝕜 := ℂ) (hardyMonomial b) x (‖hardyMonomial b‖ : ℂ)⁻¹,
    inner_smul_left (𝕜 := ℂ) (hardyMonomial b) y (‖hardyMonomial b‖ : ℂ)⁻¹,h b]

private def adjointWeight {m : ℕ} (a : Fin m → ℕ) (i : Fin m) : ℂ :=
  ((a i : ℂ) + 1) / (hardyDegree a : ℂ)

theorem hardyCoordinateAdjoint_succ {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (i : Fin m) :
    (hardyCoordinateShift i).adjoint (hardyMonomial (monomialUnitIndex i + a)) =
      adjointWeight a i • hardyMonomial a := by
  apply hardy_ext_inner hm
  intro b
  rw [ContinuousLinearMap.adjoint_inner_right,coordinateShift_monomial,
    inner_smul_right (𝕜 := ℂ) (hardyMonomial b) (hardyMonomial a) (adjointWeight a i)]
  by_cases h : b = a
  · subst b
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    have he : (hardyDegree a : ℂ) * (‖hardyMonomial (monomialUnitIndex i + a)‖ : ℂ)^2 =
        ((a i : ℂ) + 1) * (‖hardyMonomial a‖ : ℂ)^2 := by
      exact_mod_cast sphereMonomialMoment_succ a i
    unfold adjointWeight
    field_simp [Complex.ofReal_ne_zero.mpr (hardyDegree_pos hm a).ne'] <;>
      linear_combination he
  · have h' : monomialUnitIndex i + b ≠ monomialUnitIndex i + a :=
      fun he => h (add_left_cancel he)
    rw [show inner ℂ (hardyMonomial (monomialUnitIndex i+b))
          (hardyMonomial (monomialUnitIndex i+a)) = 0 from sphereMonomial_orthogonal h',
      show inner ℂ (hardyMonomial b) (hardyMonomial a) = 0 from sphereMonomial_orthogonal h,
      mul_zero]

theorem hardyCoordinateAdjoint_zero {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (i : Fin m)
    (hi : a i = 0) : (hardyCoordinateShift i).adjoint (hardyMonomial a) = 0 := by
  apply hardy_ext_inner hm
  intro b
  rw [ContinuousLinearMap.adjoint_inner_right,coordinateShift_monomial,inner_zero_right]
  apply sphereMonomial_orthogonal
  intro h
  have he := congrFun h i
  simp [monomialUnitIndex,hi] at he

private theorem hardy_operator_ext {m : ℕ} {F G : sphereHardySpace m →L[ℂ] sphereHardySpace m}
    (h : ∀ a, F (hardyMonomial a) = G (hardyMonomial a)) : F = G := by
  have hs : Submodule.span ℂ (Set.range (hardyMonomial (m := m))) ≤ (F-G).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact sub_eq_zero.mpr (h a)
  have ht := (hardyMonomial_total m).trans
    ((Submodule.span ℂ (Set.range (hardyMonomial (m := m)))).topologicalClosure_minimal
      hs (F-G).isClosed_ker)
  apply ContinuousLinearMap.ext
  intro x
  exact sub_eq_zero.mp (show (F-G) x = 0 from ht (show x ∈ (⊤ : Submodule ℂ _) from trivial))

private theorem split_monomial_index {m : ℕ} (a : Fin m → ℕ) (i : Fin m) :
    a i = 0 ∨ ∃ b, a = monomialUnitIndex i + b := by
  by_cases h : a i = 0
  · exact Or.inl h
  · refine Or.inr ⟨fun k => if k = i then a k - 1 else a k, ?_⟩
    funext k
    by_cases hk : k = i
    · subst k
      simp only [Pi.add_apply,monomialUnitIndex,eq_self,if_true]
      omega
    · simp [monomialUnitIndex,hk]

private def hardyCommutatorAt {m : ℕ} (i j : Fin m) (a : Fin m → ℕ) : Prop :=
  (hardyCoordinateShift i).adjoint (hardyMonomial (monomialUnitIndex j + a)) -
    hardyCoordinateShift j ((hardyCoordinateShift i).adjoint (hardyMonomial a)) =
      (hardyReciprocal a : ℂ) •
        ((if i = j then hardyMonomial a else 0) -
          hardyCoordinateShift j ((hardyCoordinateShift i).adjoint (hardyMonomial a)))

private theorem hardyCommutatorAt_zero {m : ℕ} (hm : 0 < m) (i j : Fin m) (a : Fin m → ℕ)
    (hi : a i = 0) : hardyCommutatorAt i j a := by
  unfold hardyCommutatorAt
  rw [hardyCoordinateAdjoint_zero hm a i hi,map_zero,sub_zero,sub_zero]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl,hardyCoordinateAdjoint_succ hm]
    have hs : adjointWeight a i = (hardyReciprocal a : ℂ) := by
      simp only [adjointWeight,hardyReciprocal,hi,Nat.cast_zero,zero_add,Complex.ofReal_div,
        Complex.ofReal_one]
    rw [hs]
  · have hz : (monomialUnitIndex j + a) i = 0 := by
      simp only [Pi.add_apply,monomialUnitIndex,if_neg hij,hi,zero_add]
    rw [hardyCoordinateAdjoint_zero hm _ i hz,if_neg hij,smul_zero]

private theorem hardyCommutatorAt_succ {m : ℕ} (hm : 0 < m) (i j : Fin m) (b : Fin m → ℕ) :
    hardyCommutatorAt i j (monomialUnitIndex i + b) := by
  have hd : (hardyDegree b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hardyDegree_pos hm b).ne'
  have hd' : (hardyDegree b : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show hardyDegree b + 1 ≠ 0 by linarith [hardyDegree_pos hm b])
  unfold hardyCommutatorAt
  rw [show monomialUnitIndex j + (monomialUnitIndex i + b) =
      monomialUnitIndex i + (monomialUnitIndex j + b) from add_left_comm _ _ _,
    hardyCoordinateAdjoint_succ hm,hardyCoordinateAdjoint_succ hm,map_smul,coordinateShift_monomial]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    have hs : adjointWeight (monomialUnitIndex i + b) i - adjointWeight b i =
        (hardyReciprocal (monomialUnitIndex i + b) : ℂ) * (1 - adjointWeight b i) := by
      simp only [adjointWeight,hardyReciprocal,hardyDegree_add_unit,Complex.ofReal_div,
        Complex.ofReal_one,Complex.ofReal_add,Pi.add_apply,monomialUnitIndex,eq_self,if_true,
        Nat.cast_add,Nat.cast_one]
      field_simp [hd,hd'] <;> ring
    calc
      _ = (adjointWeight (monomialUnitIndex i + b) i - adjointWeight b i) •
          hardyMonomial (monomialUnitIndex i + b) := (sub_smul _ _ _).symm
      _ = _ := by rw [hs,mul_smul,sub_smul,one_smul]
  · rw [if_neg hij,zero_sub]
    have hs : adjointWeight (monomialUnitIndex j + b) i - adjointWeight b i =
        -((hardyReciprocal (monomialUnitIndex i + b) : ℂ) * adjointWeight b i) := by
      simp only [adjointWeight,hardyReciprocal,hardyDegree_add_unit,Complex.ofReal_div,
        Complex.ofReal_one,Complex.ofReal_add,Pi.add_apply,monomialUnitIndex,if_neg hij,zero_add]
      field_simp [hd,hd'] <;> ring
    calc
      _ = (adjointWeight (monomialUnitIndex j + b) i - adjointWeight b i) •
          hardyMonomial (monomialUnitIndex j + b) := (sub_smul _ _ _).symm
      _ = _ := by rw [hs,neg_smul,mul_smul,smul_neg]

/-- Exact operator identity before passing to compact operators. -/
theorem hardyCoordinate_commutator_factor {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    (hardyCoordinateShift i).adjoint * hardyCoordinateShift j -
        hardyCoordinateShift j * (hardyCoordinateShift i).adjoint =
      ((if i = j then 1 else 0) - hardyCoordinateShift j * (hardyCoordinateShift i).adjoint) *
        hardyInverseDegree hm := by
  apply hardy_operator_ext
  intro a
  have h : hardyCommutatorAt i j a := by
    rcases split_monomial_index a i with h | ⟨b,hb⟩
    · exact hardyCommutatorAt_zero hm i j a h
    · rw [hb]
      exact hardyCommutatorAt_succ hm i j b
  rw [ContinuousLinearMap.mul_apply,hardyInverseDegree_monomial,map_smul]
  by_cases hij : i = j
  · simpa only [hardyCommutatorAt,if_pos hij,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply,coordinateShift_monomial,ContinuousLinearMap.one_apply] using h
  · simpa only [hardyCommutatorAt,if_neg hij,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply,coordinateShift_monomial,ContinuousLinearMap.zero_apply] using h

/-- Compact commutation of the actual compressed coordinate and adjoint. -/
theorem hardyCoordinate_compactCommutes {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    CompactCommutes (hardyCoordinateShift i).adjoint (hardyCoordinateShift j) := by
  rw [CompactCommutes,hardyCoordinate_commutator_factor hm]
  exact (hardyInverseDegree_compact hm).clm_comp
    ((if i = j then (1 : sphereHardySpace m →L[ℂ] sphereHardySpace m) else 0) -
      hardyCoordinateShift j * (hardyCoordinateShift i).adjoint)

end CriticalEmbedding.SignedPencils.P02
