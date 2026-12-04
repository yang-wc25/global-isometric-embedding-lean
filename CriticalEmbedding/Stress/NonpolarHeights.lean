import CriticalEmbedding.Stress.SpherePaths
import Mathlib.Data.Finset.Card

/-! At a nonpolar coefficient the differential of the scalar height is onto
already on the energy sphere. The named-row assembly can prescribe an entire
tangent coefficient at one label and use the other labels for compensation. -/

noncomputable section
open scoped InnerProductSpace BigOperators

namespace CriticalEmbedding.Stress

/-- The component of the Riesz vector orthogonal to the radial line, scaled
by the prescribed height divided by its squared norm, is a tangent lift. -/
theorem exists_nonpolar_height_tangent {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (A u : F) (hu : u ∉ Submodule.span ℝ {A}) (d : ℝ) :
    ∃ H : F, ⟪A, H⟫_ℝ = 0 ∧ ⟪u, H⟫_ℝ = d := by
  let K := Submodule.span ℝ {A}
  let h := u - K.starProjection u
  have ho : h ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (K := K) u
  have hn : h ≠ 0 := fun he => hu (K.starProjection_eq_self_iff.mp (sub_eq_zero.mp he).symm)
  have hA : ⟪A, h⟫_ℝ = 0 := (K.mem_orthogonal h).mp ho A (Submodule.mem_span_singleton_self A)
  have hp : ⟪K.starProjection u, h⟫_ℝ = 0 :=
    (K.mem_orthogonal h).mp ho _ (K.starProjection_apply_mem u)
  have hinner : ⟪u, h⟫_ℝ = ‖h‖ ^ 2 := by
    calc
      ⟪u, h⟫_ℝ = ⟪h + K.starProjection u, h⟫_ℝ := by rw [show h + K.starProjection u = u by simp [h]]
      _ = ‖h‖ ^ 2 := by rw [inner_add_left, hp, add_zero, real_inner_self_eq_norm_sq]
  refine ⟨(d / ‖h‖ ^ 2) • h, ?_, ?_⟩
  · rw [real_inner_smul_right, hA, mul_zero]
  · rw [real_inner_smul_right, hinner, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The four columns in the prescribed orthonormal energy coordinates, with
the Euclidean direct-sum inner product. -/
def fourEnergyColumns (A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) : PiLp 2 (fun _ : Fin 4 => E) :=
  WithLp.toLp 2 fun i => A (EuclideanSpace.basisFun (Fin 4) ℝ i)

/-- The Riesz representative of the physical reading A ↦ ⟪l,A r⟫. -/
def heightRieszColumns (l : E) (r : EuclideanSpace ℝ (Fin 4)) : PiLp 2 (fun _ : Fin 4 => E) :=
  WithLp.toLp 2 fun i => ⟪EuclideanSpace.basisFun (Fin 4) ℝ i, r⟫_ℝ • l

theorem inner_heightRieszColumns (l : E) (r : EuclideanSpace ℝ (Fin 4))
    (H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) :
    ⟪heightRieszColumns l r, fourEnergyColumns H⟫_ℝ = ⟪l, H r⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have expand : ∑ i, ⟪e i, r⟫_ℝ • H (e i) = H r := by
    simpa only [map_sum, map_smul] using congrArg H (e.sum_repr' r)
  change (∑ i, ⟪⟪e i, r⟫_ℝ • l, H (e i)⟫_ℝ) = _
  rw [← expand, inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_smul_right]

/-- One nonpolar, four-column sphere supplies any scalar reading without a
rank condition on A. The tangent equation is the existing radial functional. -/
theorem exists_nonpolar_fourColumn_reading (A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (l : E) (r : EuclideanSpace ℝ (Fin 4))
    (hnon : heightRieszColumns l r ∉ Submodule.span ℝ {fourEnergyColumns A}) (d : ℝ) :
    ∃ H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) A H = 0 ∧ ⟪l, H r⟫_ℝ = d := by
  obtain ⟨v, htan, hval⟩ := exists_nonpolar_height_tangent _ _ hnon d
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let H := e.toBasis.constr ℝ fun i => v i
  have hc : fourEnergyColumns H = v := by
    ext i
    exact e.toBasis.constr_basis ℝ _ i
  refine ⟨H, ?_, ?_⟩
  · change ⟪fourEnergyColumns A, fourEnergyColumns H⟫_ℝ = 0
    rwa [hc]
  · rw [← inner_heightRieszColumns, hc]
    exact hval

/-- A normalized path realizes the scalar tangent as an actual derivative
while preserving the supplied energy at all times. -/
theorem exists_nonpolar_height_path (A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (l : E) (r : EuclideanSpace ℝ (Fin 4))
    (hnon : heightRieszColumns l r ∉ Submodule.span ℝ {fourEnergyColumns A})
    (R : ℝ) (hR : 0 < R) (hA : (∑ i : Fin 4, ‖A (EuclideanSpace.single i 1)‖ ^ 2) = R ^ 2)
    (d : ℝ) : ∃ P : ℝ → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      P 0 = A ∧ (∀ s, (∑ i : Fin 4, ‖P s (EuclideanSpace.single i 1)‖ ^ 2) = R ^ 2) ∧
      (∀ x (n : WithTop ℕ∞), ContDiff ℝ n (fun s => P s x)) ∧
      HasDerivAt (fun s => ⟪l, P s r⟫_ℝ) d 0 := by
  obtain ⟨H, ht, hd⟩ := exists_nonpolar_fourColumn_reading A l r hnon d
  refine ⟨coefficientSpherePath R A H, coefficientSpherePath_zero hR _ _,
    coefficientSpherePath_energy hR _ _ hA ht, fun x n => coefficientSpherePath_contDiff_apply hR _ _ x n, ?_⟩
  rw [← hd]
  exact (innerSL ℝ l).hasFDerivAt.comp_hasDerivAt 0
    (coefficientSpherePath_hasDerivAt hR A H r)

/-- At a marked root, prescribe a whole tangent coefficient at one label and
any covector variation on the stress space. A genuine k-element list avoiding
the fixed label exists by the cardinal inequality and supplies detection. -/
theorem exists_nonpolar_readings_with_fixed_coefficient {W I : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I] [DecidableEq I]
    (row : I → W →ₗ[ℝ] ℝ) (i₀ : I) (k : ℕ) (hk : k ≤ Fintype.card I - 1)
    (κ : ℝ) (hκ : 0 < κ) (hfloor : ∀ s : Finset I, s.card = k → ∀ w,
      κ * ‖w‖ ^ 2 ≤ ∑ i ∈ s, (row i w) ^ 2)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (l : E) (r : I → EuclideanSpace ℝ (Fin 4))
    (hnon : ∀ i, i ≠ i₀ → heightRieszColumns l (r i) ∉ Submodule.span ℝ {fourEnergyColumns (A i)})
    (H₀ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (hH₀ : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A i₀) H₀ = 0)
    (target : W →ₗ[ℝ] ℝ) :
    ∃ H : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E, H i₀ = H₀ ∧
      (∀ i, coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A i) (H i) = 0) ∧
      ∀ w, ∑ i, row i w * ⟪l, H i (r i)⟫_ℝ = target w := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ.erase i₀).card by simpa [Finset.card_erase_of_mem] using hk)
  let t (i : I) : W →ₗ[ℝ] ℝ := if i = i₀ then 0 else row i
  have detect (w : W) (hw : ∀ i, t i w = 0) : w = 0 := by
    have hzero : ∑ i ∈ s, (row i w)^2 = 0 := Finset.sum_eq_zero fun i hi => by
      have hrow : row i w = 0 := by simpa [t, Finset.ne_of_mem_erase (hs hi)] using hw i
      simp [hrow]
    by_contra hn
    exact (not_le_of_gt (mul_pos hκ (pow_pos (norm_pos_iff.mpr hn) 2)))
      (hzero ▸ hfloor s hcard w)
  let a := ⟪l, H₀ (r i₀)⟫_ℝ
  let F := target - a • row i₀
  obtain ⟨d, hd⟩ := exists_tensor_sum_of_detects t detect F
  have vary (i : I) : ∃ H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A i) H = 0 ∧
      (i = i₀ → H = H₀) ∧ (i ≠ i₀ → ⟪l, H (r i)⟫_ℝ = d i) := by
    by_cases hi : i = i₀
    · subst i
      exact ⟨H₀, hH₀, fun _ => rfl, fun h => (h rfl).elim⟩
    · obtain ⟨H, ht, hv⟩ := exists_nonpolar_fourColumn_reading (A i) l (r i) (hnon i hi) (d i)
      exact ⟨H, ht, fun h => (hi h).elim, fun _ => hv⟩
  choose H htan hfix hval using vary
  refine ⟨H, hfix i₀ rfl, htan, ?_⟩
  intro w
  calc
    _ = ∑ i, ((t i w • d i) + if i = i₀ then row i₀ w * a else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = i₀
      · subst i
        simp [t, a, hfix i₀ rfl]
      · simp [t, hi, hval i hi, smul_eq_mul]
    _ = F w + row i₀ w * a := by rw [Finset.sum_add_distrib, hd]; simp
    _ = target w := by change target w - a * row i₀ w + row i₀ w * a = target w; ring

#print axioms exists_nonpolar_height_tangent
#print axioms inner_heightRieszColumns
#print axioms exists_nonpolar_fourColumn_reading
#print axioms exists_nonpolar_height_path
#print axioms exists_nonpolar_readings_with_fixed_coefficient

end CriticalEmbedding.Stress
