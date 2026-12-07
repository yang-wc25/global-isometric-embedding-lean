import CriticalEmbedding.Stress.NonpolarHeights
import CriticalEmbedding.Stress.SphereHemisphereChart
import CriticalEmbedding.Installation.PulseRotation
import CriticalEmbedding.Stress.ReferenceNormalSphereFamily

open CriticalEmbedding.Stress CriticalEmbedding.Installation
open Manifold GlobalEmbedding.Paper
open scoped BigOperators

universe u v w z

namespace CriticalEmbedding.Installation.PulseRotation

/-- The rotation of the four-column energy space takes the initial coefficient
    to the actual normalized coefficient at every real time. -/
theorem rotation_fourEnergyColumns_coefficientSpherePath {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (hR : 0 < R) (A H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (hA : (∑ i : Fin 4, ‖A (EuclideanSpace.single i 1)‖ ^ 2) = R ^ 2)
    (hH : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) A H = 0) :
    ∀ t : ℝ,
      let a := fourEnergyColumns A
      let P := fourEnergyColumns (coefficientSpherePath R A H t)
      PulseRotation.rotation (R⁻¹ • a) (R⁻¹ • P) a = P
  := by
  have henergy (T : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) :
      ‖fourEnergyColumns T‖ ^ 2 =
        columnEnergy (fun i : Fin 4 ↦ T (EuclideanSpace.single i 1)) := by
    calc
      _ = ∑ i : Fin 4, ‖fourEnergyColumns T i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 ↦ E) (fourEnergyColumns T)
      _ = _ := by
        change (∑ i : Fin 4, ‖T (EuclideanSpace.basisFun (Fin 4) ℝ i)‖ ^ 2) =
          ∑ i : Fin 4, ‖T (EuclideanSpace.single i 1)‖ ^ 2
        simp only [EuclideanSpace.basisFun_apply]
  let a := fourEnergyColumns A
  let v := fourEnergyColumns H
  have ha : ‖a‖ = R := by
    calc
      ‖a‖ = Real.sqrt (‖a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg a)).symm
      _ = Real.sqrt (R ^ 2) := congrArg Real.sqrt ((henergy A).trans hA)
      _ = R := Real.sqrt_sq hR.le
  have hav : inner ℝ a v = 0 := hH
  intro t
  let P := fourEnergyColumns (coefficientSpherePath R A H t)
  change PulseRotation.rotation (R⁻¹ • a) (R⁻¹ • P) a = P
  have hpath : P = hemispherePoint R a (t • v) := by
    calc
      P = energyRadiusFactor R (columnEnergy (fun i : Fin 4 ↦ H (EuclideanSpace.single i 1))) t •
          (a + t • v) := PiLp.ext (fun _ ↦ rfl)
      _ = energyRadiusFactor R (‖v‖ ^ 2) t • (a + t • v) :=
        congrArg (fun q ↦ energyRadiusFactor R q t • (a + t • v)) (henergy H).symm
      _ = _ := (hemispherePoint_smul R a v t).symm
  have htv : inner ℝ a (t • v) = 0 := by rw [real_inner_smul_right, hav, mul_zero]
  have hP : ‖P‖ = R ∧ 0 < inner ℝ a P := by
    rw [hpath]
    exact hemispherePoint_mem hR ha htv
  have hunit (x : PiLp 2 (fun _ : Fin 4 ↦ E)) (hx : ‖x‖ = R) : ‖R⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hx, inv_mul_cancel₀ hR.ne']
  have hpos : 0 < inner ℝ (R⁻¹ • a) (R⁻¹ • P) := by
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hR) (mul_pos (inv_pos.mpr hR) hP.2)
  apply smul_right_injective (PiLp 2 (fun _ : Fin 4 ↦ E)) (inv_ne_zero hR.ne')
  simpa only [map_smul] using
    PulseRotation.rotation_sends_held (R⁻¹ • a) (R⁻¹ • P) (hunit a ha) (hunit P hP.1)
      (add_pos zero_lt_one hpos).ne'

/-- The same coefficient path stays on the prescribed energy sphere and in
    the open hemisphere of its initial four-column vector. -/
theorem fourEnergyColumns_coefficientSpherePath_mem_hemisphere
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (hR : 0 < R) (A H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (hA : (∑ i : Fin 4, ‖A (EuclideanSpace.single i 1)‖ ^ 2) = R ^ 2)
    (hH : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) A H = 0) :
    ∀ t : ℝ,
      let a := fourEnergyColumns A
      let P := fourEnergyColumns (coefficientSpherePath R A H t)
      ‖P‖ = R ∧ 0 < inner ℝ a P := by
  have norm_of_energy (T : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
      (hT : (∑ i : Fin 4, ‖T (EuclideanSpace.single i 1)‖ ^ 2) = R ^ 2) :
      ‖fourEnergyColumns T‖ = R := by
    have hs := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 ↦ E) (fourEnergyColumns T)
    change ‖fourEnergyColumns T‖ ^ 2 =
      ∑ i : Fin 4, ‖T (EuclideanSpace.basisFun (Fin 4) ℝ i)‖ ^ 2 at hs
    simp only [EuclideanSpace.basisFun_apply] at hs
    calc
      _ = Real.sqrt (‖fourEnergyColumns T‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (R ^ 2) := congrArg Real.sqrt (hs.trans hT)
      _ = R := Real.sqrt_sq hR.le
  intro t
  let a := fourEnergyColumns A
  let v := fourEnergyColumns H
  let P := fourEnergyColumns (coefficientSpherePath R A H t)
  let q := columnEnergy (fun i : Fin 4 ↦ H (EuclideanSpace.single i 1))
  change ‖P‖ = R ∧ 0 < inner ℝ a P
  refine ⟨norm_of_energy _ (coefficientSpherePath_energy hR A H hA hH t), ?_⟩
  have ha : ‖a‖ = R := norm_of_energy A hA
  have hav : inner ℝ a v = 0 := hH
  have hP : P = energyRadiusFactor R q t • (a + t • v) := PiLp.ext (fun _ ↦ rfl)
  have hq : 0 ≤ q := columnEnergy_nonneg _
  have hscale : 0 < energyRadiusFactor R q t :=
    div_pos hR (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hR 2)
      (mul_nonneg (sq_nonneg t) hq)))
  rw [hP, real_inner_smul_right, inner_add_right, real_inner_smul_right, hav,
    mul_zero, add_zero, real_inner_self_eq_norm_sq, ha]
  exact mul_pos hscale (pow_pos hR 2)

private theorem normalized_inner_denominator_gt_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ℝ) (hR : 0 < R) (a p : V) (hp : 0 < inner ℝ a p) :
    1 < 1 + inner ℝ (R⁻¹ • a) (R⁻¹ • p) := by
  rw [real_inner_smul_left, real_inner_smul_right]
  exact lt_add_of_pos_right 1
    (mul_pos (inv_pos.mpr hR) (mul_pos (inv_pos.mpr hR) hp))

/-- The same rotation and hemisphere estimates apply to the actual normal
    sphere spray at a fixed mark, with the same ambient parameter direction. -/
theorem rotation_referenceNormalSphereSpray
    {E : Type u} {H : Type v} {M : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M)
    (R χ : Y → ℝ)
    (A : Y → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : Y) (hR : 0 < R y) (hχ : χ y = 1)
    (hA : ∀ u, A y u ∈ normalSpace (I := I) f (π y))
    (henergy : (∑ i : Fin 4, ‖A y (EuclideanSpace.single i 1)‖ ^ 2) = (R y) ^ 2)
    (K : EuclideanSpace ℝ (Fin 4) →L[ℝ] normalSpace (I := I) f (π y))
    (hK : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ)
      ((A y).codRestrict (normalSpace (I := I) f (π y)) hA).toLinearMap K.toLinearMap = 0) :
    ∀ s : ℝ,
      let S := normalSpace (I := I) f (π y)
      let a := fourEnergyColumns ((A y).codRestrict S hA).toLinearMap
      let P := fourEnergyColumns
        ((referenceNormalSphereSpray (I := I) f π R χ A (s • (S.subtypeL.comp K)) 1 y).codRestrict S
          (referenceNormalSphereSpray_normal (I := I) f π R χ A
            (s • (S.subtypeL.comp K)) 1 y hA))
      ‖P‖ = R y ∧ 0 < inner ℝ a P ∧
        1 < 1 + inner ℝ ((R y)⁻¹ • a) ((R y)⁻¹ • P) ∧
        PulseRotation.rotation ((R y)⁻¹ • a) ((R y)⁻¹ • P) a = P := by
  intro s
  let S := normalSpace (I := I) f (π y)
  let A₀ := ((A y).codRestrict S hA).toLinearMap
  let P :=
    (referenceNormalSphereSpray (I := I) f π R χ A (s • (S.subtypeL.comp K)) 1 y).codRestrict S
      (referenceNormalSphereSpray_normal (I := I) f π R χ A
        (s • (S.subtypeL.comp K)) 1 y hA)
  have hP : P = coefficientSpherePath (R y) A₀ K.toLinearMap s := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact referenceNormalSphereSpray_eq_coefficientSpherePath (I := I)
      f π R χ A y hχ hA K hK s u
  change ‖fourEnergyColumns P‖ = R y ∧
    0 < inner ℝ (fourEnergyColumns A₀) (fourEnergyColumns P) ∧
    1 < 1 + inner ℝ ((R y)⁻¹ • fourEnergyColumns A₀) ((R y)⁻¹ • fourEnergyColumns P) ∧
    PulseRotation.rotation ((R y)⁻¹ • fourEnergyColumns A₀) ((R y)⁻¹ • fourEnergyColumns P)
      (fourEnergyColumns A₀) = fourEnergyColumns P
  rw [hP]
  have henergy₀ : (∑ i : Fin 4, ‖A₀ (EuclideanSpace.single i 1)‖ ^ 2) = (R y) ^ 2 := henergy
  have hhem := fourEnergyColumns_coefficientSpherePath_mem_hemisphere
    (R y) hR A₀ K.toLinearMap henergy₀ hK s
  refine ⟨hhem.1, hhem.2, ?_,
    rotation_fourEnergyColumns_coefficientSpherePath (R y) hR A₀ K.toLinearMap henergy₀ hK s⟩
  exact normalized_inner_denominator_gt_one (R y) hR _ _ hhem.2

end CriticalEmbedding.Installation.PulseRotation
