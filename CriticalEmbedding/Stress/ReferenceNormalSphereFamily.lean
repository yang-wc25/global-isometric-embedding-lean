import CriticalEmbedding.Stress.ReferenceNormalSphereSpray
import CriticalEmbedding.Stress.LocalSphereSpan
import CriticalEmbedding.Stress.SphereHemisphereChart
import GlobalEmbedding.Paper.HilbertSchmidtCoordinateNorm
import GlobalEmbedding.Paper.ManifoldFiniteOperatorSmoothness

open Manifold GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.Stress

universe u v w z u' v' w'

theorem referenceNormalSphereSpray_parameter_hasDerivAt {E : Type u} {H : Type v} {M : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M)
    (R χ : Y → ℝ)
    (A : Y → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : Y) (hr : 0 < R y) (hc : χ y = 1)
    (K : EuclideanSpace ℝ (Fin 4) →L[ℝ] normalSpace (I := I) f (π y))
    (hK : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A y).toLinearMap
      (((normalSpace (I := I) f (π y)).subtypeL.comp K).toLinearMap) = 0) :
    ∃ a : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N), ∀ u,
      HasDerivAt (fun s : ℝ ↦ referenceNormalSphereSpray (I := I) f π R χ A (s • a) 1 y u)
        (K u : EuclideanSpace ℝ (Fin N)) 0
  := by
  obtain ⟨a, ha⟩ := referenceNormalSphereSpray_realizes (I := I) f π R χ A y hr hc K hK
  have ht (s : ℝ) :
      referenceNormalSphereTangent (I := I) f π R χ A (s • a) y =
        s • referenceNormalSphereTangent (I := I) f π R χ A a y := by
    let B := (referenceNormalFourColumns (I := I) f (π y) a).toLinearMap
    have hB : (referenceNormalFourColumns (I := I) f (π y) (s • a)).toLinearMap = s • B := by
      rw [map_smul]
      exact ContinuousLinearMap.toLinearMap_smul s _
    unfold referenceNormalSphereTangent supportedCoefficientTangent
    rw [hB]
    simp only [hc, one_smul, map_smul, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul, one_mul, B]
  let T := referenceNormalSphereTangent (I := I) f π R χ A a y
  have hline (s : ℝ) :
      referenceNormalSphereSpray (I := I) f π R χ A (s • a) 1 y =
        referenceNormalSphereSpray (I := I) f π R χ A a s y := by
    unfold referenceNormalSphereSpray
    rw [ht s]
    have he : columnEnergy (fun i : Fin 4 ↦ (s • T) (EuclideanSpace.single i 1)) =
        s ^ 2 * columnEnergy (fun i : Fin 4 ↦ T (EuclideanSpace.single i 1)) :=
      columnEnergy_smul s _
    change coefficientSpherePath (R y) (A y).toLinearMap (s • T) 1 =
      coefficientSpherePath (R y) (A y).toLinearMap T s
    simp only [coefficientSpherePath, he, energyRadiusFactor, one_pow, one_mul, one_smul]
  refine ⟨a, fun u ↦ ?_⟩
  have hcurve :
      (fun s : ℝ ↦ referenceNormalSphereSpray (I := I) f π R χ A (s • a) 1 y u) =
        fun s : ℝ ↦ referenceNormalSphereSpray (I := I) f π R χ A a s y u := by
    funext s
    rw [hline s]
  rw [hcurve]
  exact ha u

theorem referenceNormalSphereSpray_eq_coefficientSpherePath {E : Type u} {H : Type v} {M : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M)
    (R χ : Y → ℝ)
    (A : Y → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : Y) (hc : χ y = 1)
    (hA : ∀ u, A y u ∈ normalSpace (I := I) f (π y))
    (K : EuclideanSpace ℝ (Fin 4) →L[ℝ] normalSpace (I := I) f (π y))
    (hK : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ)
      ((A y).codRestrict (normalSpace (I := I) f (π y)) hA).toLinearMap K.toLinearMap = 0) :
    ∀ (s : ℝ) (u : EuclideanSpace ℝ (Fin 4)),
      referenceNormalSphereSpray (I := I) f π R χ A
          (s • ((normalSpace (I := I) f (π y)).subtypeL.comp K)) 1 y u =
        ↑(coefficientSpherePath (R y)
          ((A y).codRestrict (normalSpace (I := I) f (π y)) hA).toLinearMap K.toLinearMap s u)
  := by
  let a := (normalSpace (I := I) f (π y)).subtypeL.comp K
  have hp : referenceNormalFourColumns (I := I) f (π y) a = a :=
    referenceNormalFourColumns_fixes (I := I) f (π y) K
  have hrad : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ)
      (A y).toLinearMap a.toLinearMap = 0 := hK
  intro s u
  have hproj : referenceNormalFourColumns (I := I) f (π y) (s • a) = s • a := by
    rw [map_smul, hp]
  have hT : referenceNormalSphereTangent (I := I) f π R χ A (s • a) y =
      s • a.toLinearMap := by
    unfold referenceNormalSphereTangent
    rw [hproj]
    change χ y • (s • a.toLinearMap -
      (coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A y).toLinearMap
        (s • a.toLinearMap) / (R y) ^ 2) • (A y).toLinearMap) = s • a.toLinearMap
    rw [map_smul, hrad, smul_zero, zero_div, zero_smul, sub_zero, hc, one_smul]
  have he : columnEnergy (fun i : Fin 4 ↦ (s • a.toLinearMap) (EuclideanSpace.single i 1)) =
      s ^ 2 * columnEnergy (fun i : Fin 4 ↦ a.toLinearMap (EuclideanSpace.single i 1)) :=
    columnEnergy_smul s _
  calc
    referenceNormalSphereSpray (I := I) f π R χ A (s • a) 1 y u =
        coefficientSpherePath (R y) (A y).toLinearMap a.toLinearMap s u := by
      unfold referenceNormalSphereSpray
      rw [hT]
      simp only [coefficientSpherePath, he, energyRadiusFactor, one_pow, one_mul, one_smul]
    _ = _ := rfl

theorem referenceNormalSphereSpray_hasFDerivAt_parameter {E : Type u} {H : Type v} {M : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M)
    (R χ : Y → ℝ)
    (A : Y → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : Y) (hr : 0 < R y) :
    let P := EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N)
    ∃ L : P →L[ℝ] P,
      HasFDerivAt (fun a : P ↦
        (referenceNormalSphereSpray (I := I) f π R χ A a 1 y).toContinuousLinearMap) L 0 ∧
      ∀ a : P, L a =
        (referenceNormalSphereTangent (I := I) f π R χ A a y).toContinuousLinearMap
  := by
  let D := EuclideanSpace ℝ (Fin 4)
  let V := EuclideanSpace ℝ (Fin N)
  let P := D →L[ℝ] V
  let Flat := EuclideanSpace ℝ (Fin (N * 4))
  let pack : (D →ₗ[ℝ] V) ≃ₗ[ℝ] P := LinearMap.toContinuousLinearMap
  let C : (D →ₗ[ℝ] V) →ₗ[ℝ] (D →ₗ[ℝ] V) :=
    chartTangentProjection R χ (fun z ↦ (A z).toLinearMap) y
  let normalProj : P →L[ℝ] P := referenceNormalFourColumns (I := I) f (π y)
  let T (a : P) : D →ₗ[ℝ] V := referenceNormalSphereTangent (I := I) f π R χ A a y
  let L : P →L[ℝ] P :=
    (pack.toLinearMap.comp (C.comp (pack.symm.toLinearMap.comp normalProj.toLinearMap))).toContinuousLinearMap
  have hL (a : P) : L a = pack (T a) := by
    change pack (C (normalProj a).toLinearMap) = pack (T a)
    exact congrArg (fun k : D →ₗ[ℝ] V ↦ pack k)
      (chartTangentProjection_apply R χ (fun z ↦ (A z).toLinearMap) y (normalProj a).toLinearMap)
  refine ⟨L, ?_, hL⟩
  let e : Flat ≃L[ℝ] P := (hilbertSchmidtCoordinateEquiv 4 N).toContinuousLinearEquiv
  let B : P →L[ℝ] Flat := e.symm.toContinuousLinearMap.comp L
  have heB (a : P) : e (B a) = L a := e.apply_symm_apply (L a)
  have hnorm (a : P) : ‖B a‖ ^ 2 =
      columnEnergy (fun j : Fin 4 ↦ (L a) (EuclideanSpace.single j 1)) := by
    have h := hilbertSchmidt_coordinate_norm 4 N (B a)
    change ‖B a‖ ^ 2 =
      columnEnergy (fun j : Fin 4 ↦ (e (B a)) (EuclideanSpace.single j 1)) at h
    simpa only [heB a] using h
  have hfun : (fun a : P ↦
      (referenceNormalSphereSpray (I := I) f π R χ A a 1 y).toContinuousLinearMap) =
      (fun a : P ↦ e (hemispherePoint (R y) (e.symm (A y)) (B a))) := by
    funext a
    have hq : columnEnergy (fun j : Fin 4 ↦ T a (EuclideanSpace.single j 1)) = ‖B a‖ ^ 2 := by
      have hcols : (fun j : Fin 4 ↦ T a (EuclideanSpace.single j 1)) =
          (fun j : Fin 4 ↦ (L a) (EuclideanSpace.single j 1)) := by
        funext j
        let u : D := EuclideanSpace.single j 1
        change (T a) u = (L a) u
        calc
          (T a) u = (pack (T a)) u := by
            with_unfolding_all exact (congrFun (LinearMap.coe_toContinuousLinearMap' (T a)) u).symm
          _ = (L a) u := congrArg (fun q : P ↦ q u) (hL a).symm
      exact (congrArg (fun c : Fin 4 → V ↦ columnEnergy c) hcols).trans (hnorm a).symm
    have hA' : pack (A y).toLinearMap = A y := pack.apply_symm_apply (A y)
    change pack (energyRadiusFactor (R y)
      (columnEnergy (fun j : Fin 4 ↦ T a (EuclideanSpace.single j 1))) 1 •
      ((A y).toLinearMap + (1 : ℝ) • T a)) =
      e (hemispherePoint (R y) (e.symm (A y)) (B a))
    simp only [hq, energyRadiusFactor, hemispherePoint, one_pow, one_mul, one_smul,
      map_smul, map_add, hA', ← hL a, e.apply_symm_apply, heB a]
  have hh : HasFDerivAt (hemispherePoint (R y) (e.symm (A y)))
      (ContinuousLinearMap.id ℝ Flat) (B 0) := by
    rw [map_zero]
    exact hemispherePoint_hasFDerivAt_zero hr (e.symm (A y))
  have hi := hh.comp (0 : P) B.hasFDerivAt
  have ho := e.toContinuousLinearMap.hasFDerivAt.comp (0 : P) hi
  have hd : e.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ Flat).comp B) = L := by
    apply ContinuousLinearMap.ext
    intro a
    exact e.apply_symm_apply (L a)
  rw [hfun]
  simp only [Function.comp_def, hd, ContinuousLinearEquiv.coe_coe] at ho
  with_unfolding_all exact ho

theorem referenceNormalSphereSpray_contMDiff_operator {E : Type u} {H : Type v} {M : Type w} {EY : Type u'} {HY : Type v'} {Y : Type w'}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    {N : ℕ} (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : Y → ℝ)
    (A : Y → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x))
    (hπ : ContMDiff IY I ∞ π) (hR : ∀ y, 0 < R y)
    (hRs : ContMDiff IY 𝓘(ℝ) ∞ R) (hχ : ContMDiff IY 𝓘(ℝ) ∞ χ)
    (hAs : ContMDiff IY
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞ A) :
    ContMDiff ((𝓘(ℝ).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N))).prod IY)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞
      (fun z : (ℝ × (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N))) × Y ↦
        LinearMap.toContinuousLinearMap
          (referenceNormalSphereSpray (I := I) f π R χ A z.1.2 z.1.1 z.2))
  := by
  intro z
  apply (GlobalEmbedding.Paper.manifold_finite_operator_smooth_iff _ z).2
  intro u
  exact (referenceNormalSphereSpray_joint (I := I) (IY := IY) f π R χ A
    hf hinj hπ hR hRs hχ hAs u) z

end CriticalEmbedding.Stress
