import CriticalEmbedding.Installation.NativeShapeTransform
import CriticalEmbedding.Foundations.Phase1.TensorInterfaces
import CriticalEmbedding.NewBatch09.Normal.InImageNormalStrain
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09

open Installation NewBatch09

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

theorem native_row_image_iff_physical_stress_annihilation
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (x : M) (hx : x ∈ e.source) (c : E n) (s : {r : ℝ // 0 < r}) (y : E n)
    (hy : c + (s : ℝ) • y = e x) (μ : ℝ) (hμ : μ ≠ 0)
    (U : Fin q → E n → E p) (W : E n →L[ℝ] E n →L[ℝ] ℝ)
    (hW : W.toLinearMap₁₂.IsSymm) :
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    let L := mvfderiv 𝓘(ℝ, E n) (fun z : M => (s : ℝ)⁻¹ • (e z - c)) x
    bilinearEntries n W ∈ (normalRowEntryMap μ f U y).range ↔
      ∀ Q : SymmetricSquare (TangentSpace 𝓘(ℝ, E n) x),
        (∀ i : Fin q, inner ℝ (U i y) (trueSecondForm F hF x Q : E p) = 0) →
          symmetricBilinearDescend W.toLinearMap₁₂ hW.eq
            (symmetricSquareLinearMap L.toLinearMap Q) = 0
    := by
  classical
  intro f L
  let V := TangentSpace 𝓘(ℝ, E n) x
  let B : SymmetricSquare V →ₗ[ℝ] (Fin q → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (U i y)).toLinearMap.comp
      ((normalSpace (I := 𝓘(ℝ, E n)) F x).subtype.comp (trueSecondForm F hF x))
  let reading : SymmetricSquare V →ₗ[ℝ] ℝ :=
    (symmetricBilinearDescend W.toLinearMap₁₂ hW.eq).comp
      (symmetricSquareLinearMap L.toLinearMap)
  let d := (s : ℝ) * μ
  have hd : d ≠ 0 := mul_ne_zero s.property.ne' hμ
  have hchart : e.MDifferentiable 𝓘(ℝ, E n) 𝓘(ℝ, E n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hchartDeriv : Function.Bijective (mvfderiv 𝓘(ℝ, E n) (e : M → E n) x) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x)).bijective.comp
      (hchart.mfderiv_bijective hx)
  have hL : Function.Bijective L := by
    dsimp only [L]
    rw [mvfderiv_native_chart_coordinates e he x hx c s]
    change Function.Bijective (fun v : V =>
      (s : ℝ)⁻¹ • mvfderiv 𝓘(ℝ, E n) (e : M → E n) x v)
    constructor
    · intro v w hvw
      apply hchartDeriv.injective
      simpa only [smul_smul, mul_inv_cancel₀ s.property.ne', one_smul] using
        congrArg (fun z : E n => (s : ℝ) • z) hvw
    · intro z
      obtain ⟨v, hv⟩ := hchartDeriv.surjective ((s : ℝ) • z)
      exact ⟨v, by rw [hv, smul_smul, inv_mul_cancel₀ s.property.ne', one_smul]⟩
  have hread (v w : V) :
      reading (symmetricSquareProduct V v w) = W (L v) (L w) := by
    change symmetricBilinearDescend W.toLinearMap₁₂ hW.eq
      (symmetricSquareLinearMap L.toLinearMap (symmetricSquareProduct V v w)) = _
    rw [Phase1.symmetricSquareLinearMap_product, symmetricBilinearDescend_product]
  have hrow (i : Fin q) (v w : V) :
      B (symmetricSquareProduct V v w) i =
        d * normalizedNormalShapeRow μ f (U i) y (L v) (L w) := by
    have hII := nativeProjectedHessian_rescaled_tangents F hF e he x hx c s y hy v w
    change (s : ℝ) • nativeProjectedHessian f y (L v) (L w) =
      (trueSecondForm F hF x (symmetricSquareProduct V v w) : E p) at hII
    change inner ℝ (U i y) (trueSecondForm F hF x (symmetricSquareProduct V v w) : E p) =
      ((s : ℝ) * μ) * (μ⁻¹ * inner ℝ (U i y) (nativeProjectedHessian f y (L v) (L w)))
    rw [← hII, real_inner_smul_right, mul_assoc (s : ℝ) μ, ← mul_assoc μ μ⁻¹,
      mul_inv_cancel₀ hμ, one_mul]
  let dualCoords := LinearEquiv.piRing ℝ ℝ (Fin q) ℝ
  let coeff (z : Fin q → ℝ) : E q :=
    (EuclideanSpace.equiv (Fin q) ℝ).symm (fun i => d * z i)
  have hcoeff (z : Fin q → ℝ) (i : Fin q) : coeff z i = d * z i := rfl
  have hsynthesis (z : Fin q → ℝ) (v w : V) :
      dualCoords.symm z (B (symmetricSquareProduct V v w)) =
        normalRowSynthesis μ f U y (coeff z) (L v) (L w) := by
    change (LinearEquiv.piRing ℝ ℝ (Fin q) ℝ).symm z _ = _
    rw [LinearEquiv.piRing_symm_apply, normalRowSynthesis_apply]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hrow, hcoeff]
    ring
  constructor
  · rintro ⟨a, ha⟩
    have hWrow : normalRowSynthesis μ f U y a = W :=
      bilinearEntries_injective n ha
    let z : Fin q → ℝ := fun i => d⁻¹ * a i
    have hza : coeff z = a := by
      ext i
      change d * (d⁻¹ * a i) = a i
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    have hequal : reading = (dualCoords.symm z).comp B := by
      apply (symmetricSquareRelations V).linearMap_qext
      apply TensorProduct.ext'
      intro v w
      change reading (symmetricSquareProduct V v w) =
        dualCoords.symm z (B (symmetricSquareProduct V v w))
      rw [hread, hsynthesis, hza, hWrow]
    intro Q hQ
    have hBQ : B Q = 0 := funext hQ
    change reading Q = 0
    rw [hequal, LinearMap.comp_apply, hBQ, map_zero]
  · intro hzero
    have hann : reading ∈ B.ker.dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator (W := B.ker) reading).mpr
      intro Q hQ
      have hBQ : B Q = 0 := hQ
      exact hzero Q (fun i => congrFun hBQ i)
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hann
    obtain ⟨ψ, hψ⟩ := hann
    let z := dualCoords ψ
    have hdual : dualCoords.symm z = ψ := dualCoords.symm_apply_apply ψ
    refine ⟨coeff z, ?_⟩
    change bilinearEntries n (normalRowSynthesis μ f U y (coeff z)) = bilinearEntries n W
    apply congrArg (bilinearEntries n)
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    obtain ⟨v, rfl⟩ := hL.surjective a
    obtain ⟨w, rfl⟩ := hL.surjective b
    calc
      normalRowSynthesis μ f U y (coeff z) (L v) (L w) =
          dualCoords.symm z (B (symmetricSquareProduct V v w)) := (hsynthesis z v w).symm
      _ = ψ (B (symmetricSquareProduct V v w)) := by rw [hdual]
      _ = reading (symmetricSquareProduct V v w) :=
        DFunLike.congr_fun hψ (symmetricSquareProduct V v w)
      _ = W (L v) (L w) := hread v w

open Set
open scoped BigOperators

theorem inImage_normal_strain_eqOn_of_physical_stress_annihilation
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : μ ≠ 0)
    (U : Fin q → E n → E p) (W : E n → E n →L[ℝ] E n →L[ℝ] ℝ)
    (O : Set (E n)) (hO : IsOpen O)
    (hchart : MapsTo (fun y : E n => c + (s : ℝ) • y) O e.target)
    (hW : ContDiffOn ℝ 1 W O) (hsym : ∀ y ∈ O, (W y).toLinearMap₁₂.IsSymm)
    (hU : ∀ i, DifferentiableOn ℝ (U i) O) :
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    (∀ i, ∀ y ∈ O, U i y ∈ (LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ) →
    (∀ i, ContDiffOn ℝ 1 (normalizedNormalShapeRow μ f (U i)) O) →
    (∀ y ∈ O, Function.Injective (normalRowEntryMap μ f U y)) →
    (∀ y, ∀ hy : y ∈ O,
      let x := e.symm (c + (s : ℝ) • y)
      let L := mvfderiv 𝓘(ℝ, E n) (fun z : M => (s : ℝ)⁻¹ • (e z - c)) x
      ∀ Q : SymmetricSquare (TangentSpace 𝓘(ℝ, E n) x),
        (∀ i : Fin q, inner ℝ (U i y) (trueSecondForm F hF x Q : E p) = 0) →
          symmetricBilinearDescend (W y).toLinearMap₁₂ (hsym y hy).eq
            (symmetricSquareLinearMap L.toLinearMap Q) = 0) →
    EqOn (fun y => μ⁻¹ • normalMixedTensor f
      (fun z => ∑ i, (inImageNormalCoefficient μ f U W z) i • U i z) y)
      (fun y => -W y) O := by
  intro f hn hrow hinj hstress
  have hf : ContDiffOn ℝ 2 f O := by
    intro y hy
    have hcoord : ContDiffAt ℝ 2 (F ∘ (e.symm : E n → M)) (c + (s : ℝ) • y) :=
      (((hF _).comp _ (contMDiffAt_symm_of_mem_maximalAtlas he (hchart hy))).contDiffAt).of_le
        (by norm_num)
    have haff : ContDiffAt ℝ 2 (fun z : E n => c + (s : ℝ) • z) y :=
      contDiffAt_const.add (contDiffAt_id.const_smul (s : ℝ))
    change ContDiffWithinAt ℝ 2 (fun z : E n => (s : ℝ)⁻¹ •
      ((F ∘ (e.symm : E n → M)) (c + (s : ℝ) • z) - (F ∘ (e.symm : E n → M)) c)) O y
    exact (((hcoord.comp y haff).sub contDiffAt_const).const_smul _).contDiffWithinAt
  apply inImage_normal_strain_eqOn μ f U W hO hf hU hn hrow hW hinj
  intro y hy
  let x := e.symm (c + (s : ℝ) • y)
  have hx : x ∈ e.source := e.map_target (hchart hy)
  have hxy : c + (s : ℝ) • y = e x := (e.right_inv (hchart hy)).symm
  exact (native_row_image_iff_physical_stress_annihilation F hF e he x hx c s y hxy
    μ hμ U (W y) (hsym y hy)).2 (hstress y hy)

end CriticalEmbedding.ThirdBatch09
