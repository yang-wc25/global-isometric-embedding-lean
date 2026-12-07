import CriticalEmbedding.Installation.NativeShapeTransform
import CriticalEmbedding.NewBatch09.Normal.ShapeRowSynthesis
import Mathlib.LinearAlgebra.Dual.Lemmas
import CriticalEmbedding.Foundations.Phase1.Interfaces
import Upgrade.ProtectionSupported

noncomputable section
open Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09

open Installation NewBatch09

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

theorem native_row_count_le_finrank_true_second_form_range
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (z : e.target)
    (μ : ℝ) (U : Fin q → E n → E p) :
    let x := e.symm (z : E n)
    let y := (s : ℝ)⁻¹ • ((z : E n) - c)
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    Function.Injective (normalRowEntryMap μ f U y) →
      q ≤ Module.finrank ℝ (trueSecondForm F hF x).range
    := by
  classical
  intro x y f hinj
  let T := TangentSpace 𝓘(ℝ, E n) x
  let N := normalSpace (I := 𝓘(ℝ, E n)) F x
  let II := trueSecondForm F hF x
  let R := II.range
  let row (i : Fin q) : Module.Dual ℝ R :=
    (innerSL ℝ (U i y)).toLinearMap.comp (N.subtype.comp R.subtype)
  let J : (Fin q → ℝ) →ₗ[ℝ] Module.Dual ℝ R :=
    Finset.univ.sum fun i : Fin q =>
      (LinearMap.proj i : (Fin q → ℝ) →ₗ[ℝ] ℝ).smulRight (row i)
  have hread (a : Fin q → ℝ) (t : R) :
      J a t = Finset.univ.sum (fun i : Fin q =>
        a i * inner ℝ (U i y) ((t : N) : E p)) := by
    simp only [J, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, smul_eq_mul] <;> rfl
  have hx : x ∈ e.source := e.map_target z.property
  have hy : c + (s : ℝ) • y = e x := by
    change c + (s : ℝ) • ((s : ℝ)⁻¹ • ((z : E n) - c)) = e (e.symm (z : E n))
    rw [smul_smul, mul_inv_cancel₀ s.property.ne', one_smul, e.right_inv z.property] <;> abel
  let D := mvfderiv 𝓘(ℝ, E n) (e : M → E n) x
  have hchart : e.MDifferentiable 𝓘(ℝ, E n) 𝓘(ℝ, E n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hD : Function.Surjective D :=
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x)).bijective.comp
      (hchart.mfderiv_bijective hx)).surjective
  let coords := EuclideanSpace.equiv (Fin q) ℝ
  have hcoord (a : Fin q → ℝ) (i : Fin q) : coords.symm a i = a i := rfl
  let value (v w : T) : R :=
    ⟨II (symmetricSquareProduct T v w), ⟨symmetricSquareProduct T v w, rfl⟩⟩
  have hslot (a : Fin q → ℝ) (v w : T) :
      normalRowSynthesis μ f U y (coords.symm a) (D v) (D w) =
        (μ⁻¹ * (s : ℝ)) * J a (value v w) := by
    have hII : nativeSecondFormArray f y (D v) (D w) =
        (s : ℝ) • ((value v w : N) : E p) :=
      nativeProjectedHessian_chart_tangents F hF e he x hx c s y hy v w
    rw [normalRowSynthesis_apply, hread]
    simp only [_root_.sum_apply, _root_.smul_apply, normalizedNormalShapeRow,
      normalHessianPair_apply, smul_eq_mul, hcoord, hII, real_inner_smul_right, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hJ : Function.Injective J := by
    intro a b hab
    have hforms : normalRowSynthesis μ f U y (coords.symm a) =
        normalRowSynthesis μ f U y (coords.symm b) := by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro t
      obtain ⟨v, hv⟩ := hD u
      obtain ⟨w, hw⟩ := hD t
      rw [← hv, ← hw, hslot a v w, hslot b v w, hab]
    exact coords.symm.injective (hinj (congrArg (bilinearEntries n) hforms))
  calc
    q = Module.finrank ℝ (Fin q → ℝ) := by simp [Module.finrank_pi]
    _ ≤ Module.finrank ℝ (Module.Dual ℝ R) :=
      LinearMap.finrank_le_finrank_of_injective (f := J) hJ
    _ = Module.finrank ℝ R := by rw [Subspace.dual_finrank_eq]

theorem true_second_form_surjective_and_critical_kernel_finrank_of_full_native_rows
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (z : e.target)
    (μ : ℝ) (U : Fin q → E n → E p) (hcount : q = p - n) :
    let x := e.symm (z : E n)
    let y := (s : ℝ)⁻¹ • ((z : E n) - c)
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E p) F x) →
    Function.Injective (normalRowEntryMap μ f U y) →
    Function.Surjective (trueSecondForm F hF x) ∧
      (p = criticalDim n → Module.finrank ℝ (trueSecondForm F hF x).ker = n)
    := by
  intro x y f himm hentry
  have hrank : q ≤ Module.finrank ℝ (trueSecondForm F hF x).range :=
    native_row_count_le_finrank_true_second_form_range F hF e he c s z μ U hentry
  have honto : Function.Surjective (trueSecondForm F hF x) := by
    apply (GlobalEmbedding.Upgrade.trueSecondForm_surjective_iff_finrank_ge F hF x himm).2
    simpa only [hcount, finrank_euclideanSpace_fin] using hrank
  refine ⟨honto, ?_⟩
  intro hcritical
  have hT : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E n) x) = n := by
    simpa only [finrank_euclideanSpace_fin] using
      (tangentSpaceCastModel 𝓘(ℝ, E n) x).toLinearEquiv.finrank_eq
  have hN : Module.finrank ℝ (normalSpace (I := 𝓘(ℝ, E n)) F x) = p - n := by
    simpa only [finrank_euclideanSpace_fin] using immersion_normal_rank F x himm
  have hkernel := CriticalEmbedding.Phase1.stress_kernel_finrank hT hN
    (trueSecondForm F hF x) honto
  have hA : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E p) (F x)) = p := by
    simpa only [finrank_euclideanSpace_fin] using
      (tangentSpaceCastModel 𝓘(ℝ, E p) (F x)).toLinearEquiv.finrank_eq
  have hnp : n ≤ p := by
    have hd := LinearMap.finrank_le_finrank_of_injective
      (f := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E p) F x).toLinearMap) himm
    simpa only [hT, hA] using hd
  rw [hkernel, ← hcritical]
  omega

end CriticalEmbedding.ThirdBatch09
