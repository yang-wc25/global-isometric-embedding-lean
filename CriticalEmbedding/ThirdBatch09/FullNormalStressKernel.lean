import CriticalEmbedding.NewBatch09.Normal.ShapeRowSynthesis
import GlobalEmbedding.Paper.ImmersionNormalRank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
open Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09

open Installation NewBatch09

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

theorem full_normal_row_readings_zero_iff_true_second_form_zero
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (_he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (z : e.target)
    (μ : ℝ) (U : Fin q → E n → E p) (hcount : q = p - n) :
    let x := e.symm (z : E n)
    let y := (s : ℝ)⁻¹ • ((z : E n) - c)
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E p) F x) →
    (∀ i, U i y ∈ normalSpace (I := 𝓘(ℝ, E n)) F x) →
    Function.Injective (normalRowEntryMap μ f U y) →
    ∀ Q : SymmetricSquare (TangentSpace 𝓘(ℝ, E n) x),
      (∀ i : Fin q, inner ℝ (U i y) (trueSecondForm F hF x Q : E p) = 0) ↔
        trueSecondForm F hF x Q = 0
    := by
  classical
  intro x y f himm hn hinj
  let N := normalSpace (I := 𝓘(ℝ, E n)) F x
  let P : (Fin q → ℝ) →ₗ[ℝ] N :=
    Fintype.linearCombination ℝ (fun i => (⟨U i y, hn i⟩ : N))
  let coords := EuclideanSpace.equiv (Fin q) ℝ
  have hP (a : Fin q → ℝ) :
      (P a : E p) = Finset.univ.sum (fun i => a i • U i y) := by
    simp only [P, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  have hfactor (a : Fin q → ℝ) :
      normalRowSynthesis μ f U y (coords.symm a) =
        μ⁻¹ • normalHessianPair (P a : E p) (nativeSecondFormArray f y) := by
    rw [normalRowSynthesis_apply, hP]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp only [_root_.sum_apply, normalizedNormalShapeRow, _root_.smul_apply,
      normalHessianPair_apply, smul_eq_mul, sum_inner, real_inner_smul_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change a i * (μ⁻¹ * inner ℝ (U i y) (nativeSecondFormArray f y v w)) =
      μ⁻¹ * (a i * inner ℝ (U i y) (nativeSecondFormArray f y v w))
    ring
  have hPinj : Function.Injective P := by
    intro a b hab
    have hforms : normalRowSynthesis μ f U y (coords.symm a) =
        normalRowSynthesis μ f U y (coords.symm b) := by
      rw [hfactor a, hfactor b, hab]
    exact coords.symm.injective (hinj (congrArg (bilinearEntries n) hforms))
  have hdim : Module.finrank ℝ (Fin q → ℝ) = Module.finrank ℝ N := by
    calc
      Module.finrank ℝ (Fin q → ℝ) = q := by simp [Module.finrank_pi]
      _ = p - n := hcount
      _ = Module.finrank ℝ N := by
        simpa only [N, finrank_euclideanSpace_fin] using (immersion_normal_rank F x himm).symm
  have honto : Function.Surjective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hPinj
  intro Q
  constructor
  · intro hread
    let v : N := trueSecondForm F hF x Q
    obtain ⟨a, ha⟩ := honto v
    have hsum : (v : E p) = Finset.univ.sum (fun i => a i • U i y) :=
      (congrArg (fun t : N => (t : E p)) ha).symm.trans (hP a)
    have hself : inner ℝ (v : E p) (v : E p) = 0 := by
      calc
        inner ℝ (v : E p) (v : E p) =
            inner ℝ (Finset.univ.sum (fun i => a i • U i y)) (v : E p) :=
          congrArg (fun t : E p => inner ℝ t (v : E p)) hsum
        _ = 0 := by
          simp only [sum_inner, real_inner_smul_left, v, hread, mul_zero, Finset.sum_const_zero]
    exact Subtype.ext (inner_self_eq_zero.mp hself)
  · intro hQ i
    simp [hQ]

end CriticalEmbedding.ThirdBatch09
