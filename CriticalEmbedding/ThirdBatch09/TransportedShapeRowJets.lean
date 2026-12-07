import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.Installation.ShapeResponse
import CriticalEmbedding.NewBatch09.Normal.FrameShapeRows
import NormalPolar.ConstructionCompression

noncomputable section
open Set
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09
open Installation Installation.NativeAccelerationJets Installation.PolarGap

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)

theorem normalizedNormalShapeRow_transport_jetBudget
    (J : ℕ) (σ : {r : ℝ // 0 < r}) (O : Set X) (hO : IsOpen O)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (f u ν : X → Y)
    (hf : ContDiffOn ℝ 2 f O) (hu : ContDiffOn ℝ 2 u O)
    (hn : ∀ x ∈ O, ν x ∈ firstJetNormal (fderiv ℝ f x))
    (V Q Rold Hf Hu : ℝ)
    (hν : JetBudget J σ O O ν V)
    (hQ : JetBudget J σ O O (NormalColumns.actualColumnResponse f u μ ν) Q)
    (hold : JetBudget J σ O O (NewBatch09.normalizedNormalShapeRow μ f ν) Rold)
    (hHf : JetBudget J σ O O (ShapeResponse.rawHessian f) Hf)
    (hHu : JetBudget J σ O O (ShapeResponse.rawHessian u) Hu) :
    JetBudget J σ O O
      (NewBatch09.normalizedNormalShapeRow μ (f + μ • u) (ShapeResponse.transportedColumn f u μ ν))
      (Rold + 2 ^ J * Q * Hf + 2 ^ J * (V + Q) * Hu) := by
  let D := NormalColumns.actualColumnResponse f u μ ν
  let N := ShapeResponse.transportedColumn f u μ ν
  let R₀ := NewBatch09.normalizedNormalShapeRow μ f ν
  let S := fun x => NewBatch09.normalHessianPair (D x) (ShapeResponse.rawHessian f x)
  let T := fun x => NewBatch09.normalHessianPair (N x) (ShapeResponse.rawHessian u x)
  have hN : JetBudget J σ O O N (V + Q) := by
    change JetBudget J σ O O (ShapeResponse.transportedColumn f u μ ν) (V + Q)
    rw [ShapeResponse.transportedColumn_eq f u hμ.ne' ν]
    apply (JetBudget.add hO Subset.rfl hν (JetBudget.const_smul hO Subset.rfl μ hQ)).le
    rw [abs_of_pos hμ]
    exact add_le_add_left (mul_le_of_le_one_left hQ.2.1 hμ₁) V
  have hS : JetBudget J σ O O S (2^J * Q * Hf) :=
    JetBudget.bilinear (f := D) (g := ShapeResponse.rawHessian f) hO Subset.rfl
      NewBatch09.normalHessianPair NewBatch09.norm_normalHessianPair_le_one hQ hHf
  have hT : JetBudget J σ O O T (2^J * (V + Q) * Hu) :=
    JetBudget.bilinear (f := N) (g := ShapeResponse.rawHessian u) hO Subset.rfl
      NewBatch09.normalHessianPair NewBatch09.norm_normalHessianPair_le_one hN hHu
  have bsum : JetBudget J σ O O (R₀ + S + T) (Rold + 2^J * Q * Hf + 2^J * (V + Q) * Hu) :=
    JetBudget.add hO Subset.rfl (JetBudget.add hO Subset.rfl hold hS) hT
  have hnNew (x : X) (_hx : x ∈ O) : N x ∈ firstJetNormal (fderiv ℝ (f + μ • u) x) := by
    change GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ (f + μ • u) x)).starProjection
      (firstJetNormal (fderiv ℝ f x)).starProjection (ν x) ∈ _
    rw [GlobalEmbedding.NormalPolar.actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have readRow (g c : X → Y) (hc : ∀ x ∈ O, c x ∈ firstJetNormal (fderiv ℝ g x))
      (x : X) (hx : x ∈ O) (v w : X) :
      NewBatch09.normalizedNormalShapeRow μ g c x v w =
        μ⁻¹ * inner ℝ (c x) (ShapeResponse.rawHessian g x v w) :=
    congrArg (fun A : X →L[ℝ] X →L[ℝ] ℝ => A v w)
      (NewBatch09.normalizedNormalShapeRow_eqOn_hessian μ g c hc hx)
  have heq : EqOn (NewBatch09.normalizedNormalShapeRow μ (f + μ • u) N) (R₀ + S + T) O := by
    intro x hx
    ext v w
    change NewBatch09.normalizedNormalShapeRow μ (f + μ • u) N x v w =
      NewBatch09.normalizedNormalShapeRow μ f ν x v w +
        inner ℝ (D x) (ShapeResponse.rawHessian f x v w) +
        inner ℝ (N x) (ShapeResponse.rawHessian u x v w)
    rw [readRow (f + μ • u) N hnNew x hx, readRow f ν hn x hx]
    have h := (ShapeResponse.dividedEntry_eventuallyEq f u hμ.ne' ν v w O hO hf hu x hx).eq_of_nhds
    change μ⁻¹ * (inner ℝ (N x) (ShapeResponse.rawHessian (f + μ • u) x v w) -
      inner ℝ (ν x) (ShapeResponse.rawHessian f x v w)) =
      inner ℝ (D x) (ShapeResponse.rawHessian f x v w) +
        inner ℝ (N x) (ShapeResponse.rawHessian u x v w) at h
    rw [mul_sub] at h
    linarith only [h]
  refine ⟨bsum.1.congr heq, bsum.2.1, ?_⟩
  intro j hj x hx
  rw [((heq.eventuallyEq_of_mem (hO.mem_nhds hx)).iteratedFDeriv ℝ j).eq_of_nhds]
  exact bsum.2.2 j hj x hx

end CriticalEmbedding.ThirdBatch09
end
