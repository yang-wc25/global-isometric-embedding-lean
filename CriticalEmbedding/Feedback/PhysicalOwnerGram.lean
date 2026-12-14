import CriticalEmbedding.Installation.PolarGap
import CriticalEmbedding.Feedback.NormalPriceRows

/-! Projection of a sum on the normal space at the original centre.
The entries may come from different points. The two missing components
are orthogonal to the central normal space, so the whole Gram loss is
quadratic in the projection gap, including the off-diagonal terms. -/
noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation
open CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem owner_projection_remainder (K : Submodule ℝ V) (v w : V) :
    inner ℝ v w - inner ℝ (K.starProjection v) (K.starProjection w) =
      inner ℝ (v-K.starProjection v) (w-K.starProjection w) := by
  have a := K.starProjection_inner_eq_zero v _ (K.starProjection_apply_mem w)
  have b := K.starProjection_inner_eq_zero w _ (K.starProjection_apply_mem v)
  rw [inner_sub_left,sub_eq_zero] at a
  rw [real_inner_comm,inner_sub_right,sub_eq_zero] at b
  rw [inner_sub_left,inner_sub_right,inner_sub_right,a,b,sub_self,sub_zero]

#print axioms owner_projection_remainder

theorem owner_projection_sum (K : Submodule ℝ V) {«ι» : Type*} [Fintype «ι»]
    (A : «ι» → Submodule ℝ V) (v : «ι» → V) (B : «ι» → ℝ)
    {ε : ℝ} (nn : 0 ≤ ε) (gap : ∀ i, ‖(A i).starProjection-K.starProjection‖ ≤ ε)
    (normal : ∀ i, v i ∈ A i) (size : ∀ i, ‖v i‖ ≤ 2*B i) :
    ‖(∑ i, v i) - K.starProjection (∑ i, v i)‖ ≤ (2*ε)*(∑ i, B i) := by
  rw [map_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hit : ((A i).starProjection - K.starProjection) (v i) = v i-K.starProjection (v i) := by
    rw [ContinuousLinearMap.sub_apply,Submodule.starProjection_eq_self_iff.mpr (normal i)]
  rw [←hit]
  exact (((A i).starProjection-K.starProjection).le_opNorm _).trans
    ((mul_le_mul (gap i) (size i) (norm_nonneg _) nn).trans_eq (by ring))

#print axioms owner_projection_sum

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem paid_owner_gram {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S k F e σ)
    {metric : S ≃L[ℝ] StrongDual ℝ S} {J : ℕ} {room : Set X} {t row inverse : ℝ}
    (paid : PurchasedNormalRowBounds N metric J room t row inverse)
    (u : Pos) (fit : (u:ℝ) ≤ 2*t) (O : Set X) (inside : O ⊆ room) (valid : O ⊆ N.domain)
    (K : Submodule ℝ Y) (ε : ℝ) (nn : 0 ≤ ε)
    (gap : ∀ z ∈ O,
      ‖(firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) z)).starProjection-K.starProjection‖ ≤ ε) :
    ∀ {«ι» κ : Type*} [Fintype «ι»] [Fintype κ] (x : «ι» → X) (y : κ → X)
      (b : «ι» → CriticalEmbedding.E k) (c : κ → CriticalEmbedding.E k),
      (∀ i, x i ∈ O) → (∀ j, y j ∈ O) →
      let v := ∑ i, N.frame (x i) (b i)
      let w := ∑ j, N.frame (y j) (c j)
      |inner ℝ v w - inner ℝ (K.starProjection v) (K.starProjection w)| ≤
        4*ε^2*(∑ i, ‖b i‖)*(∑ j, ‖c j‖) := by
  intro «ι» κ _ _ x y b c hx hy v w
  let A := fun z => firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) z)
  have size (z : X) (hz : z ∈ O) (a : CriticalEmbedding.E k) : ‖N.frame z a‖ ≤ 2*‖a‖ :=
    ((N.frame z).le_opNorm a).trans (mul_le_mul_of_nonneg_right
      (reader_zero_le (paid.2 u fit O inside).2.2 z hz) (norm_nonneg _))
  have left : ‖v-K.starProjection v‖ ≤ (2*ε)*(∑ i, ‖b i‖) :=
    owner_projection_sum K (fun i => A (x i)) (fun i => N.frame (x i) (b i)) (fun i => ‖b i‖)
      nn (fun i => gap _ (hx i)) (fun i => N.normal _ (valid (hx i)) _) (fun i => size _ (hx i) _)
  have right : ‖w-K.starProjection w‖ ≤ (2*ε)*(∑ j, ‖c j‖) :=
    owner_projection_sum K (fun j => A (y j)) (fun j => N.frame (y j) (c j)) (fun j => ‖c j‖)
      nn (fun j => gap _ (hy j)) (fun j => N.normal _ (valid (hy j)) _) (fun j => size _ (hy j) _)
  rw [owner_projection_remainder]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul left right (norm_nonneg _) ((norm_nonneg _).trans left)).trans_eq (by ring))

#print axioms paid_owner_gram
end CriticalEmbedding.Feedback.PhysicalBand
