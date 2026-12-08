import CriticalEmbedding.SignedPencils.P04.PhysicalShapeContinuation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The actual unit-stress sphere under a change of the full shape

The Schur graph identifies the old stress kernel with the new one. Its
positive radial normalization covers the entire new unit sphere, is
injective on the old unit sphere, and preserves every signed linear
reading. Smoothness is proved on the genuine pivot domain. An operator
norm estimate gives a single neighborhood for all unit stresses.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P04

open Module Set Filter Topology GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1
open scoped ContDiff

section RadialEstimate

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem normalize_error (x y : H) (hx : x ≠ 0) (hy : ‖y‖ = 1) :
    ‖‖x‖⁻¹ • x - y‖ ≤ 2 * ‖x-y‖ := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hrad : ‖‖x‖⁻¹ • x - x‖ = |1 - ‖x‖| := by
    rw [show ‖x‖⁻¹ • x - x = (‖x‖⁻¹ - 1) • x by simp [sub_smul],
      norm_smul,Real.norm_eq_abs]
    calc
      |‖x‖⁻¹-1| * ‖x‖ = |(‖x‖⁻¹-1)*‖x‖| := by
        rw [abs_mul,abs_of_nonneg (norm_nonneg x)]
      _ = |1-‖x‖| := by rw [sub_mul,inv_mul_cancel₀ hn,one_mul]
  have hdist : |1-‖x‖| ≤ ‖x-y‖ := by
    rw [abs_sub_comm]
    simpa only [hy] using abs_norm_sub_norm_le x y
  calc
    ‖‖x‖⁻¹ • x - y‖ ≤ ‖‖x‖⁻¹ • x - x‖ + ‖x-y‖ := by
      rw [← sub_add_sub_cancel (‖x‖⁻¹ • x) x y]
      exact norm_add_le _ _
    _ = |1-‖x‖| + ‖x-y‖ := by rw [hrad]
    _ ≤ ‖x-y‖ + ‖x-y‖ := add_le_add hdist (le_refl _)
    _ = 2 * ‖x-y‖ := by ring

end RadialEstimate

variable {S N : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    [FiniteDimensional ℝ N]

theorem stressKernelGraph_injective (C₀ C : S →L[ℝ] N) :
    Function.Injective (rankQKernelGraph C₀ C) := by
  intro a b hab
  have h := congrArg (rankQKernelProjection C₀) hab
  simpa only [rankQKernelProjection_graph] using h

theorem stressKernelGraph_ne_zero (C₀ C : S →L[ℝ] N)
    {σ : C₀.ker} (hσ : σ ≠ 0) : rankQKernelGraph C₀ C σ ≠ 0 := by
  intro hz
  apply hσ
  exact stressKernelGraph_injective C₀ C (hz.trans (map_zero _).symm)

/-- Positive normalization of the actual Schur graph. This is defined
on the original kernel and lands in the ambient physical stress space. -/
def normalizedStressGraph (C₀ C : S →L[ℝ] N) (σ : C₀.ker) : S :=
  ‖rankQKernelGraph C₀ C σ‖⁻¹ • rankQKernelGraph C₀ C σ

theorem normalizedStressGraph_norm (C₀ C : S →L[ℝ] N)
    {σ : C₀.ker} (hσ : σ ≠ 0) : ‖normalizedStressGraph C₀ C σ‖ = 1 :=
  norm_smul_inv_norm (stressKernelGraph_ne_zero C₀ C hσ)

theorem normalizedStressGraph_mem (C₀ C : S →L[ℝ] N)
    (h₀ : Function.Surjective C₀) (hp : (rankQBlockA C₀ C).IsInvertible)
    (σ : C₀.ker) : normalizedStressGraph C₀ C σ ∈ C.ker := by
  apply Submodule.smul_mem
  exact shape_kernel_graph_range C₀ C h₀ hp ▸ ⟨σ,rfl⟩

theorem normalizedStressGraph_self (C₀ : S →L[ℝ] N)
    (σ : C₀.ker) (hσ : ‖σ‖ = 1) : normalizedStressGraph C₀ C₀ σ = (σ : S) := by
  simp [normalizedStressGraph,openedKernelGraph_self,show ‖(σ:S)‖ = 1 from hσ]

theorem normalizedStressGraph_pos_smul (C₀ C : S →L[ℝ] N)
    (σ : C₀.ker) {a : ℝ} (ha : 0 < a) :
    normalizedStressGraph C₀ C (a • σ) = normalizedStressGraph C₀ C σ := by
  simp only [normalizedStressGraph,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
    mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]

/-- Normalization preserves the strict sign of every physical linear
reading of the transported stress, including the nominated quadratic
mixed-stress readings. -/
theorem normalizedStressGraph_signed_iff (C₀ C : S →L[ℝ] N)
    (σ : C₀.ker) (hσ : σ ≠ 0) (ell : S →ₗ[ℝ] ℝ) (s : ℝ) :
    0 < s * ell (normalizedStressGraph C₀ C σ) ↔
      0 < s * ell (rankQKernelGraph C₀ C σ) := by
  have hp : 0 < ‖rankQKernelGraph C₀ C σ‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (stressKernelGraph_ne_zero C₀ C hσ))
  have heq : s * ell (normalizedStressGraph C₀ C σ) =
      ‖rankQKernelGraph C₀ C σ‖⁻¹ * (s * ell (rankQKernelGraph C₀ C σ)) := by
    simp only [normalizedStressGraph,map_smul,smul_eq_mul]
    ring
  rw [heq]
  exact mul_pos_iff_of_pos_left hp

theorem normalizedStressGraph_reading_zero_iff (C₀ C : S →L[ℝ] N)
    (σ : C₀.ker) (hσ : σ ≠ 0) (ell : S →ₗ[ℝ] ℝ) :
    ell (normalizedStressGraph C₀ C σ) = 0 ↔ ell (rankQKernelGraph C₀ C σ) = 0 := by
  have hn : ‖rankQKernelGraph C₀ C σ‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (stressKernelGraph_ne_zero C₀ C hσ)
  simp [normalizedStressGraph,map_smul,smul_eq_mul,hn]

/-- The reading in this equivalence is the original mixed physical
stress contraction, evaluated on the same current angular covector. -/
theorem normalizedStressGraph_mixed_signed_iff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C₀ C : S →L[ℝ] N) (σ : C₀.ker) (hσ : σ ≠ 0)
    (ξ : StrongDual ℝ V) (s : ℝ) :
    0 < s * mixedStressCovector j ξ ξ
        (normalizedStressGraph C₀ C σ) ↔
      0 < s * mixedStressCovector j ξ ξ
        (rankQKernelGraph C₀ C σ) := by
  exact normalizedStressGraph_signed_iff C₀ C σ hσ
    (ambientMixedAngularPencil j ξ ξ).toLinearMap s

/-- Every current unit stress is represented by an original unit stress.
The preimage is the positive normalization of the genuine Schur projection. -/
theorem normalizedStressGraph_surjective (C₀ C : S →L[ℝ] N)
    (hp : (rankQBlockA C₀ C).IsInvertible) (τ : S)
    (hτ : τ ∈ C.ker) (hunit : ‖τ‖ = 1) :
    ∃ σ : C₀.ker, ‖σ‖ = 1 ∧ normalizedStressGraph C₀ C σ = τ := by
  let k := rankQKernelProjection C₀ τ
  have hk : rankQKernelGraph C₀ C k = τ :=
    rankQKernelGraph_projection_of_mem_ker C₀ C hp τ hτ
  have hk₀ : k ≠ 0 := by
    intro hz
    have ht : τ = 0 := by rw [← hk,hz,map_zero]
    rw [ht,norm_zero] at hunit
    exact zero_ne_one hunit
  refine ⟨‖k‖⁻¹ • k,norm_smul_inv_norm hk₀,?_⟩
  rw [normalizedStressGraph_pos_smul C₀ C k (inv_pos.mpr (norm_pos_iff.mpr hk₀))]
  simp [normalizedStressGraph,hk,hunit]

/-- The positive-ray identification is one-to-one after choosing unit
representatives. The proof uses the actual projection as a left inverse. -/
theorem normalizedStressGraph_injective_on_units (C₀ C : S →L[ℝ] N)
    (σ ρ : C₀.ker) (hσ : ‖σ‖ = 1) (hρ : ‖ρ‖ = 1)
    (he : normalizedStressGraph C₀ C σ = normalizedStressGraph C₀ C ρ) : σ = ρ := by
  have hσ₀ : σ ≠ 0 := by intro h; rw [h,norm_zero] at hσ; exact zero_ne_one hσ
  have hρ₀ : ρ ≠ 0 := by intro h; rw [h,norm_zero] at hρ; exact zero_ne_one hρ
  let a := ‖rankQKernelGraph C₀ C σ‖⁻¹
  let b := ‖rankQKernelGraph C₀ C ρ‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr (stressKernelGraph_ne_zero C₀ C hσ₀))
  have hb : 0 < b := inv_pos.mpr (norm_pos_iff.mpr (stressKernelGraph_ne_zero C₀ C hρ₀))
  have hv : a • σ = b • ρ := by
    have h := congrArg (rankQKernelProjection C₀) he
    simpa only [normalizedStressGraph,map_smul,rankQKernelProjection_graph] using h
  have hab : a = b := by
    have h := congrArg norm hv
    simpa only [norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le,hσ,hρ,mul_one] using h
  rw [← hab] at hv
  calc
    σ = a⁻¹ • (a • σ) := (inv_smul_smul₀ ha.ne' σ).symm
    _ = a⁻¹ • (a • ρ) := congrArg (a⁻¹ • ·) hv
    _ = ρ := inv_smul_smul₀ ha.ne' ρ

abbrev UnitStress (C : S →L[ℝ] N) := {σ : C.ker // ‖σ‖ = 1}

/-- A bijection between the two actual unit-stress spheres. It requires
no chosen global stress frame, orientation, or parallelization. -/
def stressSphereEquiv (C₀ C : S →L[ℝ] N) (h₀ : Function.Surjective C₀)
    (hp : (rankQBlockA C₀ C).IsInvertible) : UnitStress C₀ ≃ UnitStress C := by
  let f : UnitStress C₀ → UnitStress C := fun σ =>
    ⟨⟨normalizedStressGraph C₀ C σ.val,normalizedStressGraph_mem C₀ C h₀ hp σ.val⟩,
      normalizedStressGraph_norm C₀ C (by
        intro h
        have he := σ.property
        rw [h,norm_zero] at he
        exact zero_ne_one he)⟩
  apply Equiv.ofBijective f
  constructor
  · intro σ ρ h
    apply Subtype.ext
    apply normalizedStressGraph_injective_on_units C₀ C σ.val ρ.val σ.property ρ.property
    exact congrArg (fun z : UnitStress C => ((z.val : C.ker) : S)) h
  · intro τ
    obtain ⟨σ,hσ,he⟩ := normalizedStressGraph_surjective C₀ C hp τ.val τ.val.property τ.property
    refine ⟨⟨σ,hσ⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact he

/-- The same normalized map is smooth jointly in the full shape and
the original nonzero stress, on the actual Schur pivot domain. -/
theorem normalizedStressGraph_smooth (C₀ C : S →L[ℝ] N)
    (hp : (rankQBlockA C₀ C).IsInvertible) (σ : C₀.ker) (hσ : σ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : (S →L[ℝ] N) × C₀.ker => normalizedStressGraph C₀ z.1 z.2) (C,σ) := by
  have hG : ContDiffAt ℝ ∞
      (fun z : (S →L[ℝ] N) × C₀.ker => rankQKernelGraph C₀ z.1 z.2) (C,σ) :=
    ((schur_graphs_smooth_at_pivot C₀ C hp).1.comp (C,σ) contDiffAt_fst).clm_apply contDiffAt_snd
  have hn := hG.norm ℝ (stressKernelGraph_ne_zero C₀ C hσ)
  exact (hn.inv (norm_ne_zero_iff.mpr (stressKernelGraph_ne_zero C₀ C hσ))).smul hG

private theorem norm_difference_at {T Y : Type*} [TopologicalSpace T] [SeminormedAddCommGroup Y]
    (f : T → Y) (t : T) (hf : ContinuousAt f t) :
    ContinuousAt (fun x => ‖f x-f t‖) t :=
  (hf.sub continuousAt_const).norm

/-- A single neighborhood controls all stresses on the original unit
sphere. The factor two follows from radial normalization itself, so no
pointwise choice of neighborhoods or trivialization is needed. -/
theorem normalizedStressGraph_uniform_near_self (C₀ : S →L[ℝ] N)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ C in 𝓝 C₀, ∀ σ : C₀.ker, ‖σ‖ = 1 →
      ‖normalizedStressGraph C₀ C σ - (σ : S)‖ < ε := by
  have hi : (rankQBlockA C₀ C₀).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hG := (schur_graphs_smooth_at_pivot C₀ C₀ hi).1.continuousAt
  have hn : ContinuousAt
      (fun C => ‖rankQKernelGraph C₀ C - rankQKernelGraph C₀ C₀‖) C₀ :=
    norm_difference_at (rankQKernelGraph C₀) C₀ hG
  have hnear : ∀ᶠ C in 𝓝 C₀,
      ‖rankQKernelGraph C₀ C - rankQKernelGraph C₀ C₀‖ < ε / 2 :=
    hn.eventually (isOpen_Iio.mem_nhds (by
      change ‖rankQKernelGraph C₀ C₀-rankQKernelGraph C₀ C₀‖ < ε/2
      rw [sub_self,ContinuousLinearMap.opNorm_zero]
      exact half_pos hε))
  filter_upwards [hnear] with C hC
  intro σ hσ
  have hσ₀ : σ ≠ 0 := by intro h; rw [h,norm_zero] at hσ; exact zero_ne_one hσ
  have hbound : ‖rankQKernelGraph C₀ C σ - (σ:S)‖ ≤
      ‖rankQKernelGraph C₀ C - rankQKernelGraph C₀ C₀‖ := by
    simpa only [ContinuousLinearMap.sub_apply,openedKernelGraph_self,hσ,mul_one] using
      (rankQKernelGraph C₀ C - rankQKernelGraph C₀ C₀).le_opNorm σ
  have he := normalize_error (rankQKernelGraph C₀ C σ) (σ:S)
    (stressKernelGraph_ne_zero C₀ C hσ₀) hσ
  change ‖normalizedStressGraph C₀ C σ - (σ:S)‖ ≤ 2 * ‖rankQKernelGraph C₀ C σ - (σ:S)‖ at he
  linarith

/-- Positive linear readings with a fixed floor persist for all nominated
unit stresses in one neighborhood of the full shape. This is the form
used when finite marked neighborhoods are passed to installation. -/
theorem normalizedStressGraph_uniform_signed_floor (C₀ : S →L[ℝ] N)
    (ell : S →L[ℝ] ℝ) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ C in 𝓝 C₀, ∀ σ : C₀.ker, ‖σ‖ = 1 → δ ≤ s * ell σ →
      0 < s * ell (normalizedStressGraph C₀ C σ) := by
  let M := |s| * ‖ell‖
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg s) (norm_nonneg ell)
  have hε : 0 < δ / (2 * (M+1)) := div_pos hδ (by positivity)
  filter_upwards [normalizedStressGraph_uniform_near_self C₀ hε] with C hC
  intro σ hσ hfloor
  have hdist := hC σ hσ
  let v := normalizedStressGraph C₀ C σ - (σ:S)
  have he : |s * ell (normalizedStressGraph C₀ C σ) - s * ell σ| ≤ M * ‖v‖ := by
    rw [← mul_sub,← map_sub,abs_mul]
    change |s| * ‖ell v‖ ≤ M * ‖v‖
    exact (mul_le_mul_of_nonneg_left (ell.le_opNorm v) (abs_nonneg s)).trans_eq (mul_assoc _ _ _).symm
  have hh : M * ‖v‖ < δ := by
    have hv : 0 ≤ ‖v‖ := norm_nonneg _
    have hstrict : ‖v‖ * (2 * (M+1)) < δ :=
      (lt_div_iff₀ (show 0 < 2*(M+1) by positivity)).mp hdist
    nlinarith
  have hlow := neg_le_abs (s * ell (normalizedStressGraph C₀ C σ) - s * ell σ)
  linarith

end CriticalEmbedding.SignedPencils.P04
