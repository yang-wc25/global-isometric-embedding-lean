import CriticalEmbedding.Installation.UniformPolar
import GlobalEmbedding.Paper.FreeGramRightInverse
import Initialization.Geometry.CoframeFreezing
import Smoothing.WeightedActualGram
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Dual tangent lift at an actual first jet

The covector primitive in TeX 2100–2103 is raised in the Euclidean source
and lifted through the actual operator T by T(T* T)⁻¹. The numerical class
sets the size of the lift and the derivative constants of this response
before any particular map or slope is selected.
-/

noncomputable section

open Set Metric Manifold GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.Installation

open FirstJetClass

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The covector is raised by the real Riesz isometry and lifted through
the original first jet, without choosing tangent or normal basis vectors. -/
def dualTangentLift (T : X →L[ℝ] Y) (ξ : StrongDual ℝ X) : Y :=
  freeGramRightInverse T ((InnerProductSpace.toDual ℝ X).symm ξ)

/-- The lift is a genuine tangent vector in the image of the first jet. -/
theorem dualTangentLift_mem_range (T : X →L[ℝ] Y) (ξ : StrongDual ℝ X) :
    dualTangentLift T ξ ∈ LinearMap.range T.toLinearMap :=
  ⟨(T.adjoint.comp T).inverse ((InnerProductSpace.toDual ℝ X).symm ξ), rfl⟩

/-- Exact covector pairing on both the old jet and the actual lifted vector. -/
theorem dualTangentLift_pair {T : X →L[ℝ] Y} {B a : ℝ} (hT : T ∈ firstJets B a)
    (ha : 0 < a) (ξ : StrongDual ℝ X) (v : X) : inner ℝ (dualTangentLift T ξ) (T v) = ξ v := by
  let w := (InnerProductSpace.toDual ℝ X).symm ξ
  have h := congrArg (fun f : X →L[ℝ] X => f w)
    (freeGramRightInverse_spec T (UniformPolar.injective_of_lower T a ha hT.2))
  have hright : T.adjoint (dualTangentLift T ξ) = w := h
  rw [← T.adjoint_inner_left, hright]
  exact InnerProductSpace.toDual_symm_apply

/-- The sharp constant is the reciprocal of the lower singular-value
reserve; the estimate also covers a zero-dimensional source. -/
theorem norm_dualTangentLift_le {T : X →L[ℝ] Y} {B a : ℝ} (hT : T ∈ firstJets B a)
    (ha : 0 < a) (ξ : StrongDual ℝ X) : ‖dualTangentLift T ξ‖ ≤ ‖ξ‖ / a := by
  let Z := dualTangentLift T ξ
  obtain ⟨v, hv⟩ := dualTangentLift_mem_range T ξ
  change T v = Z at hv
  have hpair : ‖Z‖ ^ 2 = ξ v := calc
    _ = inner ℝ Z Z := (real_inner_self_eq_norm_sq Z).symm
    _ = inner ℝ Z (T v) := by rw [hv]
    _ = ξ v := dualTangentLift_pair hT ha ξ v
  have hcore : ‖Z‖ ^ 2 ≤ ‖ξ‖ * ‖v‖ := hpair.le.trans ((le_abs_self _).trans (ξ.le_opNorm v))
  have hlow := hT.2 v
  rw [hv] at hlow
  change ‖Z‖ ≤ ‖ξ‖ / a
  by_cases hz : Z = 0
  · rw [hz, norm_zero]
    exact div_nonneg (norm_nonneg _) ha.le
  apply (le_div_iff₀ ha).mpr
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hz)).mp
  calc
    (‖Z‖ * a) * ‖Z‖ = a * ‖Z‖ ^ 2 := by ring
    _ ≤ a * (‖ξ‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcore ha.le
    _ = ‖ξ‖ * (a * ‖v‖) := by ring
    _ ≤ ‖ξ‖ * ‖Z‖ := mul_le_mul_of_nonneg_left hlow (norm_nonneg _)

/-- Joint smoothness on the open locus of injective jets, including the
covector argument. -/
theorem contDiffOn_dualTangentLift :
    ContDiffOn ℝ ∞ (fun p : (X →L[ℝ] Y) × StrongDual ℝ X => dualTangentLift p.1 p.2)
      {p | Function.Injective p.1} := by
  let O : Set ((X →L[ℝ] Y) × StrongDual ℝ X) := {p | Function.Injective p.1}
  let sharp : StrongDual ℝ X →L[ℝ] X :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hG : ContDiffOn ℝ ∞ (fun p : (X →L[ℝ] Y) × StrongDual ℝ X => freeGramRightInverse p.1) O :=
    (freeGramRightInverse_contMDiffOn (I := 𝓘(ℝ, (X →L[ℝ] Y) × StrongDual ℝ X))
      Prod.fst contDiff_fst.contMDiff.contMDiffOn (fun _ hp => hp)).contDiffOn
  exact hG.clm_apply (sharp.contDiff.comp contDiff_snd).contDiffOn

/-- Every derivative of the numerical response is bounded on the product
of the prescribed first-jet class and a prescribed covector ball. These
constants precede the particular map, covector field, and amplitude. -/
theorem exists_uniform_dualTangentLift_jet_bounds [FiniteDimensional ℝ Y] (B a R : ℝ) (ha : 0 < a) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ j (T : X →L[ℝ] Y), T ∈ firstJets B a →
      ∀ ξ : StrongDual ℝ X, ‖ξ‖ ≤ R →
        ‖iteratedFDeriv ℝ j (fun p : (X →L[ℝ] Y) × StrongDual ℝ X =>
          dualTangentLift p.1 p.2) (T, ξ)‖ ≤ C j := by
  let O : Set ((X →L[ℝ] Y) × StrongDual ℝ X) := {p | Function.Injective p.1}
  let K := firstJets (E := X) (F := Y) B a ×ˢ closedBall (0 : StrongDual ℝ X) R
  have hK : IsCompact K := (isCompact_firstJets B a).prod (isCompact_closedBall _ _)
  have ho : IsOpen O := ContinuousLinearMap.isOpen_injective.preimage continuous_fst
  have hsub : K ⊆ O := fun p hp => UniformPolar.injective_of_lower p.1 a ha hp.1.2
  obtain ⟨C, hC, h⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds hK ho hsub
    _ contDiffOn_dualTangentLift
  refine ⟨C, hC, fun j T hT ξ hξ => h j _ ⟨hT, ?_⟩⟩
  simpa only [mem_closedBall, dist_zero_right] using hξ

/-- For a field of actual jets and covectors, input derivative budgets give
one scaled bound up to the prescribed order. The price is fixed before
the fields, domain, and positive scale. -/
theorem exists_dualTangentLift_field_jet_bound {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (B a M W : ℝ) (ha : 0 < a) (hM : 0 ≤ M) (hW : 0 ≤ W) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (O : Set D), IsOpen O → ∀ (A : D → X →L[ℝ] Y) (ξ : D → StrongDual ℝ X),
      ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ ξ O → (∀ x ∈ O, A x ∈ firstJets B a) →
      ∀ ell : ℝ, 0 < ell →
      (∀ k ≤ J, ∀ x ∈ O, ell ^ k * ‖iteratedFDeriv ℝ k A x‖ ≤ M) →
      (∀ k ≤ J, ∀ x ∈ O, ell ^ k * ‖iteratedFDeriv ℝ k ξ x‖ ≤ W) →
      ContDiffOn ℝ ∞ (fun x => dualTangentLift (A x) (ξ x)) O ∧
      ∀ k ≤ J, ∀ x ∈ O, ell ^ k *
        ‖iteratedFDeriv ℝ k (fun y => dualTangentLift (A y) (ξ y)) x‖ ≤ C := by
  let L := 2 ^ J * M * GlobalEmbedding.Continuation.slowInverseMajorant (a^2)⁻¹ (2^J * M^2) J
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (by positivity) hM)
    (GlobalEmbedding.Continuation.slowInverseMajorant_nonneg (by positivity) (by positivity) J)
  refine ⟨2^J * L * W, by positivity, ?_⟩
  intro O hO A ξ hA hξ hclass ell hell hjet hcov
  have hreserve (x : D) (hx : x ∈ O) (v : X) : a^2 * ‖v‖^2 ≤ ‖A x v‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg ha.le (norm_nonneg _)) ((hclass x hx).2 v) _
  obtain ⟨hGram, hbound⟩ := GlobalEmbedding.Continuation.actual_freeGramRightInverse_slow_jets
    A O hO hA J ell (a^2) M hell (sq_pos_of_pos ha) hM hreserve hjet
  let sharp : StrongDual ℝ X ≃ₗᵢ[ℝ] X := (InnerProductSpace.toDual ℝ X).symm
  have hsharp : ContDiffOn ℝ ∞ (sharp ∘ ξ) O :=
    sharp.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hξ
  refine ⟨hGram.clm_apply hsharp, ?_⟩
  intro k hk x hx
  have hw (j : ℕ) (hj : j ≤ k) : ell ^ (j+0) * ‖iteratedFDeriv ℝ j (sharp ∘ ξ) x‖ ≤ W := by
    rw [Nat.add_zero, sharp.norm_iteratedFDeriv_comp_left]
    exact hcov j (hj.trans hk) x hx
  have h := scaled_clm_apply O hO (fun y => freeGramRightInverse (A y)) (sharp ∘ ξ)
    hGram hsharp k 0 ell L W hell.le (fun j hj => hbound j (hj.trans hk) x hx) hw hx
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hk) hL) hW)

#print axioms dualTangentLift_mem_range
#print axioms dualTangentLift_pair
#print axioms norm_dualTangentLift_le
#print axioms exists_dualTangentLift_field_jet_bound
#print axioms contDiffOn_dualTangentLift
#print axioms exists_uniform_dualTangentLift_jet_bounds

end CriticalEmbedding.Installation
