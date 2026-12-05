import CriticalEmbedding.NewBatch08.ForcingSupportedCutoff
import CriticalEmbedding.Installation.NativeAccelerationJets

/-!
# Finite jets of the cutoff coefficient in moving stress coordinates

The exact pointwise coefficient is computed with each point's own metric,
row inverse and stress chart. The estimates at a single positive width
price all their required variations on a common open buffer.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch08

open Filter CriticalEmbedding.Phase1 GlobalEmbedding.Paper
open CriticalEmbedding.Installation.NativeAccelerationJets
open scoped Topology ContDiff

variable {S E V W : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The current stress identification, in the fixed normed reference chart. -/
def relativeStressChart (j₀ j : S ≃ₗ[ℝ] SymmetricSquare E) : S →L[ℝ] S :=
  LinearMap.toContinuousLinearMap (j₀.symm.toLinearMap.comp j.toLinearMap)

/-- The actual moving-chart contraction factors through its relative chart. -/
theorem contractionKernelCovectorOperator_relativeStressChart
    (j₀ j : S ≃ₗ[ℝ] SymmetricSquare E) (b : StrongDual ℝ E) :
    contractionKernelCovectorOperator j.toLinearMap b =
      (contractionKernelCovectorOperator j₀.toLinearMap b).comp (relativeStressChart j₀ j) := by
  ext q
  rw [ContinuousLinearMap.comp_apply, contractionKernelCovectorOperator_apply,
    contractionKernelCovectorOperator_apply]
  change contractionKernelQuotientMap b.toLinearMap (j q) =
    contractionKernelQuotientMap b.toLinearMap (j₀ (j₀.symm (j q)))
  rw [j₀.apply_symm_apply]

/-- All ordinary jets of the supported-forcing cutoff commutator. The
original row inverse and the relative stress chart both vary with x. -/
theorem projectedCovectorCoefficient_cutoff_jetBudget_of_forcing_support
    (H : E → S ≃L[ℝ] StrongDual ℝ S) (B : E → S →L[ℝ] W)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare E) (j : E → S ≃ₗ[ℝ] SymmetricSquare E)
    (P : E → V) (c : E → StrongDual ℝ E) (T : E → StrongDual ℝ S) (χ : E → ℝ)
    (k : ℕ) (r : {t : ℝ // 0 < t}) {O U : Set E} (hO : IsOpen O) (hU : U ⊆ O)
    (hP : ∀ x ∈ O, ContDiffAt ℝ 2 P x)
    (hinj : ∀ x ∈ O, Function.Injective (fderiv ℝ P x))
    (hc₁ : ∀ x ∈ O, DifferentiableAt ℝ c x)
    (hplateau : ∀ x ∈ tsupport T, χ x = 1)
    {AR AJ Ac Aχ : ℝ}
    (hR : JetBudget k r O U (fun x ↦ metricRowRightInverse (H x) (B x)) AR)
    (hJ : JetBudget k r O U (fun x ↦ relativeStressChart j₀ (j x)) AJ)
    (hc : JetBudget k r O U c Ac) (hχ : JetBudget (k+1) r O U χ Aχ) :
    JetBudget k r O U
      (fun x ↦ projectedCovectorCoefficient (H x) (B x) (j x) P
          (fun y ↦ χ y • c y) (T x) x -
        χ x • projectedCovectorCoefficient (H x) (B x) (j x) P c (T x) x)
      ((8 : ℝ)^k * ‖contractionKernelCovectorOperator j₀.toLinearMap‖ *
        AR * AJ * Ac * (Aχ / (r : ℝ))) := by
  let R := fun x ↦ metricRowRightInverse (H x) (B x)
  let J := fun x ↦ relativeStressChart j₀ (j x)
  let K := contractionKernelCovectorOperator j₀.toLinearMap
  let ξ := fderiv ℝ χ
  have hξ : JetBudget k r O U ξ (Aχ / (r : ℝ)) := by
    refine ⟨hχ.1.fderiv_of_isOpen hO (by simp), div_nonneg hχ.2.1 r.property.le, ?_⟩
    intro i hi x hx
    apply (le_div_iff₀ r.property).2
    change (r : ℝ)^i * ‖iteratedFDeriv ℝ i (fderiv ℝ χ) x‖ * r ≤ Aχ
    rw [norm_iteratedFDeriv_fderiv]
    calc
      _ = (r : ℝ)^(i+1) * ‖iteratedFDeriv ℝ (i+1) χ x‖ := by rw [pow_succ]; ring
      _ ≤ Aχ := hχ.2.2 (i+1) (Nat.succ_le_succ hi) x hx
  have hKc : JetBudget k r O U (fun x ↦ K (c x)) (‖K‖ * Ac) := by
    refine ⟨K.contDiff.comp_contDiffOn hc.1, mul_nonneg (norm_nonneg K) hc.2.1, ?_⟩
    intro i hi x hx
    have hi' : (i : ℕ∞ω) ≤ k := by exact_mod_cast hi
    have hlin := K.norm_iteratedFDeriv_comp_left (hc.1.contDiffAt (hO.mem_nhds (hU hx))) hi'
    calc
      _ ≤ (r : ℝ)^i * (‖K‖ * ‖iteratedFDeriv ℝ i c x‖) :=
        mul_le_mul_of_nonneg_left hlin (pow_nonneg r.property.le _)
      _ = ‖K‖ * ((r : ℝ)^i * ‖iteratedFDeriv ℝ i c x‖) := by ring
      _ ≤ ‖K‖ * Ac := mul_le_mul_of_nonneg_left (hc.2.2 i hi x hx) (norm_nonneg K)
  have hleft := JetBudget.bilinear hO hU (ContinuousLinearMap.compL ℝ S E ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ S E ℝ) hξ hKc
  have hright := JetBudget.bilinear hO hU (ContinuousLinearMap.compL ℝ W S S)
    (ContinuousLinearMap.norm_compL_le ℝ W S S) hJ hR
  have hmodel := JetBudget.bilinear hO hU (ContinuousLinearMap.compL ℝ W S ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ W S ℝ) hleft hright
  let actual := fun x ↦ projectedCovectorCoefficient (H x) (B x) (j x) P
    (fun y ↦ χ y • c y) (T x) x - χ x • projectedCovectorCoefficient (H x) (B x) (j x) P c (T x) x
  let model := fun x ↦ ((ξ x).comp (K (c x))).comp ((J x).comp (R x))
  have heq : O.EqOn actual model := by
    intro x hx
    have hχx := (hχ.1.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    dsimp only [actual]
    rw [projectedCovectorCoefficient_cutoff_of_forcing_support (H x) (B x) (j x) P c T χ x
      (hP x hx) (hc₁ x hx) hχx (hinj x hx) hplateau]
    change ((ξ x).comp (contractionKernelCovectorOperator (j x).toLinearMap (c x))).comp (R x) = _
    rw [contractionKernelCovectorOperator_relativeStressChart j₀ (j x) (c x)]
    rfl
  have hcap : (2 : ℝ)^k * (2^k * (Aχ / (r : ℝ)) * (‖K‖ * Ac)) * (2^k * AJ * AR) =
      8^k * ‖K‖ * AR * AJ * Ac * (Aχ / (r : ℝ)) := by
    have h8 : (8 : ℝ)^k = 2^k * 2^k * 2^k := by rw [← mul_pow, ← mul_pow]; norm_num
    rw [h8]
    ring
  have hmodel' : JetBudget k r O U model
      ((8 : ℝ)^k * ‖K‖ * AR * AJ * Ac * (Aχ / (r : ℝ))) := hmodel.le hcap.le
  refine ⟨hmodel'.1.congr heq, hmodel'.2.1, ?_⟩
  intro i hi x hx
  have hgerm : actual =ᶠ[𝓝 x] model := Filter.mem_of_superset (hO.mem_nhds (hU hx)) heq
  change (r : ℝ)^i * ‖iteratedFDeriv ℝ i actual x‖ ≤ _
  rw [(hgerm.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hmodel'.2.2 i hi x hx

#print axioms relativeStressChart
#print axioms contractionKernelCovectorOperator_relativeStressChart
#print axioms projectedCovectorCoefficient_cutoff_jetBudget_of_forcing_support

end CriticalEmbedding.NewBatch08
