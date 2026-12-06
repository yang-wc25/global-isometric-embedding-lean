import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import CriticalEmbedding.Foundations.Phase1.BundleKernel

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

theorem fixed_row_data_of_moving_stress_chart
    {D S V Y : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : D → S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y)
    (p₀ : D) {O : Set D} (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hB : ContDiffOn ℝ ∞ B O) :
    let E := fun p : D => ((j p).trans (j p₀).symm).toContinuousLinearEquiv
    let J := fun p : D => (E p).toContinuousLinearMap
    let R := fun p : D => (E p).symm.toContinuousLinearMap
    let Bfix := fun p : D => (B p).comp (R p)
    ContDiffOn ℝ ∞ J O →
      Bfix p₀ = B p₀ ∧ ContDiffOn ℝ ∞ Bfix O ∧
      (∀ (p : D) (q : S), Bfix p (J p q) = B p q) ∧
      (∀ (p : D) (ξ : StrongDual ℝ V),
        (normedMixedStressPencil (j p₀) (Bfix p) ξ).ker =
          (normedMixedStressPencil (j p) (B p) ξ).ker) ∧
      ∀ (v : D) (q : S), ((fderiv ℝ Bfix p₀) v) q =
        ((fderiv ℝ B p₀) v) q - B p₀ (((fderiv ℝ J p₀) v) q)
  := by
  classical
  intro E J R Bfix hJ
  have hj (p : D) (q : S) : j p₀ (J p q) = j p q := by
    change j p₀ ((j p₀).symm (j p q)) = j p q
    exact (j p₀).apply_symm_apply _
  have hJ₀ (q : S) : J p₀ q = q := by
    change (j p₀).symm (j p₀ q) = q
    exact (j p₀).symm_apply_apply q
  have hbase : Bfix p₀ = B p₀ := by
    ext q
    change B p₀ ((j p₀).symm (j p₀ q)) = B p₀ q
    rw [(j p₀).symm_apply_apply]
  have hrow (p : D) (q : S) : Bfix p (J p q) = B p q := by
    change B p ((E p).symm (E p q)) = B p q
    rw [(E p).symm_apply_apply]
  let : CompleteSpace S := FiniteDimensional.complete ℝ S
  have hRdef : R = fun p : D => (J p).inverse := by
    funext p
    exact (ContinuousLinearMap.inverse_equiv (E p)).symm
  have hR : ContDiffOn ℝ ∞ R O := by
    rw [hRdef]
    apply hO.contDiffOn_iff.mpr
    intro p hp
    exact (contDiffAt_map_inverse (n := ∞) (E p)).comp p
      (hJ.contDiffAt (hO.mem_nhds hp))
  have hfix : ContDiffOn ℝ ∞ Bfix O := hB.clm_comp hR
  refine ⟨hbase, hfix, hrow, ?_, ?_⟩
  · intro p ξ
    let k : (B p).ker ≃L[ℝ] (Bfix p).ker :=
      bundleRowKernelEquiv (B p) (Bfix p) (E p) (ContinuousLinearEquiv.refl ℝ Y)
        (fun q => hrow p q)
    apply SetLike.ext
    intro b
    simp only [mem_normedMixedStressPencil_ker_iff]
    have hread (x : (B p).ker) :
        mixedStressCovector (j p₀) ξ b (k x : S) = mixedStressCovector (j p) ξ b (x : S) := by
      have hval : (k x : S) = J p (x : S) := rfl
      simp only [mixedStressCovector_apply, hval, hj]
    constructor
    · intro hb q hq
      let x : (B p).ker := ⟨q, hq⟩
      exact (hread x).symm.trans (hb (k x : S) (k x).property)
    · intro hb q hq
      let y : (Bfix p).ker := ⟨q, hq⟩
      obtain ⟨x, hx⟩ := k.surjective y
      have hval : (k x : S) = q := congrArg Subtype.val hx
      rw [← hval]
      exact (hread x).trans (hb (x : S) x.property)
  · intro v q
    have hB' := ((hB.contDiffAt (hO.mem_nhds hp₀)).differentiableAt (by simp)).hasFDerivAt
    have hJ' := ((hJ.contDiffAt (hO.mem_nhds hp₀)).differentiableAt (by simp)).hasFDerivAt
    have hfix' := ((hfix.contDiffAt (hO.mem_nhds hp₀)).differentiableAt (by simp)).hasFDerivAt
    have hJq : HasFDerivAt (fun p : D => J p q)
        ((ContinuousLinearMap.apply ℝ S q).comp (fderiv ℝ J p₀)) p₀ :=
      (ContinuousLinearMap.apply ℝ S q).hasFDerivAt.comp p₀ hJ'
    have hBq : HasFDerivAt (fun p : D => B p q)
        ((ContinuousLinearMap.apply ℝ Y q).comp (fderiv ℝ B p₀)) p₀ :=
      (ContinuousLinearMap.apply ℝ Y q).hasFDerivAt.comp p₀ hB'
    have hprod := hfix'.clm_apply hJq
    have hfun : (fun p : D => Bfix p (J p q)) = fun p : D => B p q :=
      funext fun p => hrow p q
    rw [hfun] at hprod
    have he := congrArg (fun T : D →L[ℝ] Y => T v) (hprod.unique hBq)
    change Bfix p₀ (fderiv ℝ J p₀ v q) + fderiv ℝ Bfix p₀ v (J p₀ q) =
      fderiv ℝ B p₀ v q at he
    rw [hbase, hJ₀] at he
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he)

end CriticalEmbedding.NewBatch01
