import CriticalEmbedding.NewBatch10.EqualDimRegularZeros
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.LocallyConvex.SeparatingDual

open MeasureTheory Set
open scoped ContDiff

namespace CriticalEmbedding.ThirdBatch02

/-- Almost every linear projection to twice the chart dimension preserves the
injectivity of the derivative of a fixed immersion throughout the open chart. -/
theorem ae_injective_fderiv_linear_postcomp_of_finrank_eq_twice
    {p : ℕ} {E F Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (e : (Fin p → ℝ) ≃L[ℝ] (F →L[ℝ] Y))
    (hY : Module.finrank ℝ Y = 2 * Module.finrank ℝ E)
    {U : Set E} (hU : IsOpen U) (f : E → F)
    (hf : ContDiffOn ℝ ∞ f U)
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    ∀ᵐ t : (Fin p → ℝ) ∂volume, ∀ x ∈ U,
      Function.Injective (fderiv ℝ ((e t) ∘ f) x) := by
  classical
  let P := Fin p → ℝ
  let W : Set (E × E) := U ×ˢ ({0} : Set E)ᶜ
  let S : Set (P × (E × E)) := (univ : Set P) ×ˢ W
  let V (q : E × E) := fderiv ℝ f q.1 q.2
  let G (z : P × (E × E)) := e z.1 (V z.2)
  have hW : IsOpen W := hU.prod isClosed_singleton.isOpen_compl
  have hS : IsOpen S := isOpen_univ.prod hW
  have hDf := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2
  have hV : ContDiffOn ℝ ∞ V W :=
    (hDf.comp (f := Prod.fst) contDiff_fst.contDiffOn (fun _ hq ↦ hq.1)).clm_apply
      contDiff_snd.contDiffOn
  have hG : ContDiffOn ℝ ∞ G S :=
    (e.toContinuousLinearMap.contDiff.comp contDiff_fst).contDiffOn.clm_apply
      (hV.comp (f := Prod.snd) contDiff_snd.contDiffOn (fun _ hz ↦ hz.2))
  have hdim : Module.finrank ℝ (E × E) = Module.finrank ℝ Y := by
    rw [Module.finrank_prod, hY, two_mul]
  -- Every target vector is attained by varying only the projection matrix.
  have htotal : ∀ z ∈ S, Function.Surjective (fderiv ℝ G z) := by
    rintro ⟨t, x, v⟩ hz
    have hx : x ∈ U := hz.2.1
    have hv : v ≠ 0 := hz.2.2
    have hVne : V (x, v) ≠ 0 := by
      intro hzero
      exact hv (hi x hx (hzero.trans (map_zero (fderiv ℝ f x)).symm))
    let B : P →L[ℝ] Y := (ContinuousLinearMap.apply ℝ Y (V (x, v))).comp e.toContinuousLinearMap
    have hDG := ((hG.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hparam : (fderiv ℝ G (t, (x, v))).comp (ContinuousLinearMap.inl ℝ P (E × E)) = B :=
      (hDG.comp (f := fun s : P ↦ (s, (x, v))) t
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) t (x, v))).unique B.hasFDerivAt
    intro y
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hVne
    let s := e.symm (φ.smulRight y)
    refine ⟨ContinuousLinearMap.inl ℝ P (E × E) s, (DFunLike.congr_fun hparam s).trans ?_⟩
    change (e (e.symm (φ.smulRight y))) (V (x, v)) = y
    rw [e.apply_symm_apply]
    change φ (V (x, v)) • y = y
    rw [hφ, one_smul]
  filter_upwards [NewBatch10.ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq
    hdim S hS G hG (fun z hz _ _ ↦ htotal z hz)] with t ht
  intro x hx
  let A := (e t).comp (fderiv ℝ f x)
  have hpost : fderiv ℝ ((e t) ∘ f) x = A :=
    ((e t).hasFDerivAt.comp x
      ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hpost]
  intro u w he
  by_contra hne
  let v := u - w
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hzero : A v = 0 := by rw [show v = u - w from rfl, map_sub, he, sub_self]
  have hq : (x, v) ∈ W := ⟨hx, hv⟩
  have hz : (t, (x, v)) ∈ S := ⟨mem_univ _, hq⟩
  let g (q : E × E) := G (t, q)
  let D := fderiv ℝ g (x, v)
  have hsur : Function.Surjective D := ht (x, v) hz hzero
  have hinj : Function.Injective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) hdim).2 hsur
  have hg : ContDiffOn ℝ ∞ g W := (e t).contDiff.comp_contDiffOn hV
  have hD := ((hg.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  -- Along the vertical fiber the actual velocity map is linear in its argument.
  have hvertical : D.comp (ContinuousLinearMap.inr ℝ E E) = A :=
    (hD.comp (f := fun k : E ↦ (x, k)) v
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x v)).unique A.hasFDerivAt
  have hradial : D (0, v) = 0 := (DFunLike.congr_fun hvertical v).trans hzero
  have hpair : (0, v) = (0 : E × E) := hinj (hradial.trans (map_zero D).symm)
  exact hv (congrArg Prod.snd hpair)

end CriticalEmbedding.ThirdBatch02
