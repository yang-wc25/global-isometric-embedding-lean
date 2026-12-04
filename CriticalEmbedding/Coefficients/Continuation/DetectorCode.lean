import GlobalEmbedding.Targets.FiniteParameterAvoidance
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Logic.Equiv.Fin.Basic

/-! Real detector-code avoidance at manuscript lines 722–735 and 1241–1244.
The coefficient functions live on a supplied smooth host of the defect set. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold MeasureTheory Set
open scoped BigOperators ContDiff

variable {q m : ℕ} {Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

/-- The real code stores row `i`, component `k` at the paired coordinate `(i,k)`. -/
noncomputable def detectorCodeEquation (c : Fin q → Y → ℝ)
    (z : (Fin (q * m) → ℝ) × Y) (k : Fin m) : ℝ :=
  ∑ i, c i z.2 * z.1 (finProdFinEquiv (i, k))

private noncomputable def detectorAtWeights (w : Fin q → ℝ) :
    (Fin (q * m) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p k => ∑ i, w i * p (finProdFinEquiv (i, k))
    map_add' := by
      intro p v
      funext k
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r p
      funext k
      change (∑ i, w i * (r * p (finProdFinEquiv (i, k)))) =
        r * ∑ i, w i * p (finProdFinEquiv (i, k))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _ }

private theorem detectorAtWeights_surjective (w : Fin q → ℝ) (hw : ∃ i, w i ≠ 0) :
    Function.Surjective (detectorAtWeights (m := m) w) := by
  obtain ⟨i₀, hi⟩ := hw
  intro y
  let v : Fin (q * m) → ℝ := fun t =>
    if (finProdFinEquiv.symm t).1 = i₀ then (w i₀)⁻¹ * y (finProdFinEquiv.symm t).2 else 0
  refine ⟨v, ?_⟩
  funext k
  change (∑ i, w i * v (finProdFinEquiv (i, k))) = y k
  have hpair (i : Fin q) : finProdFinEquiv.symm (finProdFinEquiv (i, k)) = (i, k) :=
    Equiv.symm_apply_apply _ _
  rw [Finset.sum_eq_single i₀]
  · simp only [v, hpair]
    simp [← mul_assoc, hi]
  · intro i _ hne
    simp only [v, hpair, ite_eq_right hne, mul_zero]
  · simp

/-- The detector is jointly smooth when each active weight is smooth on its host. -/
theorem contMDiff_detectorCodeEquation (c : Fin q → Y → ℝ)
    (hc : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (c i)) :
    ContMDiff ((𝓘(ℝ, Fin (q * m) → ℝ)).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin m → ℝ) ∞
      (detectorCodeEquation (m := m) c) := by
  let B : (Fin (q * m) → ℝ) × (Fin q → ℝ) → (Fin m → ℝ) :=
    fun z k => ∑ i, z.2 i * z.1 (finProdFinEquiv (i, k))
  have hB : ContDiff ℝ ∞ B := by
    apply contDiff_pi.mpr
    intro k
    apply ContDiff.sum
    intro i _
    exact ((contDiff_apply ℝ _ i).comp contDiff_snd).mul
      ((contDiff_apply ℝ _ (finProdFinEquiv (i, k))).comp contDiff_fst)
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin q → ℝ) ∞ (fun x i => c i x) :=
    contMDiff_pi_module_iff.mpr hc
  exact hB.comp_contMDiff (contMDiff_fst.prodMk_space (hw.comp contMDiff_snd))

/-- At each marked point with a nonzero weight the actual joint derivative is
onto. Its parameter-direction restriction is the weighted linear code evaluation. -/
theorem surjective_mfderiv_detectorCodeEquation (c : Fin q → Y → ℝ)
    (hc : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (c i))
    (p : Fin (q * m) → ℝ) (x : Y) (hx : ∃ i, c i x ≠ 0) :
    Function.Surjective (mfderiv ((𝓘(ℝ, Fin (q * m) → ℝ)).prod 𝓘(ℝ, E))
      𝓘(ℝ, Fin m → ℝ) (detectorCodeEquation (m := m) c) (p, x)) := by
  let e : (Fin (q * m) → ℝ) → (Fin (q * m) → ℝ) × Y := fun v => (v, x)
  let I := (𝓘(ℝ, Fin (q * m) → ℝ)).prod 𝓘(ℝ, E)
  have he : MDifferentiableAt 𝓘(ℝ, Fin (q * m) → ℝ) I e p :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hD : MDifferentiableAt I 𝓘(ℝ, Fin m → ℝ) (detectorCodeEquation (m := m) c) (e p) :=
    (contMDiff_detectorCodeEquation (m := m) c hc).mdifferentiableAt (by simp)
  let L : (Fin (q * m) → ℝ) →L[ℝ] (Fin m → ℝ) := detectorAtWeights (fun i => c i x)
  have hcomp : mfderiv 𝓘(ℝ, Fin (q * m) → ℝ) 𝓘(ℝ, Fin m → ℝ)
      (detectorCodeEquation (m := m) c ∘ e) p = L := L.mfderiv_eq
  intro y
  obtain ⟨v, hv⟩ := detectorAtWeights_surjective (fun i => c i x) hx y
  refine ⟨mfderiv 𝓘(ℝ, Fin (q * m) → ℝ) I e p v, ?_⟩
  have hchain := mfderiv_comp_apply p hD he v
  exact hchain.symm.trans ((DFunLike.congr_fun hcomp v).trans hv)

/-- For one supplied host, almost every single real detector code is nonzero at
every relevant point if the host dimension is strictly less than the code row
length. The chosen subset may be arbitrary; nonvanishing of a weight is needed
only there. -/
theorem detectorCodeBadParametersNull [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) ∞ Y] [SecondCountableTopology Y]
    (c : Fin q → Y → ℝ) (hc : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (c i))
    (Z : Set Y) (hactive : ∀ x ∈ Z, ∃ i, c i x ≠ 0) (hdim : Module.finrank ℝ E < m) :
    volume {p : Fin (q * m) → ℝ | ∃ x ∈ Z, detectorCodeEquation (m := m) c (p, x) = 0} = 0 := by
  let R : Set ((Fin (q * m) → ℝ) × Y) := {z | z.2 ∈ Z ∧ detectorCodeEquation (m := m) c z = 0}
  have hnull := GlobalEmbedding.Paper.finite_parameter_avoidance
    (a := Module.finrank ℝ E) rfl univ isOpen_univ (detectorCodeEquation (m := m) c)
    (contMDiff_detectorCodeEquation (m := m) c hc).contMDiffOn R
    (fun z hz => ⟨mem_univ _, hz.2⟩) hdim (by
      intro z hz
      obtain ⟨p, x⟩ := z
      have hsur := surjective_mfderiv_detectorCodeEquation (m := m) c hc p x (hactive x hz.1)
      rw [LinearMap.range_eq_top.mpr hsur, finrank_top]
      exact le_of_eq (Module.finrank_fin_fun ℝ).symm)
  apply measure_mono_null _ hnull
  rintro p ⟨x, hx, hz⟩
  exact ⟨(p, x), ⟨hx, hz⟩, rfl⟩

#print axioms contMDiff_detectorCodeEquation
#print axioms surjective_mfderiv_detectorCodeEquation
#print axioms detectorCodeBadParametersNull

end CriticalEmbedding.Coefficients.Continuation
