import CriticalEmbedding.NewBatch01.RadialHosts.GramNormalization
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The same host as a split immersion on its actual Gram unit shell

The ambient readout divides by the actual first projective coordinate.
Only its germ at the normalized image is asserted to be analytic.
-/

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Filter Topology
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {V S W P Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Normalize the actual angular covector and retain a local analytic ambient
left inverse, its split derivative, and the original mixed-stress readings. -/
theorem mixedStress_gram_immersion_at
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef)
    (σ : Z → P) (Ψ : P → Z) (u : Z)
    (hσ : AnalyticAt ℝ σ u) (hΨ : AnalyticAt ℝ Ψ (σ u))
    (hleft : Ψ ∘ σ =ᶠ[𝓝 u] id) :
    let ξ := fun w => e (1, σ w)
    let ν := fun w => (Real.sqrt (G (ξ w)))⁻¹ • ξ w
    let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
    let Ω := Ψ ∘ π
    (∀ w, π (ν w) = σ w) ∧
      AnalyticAt ℝ ν u ∧ AnalyticAt ℝ Ω (ν u) ∧
      (Ω ∘ ν =ᶠ[𝓝 u] id) ∧
      (fderiv ℝ Ω (ν u)).comp (fderiv ℝ ν u) = ContinuousLinearMap.id ℝ Z ∧
      Function.Injective (fderiv ℝ ν u) ∧ G (ν u) = 1 ∧
      (mixedStressPencil j C (ν u)).ker = (mixedStressPencil j C (ξ u)).ker ∧
      ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q (ν u) = (G (ξ u))⁻¹ * Q (ξ u) := by
  let ξ : Z → StrongDual ℝ V := fun w => e (1, σ w)
  let a : Z → ℝ := fun w => (Real.sqrt (G (ξ w)))⁻¹
  let ν : Z → StrongDual ℝ V := fun w => a w • ξ w
  let π : StrongDual ℝ V → P := fun ζ => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
  let Ω : StrongDual ℝ V → Z := Ψ ∘ π
  have hpos (w : Z) : 0 < G (ξ w) :=
    (mixedStress_gram_unit_readings j C e G hG (σ w)).1
  have ha (w : Z) : a w ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr (hpos w))).ne'
  have hcoord (w : Z) : e.symm (ν w) = a w • (1, σ w) := by
    change e.symm (a w • e (1, σ w)) = a w • (1, σ w)
    rw [map_smul, e.symm_apply_apply]
  have hfirst (w : Z) : (e.symm (ν w)).1 = a w := by
    rw [hcoord]
    simp
  have hπν (w : Z) : π (ν w) = σ w := by
    change ((e.symm (ν w)).1)⁻¹ • (e.symm (ν w)).2 = σ w
    rw [hcoord]
    change (a w * 1)⁻¹ • (a w • σ w) = σ w
    simpa only [mul_one] using inv_smul_smul₀ (ha w) (σ w)
  have hξ : AnalyticAt ℝ ξ u := (e.analyticAt _).comp (analyticAt_const.prod hσ)
  have hq : AnalyticAt ℝ (fun w => G (ξ w)) u :=
    (analyticAt_quadratic_of_finiteDimensional G (ξ u)).comp hξ
  have hsqrt : AnalyticAt ℝ (fun w => Real.sqrt (G (ξ w))) u :=
    (Real.contDiffAt_sqrt (n := ω) (hpos u).ne').analyticAt.comp_of_eq
      (f := fun w : Z => G (ξ w)) hq rfl
  have haAn : AnalyticAt ℝ a u := hsqrt.inv (Real.sqrt_pos.mpr (hpos u)).ne'
  have hν : AnalyticAt ℝ ν u := haAn.smul hξ
  have hfst : AnalyticAt ℝ (fun ζ : StrongDual ℝ V => (e.symm ζ).1) (ν u) :=
    ((ContinuousLinearMap.fst ℝ ℝ P).analyticAt _).comp (e.symm.analyticAt _)
  have hsnd : AnalyticAt ℝ (fun ζ : StrongDual ℝ V => (e.symm ζ).2) (ν u) :=
    ((ContinuousLinearMap.snd ℝ ℝ P).analyticAt _).comp (e.symm.analyticAt _)
  have hnonzero : (e.symm (ν u)).1 ≠ 0 := by rw [hfirst]; exact ha u
  have hπ : AnalyticAt ℝ π (ν u) := (hfst.inv hnonzero).smul hsnd
  have hΨ' : AnalyticAt ℝ Ψ (π (ν u)) := by rw [hπν]; exact hΨ
  have hΩ : AnalyticAt ℝ Ω (ν u) := hΨ'.comp hπ
  have hread : Ω ∘ ν =ᶠ[𝓝 u] Ψ ∘ σ :=
    Filter.Eventually.of_forall fun w => congrArg Ψ (hπν w)
  have hnear : Ω ∘ ν =ᶠ[𝓝 u] id := hread.trans hleft
  have hsplit : (fderiv ℝ Ω (ν u)).comp (fderiv ℝ ν u) = ContinuousLinearMap.id ℝ Z :=
    (fderiv_comp u hΩ.differentiableAt hν.differentiableAt).symm.trans
      ((hnear.fderiv_eq (𝕜 := ℝ)).trans fderiv_id)
  have hvalues := mixedStress_gram_unit_readings j C e G hG (σ u)
  refine ⟨hπν, hν, hΩ, hnear, hsplit, ?_, hvalues.2.1, hvalues.2.2.1, hvalues.2.2.2⟩
  have hback : Function.LeftInverse (fderiv ℝ Ω (ν u)) (fderiv ℝ ν u) :=
    fun z => congrArg (fun A : Z →L[ℝ] Z => A z) hsplit
  exact hback.injective

end CriticalEmbedding.NewBatch01
