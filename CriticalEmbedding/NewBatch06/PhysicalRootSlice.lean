import CriticalEmbedding.NewBatch06.PhysicalCompatibilityChart
import CriticalEmbedding.NewBatch06.PhysicalPairSpectrum

/-! The ratio of a continued physical graph on its central parameter slice. -/

noncomputable section
open Filter
open scoped ComplexOrder Topology

namespace CriticalEmbedding.NewBatch06

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- When the central tables restrict the original moving plane and zero is its only
compatible chart value, the continued graph has the same spectral ratio germ and
the same time derivative as that plane. -/
theorem continuedPhysicalRatio_baseSlice_germ
    (A B : ℝ → Matrix ι (Fin 2) ℂ) (g : ℝ → ℂ) (H : ℝ → Matrix ι ι ℂ)
    (X₀ F₀ : Matrix ι κ ℂ) (a c₀ c₁ : κ → ℝ) (t : ℝ)
    (hmatch : ∀ᶠ s in 𝓝 t, A s = X₀ * realPairColumns a (c₀ + s • c₁) ∧
      B s = F₀ * realPairColumns a (c₀ + s • c₁))
    (huniq : ∀ᶠ s in 𝓝 t, ∀ z : ℂ, physicalCompatibilityCurve
      (X₀ * realPairColumns a (c₀ + s • c₁)) (F₀ * realPairColumns a (c₀ + s • c₁)) z = 0 →
      z = 0)
    (hphase : ∀ᶠ s in 𝓝 t, (H s).transpose = H s ∧
      H s * rightChartColumns (A s) (g s) = rightChartColumns (B s) (g s) ∧
      (phaseImaginaryWeight (H s)).PosSemidef) :
    let actual := fun s : ℝ =>
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H s)) (rightChartColumns (A s) (g s))
      spectralRatio (gramCross Z) (gramDet Z)
    let plane := planeSpectralRatio (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀) a c₀ c₁
    actual =ᶠ[𝓝 t] plane ∧ deriv actual t = deriv plane t := by
  let C (s : ℝ) := realPairColumns a (c₀ + s • c₁)
  have hcols : ∀ᶠ s in 𝓝 t, rightChartColumns (A s) (g s) = X₀ * C s ∧
      rightChartColumns (B s) (g s) = F₀ * C s := by
    filter_upwards [hmatch, huniq, hphase] with s hm hu hp
    have hz : g s = 0 := by
      apply hu (g s)
      rw [← hm.1, ← hm.2]
      exact congrFun (congrFun (isotropic_of_symmetric_phase (H s) _ _ hp.1 hp.2.1) 0) 1
    simpa only [rightChartColumns, hz, zero_smul, add_zero] using hm
  have hgraph : ∀ᶠ s in 𝓝 t, (H s).transpose = H s ∧ H s * (X₀ * C s) = F₀ * C s ∧
      (phaseImaginaryWeight (H s)).PosSemidef := by
    filter_upwards [hphase, hcols] with s hp hc
    exact ⟨hp.1, hc.1 ▸ hc.2 ▸ hp.2.1, hp.2.2⟩
  have hplane := (weightedPhysicalPair_ratio_germ H X₀ F₀ a c₀ c₁ t hgraph).1
  let value (s : ℝ) (Q : Matrix ι (Fin 2) ℂ) :=
    let Z := sqrtWeightedColumns (phaseImaginaryWeight (H s)) Q
    spectralRatio (gramCross Z) (gramDet Z)
  have hratio : (fun s => value s (rightChartColumns (A s) (g s))) =ᶠ[𝓝 t]
      (fun s => value s (X₀ * C s)) :=
    hcols.mono fun s hc => congrArg (value s) hc.1
  have heq := hratio.trans hplane
  exact ⟨heq, heq.deriv_eq⟩

end CriticalEmbedding.NewBatch06
