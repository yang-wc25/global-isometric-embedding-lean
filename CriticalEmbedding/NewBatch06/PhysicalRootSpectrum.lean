import CriticalEmbedding.NewBatch06.PhysicalRootHessian
import CriticalEmbedding.NewBatch06.PhysicalGramPersistence

/-! # The actual weighted spectrum along a continued physical root

The continued root and its interpolating Hessian are chosen together once.
The weighted columns below use this same Hessian and these same root columns.
-/

noncomputable section
open Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

variable {E W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup W] [Module ℝ W] [Fintype ι] [DecidableEq ι]

/-- On a common neighborhood of a simple physical root, the actual position
columns are independent and the Hessian-weighted two-column operator has a
positive and a negative spectral value. Their quotient is computed from the
actual Gram matrix. The continued root retains its joint local uniqueness. -/
theorem exists_nearby_physical_root_spectrum
    (X F : E → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (x₀ : E)
    (hX : ∀ v : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => X y (b v)) x)
    (hF : ∀ v : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => F y (b v)) x)
    (hroot : phaseCompatibilityMatrix
      (physicalRightColumns (X x₀) b) (physicalRightColumns (F x₀) b) 0 1 = 0)
    (him : (phaseRowGram (physicalRightColumns (X x₀) b)
      (physicalRightColumns (F x₀) b) 0 1).im ≠ 0)
    (hT : (phaseRowGram (physicalRightColumns (X x₀) b)
      (physicalRightColumns (F x₀) b)).PosDef) :
    ∃ g : E → ℂ, ∃ H : E → Matrix ι ι ℂ, g x₀ = 0 ∧
      (let U := fun x => rightChartColumns (physicalRightColumns (X x) b) (g x)
       let V := fun x => rightChartColumns (physicalRightColumns (F x) b) (g x)
       ∀ᶠ x in 𝓝 x₀,
         let T := phaseRowGram (U x) (V x)
         let Z := sqrtWeightedColumns (phaseImaginaryWeight (H x)) (U x)
         let p := spectralPlus (gramCross Z) (gramDet Z)
         let m := spectralMinus (gramCross Z) (gramDet Z)
         ContDiffAt ℝ ∞ g x ∧ ‖g x‖ < 1 ∧ ContDiffAt ℝ ∞ U x ∧ ContDiffAt ℝ ∞ V x ∧
           phaseCompatibilityMatrix (U x) (V x) = 0 ∧
           ContDiffAt ℝ ∞ H x ∧ (H x).transpose = H x ∧ H x * U x = V x ∧
           (phaseImaginaryWeight (H x)).PosDef ∧
           LinearIndependent ℂ (U x).col ∧ T.PosDef ∧ twoColumnGram Z = T ∧
           0 < T.det.re ∧ 0 < p ∧ m < 0 ∧
           (p : ℂ) ∈ spectrum ℂ (twoColumnOperator Z) ∧
           (m : ℂ) ∈ spectrum ℂ (twoColumnOperator Z) ∧
           p / |m| = spectralRatio (T 0 1).im T.det.re ∧ 0 < p / |m|) ∧
      ∀ᶠ w : E × ℂ in 𝓝 (x₀, 0), physicalCompatibilityCurve
        (physicalRightColumns (X w.1) b) (physicalRightColumns (F w.1) b) w.2 = 0 ↔
          g w.1 = w.2 := by
  obtain ⟨g, H, hg₀, hwin, huniq⟩ :=
    exists_nearby_smooth_physical_root_and_hessian X F b x₀ hX hF hroot him hT
  let U := fun x => rightChartColumns (physicalRightColumns (X x) b) (g x)
  let V := fun x => rightChartColumns (physicalRightColumns (F x) b) (g x)
  have hU₀ : ContinuousAt U x₀ := hwin.self_of_nhds.2.2.1.continuousAt
  have hbase : (phaseRowGram (U x₀) (V x₀)).PosDef := by
    simpa [U, V, rightChartColumns, hg₀] using hT
  have hgraph : ∀ᶠ x in 𝓝 x₀, (H x).transpose = H x ∧ H x * U x = V x ∧
      (phaseImaginaryWeight (H x)).PosDef := hwin.mono fun _ hx => hx.2.2.2.2.2.2
  have hpos := eventually_independent_columns_and_positive_phaseRowGram U V H x₀ hU₀ hbase hgraph
  refine ⟨g, H, hg₀, ?_, huniq⟩
  filter_upwards [hwin, hpos] with x hw hx
  obtain ⟨hg, hsmall, hUs, hVs, hΩ, hHs, hsym, hphase, hB⟩ := hw
  let T := phaseRowGram (U x) (V x)
  let Z := sqrtWeightedColumns (phaseImaginaryWeight (H x)) (U x)
  have hG : twoColumnGram Z = T :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (H x) (U x) (V x) hsym hphase hB.posSemidef
  have hZ : (twoColumnGram Z).PosDef := hG.symm ▸ hx.2
  have hcross : gramCross Z = (T 0 1).im :=
    congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 1).im) hG
  have hdet : gramDet Z = T.det.re :=
    congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det.re) hG
  have hd := gramDet_pos_of_posDef Z hZ
  obtain ⟨hp, hm, hps, hms, _, _⟩ := signed_gram_eigenvalues Z hZ
  have hratio : spectralRatio (gramCross Z) (gramDet Z) = spectralRatio (T 0 1).im T.det.re := by
    rw [hcross, hdet]
  exact ⟨hg, hsmall, hUs, hVs, hΩ, hHs, hsym, hphase, hB, hx.1, hx.2, hG,
    hdet ▸ hd, hp, hm, hps, hms, hratio, div_pos hp (abs_pos.mpr hm.ne)⟩

end CriticalEmbedding.NewBatch06
