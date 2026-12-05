import CriticalEmbedding.NewBatch06.PhysicalPairRestriction
import CriticalEmbedding.NewBatch06.TransverseSpectralCurve

/-! Identify the spectrum of the square-root-weighted physical columns with
the ratio on the same moving real plane. -/

noncomputable section
open Filter
open scoped ComplexOrder Topology

namespace CriticalEmbedding.NewBatch06

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The position table on the two specified coefficient vectors, weighted
by the square root of the imaginary part of their interpolating Hessian. -/
def weightedPhysicalPair (H : Matrix ι ι ℂ) (X : Matrix ι κ ℂ) (a c : κ → ℝ) :
    Matrix ι (Fin 2) ℂ :=
  sqrtWeightedColumns (phaseImaginaryWeight H) (X * realPairColumns a c)

theorem weightedPhysicalPair_invariants (H : Matrix ι ι ℂ) (X F : Matrix ι κ ℂ)
    (a c : κ → ℝ) (hH : H.transpose = H)
    (hF : H * (X * realPairColumns a c) = F * realPairColumns a c)
    (hB : (phaseImaginaryWeight H).PosSemidef) :
    gramCross (weightedPhysicalPair H X a c) = physicalImagForm X F a c ∧
      gramDet (weightedPhysicalPair H X a c) =
        planeDiscriminant (physicalRealForm X F) (physicalImagForm X F) a c := by
  unfold gramCross gramDet weightedPhysicalPair
  rw [twoColumnGram_sqrtWeighted_realPair_eq_block H X F a c hH hF hB,
    restrictedHermitianBlock_det _ _ (physicalRealForm_isSymm X F) (physicalImagForm_isAlt X F)]
  exact ⟨rfl, rfl⟩

/-- The computed quotient agrees with the moving-plane ratio. On a positive
restriction its numerator and denominator come from the positive and negative
spectral values of this very weighted operator. -/
theorem weightedPhysicalPair_signed_ratio (H : Matrix ι ι ℂ) (X F : Matrix ι κ ℂ)
    (a c₀ c₁ : κ → ℝ) (t : ℝ) (hH : H.transpose = H)
    (hF : H * (X * realPairColumns a (c₀ + t • c₁)) = F * realPairColumns a (c₀ + t • c₁))
    (hB : (phaseImaginaryWeight H).PosSemidef) :
    let c := c₀ + t • c₁
    let U := weightedPhysicalPair H X a c
    let p := spectralPlus (gramCross U) (gramDet U)
    let m := spectralMinus (gramCross U) (gramDet U)
    p / |m| = planeSpectralRatio (physicalRealForm X F) (physicalImagForm X F) a c₀ c₁ t ∧
      ((restrictedHermitianBlock (physicalRealForm X F) (physicalImagForm X F) a c).PosDef →
        0 < p ∧ m < 0 ∧ (p : ℂ) ∈ spectrum ℂ (twoColumnOperator U) ∧
          (m : ℂ) ∈ spectrum ℂ (twoColumnOperator U)) := by
  let U := weightedPhysicalPair H X a (c₀ + t • c₁)
  have hG : twoColumnGram U =
      restrictedHermitianBlock (physicalRealForm X F) (physicalImagForm X F) a (c₀ + t • c₁) :=
    twoColumnGram_sqrtWeighted_realPair_eq_block H X F a _ hH hF hB
  constructor
  · change spectralRatio (gramCross U) (gramDet U) = _
    unfold gramCross gramDet planeSpectralRatio
    rw [hG]
  · intro hT
    have hU : (twoColumnGram U).PosDef := hG.symm ▸ hT
    obtain ⟨hp, hm, hpK, hmK, _⟩ := signed_gram_eigenvalues U hU
    exact ⟨hp, hm, hpK, hmK⟩

/-- Local interpolation on just these two columns identifies the germ, and
hence the derivative, of the weighted ratio with the moving-plane ratio. -/
theorem weightedPhysicalPair_ratio_germ (H : ℝ → Matrix ι ι ℂ) (X F : Matrix ι κ ℂ)
    (a c₀ c₁ : κ → ℝ) (t : ℝ)
    (hphase : ∀ᶠ s in 𝓝 t, (H s).transpose = H s ∧
      H s * (X * realPairColumns a (c₀ + s • c₁)) = F * realPairColumns a (c₀ + s • c₁) ∧
      (phaseImaginaryWeight (H s)).PosSemidef) :
    let actual := fun s : ℝ =>
      let U := weightedPhysicalPair (H s) X a (c₀ + s • c₁)
      spectralRatio (gramCross U) (gramDet U)
    let plane := planeSpectralRatio (physicalRealForm X F) (physicalImagForm X F) a c₀ c₁
    actual =ᶠ[𝓝 t] plane ∧ deriv actual t = deriv plane t := by
  dsimp only
  have heq : (fun s : ℝ =>
      let U := weightedPhysicalPair (H s) X a (c₀ + s • c₁)
      spectralRatio (gramCross U) (gramDet U)) =ᶠ[𝓝 t]
        planeSpectralRatio (physicalRealForm X F) (physicalImagForm X F) a c₀ c₁ := by
    filter_upwards [hphase] with s hs
    exact (weightedPhysicalPair_signed_ratio (H s) X F a c₀ c₁ s hs.1 hs.2.1 hs.2.2).1
  exact ⟨heq, heq.deriv_eq⟩

end CriticalEmbedding.NewBatch06
