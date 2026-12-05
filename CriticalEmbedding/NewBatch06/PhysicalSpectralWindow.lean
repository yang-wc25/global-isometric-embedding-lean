import CriticalEmbedding.NewBatch06.PhysicalSpectralRealization
import CriticalEmbedding.NewBatch06.InnerSpectralBracket
import CriticalEmbedding.NewBatch06.SpectralCenter

/-! A single positive Hessian and its actual signed spectral ratio on a
closed interval about the specified quadratic center. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- On a smaller closed interval about the same center, the quotient of the
two actual spectral values has the derivative floor, strict endpoint margins,
unique center and inverse estimate of the elected plane. -/
theorem exists_physical_spectral_window_at_center
    (X F : Matrix ι κ ℂ) (a c₀ c₁ : κ → ℝ) (q : ℚ) {l r t μ : ℝ}
    (ht : t ∈ Ioo l r) (hμ : 0 < μ)
    (hcenter : planeSpectralRatio (physicalRealForm X F) (physicalImagForm X F)
      a c₀ c₁ t = quadraticSurd q)
    (hwindow : ∀ s ∈ Icc l r,
      let P := realPairColumns a (c₀ + s • c₁)
      phaseCompatibilityMatrix (X * P) (F * P) = 0 ∧ (phaseRowGram (X * P) (F * P)).PosDef)
    (hfloor : ∀ s ∈ Icc l r, μ ≤
      deriv (planeSpectralRatio (physicalRealForm X F) (physicalImagForm X F) a c₀ c₁) s) :
    ∃ H : ℝ → Matrix ι ι ℂ,
      let U := fun s : ℝ => weightedPhysicalPair (H s) X a (c₀ + s • c₁)
      let p := fun s => spectralPlus (gramCross (U s)) (gramDet (U s))
      let m := fun s => spectralMinus (gramCross (U s)) (gramDet (U s))
      let actual := fun s => p s / |m s|
      ∃ L R η : ℝ, l < L ∧ L < t ∧ t < R ∧ R < r ∧ 0 < η ∧
        actual L + η < quadraticSurd q ∧ quadraticSurd q + η < actual R ∧
        actual t = quadraticSurd q ∧
        (∀ s ∈ Icc L R, actual s = quadraticSurd q ↔ s = t) ∧
        (∀ s ∈ Icc L R, |s - t| ≤ |actual s - quadraticSurd q| / μ) ∧
        ∀ s ∈ Icc L R,
          let P := realPairColumns a (c₀ + s • c₁)
          μ ≤ deriv actual s ∧
            actual s = planeSpectralRatio (physicalRealForm X F) (physicalImagForm X F)
              a c₀ c₁ s ∧
            ContDiffAt ℝ ∞ H s ∧ (H s).transpose = H s ∧ H s * (X * P) = F * P ∧
            (phaseImaginaryWeight (H s)).PosDef ∧ 0 < p s ∧ m s < 0 ∧
            (p s : ℂ) ∈ spectrum ℂ (twoColumnOperator (U s)) ∧
            (m s : ℂ) ∈ spectrum ℂ (twoColumnOperator (U s)) := by
  obtain ⟨H, hphys, heq, _⟩ :=
    exists_smooth_weighted_physical_pair_on_interval X F a c₀ c₁ ht hwindow
  let U (s : ℝ) := weightedPhysicalPair (H s) X a (c₀ + s • c₁)
  let actual (s : ℝ) := spectralRatio (gramCross (U s)) (gramDet (U s))
  let plane := planeSpectralRatio (physicalRealForm X F) (physicalImagForm X F) a c₀ c₁
  change actual =ᶠ[𝓝 t] plane at heq
  have hlocal : ∀ᶠ s in 𝓝 t, actual =ᶠ[𝓝 s] plane := Filter.Eventually.eventually_nhds heq
  obtain ⟨L, R, η, hlL, hLt, htR, hRr, hη, hlo, hhi, htest⟩ :=
    exists_inner_closed_bracket_at_same_center ht.1 ht.2 hμ hfloor (hphys.and hlocal)
  have hLR := hLt.trans htR
  have hval (s : ℝ) (hs : s ∈ Icc L R) : actual s = plane s :=
    (htest s hs).2.eq_of_nhds
  have hder (s : ℝ) (hs : s ∈ Icc L R) : μ ≤ deriv actual s := by
    rw [(htest s hs).2.deriv_eq]
    exact hfloor s ⟨hlL.le.trans hs.1, hs.2.trans hRr.le⟩
  have hleft : actual L + η < quadraticSurd q := by
    rw [hval L (left_mem_Icc.mpr hLR.le), ← hcenter]
    exact hlo
  have hright : quadraticSurd q + η < actual R := by
    rw [hval R (right_mem_Icc.mpr hLR.le), ← hcenter]
    exact hhi
  have hfixed : actual t = quadraticSurd q := heq.eq_of_nhds.trans hcenter
  obtain ⟨t', _, _, huniq, hbound⟩ := exists_unique_interior_center_of_deriv_floor
    hLR hμ hder ((lt_add_of_pos_right _ hη).trans hleft) ((lt_add_of_pos_right _ hη).trans hright)
  have hsame : t = t' := (huniq t ⟨hLt.le, htR.le⟩).mp hfixed
  subst t'
  exact ⟨H, L, R, η, hlL, hLt, htR, hRr, hη, hleft, hright, hfixed, huniq, hbound,
    fun s hs => ⟨hder s hs, hval s hs, (htest s hs).1⟩⟩

end CriticalEmbedding.NewBatch06
