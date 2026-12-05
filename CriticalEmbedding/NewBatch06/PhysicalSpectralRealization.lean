import CriticalEmbedding.NewBatch06.PhysicalHessian
import CriticalEmbedding.NewBatch06.PhysicalPairSpectrum

/-! Realize the weighted spectrum on one already elected physical plane.
The interpolating Hessian is produced from the actual interval data, and
the same frame is retained through its spectrum and ratio derivative. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder

namespace CriticalEmbedding.NewBatch06

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- At an interior point of the same compatible positive interval, produce
one smooth local Hessian and the actual signed spectrum of its weighted
two-column operator. Its ratio germ and derivative are those of the same
plane curve; no Hessian or smooth square root is assumed as an input. -/
theorem exists_smooth_weighted_physical_pair_on_interval
    (X F : Matrix ι κ ℂ) (a c₀ c₁ : κ → ℝ) {l r t : ℝ}
    (ht : t ∈ Ioo l r)
    (hwindow : ∀ s ∈ Icc l r,
      let P := realPairColumns a (c₀ + s • c₁)
      phaseCompatibilityMatrix (X * P) (F * P) = 0 ∧
        (phaseRowGram (X * P) (F * P)).PosDef) :
    ∃ H : ℝ → Matrix ι ι ℂ,
      (∀ᶠ s in 𝓝 t,
        let P := realPairColumns a (c₀ + s • c₁)
        let U := weightedPhysicalPair (H s) X a (c₀ + s • c₁)
        let p := spectralPlus (gramCross U) (gramDet U)
        let m := spectralMinus (gramCross U) (gramDet U)
        ContDiffAt ℝ ∞ H s ∧ (H s).transpose = H s ∧ H s * (X * P) = F * P ∧
          (phaseImaginaryWeight (H s)).PosDef ∧
          0 < p ∧ m < 0 ∧ (p : ℂ) ∈ spectrum ℂ (twoColumnOperator U) ∧
          (m : ℂ) ∈ spectrum ℂ (twoColumnOperator U)) ∧
      let actual := fun s : ℝ =>
        let U := weightedPhysicalPair (H s) X a (c₀ + s • c₁)
        spectralRatio (gramCross U) (gramDet U)
      let plane := planeSpectralRatio (physicalRealForm X F) (physicalImagForm X F) a c₀ c₁
      actual =ᶠ[𝓝 t] plane ∧ deriv actual t = deriv plane t := by
  let P := fun s : ℝ => realPairColumns a (c₀ + s • c₁)
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · change ContDiff ℝ ∞ (fun _ : ℝ => (a i : ℂ))
      exact contDiff_const
    · change ContDiff ℝ ∞ (fun s : ℝ => ((c₀ i + s * c₁ i : ℝ) : ℂ))
      exact Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hmul (A : Matrix ι κ ℂ) : ContDiff ℝ ∞ (fun s => A * P s) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    apply ContDiff.sum
    intro k _
    exact contDiff_const.mul ((contDiff_pi.mp (contDiff_pi.mp hP k)) j)
  have hinside : ∀ᶠ s in 𝓝 t, s ∈ Ioo l r := isOpen_Ioo.mem_nhds ht
  have hvalid : ∀ᶠ s in 𝓝 t,
      phaseCompatibilityMatrix (X * P s) (F * P s) = 0 ∧
        (phaseRowGram (X * P s) (F * P s)).PosDef :=
    hinside.mono fun s hs => hwindow s ⟨hs.1.le, hs.2.le⟩
  obtain ⟨H, hH⟩ := exists_smooth_physical_hessian
    (fun s => X * P s) (fun s => F * P s) t
    (Eventually.of_forall fun _ => (hmul X).contDiffAt)
    (Eventually.of_forall fun _ => (hmul F).contDiffAt)
    (hvalid.mono fun _ hs => hs.1) hvalid.self_of_nhds.2
  have hphase : ∀ᶠ s in 𝓝 t, (H s).transpose = H s ∧
      H s * (X * realPairColumns a (c₀ + s • c₁)) = F * realPairColumns a (c₀ + s • c₁) ∧
      (phaseImaginaryWeight (H s)).PosSemidef :=
    hH.mono fun _ hs => ⟨hs.2.1, hs.2.2.1, hs.2.2.2.posSemidef⟩
  refine ⟨H, ?_, weightedPhysicalPair_ratio_germ H X F a c₀ c₁ t hphase⟩
  filter_upwards [hH, hvalid] with s hs hv
  have hblock : (restrictedHermitianBlock (physicalRealForm X F)
      (physicalImagForm X F) a (c₀ + s • c₁)).PosDef := by
    rw [← phaseRowGram_realPair_eq_block X F a (c₀ + s • c₁)]
    exact hv.2
  have hspec := (weightedPhysicalPair_signed_ratio (H s) X F a c₀ c₁ s
    hs.2.1 hs.2.2.1 hs.2.2.2.posSemidef).2 hblock
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hspec⟩

end CriticalEmbedding.NewBatch06
