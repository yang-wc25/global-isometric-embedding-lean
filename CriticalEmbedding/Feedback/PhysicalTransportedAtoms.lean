import CriticalEmbedding.Feedback.PhysicalSheetMoments

/-! Keep the actual submitted tuple when reading a registered letter.
A measurable change of labels takes the original marginal to the live
sheet law. Tensor tests there are pulled back along the inverse of that
same change of labels, which need not be linear. -/

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators Topology Classical ENNReal NNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {p : ℕ} {Y : Fin p → Type*} [∀ j, NormedAddCommGroup (Y j)]
  [∀ j, NormedSpace ℝ (Y j)] [∀ j, FiniteDimensional ℝ (Y j)]
  [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
  (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))

theorem transported_sheet_atoms (compact : ∀ j, IsCompact (K j))
    (mass : ∀ j, 0 < compactMaterialHaar (K j) (μ j) univ) (j : Fin p)
    {Z : Type*} [MeasurableSpace Z] (take : K j ≃ᵐ Z) {ν : Measure Z}
    (registered : MeasurePreserving take (compactMaterialHaar (K j) (μ j)) ν)
    (full : Measure (univ.pi K))
    (fixed : full = compactMaterialHaar (univ.pi K) (Measure.pi μ)) :
    let single := compactMaterialHaar (K j) (μ j)
    let density := ((complementMass μ K j)⁻¹).toNNReal
    let weighted := full.withDensity (fun _ => (density : ℝ≥0∞))
    weighted.map (sheetRead K j) = single ∧
    MeasurePreserving (take ∘ (sheetRead K j)) weighted ν ∧
    0 < single.real univ ∧
    ∀ {q L : ℕ} (R : PositiveMomentRule (samplingProbability full)
      (polynomialMoments (polynomialMomentExponent (σ:=Axes (∀ i, Y i)) q) (coords (univ.pi K))) L)
      (node : Fin L → univ.pi K), R.node = node →
      let amount := fun b => full.real univ * (density:ℝ) * R.weight b
      (∀ b, amount b ∈ Ioc (0:ℝ) (single.real univ)) ∧
      (∑ b, amount b) = single.real univ ∧
      (∀ k ≤ q, ∀ H : Y j [×k]→L[ℝ] ℝ,
        (∑ b, amount b • H (fun _ => (node b).val j)) =
          ∫ θ : K j, H (fun _ => θ.val) ∂single ∧
        (∑ b, amount b • H (fun _ => (node b).val j)) =
          ∫ θ, H (fun _ => (take.symm θ).val) ∂ν) ∧
      ∀ b (volume cut intensity : ℝ),
        volume * (R.weight b * (full.real univ * cut * (density:ℝ) * intensity)) =
          volume * ((single.real univ * R.weight b) * (cut * intensity)) := by
  subst full
  intro single density weighted
  obtain ⟨projected,pos,scalar,charges⟩ := projected_sheet_atoms μ K compact mass j
  have pushed : MeasurePreserving (sheetRead K j) weighted single :=
    ⟨sheet_read_measurable K j,projected⟩
  refine ⟨projected,registered.comp pushed,pos,?_⟩
  intro q L R node named amount
  obtain ⟨live,total,read⟩ := charges R.weight R.positive R.total
  refine ⟨live,total,?_,read⟩
  intro k hk H
  have moments := projected_sheet_moments μ K compact mass j R k hk H
  rw [named] at moments
  have exactAt :
      (∑ b, amount b • H (fun _ => (node b).val j)) =
        ∫ θ : K j, H (fun _ => θ.val) ∂single := by
    dsimp only [amount,density]
    simp_rw [scalar]
    exact moments
  refine ⟨exactAt,exactAt.trans ?_⟩
  simpa only [MeasurableEquiv.symm_apply_apply] using
    registered.integral_comp take.measurableEmbedding (fun θ => H (fun _ => (take.symm θ).val))

#print axioms transported_sheet_atoms
end CriticalEmbedding.Endpoint.PhysicalAngles
