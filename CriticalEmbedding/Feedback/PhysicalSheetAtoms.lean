import CriticalEmbedding.Feedback.PhysicalProductColumns

/-! The density used by the physical grid projects its product law onto
the original sheet law. Its strictly positive angular atoms have exactly
that total before the spatial cutoff or the signed intensity is applied. -/

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators Topology Classical ENNReal NNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {p : ℕ} {Y : Fin p → Type*} [∀ j, NormedAddCommGroup (Y j)]
  [∀ j, NormedSpace ℝ (Y j)] [∀ j, FiniteDimensional ℝ (Y j)]
  [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
  (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))

theorem projected_sheet_atoms (compact : ∀ j, IsCompact (K j))
    (mass : ∀ j, 0 < compactMaterialHaar (K j) (μ j) univ) (j : Fin p) :
    let full := compactMaterialHaar (univ.pi K) (Measure.pi μ)
    let single := compactMaterialHaar (K j) (μ j)
    let density := ((complementMass μ K j)⁻¹).toNNReal
    (full.withDensity (fun _ => (density : ℝ≥0∞))).map (sheetRead K j) = single ∧
    0 < single.real univ ∧ full.real univ * (density:ℝ) = single.real univ ∧
    ∀ {L : ℕ} (weight : Fin L → ℝ), (∀ b, 0 < weight b) → (∑ b, weight b) = 1 →
      let atom := fun b => full.real univ * (density:ℝ) * weight b
      (∀ b, atom b ∈ Ioc (0:ℝ) (single.real univ)) ∧
      (∑ b, atom b) = single.real univ ∧
      ∀ b (volume cut intensity : ℝ),
        volume * (weight b * (full.real univ * cut * (density:ℝ) * intensity)) =
          volume * ((single.real univ * weight b) * (cut * intensity)) := by
  intro full single density
  have pushed := material_angle_projection μ K compact mass j
  have scalar : full.real univ * (density:ℝ) = single.real univ := by
    have atTop := congrArg (fun ν : Measure (K j) => ν univ) pushed
    rw [Measure.map_apply (sheet_read_measurable K j) MeasurableSet.univ,preimage_univ,
      materialAngleLaw,withDensity_const,Measure.smul_apply,smul_eq_mul] at atTop
    rw [measureReal_def,measureReal_def,← atTop,ENNReal.toReal_mul,ENNReal.coe_toReal,mul_comm]
  letI : IsFiniteMeasure single := (compactMaterialHaar_spec _ _ (compact j)).1
  have positive : 0 < single.real univ := ENNReal.toReal_pos (mass j).ne' (measure_ne_top single _)
  refine ⟨pushed,positive,scalar,?_⟩
  intro L weight live unit atom
  have amount : ∀ b, 0 < atom b := by
    intro b
    dsimp only [atom]
    rw [scalar]
    exact mul_pos positive (live b)
  have total : (∑ b, atom b) = single.real univ := by
    dsimp only [atom]
    rw [← Finset.mul_sum,unit,mul_one,scalar]
  refine ⟨fun b => ⟨amount b,?_⟩,total,?_⟩
  · exact (Finset.single_le_sum (f:=atom) (fun i _ => (amount i).le) (Finset.mem_univ b)).trans_eq total
  · intro b volume cut intensity
    rw [← scalar]
    ring

#print axioms projected_sheet_atoms
end CriticalEmbedding.Endpoint.PhysicalAngles
