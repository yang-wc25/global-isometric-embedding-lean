import CriticalEmbedding.Feedback.PhysicalOriginalAngles
import CriticalEmbedding.Endpoint.FixedMomentSampling

/-! Projection and cancellation for the actual compact product law.
The draw is made before inserting the compensating density. The
material integral and the spectral exclusion therefore have different,
explicit factors, both calculated from the same complementary mass. -/

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators Topology Classical ENNReal NNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000

variable {J : Type*} [Fintype J] [DecidableEq J]
  {Y : J → Type*} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
  (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure]
  (K : ∀ j, Set (Y j))

def sheetRead (j : J) (θ : Set.univ.pi K) : K j := ⟨θ.val j,θ.property j (Set.mem_univ j)⟩

theorem sheet_read_measurable (j : J) : Measurable (sheetRead K j) :=
  ((measurable_pi_apply j).comp measurable_subtype_coe).subtype_mk

def complementMass (j : J) : ℝ≥0∞ := ∏ i ∈ Finset.univ.erase j, μ i (K i)

theorem sheet_marginal (compact : ∀ j, IsCompact (K j)) (j : J) :
    (compactMaterialHaar (Set.univ.pi K) (Measure.pi μ)).map (sheetRead K j) =
      complementMass μ K j • compactMaterialHaar (K j) (μ j) := by
  let B := Set.univ.pi K
  have full := (compactMaterialHaar_spec B (Measure.pi μ) (isCompact_univ_pi compact)).2
  have one := (compactMaterialHaar_spec (K j) (μ j) (compact j)).2
  have emb := MeasurableEmbedding.subtype_coe (compact j).measurableSet
  have comm : (Subtype.val : K j → Y j) ∘ sheetRead K j =
      (Function.eval j : (∀ i, Y i) → Y j) ∘ (Subtype.val : B → (∀ i, Y i)) := rfl
  apply emb.map_injective
  rw [Measure.map_smul _ emb.measurable.aemeasurable,one,
    Measure.map_map emb.measurable (sheet_read_measurable K j),comm,
    ← Measure.map_map (measurable_pi_apply j) measurable_subtype_coe,full]
  change ((Measure.pi μ).restrict (Set.univ.pi K)).map (Function.eval j) = _
  rw [Measure.restrict_pi_pi,Measure.pi_map_eval]
  simp only [Measure.restrict_apply_univ,complementMass]

#print axioms sheet_marginal

theorem original_sheet_after_density (compact : ∀ j, IsCompact (K j))
    (inside : ∀ j, (0:Y j) ∈ interior (K j)) (j : J) :
    let full := compactMaterialHaar (Set.univ.pi K) (Measure.pi μ)
    let density := ((complementMass μ K j)⁻¹).toNNReal
    (full.withDensity (fun _ => (density : ℝ≥0∞))).map (sheetRead K j) =
      compactMaterialHaar (K j) (μ j) := by
  intro full density
  have live : complementMass μ K j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    ((isOpen_interior.measure_pos (μ i) ⟨0,inside i⟩).trans_le (measure_mono interior_subset)).ne'
  have finite : complementMass μ K j ≠ ⊤ :=
    (ENNReal.prod_lt_top (fun i _ => (compact i).measure_lt_top)).ne
  have actual : (density : ℝ≥0∞) = (complementMass μ K j)⁻¹ :=
    ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr live)
  rw [withDensity_const,Measure.map_smul _ (sheet_read_measurable K j).aemeasurable]
  unfold full
  rw [sheet_marginal μ K compact,smul_smul,actual,ENNReal.inv_mul_cancel live finite,one_smul]

#print axioms original_sheet_after_density

/-- The map of an exceptional event needs no measurability hypothesis
on a ratio outside the physical window. -/
theorem ordinary_sheet_charge (compact : ∀ j, IsCompact (K j)) (j : J)
    {β η h r fee : ℝ} (positive : 0 < h) (Φ : K j → ℝ)
    (charge : (compactMaterialHaar (K j) (μ j)).real (spectralFailure Φ (h^η)) ≤
      fee*h^η/(r*h^β)) :
    (compactMaterialHaar (Set.univ.pi K) (Measure.pi μ)).real
      (spectralFailure (Φ ∘ sheetRead K j) (h^η)) ≤
        ((complementMass μ K j).toReal * (fee/r)) * h^(η-β) := by
  let single := compactMaterialHaar (K j) (μ j)
  let full := compactMaterialHaar (Set.univ.pi K) (Measure.pi μ)
  let bad := spectralFailure Φ (h^η)
  letI : IsFiniteMeasure full := (compactMaterialHaar_spec _ _ (isCompact_univ_pi compact)).1
  have proj : full.real (sheetRead K j ⁻¹' bad) ≤ (complementMass μ K j).toReal * single.real bad := by
    apply (measureReal_mono (Set.preimage_mono (f:=sheetRead K j) (subset_toMeasurable single bad))).trans_eq
    unfold full
    rw [measureReal_def,← Measure.map_apply (sheet_read_measurable K j) (measurableSet_toMeasurable _ _),
      sheet_marginal μ K compact,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]
    change _ * (single (toMeasurable single bad)).toReal = _
    rw [measure_toMeasurable,measureReal_def]
  refine proj.trans ((mul_le_mul_of_nonneg_left charge ENNReal.toReal_nonneg).trans_eq ?_)
  rw [Real.rpow_sub positive]
  ring

#print axioms ordinary_sheet_charge
end CriticalEmbedding.Endpoint.PhysicalAngles
