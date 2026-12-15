import CriticalEmbedding.Feedback.PhysicalProductColumns
import CriticalEmbedding.Feedback.PhysicalProductMass
import CriticalEmbedding.Endpoint.NativeMeanColumnMaterial

/-! Use the real product density, without normalizing the selected
sheet. The incoming and projected angular columns are compared before
selecting a direction and in the same physical frame. -/
noncomputable section
open Set Function MeasureTheory Manifold GlobalEmbedding.Paper
open scoped BigOperators Topology Classical ContDiff ENNReal NNReal

namespace CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Phase1 Convergence
set_option backward.isDefEq.respectTransparency false
variable {V : ℕ → Type} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  [∀ j, FiniteDimensional ℝ (V j)] [∀ j, MeasurableSpace (V j)] [∀ j, BorelSpace (V j)]
  (μ : ∀ j, Measure (V j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (V j))

/-- The fee is fixed before both the number of sheets and their actual
arities. Its value does not involve the dimension of the product. -/
theorem registered_haar_price (compact : ∀ j, IsCompact (K j))
    (inside : ∀ j, (0:V j) ∈ interior (K j)) (arityCap : ℕ) :
    ∃ volumeFee > (0:ℝ), ∀ s : ℕ, ∀ a : Fin s → ℕ, (∀ i, a i ≤ arityCap) →
      let bodies := fun i => K (a i)
      let laws := fun i => μ (a i)
      let base := compactMaterialHaar (univ.pi bodies) (Measure.pi laws)
      ∀ i,
           let law := base.withDensity (fun _ => (productDensity μ K a i : ℝ≥0∞))
           MeasurePreserving (sheetRead bodies i) law (compactMaterialHaar (bodies i) (laws i)) ∧
           0 < law.real univ ∧ law.real univ ≤ volumeFee := by
  let fee := fun i => (μ i).real (K i)
  let total := ∑ j ∈ Finset.range (arityCap+1), fee j
  refine ⟨max 1 total,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s a cap bodies laws base
  have mass (j : Fin s) : 0 < laws j (bodies j) :=
    (isOpen_interior.measure_pos (laws j) ⟨0,inside (a j)⟩).trans_le
      (measure_mono (interior_subset : interior (bodies j) ⊆ bodies j))
  have raw (j : Fin s) : compactMaterialHaar (bodies j) (laws j) univ = laws j (bodies j) := by
    have atAll := congrArg (fun ν : Measure (V (a j)) => ν univ)
      (compactMaterialHaar_spec (bodies j) (laws j) (compact (a j))).2
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ] using atAll
  have paid (j : Fin s) : 0 < compactMaterialHaar (bodies j) (laws j) univ :=
    (mass j).trans_eq (raw j).symm
  intro i law
  have projection : law.map (sheetRead bodies i) = compactMaterialHaar (bodies i) (laws i) :=
    material_angle_projection laws bodies (fun j => compact (a j)) paid i
  have push := congrArg (fun ν : Measure (bodies i) => ν univ) projection
  rw [Measure.map_apply (sheet_read_measurable bodies i) MeasurableSet.univ,
    preimage_univ, raw i] at push
  refine ⟨⟨sheet_read_measurable bodies i,projection⟩,?_,?_⟩
  · change 0 < (law univ).toReal
    rw [push]
    exact ENNReal.toReal_pos (mass i).ne' (compact (a i)).measure_lt_top.ne
  · have hi : fee (a i) ≤ total :=
      Finset.single_le_sum (fun j _ => show 0 ≤ fee j from ENNReal.toReal_nonneg)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (cap i)))
    change (law univ).toReal ≤ max 1 total
    rw [push]
    exact hi.trans (le_max_right _ _)

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}

local notation "X" => CriticalEmbedding.E n

/-- The projected label is carried unchanged, including the two distinct
right polarizations and the original Gaussian mass. -/
theorem registered_projected_column (R N : NormalMeanChart S k F e σ)
    (z : X) (same : N.stress = R.stress) (ground : N.groundVector z = R.groundVector z)
    {s : ℕ} (a : Fin s → ℕ) (i : Fin s)
    (ξ : K (a i) → StrongDual ℝ X)
    (β : K (a i) → Fin 2 → StrongDual ℝ X) (mass : K (a i) → ℝ) :
    let bodies := fun j => K (a j)
    let laws := fun j => μ (a j)
    let law := (compactMaterialHaar (univ.pi bodies) (Measure.pi laws)).withDensity
      (fun _ => (productDensity μ K a i : ℝ≥0∞))
    let source := compactMaterialHaar (bodies i) (laws i)
    let key := sheetRead bodies i
    let mark := fun t => N.complexColumnMark z (ξ t) (β t 0) (β t 1) (mass t)
    let full := fun θ => R.complexColumnMark z (ξ (key θ))
      (β (key θ) 0) (β (key θ) 1) (mass (key θ))
    MeasurePreserving key law source →
    Integrable (fun t => N.primaryIntegrand z (mark t)) source →
    Integrable (fun θ => R.primaryIntegrand z (full θ)) law ∧
      R.primaryColumn z law full = N.primaryColumn z source mark := by
  intro bodies laws law source key mark full tracked original
  have agree (θ : univ.pi bodies) :
      R.primaryIntegrand z (full θ) = N.primaryIntegrand z (mark (key θ)) := by
    dsimp only [full,mark]
    rw [R.complexColumnMark_value,N.complexColumnMark_value]
    simp only [NormalMeanChart.groundEnergy,ground,same]
  rw [← tracked.map_eq] at original
  constructor
  · exact (original.comp_measurable tracked.measurable).congr
      (ae_of_all _ fun θ => (agree θ).symm)
  · unfold NormalMeanChart.primaryColumn
    rw [← tracked.map_eq,integral_map tracked.measurable.aemeasurable original.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ agree)

#print axioms registered_haar_price
#print axioms registered_projected_column
end CriticalEmbedding.Endpoint.PhysicalAngles
