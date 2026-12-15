import CriticalEmbedding.Feedback.RegisteredLayoutAddress

/-! Transfer of the actual extended sheet, retaining the original
angular law and both components of a radial right column.  Projection
does not re-normalize the Haar body and need not be injective. -/
noncomputable section
open Set Function MeasureTheory Manifold GlobalEmbedding.Paper
open scoped BigOperators Topology Classical ContDiff ENNReal NNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Phase1 Convergence
set_option backward.isDefEq.respectTransparency false

variable {V W P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]

/-- Take the source split itself as input. In particular, both the fee
and layout are independent of the radial variable drawn on this sheet. -/
theorem registered_radial_reader (L : W ≃L[ℝ] V × ℝ)
    (short : ∀ w, ‖L w‖ ≤ ‖w‖)
    (μ : Measure V) [μ.IsAddHaarMeasure] (K : Set V)
    (compact : IsCompact K) (inside : (0:V) ∈ interior K) :
    let I := Icc (-(1/2:ℝ)) (1/2:ℝ)
    let body := L ⁻¹' (K ×ˢ I)
    let law := (μ.prod (volume : Measure ℝ)).map L.symm
    let project : body → K := fun t => ⟨(L t.val).1,t.property.1⟩
    law.IsAddHaarMeasure ∧ IsCompact body ∧ (0:W) ∈ interior body ∧
    MeasurePreserving project (compactMaterialHaar body law) (compactMaterialHaar K μ) ∧
    ∀ (palette : Set P) (weights : Measure palette)
      (key : palette → body) (read : P →L[ℝ] W),
      MeasurePreserving key weights (compactMaterialHaar body law) →
      ‖read‖ ≤ 1 → (∀ θ, (key θ).val = read θ.val) →
      let read₀ := (ContinuousLinearMap.fst ℝ V ℝ).comp (L.toContinuousLinearMap.comp read)
      MeasurePreserving (project ∘ key) weights (compactMaterialHaar K μ) ∧
      ‖read₀‖ ≤ 1 ∧
      (∀ θ, (project (key θ)).val = read₀ θ.val) ∧
      (∀ θ : palette, (L (read θ.val)).2 ∈ I) := by
  intro I body law project
  have haar : law.IsAddHaarMeasure := by unfold law; infer_instance
  have closed : IsCompact body :=
    L.toHomeomorph.isCompact_preimage.mpr (compact.prod isCompact_Icc)
  have interval : (0:ℝ) ∈ interior I := by
    unfold I
    rw [interior_Icc]
    constructor <;> norm_num
  have interiorBody : (0:W) ∈ interior body := by
    have op : IsOpen (L ⁻¹' (interior K ×ˢ interior I)) :=
      (isOpen_interior.prod isOpen_interior).preimage L.continuous
    have sub : L ⁻¹' (interior K ×ˢ interior I) ⊆ body :=
      fun _ h => ⟨interior_subset h.1,interior_subset h.2⟩
    apply interior_maximal sub op
    rw [mem_preimage,map_zero]
    exact ⟨inside,interval⟩
  have full : (compactMaterialHaar body law).map (fun t : body => L t.val) =
      (μ.restrict K).prod ((volume : Measure ℝ).restrict I) := by
    have pre : L.symm ⁻¹' body = K ×ˢ I := by ext p; simp [body]
    rw [show (fun t : body => L t.val) = (L : W → V × ℝ) ∘ Subtype.val from rfl,
      ←Measure.map_map L.continuous.measurable measurable_subtype_coe,
      (compactMaterialHaar_spec body law closed).2]
    unfold law
    rw [Measure.restrict_map L.symm.continuous.measurable closed.measurableSet,
      pre,Measure.map_map L.continuous.measurable L.symm.continuous.measurable,
      show (L : W → V × ℝ) ∘ L.symm = id from funext L.apply_symm_apply,Measure.map_id,
      Measure.prod_restrict]
  have continuousProject : Continuous project :=
    (continuous_fst.comp (L.continuous.comp continuous_subtype_val)).subtype_mk _
  have mp : Measurable project := continuousProject.measurable
  have keep : MeasurePreserving project (compactMaterialHaar body law) (compactMaterialHaar K μ) := by
    refine ⟨mp,?_⟩
    have incl := MeasurableEmbedding.subtype_coe compact.measurableSet
    apply incl.map_injective
    rw [Measure.map_map incl.measurable mp,(compactMaterialHaar_spec K μ compact).2]
    change Measure.map (Prod.fst ∘ (fun t : body => L t.val)) _ = _
    have one : (volume : Measure ℝ) I = 1 := by norm_num [I,Real.volume_Icc]
    have mL : Measurable (fun t : body => L t.val) :=
      L.continuous.measurable.comp measurable_subtype_coe
    rw [←Measure.map_map measurable_fst mL,
      full,Measure.map_fst_prod,Measure.restrict_apply_univ,one,one_smul]
  refine ⟨haar,closed,interiorBody,keep,?_⟩
  intro palette weights key read paid le same read₀
  refine ⟨keep.comp paid,?_,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    exact (norm_fst_le (L (read p))).trans ((short _).trans
      ((read.le_opNorm p).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))))
  · intro θ
    change (L (key θ).val).1 = (L (read θ.val)).1
    rw [same]
  · intro θ
    rw [←same θ]
    exact (key θ).property.2

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}

local notation "X" => CriticalEmbedding.E n

/-- Compare the radial mark and original column through their physical
readings. Radial and original frequencies and right covectors need not agree. -/
theorem registered_radial_center (R N : NormalMeanChart S k F e σ)
    (z : X) (same : N.stress = R.stress) (ground : N.groundVector z = R.groundVector z)
    {palette : Set P} (weights : Measure palette) {K : Set V} (μ : Measure V)
    (key : palette → K)
    (track : MeasurePreserving key weights (compactMaterialHaar K μ))
    (mark : K → MeanAngularMark n) (ξ : palette → StrongDual ℝ X)
    (β : palette → Fin 2 → StrongDual ℝ X) (mass : palette → ℝ)
    (original : Integrable (fun t => N.primaryIntegrand z (mark t)) (compactMaterialHaar K μ))
    (balance : ∀ θ, N.primaryIntegrand z (N.complexColumnMark z (ξ θ) (β θ 0) (β θ 1) (mass θ)) =
      N.primaryIntegrand z (mark (key θ))) :
    let live := fun θ => R.complexColumnMark z (ξ θ) (β θ 0) (β θ 1) (mass θ)
    Integrable (fun θ => R.primaryIntegrand z (live θ)) weights ∧
      R.primaryColumn z weights live = N.primaryColumn z (compactMaterialHaar K μ) mark := by
  intro live
  have matchValue (θ : palette) :
      R.primaryIntegrand z (live θ) = N.primaryIntegrand z (mark (key θ)) := by
    dsimp only [live]
    rw [←balance θ,R.complexColumnMark_value,N.complexColumnMark_value]
    simp only [NormalMeanChart.groundEnergy,ground,same]
  rw [← track.map_eq] at original
  constructor
  · exact (original.comp_measurable track.measurable).congr
      (ae_of_all _ fun θ => (matchValue θ).symm)
  · unfold NormalMeanChart.primaryColumn
    rw [← track.map_eq,integral_map track.measurable.aemeasurable original.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ matchValue)

#print axioms registered_radial_reader
#print axioms registered_radial_center
end CriticalEmbedding.Endpoint.PhysicalAngles
