import CriticalEmbedding.Feedback.RegisteredRadialReader

/-! Early volume floors and signed readings for the old finite cells.
There is no probability normalization on any sheet. The two radial
columns are matched by integrand equality, not equality of their marks. -/
noncomputable section
open Set Function MeasureTheory Manifold GlobalEmbedding.Paper
open scoped BigOperators Topology Classical ContDiff ENNReal NNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Phase1 Convergence
set_option backward.isDefEq.respectTransparency false

theorem registered_haar_floor
    {V : ℕ → Type} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    [∀ j, FiniteDimensional ℝ (V j)] [∀ j, MeasurableSpace (V j)] [∀ j, BorelSpace (V j)]
    (μ : ∀ j, Measure (V j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (V j))
    (compact : ∀ j, IsCompact (K j)) (inside : ∀ j, (0:V j) ∈ interior (K j))
    (arityCap : ℕ) :
    ∃ floor > (0:ℝ), ∀ j ≤ arityCap, floor ≤ (compactMaterialHaar (K j) (μ j)).real univ := by
  let vol := fun j => (μ j).real (K j)
  obtain ⟨i,_,small⟩ := (Finset.range (arityCap+1)).exists_min_image vol
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have pos : 0 < μ i (K i) :=
    (isOpen_interior.measure_pos (μ i) ⟨0,inside i⟩).trans_le
      (measure_mono (interior_subset : interior (K i) ⊆ K i))
  refine ⟨vol i,ENNReal.toReal_pos pos.ne' (compact i).measure_lt_top.ne,?_⟩
  intro j hj
  have raw : compactMaterialHaar (K j) (μ j) univ = μ j (K j) := by
    have atAll := congrArg (fun ν : Measure (V j) => ν univ)
      (compactMaterialHaar_spec (K j) (μ j) (compact j)).2
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ] using atAll
  change _ ≤ (compactMaterialHaar (K j) (μ j) univ).toReal
  rw [raw]
  exact small j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}

local notation "X" => CriticalEmbedding.E n

theorem registered_radial_signed_payment (R N : NormalMeanChart S k F e σ)
    (z : X) (same : N.stress = R.stress) (ground : N.groundVector z = R.groundVector z)
    {palette : Set P} (weights : Measure palette) {K : Set V} (μ : Measure V)
    [μ.IsAddHaarMeasure] (compact : IsCompact K)
    (key : palette → K)
    (track : MeasurePreserving key weights (compactMaterialHaar K μ))
    (freq₀ : K → StrongDual ℝ X) (pair : K → Fin 2 → StrongDual ℝ X) (value : K → ℝ)
    (ξ : palette → StrongDual ℝ X) (β : palette → Fin 2 → StrongDual ℝ X)
    (mass : palette → ℝ) (q : S) {r minMass C floor volumeFee : ℝ}
    (hr : 0 < r) (hm : 0 < minMass) (hC : 0 ≤ C)
    (rate : ∀ θ, minMass ≤ value θ)
    (signed : ∀ θ, r < mixedStressCovector N.stress (freq₀ θ) (freq₀ θ) q ∧
      r^2 ≤ N.groundEnergy z (freq₀ θ) (pair θ 0) (pair θ 1)) :
    let law := compactMaterialHaar K μ
    let mark := fun θ => N.complexColumnMark z (freq₀ θ) (pair θ 0) (pair θ 1) (value θ)
    let live := fun θ => R.complexColumnMark z (ξ θ) (β θ 0) (β θ 1) (mass θ)
    floor ≤ law.real univ → law.real univ ≤ volumeFee →
    Integrable (fun θ => N.primaryIntegrand z (mark θ)) law →
    (∀ θ, ‖N.primaryIntegrand z (mark θ)‖ ≤ C) →
    (∀ θ, N.primaryIntegrand z (N.complexColumnMark z (ξ θ) (β θ 0) (β θ 1) (mass θ)) =
      N.primaryIntegrand z (mark (key θ))) →
    ‖R.primaryColumn z weights live‖ ≤ C * volumeFee ∧
      (minMass * (1/2:ℝ) * r^2 * r) * floor ≤ R.primaryColumn z weights live q := by
  intro law mark live low high original priced balance
  letI : IsFiniteMeasure law := (compactMaterialHaar_spec K μ compact).1
  have eqn := (registered_radial_center R N z same ground weights μ key track mark ξ β mass
    original balance).2
  rw [show R.primaryColumn z weights live = N.primaryColumn z law mark from eqn]
  constructor
  · have bound : ‖N.primaryColumn z law mark‖ ≤ C * law.real univ := by
      apply norm_integral_le_of_norm_le_const
      exact ae_of_all _ priced
    exact bound.trans (mul_le_mul_of_nonneg_left high hC)
  let amount := minMass * (1/2:ℝ) * r^2 * r
  have nonneg : 0 ≤ amount := by unfold amount; positivity
  have compare : (fun _ : K => amount) ≤ (fun θ => N.primaryIntegrand z (mark θ) q) := by
    intro θ
    obtain ⟨stress,energy⟩ := signed θ
    have fee := mul_le_mul (mul_le_mul_of_nonneg_right (rate θ)
      (show 0 ≤ (1/2:ℝ) by norm_num)) energy (sq_nonneg r)
      (mul_nonneg (hm.le.trans (rate θ)) (by norm_num))
    dsimp only [mark]
    rw [N.complexColumnMark_value]
    exact mul_le_mul fee stress.le hr.le
      ((show 0 ≤ minMass * (1/2:ℝ) * r^2 by positivity).trans fee)
  have integral : (∫ _ : K, amount ∂law) ≤ (∫ θ, N.primaryIntegrand z (mark θ) q ∂law) := by
    have test : Integrable (fun θ => N.primaryIntegrand z (mark θ) q) law :=
      (ContinuousLinearMap.apply ℝ ℝ q).integrable_comp original
    exact integral_mono (integrable_const amount) test compare
  refine (mul_le_mul_of_nonneg_left low nonneg).trans ?_
  change amount * law.real univ ≤ (∫ θ,N.primaryIntegrand z (mark θ) ∂law) q
  rw [ContinuousLinearMap.integral_apply original]
  simpa only [integral_const,smul_eq_mul,mul_comm (law.real univ) amount] using integral

#print axioms registered_haar_floor
#print axioms registered_radial_signed_payment
end CriticalEmbedding.Endpoint.PhysicalAngles
