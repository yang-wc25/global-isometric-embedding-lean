import CriticalEmbedding.Feedback.PhysicalAngleMarginal
import CriticalEmbedding.Endpoint.MeanKernelCompatibility

/-! Keep the original integrated covectors on a single compact product
of angles. Positivity of the actual sheet masses suffices even when a
chosen compact set has no distinguished interior point. -/

noncomputable section
open Set Function MeasureTheory Manifold GlobalEmbedding.Paper
open scoped BigOperators Topology Classical ContDiff ENNReal NNReal

namespace CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Phase1 Convergence
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1200000

variable {p : ℕ} {Y : Fin p → Type*} [∀ j, NormedAddCommGroup (Y j)]
  [∀ j, NormedSpace ℝ (Y j)] [∀ j, FiniteDimensional ℝ (Y j)]
  [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
  (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure]
  (K : ∀ j, Set (Y j)) (compact : ∀ j, IsCompact (K j))
  (mass : ∀ j, 0 < compactMaterialHaar (K j) (μ j) univ)

def materialAngleLaw (j : Fin p) : Measure (univ.pi K) :=
  (compactMaterialHaar (univ.pi K) (Measure.pi μ)).withDensity
    (fun _ => (((complementMass μ K j)⁻¹).toNNReal : ℝ≥0∞))

include compact mass in
theorem material_angle_projection (j : Fin p) :
    (materialAngleLaw μ K j).map (sheetRead K j) = compactMaterialHaar (K j) (μ j) := by
  have live : complementMass μ K j ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have push := congrArg (fun ν : Measure (Y i) => ν univ)
      (compactMaterialHaar_spec (K i) (μ i) (compact i)).2
    have total : compactMaterialHaar (K i) (μ i) univ = μ i (K i) := by
      simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
        preimage_univ,Measure.restrict_apply_univ] using push
    exact ((mass i).trans_eq total).ne'
  have finite : complementMass μ K j ≠ ⊤ :=
    (ENNReal.prod_lt_top (fun i _ => (compact i).measure_lt_top)).ne
  unfold materialAngleLaw
  rw [withDensity_const,Measure.map_smul _ (sheet_read_measurable K j).aemeasurable,
    sheet_marginal μ K compact,smul_smul,ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr live),
    ENNReal.inv_mul_cancel live finite,one_smul]

#print axioms material_angle_projection

include compact mass in
theorem material_integral_projection {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (j : Fin p) (g : K j → W) (paid : Integrable g (compactMaterialHaar (K j) (μ j))) :
    Integrable (fun θ => g (sheetRead K j θ)) (materialAngleLaw μ K j) ∧
    (∫ θ, g (sheetRead K j θ) ∂materialAngleLaw μ K j) =
      ∫ θ, g θ ∂compactMaterialHaar (K j) (μ j) := by
  rw [← material_angle_projection μ K compact mass j] at paid ⊢
  exact ⟨paid.comp_measurable (sheet_read_measurable K j),
    (integral_map (sheet_read_measurable K j).aemeasurable paid.aestronglyMeasurable).symm⟩

#print axioms material_integral_projection

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  {N : NormalMeanChart S k F e σ}
  (z : CriticalEmbedding.E n) (hz : z ∈ N.domain)
  (count : 0 < p) (coord : (N.row z).ker ≃L[ℝ] CriticalEmbedding.E n)
  (mark : ∀ j, K j → MeanAngularMark n)
  (paid : ∀ j, Integrable (fun t => N.primaryIntegrand z (mark j t))
    (compactMaterialHaar (K j) (μ j)))

def productColumnMenu : PhysicalMeanMenu N z hz (univ.pi K) where
  count := p
  count_pos := count
  dim := n
  coordinates := coord
  law := materialAngleLaw μ K
  mark := fun j θ => mark j (sheetRead K j θ)
  integrable := fun j => (material_integral_projection μ K compact mass j
    (fun t => N.primaryIntegrand z (mark j t)) (paid j)).1

#print axioms productColumnMenu

theorem product_column_projection (j : Fin p) :
    (productColumnMenu (N:=N) μ K compact mass z hz count coord mark paid).column j =
      N.primaryColumn z (compactMaterialHaar (K j) (μ j)) (mark j) :=
  (material_integral_projection μ K compact mass j
    (fun t => N.primaryIntegrand z (mark j t)) (paid j)).2

#print axioms product_column_projection

theorem product_column_signed (signed : ∀ u : CriticalEmbedding.E n, u ≠ 0 →
    ∃ j, 0 < inner ℝ (coord (N.projectMean z hz
      (N.primaryColumn z (compactMaterialHaar (K j) (μ j)) (mark j)))) u) :
    (productColumnMenu (N:=N) μ K compact mass z hz count coord mark paid).Signed := by
  intro u hu
  obtain ⟨j,hj⟩ := signed u hu
  refine ⟨j,?_⟩
  unfold PhysicalMeanMenu.vector
  rw [product_column_projection]
  exact hj

#print axioms product_column_signed

end CriticalEmbedding.Endpoint.PhysicalAngles
