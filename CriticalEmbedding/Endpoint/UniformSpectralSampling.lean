import CriticalEmbedding.Endpoint.MeanSamplingAssembly
import CriticalEmbedding.Endpoint.FixedMomentSampling
import Mathlib.MeasureTheory.Measure.Comap

/-!
# One source law for spectral avoidance and physical mean sampling

The joint material neighbourhood is chosen before the centre, scale and
density. A fixed compact source then carries both the physical mean and
the small divisor events. Finite quadrature cells are kept when their
representatives are chosen to avoid those events. Zero mass cells have
zero physical weight and need no division by their spectral value.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped BigOperators Topology ContDiff NNReal ENNReal

namespace CriticalEmbedding.Endpoint

private theorem common_positive_sampling_bound {I : Type*} (s : Finset I)
    (r : I → ℝ) (positive : ∀ i, 0 < r i) :
    ∃ a > 0, ∀ i ∈ s, a ≤ r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,below⟩ := ih
    refine ⟨min (r i) a,lt_min (positive i) ha,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (below j hj)

section HaarWindows

variable {P E I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]

/-- All finitely many actual ratio functions use one material window,
one centre window and one upper scale. Their derivative directions can
be different. Each direction belongs to its original Haar calculation. -/
theorem exists_common_haar_sampling_windows
    (m : Measure E) [m.IsAddHaarMeasure] (R : I → P × E → ℝ)
    (p₀ : P) (x₀ : E) (d : I → E) (U : I → Set (P × E))
    (openU : ∀ i, IsOpen (U i)) (inside : ∀ i, (p₀,x₀) ∈ U i)
    (regular : ∀ i, ContDiffAt ℝ 1 (R i) (p₀,x₀))
    (direction : ∀ i, 0 < fderiv ℝ (R i) (p₀,x₀) (0,d i))
    {K₀ : Set E} (compact : IsCompact K₀) :
    ∃ (Op : Set P) (W : Set E) (a₀ : ℝ) (C : I → ℝ) (N : I → ℕ),
      IsOpen Op ∧ p₀ ∈ Op ∧ IsOpen W ∧ x₀ ∈ W ∧ 0 < a₀ ∧ (∀ i, 0 < C i) ∧
      ∀ p ∈ Op, ∀ b ∈ W, ∀ a : ℝ, 0 < a → a ≤ a₀ →
        (∀ i, MapsTo (fun v : E ↦ (p,b+a • v)) K₀ (U i)) ∧
        ∀ K : Set E, MeasurableSet K → K ⊆ K₀ →
        ∀ (w : E → ℝ≥0∞) («D» : ℝ≥0), (w ≤ᵐ[m.restrict K] fun _ ↦ («D» : ℝ≥0∞)) →
        let Q := (m.restrict K).withDensity w
        ∀ i, let Φ := fun v : E ↦ R i (p,b+a • v)
          AEMeasurable Φ Q ∧
          Q.map Φ ≤ ((«D» : ℝ≥0∞)*ENNReal.ofReal (C i/a)) • volume ∧
          ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
            Q (spectralFailure Φ ε) ≤
              («D» : ℝ≥0∞)*ENNReal.ofReal (C i/a)*
                ENNReal.ofReal (4*(2*(N i : ℝ)+3)*ε) := by
  classical
  have each (i : I) := Correction.SpectralSampling.exists_local_haar_sampling_window
    m (R i) p₀ x₀ (d i) (openU i) (inside i) (regular i) (direction i) compact
  choose Op W cap C N openP baseP openW baseW capPos pricePos source using each
  obtain ⟨a₀,ha₀,small⟩ := common_positive_sampling_bound Finset.univ cap capPos
  refine ⟨⋂ i,Op i,⋂ i,W i,a₀,C,N,isOpen_iInter_of_finite openP,
    mem_iInter.mpr baseP,isOpen_iInter_of_finite openW,
    ?_,ha₀,pricePos,?_⟩
  · exact mem_iInter.mpr baseW
  intro p hp b hb a ha haa
  have actual (i : I) := source i p (mem_iInter.mp hp i) b (mem_iInter.mp hb i)
    a ha (haa.trans (small i (Finset.mem_univ i)))
  refine ⟨fun i ↦ (actual i).1,?_⟩
  intro K hK hKK w «D» hw Q i
  exact (actual i).2 K hK hKK w «D» hw

/-- Restrict the original weighted Haar law to its compact source as a
measure on the subtype. Pushing it forward recovers precisely that law;
the density is not renormalized and its total mass is retained. -/
theorem weightedHaar_compact_source
    (m : Measure E) [m.IsAddHaarMeasure] {K₀ K : Set E}
    (compact : IsCompact K₀) (measurable : MeasurableSet K) (within : K ⊆ K₀)
    (w : E → ℝ≥0∞) («D» : ℝ≥0) (bounded : w ≤ᵐ[m.restrict K] fun _ ↦ («D» : ℝ≥0∞)) :
    let Q := (m.restrict K).withDensity w
    let μ := Q.comap ((↑) : K₀ → E)
    IsFiniteMeasure Q ∧ IsFiniteMeasure μ ∧ μ.map ((↑) : K₀ → E) = Q := by
  intro Q μ
  haveI : IsFiniteMeasure (m.restrict K) := ⟨by
    simpa using (measure_mono within).trans_lt compact.measure_lt_top⟩
  have dominated : Q ≤ («D» : ℝ≥0∞) • m.restrict K := by
    simpa only [Q,withDensity_const] using withDensity_mono bounded
  letI : IsFiniteMeasure ((«D» : ℝ≥0∞) • m.restrict K) :=
    (m.restrict K).smul_finite ENNReal.coe_ne_top
  letI : IsFiniteMeasure Q := isFiniteMeasure_of_le ((«D» : ℝ≥0∞) • m.restrict K) dominated
  have hK : ∀ᵐ x ∂Q, x ∈ K :=
    (withDensity_absolutelyContinuous (m.restrict K) w).ae_le (ae_restrict_mem measurable)
  have hQ : ∀ᵐ x ∂Q, x ∈ K₀ := hK.mono (fun _ h ↦ within h)
  refine ⟨inferInstance,inferInstance,?_⟩
  let emb := MeasurableEmbedding.subtype_coe compact.measurableSet
  ext A hA
  rw [Measure.map_apply emb.measurable hA,Measure.comap_apply _ emb.injective
    (fun _ h ↦ emb.measurableSet_image.mpr h) _ (emb.measurable hA)]
  have image : ((↑) : K₀ → E) '' (((↑) : K₀ → E) ⁻¹' A) = A ∩ K₀ := by
    ext x
    simp [and_comm]
  rw [image]
  apply measure_congr
  filter_upwards [hQ] with x hx
  simp [hx]

end HaarWindows



section Nodes

variable {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]

/-- A finite partition has a positive threshold below every nonzero
cell mass. The assertion remains valid for the zero law and empty source. -/
theorem MeanSamplingCells.exists_positive_mass_floor {r : ℝ} (P : MeanSamplingCells Θ r)
    (μ : Measure Θ) [IsFiniteMeasure μ] :
    ∃ η > 0, ∀ i, μ (P.cell i) ≠ 0 → ENNReal.ofReal η < μ (P.cell i) := by
  classical
  have each (i : Fin P.count) : ∃ b > 0,
      μ (P.cell i) ≠ 0 → ENNReal.ofReal b < μ (P.cell i) := by
    by_cases zero : μ (P.cell i) = 0
    · exact ⟨1,one_pos,fun nonzero ↦ (nonzero zero).elim⟩
    have finite : μ (P.cell i) ≠ (⊤ : ℝ≥0∞) := measure_ne_top μ _
    have positive := ENNReal.toReal_pos zero finite
    refine ⟨(μ (P.cell i)).toReal/2,half_pos positive,?_⟩
    intro _
    exact (ENNReal.ofReal_lt_iff_lt_toReal (half_pos positive).le finite).mpr (half_lt_self positive)
  choose b positive smaller using each
  obtain ⟨η,hη,below⟩ := common_positive_sampling_bound Finset.univ b positive
  exact ⟨η,hη,fun i hi ↦ (ENNReal.ofReal_le_ofReal (below i (Finset.mem_univ _))).trans_lt (smaller i hi)⟩

/-- Choose one representative per cell after a finite collection of
exceptional events has been priced. Positive mass cells contain a good
representative. A null cell keeps its original centre and zero weight. -/
theorem MeanSamplingCells.exists_spectral_nodes {r : ℝ} (P : MeanSamplingCells Θ r) (hr : 0 < r)
    (μ : Measure Θ) [IsFiniteMeasure μ] {I : Type*} [Fintype I]
    (Φ : I → Θ → ℝ) (price : I → ℝ) (nonnegative : ∀ i, 0 ≤ price i)
    (bounds : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ i,
      μ (spectralFailure (Φ i) ε) ≤ ENNReal.ofReal (price i*ε)) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ pick : Fin P.count → Θ,
      (∀ j, dist (pick j) (P.origin j) < r) ∧
      (∀ j, μ (P.cell j) ≠ 0 → pick j ∈ P.cell j ∧ ∀ i, SpectralSeparated (Φ i (pick j)) ε) ∧
      ∀ j, μ (P.cell j) = 0 → pick j = P.origin j := by
  classical
  obtain ⟨η,hη,floor⟩ := P.exists_positive_mass_floor μ
  let B := ∑ i,price i
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ ↦ nonnegative i)
  let ε := min 1 (η/(2*(B+1)))
  have hden : 0 < 2*(B+1) := by positivity
  have he : 0 < ε := lt_min one_pos (div_pos hη hden)
  have he₁ : ε ≤ 1 := min_le_left _ _
  have paid : B*ε < η := by
    have h := (le_div_iff₀ hden).mp (min_le_right 1 (η/(2*(B+1))))
    change ε*(2*(B+1)) ≤ η at h
    nlinarith [mul_nonneg hB he.le]
  let bad := ⋃ i,spectralFailure (Φ i) ε
  have badBound : μ bad ≤ ENNReal.ofReal (B*ε) :=
    finite_spectral_failure_bound μ Φ price nonnegative he.le (bounds ε he.le he₁)
  have good (j : Fin P.count) (nonzero : μ (P.cell j) ≠ 0) :
      ∃ θ ∈ P.cell j, θ ∉ bad := by
    have small : μ bad < μ (P.cell j) := badBound.trans_lt
      (((ENNReal.ofReal_lt_ofReal_iff hη).mpr paid).trans (floor j nonzero))
    by_contra none
    push_neg at none
    exact (not_le_of_gt small) (measure_mono none)
  let pick : Fin P.count → Θ := fun j ↦ if h : μ (P.cell j) = 0 then P.origin j else (good j h).choose
  have picked (j : Fin P.count) (nonzero : μ (P.cell j) ≠ 0) :
      pick j ∈ P.cell j ∧ pick j ∉ bad := by
    simpa only [pick,dif_neg nonzero] using (good j nonzero).choose_spec
  refine ⟨ε,he,he₁,pick,?_,?_,?_⟩
  · intro j
    by_cases zero : μ (P.cell j) = 0
    · simpa [pick,zero] using hr
    · exact P.close j _ (picked j zero).1
  · intro j nonzero
    refine ⟨(picked j nonzero).1,?_⟩
    intro i
    exact spectralSeparated_of_not_failure (fun failure ↦ (picked j nonzero).2
      (mem_iUnion.mpr ⟨i,failure⟩))
  · intro j zero
    simp [pick,zero]

/-- Positive-mass representatives can retain a property holding almost
everywhere for the original source law. The exceptional null set is
discarded in each original cell before spectral avoidance; no source
measure, cell weight or sampling radius changes. -/
theorem MeanSamplingCells.exists_spectral_nodes_ae {r : ℝ} (P : MeanSamplingCells Θ r) (hr : 0 < r)
    (μ : Measure Θ) [IsFiniteMeasure μ] {I : Type*} [Fintype I]
    (Φ : I → Θ → ℝ) (price : I → ℝ) (nonnegative : ∀ i, 0 ≤ price i)
    (bounds : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ i,
      μ (spectralFailure (Φ i) ε) ≤ ENNReal.ofReal (price i*ε))
    (good : Θ → Prop) (full : ∀ᵐ θ ∂μ, good θ) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ pick : Fin P.count → Θ,
      (∀ j, dist (pick j) (P.origin j) < r) ∧
      (∀ j, μ (P.cell j) ≠ 0 → pick j ∈ P.cell j ∧ ∀ i, SpectralSeparated (Φ i (pick j)) ε) ∧
      (∀ j, μ (P.cell j) ≠ 0 → good (pick j)) ∧
      ∀ j, μ (P.cell j) = 0 → pick j = P.origin j := by
  classical
  obtain ⟨η,hη,floor⟩ := P.exists_positive_mass_floor μ
  let B := ∑ i,price i
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ ↦ nonnegative i)
  let ε := min 1 (η/(2*(B+1)))
  have hden : 0 < 2*(B+1) := by positivity
  have he : 0 < ε := lt_min one_pos (div_pos hη hden)
  have he₁ : ε ≤ 1 := min_le_left _ _
  have paid : B*ε < η := by
    have h := (le_div_iff₀ hden).mp (min_le_right 1 (η/(2*(B+1))))
    change ε*(2*(B+1)) ≤ η at h
    nlinarith [mul_nonneg hB he.le]
  let bad := ⋃ i,spectralFailure (Φ i) ε
  have badBound : μ bad ≤ ENNReal.ofReal (B*ε) :=
    finite_spectral_failure_bound μ Φ price nonnegative he.le (bounds ε he.le he₁)
  have chooseGood (j : Fin P.count) (nonzero : μ (P.cell j) ≠ 0) :
      ∃ θ ∈ P.cell j, θ ∉ bad ∧ good θ := by
    have same : μ (P.cell j ∩ {θ | good θ}) = μ (P.cell j) := by
      apply measure_congr
      filter_upwards [full] with θ hθ
      simp only [mem_inter_iff,mem_setOf_eq,hθ,and_true]
    have small : μ bad < μ (P.cell j ∩ {θ | good θ}) := by
      rw [same]
      exact badBound.trans_lt
        (((ENNReal.ofReal_lt_ofReal_iff hη).mpr paid).trans (floor j nonzero))
    by_contra none
    have included : P.cell j ∩ {θ | good θ} ⊆ bad := by
      intro θ hθ
      by_contra outside
      exact none ⟨θ,hθ.1,outside,hθ.2⟩
    exact (not_le_of_gt small) (measure_mono included)
  let pick : Fin P.count → Θ := fun j ↦
    if h : μ (P.cell j) = 0 then P.origin j else (chooseGood j h).choose
  have picked (j : Fin P.count) (nonzero : μ (P.cell j) ≠ 0) :
      pick j ∈ P.cell j ∧ pick j ∉ bad ∧ good (pick j) := by
    simpa only [pick,dif_neg nonzero] using (chooseGood j nonzero).choose_spec
  refine ⟨ε,he,he₁,pick,?_,?_,fun j hj ↦ (picked j hj).2.2,?_⟩
  · intro j
    by_cases zero : μ (P.cell j) = 0
    · simpa [pick,zero] using hr
    · exact P.close j _ (picked j zero).1
  · intro j nonzero
    refine ⟨(picked j nonzero).1,?_⟩
    intro i
    exact spectralSeparated_of_not_failure (fun failure ↦ (picked j nonzero).2.1
      (mem_iUnion.mpr ⟨i,failure⟩))
  · intro j zero
    simp [pick,zero]

end Nodes

section Quadrature

variable {Θ Γ «ι» I X B : Type*}
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [PseudoMetricSpace Γ] [CompactSpace Γ] [Fintype «ι»] [Fintype I]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] {m : ℕ}

/-- The observation family fixes the cells before any divisor values
or representative marks are selected. Avoidance changes only the
representatives, so every admitted input keeps its original jet error. -/
theorem exists_spectral_mean_sample (A : MaterialObservationFamily Γ «ι» Θ X B m)
    (μ : Measure Θ) [IsFiniteMeasure μ] (δ tol : ℝ) (hδ : 0 ≤ δ) (htol : 0 < tol) :
    ∃ r > 0, ∃ P : MeanSamplingCells Θ r,
      ∀ (Φ : I → Θ → ℝ) (price : I → ℝ), (∀ i, 0 ≤ price i) →
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ i,
        μ (spectralFailure (Φ i) ε) ≤ ENNReal.ofReal (price i*ε)) →
      ∃ ε > 0, ε ≤ 1 ∧ ∃ pick : Fin P.count → Θ,
        (∀ j, dist (pick j) (P.origin j) < r) ∧
        (∀ j, μ (P.cell j) ≠ 0 → pick j ∈ P.cell j ∧ ∀ i, SpectralSeparated (Φ i (pick j)) ε) ∧
        (∀ j, μ (P.cell j) = 0 → pick j = P.origin j) ∧
        ∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m,
          δ^k*‖iteratedFDeriv ℝ k
            (P.sampled μ pick (A.atInput p b)-(A.atInput p b).mean μ) z‖ ≤ tol := by
  obtain ⟨r,hr,P,quadrature⟩ := exists_simultaneous_mean_sample A μ δ tol hδ htol
  refine ⟨r,hr,P,?_⟩
  intro Φ price nonnegative bounds
  obtain ⟨ε,he,he₁,pick,close,good,zero⟩ := P.exists_spectral_nodes hr μ Φ price nonnegative bounds
  exact ⟨ε,he,he₁,pick,close,good,zero,quadrature pick close⟩

/-- The same late representatives preserve an almost-everywhere source
identity or sign while retaining all original simultaneous jet prices.
The cells are fixed before this property and the divisor values. -/
theorem exists_spectral_mean_sample_ae (A : MaterialObservationFamily Γ «ι» Θ X B m)
    (μ : Measure Θ) [IsFiniteMeasure μ] (δ tol : ℝ) (hδ : 0 ≤ δ) (htol : 0 < tol) :
    ∃ r > 0, ∃ P : MeanSamplingCells Θ r,
      ∀ (Φ : I → Θ → ℝ) (price : I → ℝ), (∀ i, 0 ≤ price i) →
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ i,
        μ (spectralFailure (Φ i) ε) ≤ ENNReal.ofReal (price i*ε)) →
      ∀ (good : Θ → Prop), (∀ᵐ θ ∂μ, good θ) →
      ∃ ε > 0, ε ≤ 1 ∧ ∃ pick : Fin P.count → Θ,
        (∀ j, dist (pick j) (P.origin j) < r) ∧
        (∀ j, μ (P.cell j) ≠ 0 → pick j ∈ P.cell j ∧ ∀ i, SpectralSeparated (Φ i (pick j)) ε) ∧
        (∀ j, μ (P.cell j) ≠ 0 → good (pick j)) ∧
        (∀ j, μ (P.cell j) = 0 → pick j = P.origin j) ∧
        ∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m,
          δ^k*‖iteratedFDeriv ℝ k
            (P.sampled μ pick (A.atInput p b)-(A.atInput p b).mean μ) z‖ ≤ tol := by
  obtain ⟨r,hr,P,quadrature⟩ := exists_simultaneous_mean_sample A μ δ tol hδ htol
  refine ⟨r,hr,P,?_⟩
  intro Φ price nonnegative bounds good full
  obtain ⟨ε,he,he₁,pick,close,separated,kept,zero⟩ :=
    P.exists_spectral_nodes_ae hr μ Φ price nonnegative bounds good full
  exact ⟨ε,he,he₁,pick,close,separated,kept,zero,quadrature pick close⟩

end Quadrature

section GlobalPositions

open Manifold Convergence Convergence.Smoothing

variable {Θ Γ «ι» I M : Type*} {n m : ℕ}
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [PseudoMetricSpace Γ] [CompactSpace Γ] [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The representative marks select actual global real and imaginary
positions with the original square roots of the cell masses. The same
positions are used on every chart and in every two-slot observation. -/
theorem GlobalPrimaryObservations.exists_spectral_global_sample
    (A : GlobalPrimaryObservations Γ «ι» Θ n M m) (μ : Measure Θ) [IsFiniteMeasure μ]
    (δ tol : ℝ) (hδ : 0 ≤ δ) (htol : 0 < tol) :
    ∃ r > 0, ∃ P : MeanSamplingCells Θ r,
      ∀ (Φ : I → Θ → ℝ) (price : I → ℝ), (∀ i, 0 ≤ price i) →
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ i,
        μ (spectralFailure (Φ i) ε) ≤ ENNReal.ofReal (price i*ε)) →
      ∃ ε > 0, ε ≤ 1 ∧ ∃ pick : Fin P.count → Θ,
        (∀ j, dist (pick j) (P.origin j) < r) ∧
        (∀ j, μ (P.cell j) ≠ 0 → pick j ∈ P.cell j ∧ ∀ i, SpectralSeparated (Φ i (pick j)) ε) ∧
        (∀ j, μ (P.cell j) = 0 → pick j = P.origin j) ∧
        ∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m, ∀ u v : E n,
          Nonempty (QuarticComponentJet (fun y ↦
            A.finiteDiagonal P μ pick p b y u v-A.continuum μ p b y u v)
            z k δ (tol*(‖u‖*‖v‖))) := by
  obtain ⟨r,hr,P,quadrature⟩ := A.exists_global_primary_sample μ δ tol hδ htol
  refine ⟨r,hr,P,?_⟩
  intro Φ price nonnegative bounds
  obtain ⟨ε,he,he₁,pick,close,good,zero⟩ := P.exists_spectral_nodes hr μ Φ price nonnegative bounds
  exact ⟨ε,he,he₁,pick,close,good,zero,quadrature pick close⟩

/-- Real and imaginary physical positions are sampled at the same
representatives retaining the original law's almost-everywhere property.
Their masses and every two-slot mean error are those of the original
cells, including zero-mass cells. -/
theorem GlobalPrimaryObservations.exists_spectral_global_sample_ae
    (A : GlobalPrimaryObservations Γ «ι» Θ n M m) (μ : Measure Θ) [IsFiniteMeasure μ]
    (δ tol : ℝ) (hδ : 0 ≤ δ) (htol : 0 < tol) :
    ∃ r > 0, ∃ P : MeanSamplingCells Θ r,
      ∀ (Φ : I → Θ → ℝ) (price : I → ℝ), (∀ i, 0 ≤ price i) →
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ i,
        μ (spectralFailure (Φ i) ε) ≤ ENNReal.ofReal (price i*ε)) →
      ∀ (good : Θ → Prop), (∀ᵐ θ ∂μ, good θ) →
      ∃ ε > 0, ε ≤ 1 ∧ ∃ pick : Fin P.count → Θ,
        (∀ j, dist (pick j) (P.origin j) < r) ∧
        (∀ j, μ (P.cell j) ≠ 0 → pick j ∈ P.cell j ∧ ∀ i, SpectralSeparated (Φ i (pick j)) ε) ∧
        (∀ j, μ (P.cell j) ≠ 0 → good (pick j)) ∧
        (∀ j, μ (P.cell j) = 0 → pick j = P.origin j) ∧
        ∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m, ∀ u v : E n,
          Nonempty (QuarticComponentJet (fun y ↦
            A.finiteDiagonal P μ pick p b y u v-A.continuum μ p b y u v)
            z k δ (tol*(‖u‖*‖v‖))) := by
  obtain ⟨r,hr,P,quadrature⟩ := A.exists_global_primary_sample μ δ tol hδ htol
  refine ⟨r,hr,P,?_⟩
  intro Φ price nonnegative bounds good full
  obtain ⟨ε,he,he₁,pick,close,separated,kept,zero⟩ :=
    P.exists_spectral_nodes_ae hr μ Φ price nonnegative bounds good full
  exact ⟨ε,he,he₁,pick,close,separated,kept,zero,quadrature pick close⟩

end GlobalPositions

section ActualHaarSource

variable {P E I Θ Γ «ι» X B : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [PseudoMetricSpace Γ] [CompactSpace Γ] [Fintype «ι»]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] {order : ℕ}

/-- The compact source is fixed before the material neighbourhood.
After a density and its true source law are fixed, the quadrature cells
are chosen before the late material, centre and scale. The representatives
then avoid every actual ratio simultaneously. `weightedHaar_compact_source`
supplies the source-law equality for the literal compact subtype. -/
theorem exists_uniform_haar_spectral_mean_sample
    (m : Measure E) [m.IsAddHaarMeasure] (R : I → P × E → ℝ)
    (p₀ : P) (x₀ : E) (d : I → E) (U : I → Set (P × E))
    (openU : ∀ i, IsOpen (U i)) (inside : ∀ i, (p₀,x₀) ∈ U i)
    (regular : ∀ i, ContDiffAt ℝ 1 (R i) (p₀,x₀))
    (direction : ∀ i, 0 < fderiv ℝ (R i) (p₀,x₀) (0,d i))
    {K₀ : Set E} (compact : IsCompact K₀) :
    ∃ (Op : Set P) (W : Set E) (a₀ : ℝ),
      IsOpen Op ∧ p₀ ∈ Op ∧ IsOpen W ∧ x₀ ∈ W ∧ 0 < a₀ ∧
      ∀ K : Set E, MeasurableSet K → K ⊆ K₀ →
      ∀ (w : E → ℝ≥0∞) («D» : ℝ≥0), (w ≤ᵐ[m.restrict K] fun _ ↦ («D» : ℝ≥0∞)) →
      ∀ (μ : Measure Θ) [IsFiniteMeasure μ] (source : Θ → E), Measurable source →
      μ.map source = (m.restrict K).withDensity w →
      ∀ (A : MaterialObservationFamily Γ «ι» Θ X B order) (δ tol : ℝ), 0 ≤ δ → 0 < tol →
      ∃ r > 0, ∃ cells : MeanSamplingCells Θ r,
      ∀ p ∈ Op, ∀ b ∈ W, ∀ a : ℝ, 0 < a → a ≤ a₀ →
        (∀ i, MapsTo (fun v : E ↦ (p,b+a • v)) K₀ (U i)) ∧
        ∃ ε > 0, ε ≤ 1 ∧ ∃ pick : Fin cells.count → Θ,
          (∀ j, dist (pick j) (cells.origin j) < r) ∧
          (∀ j, μ (cells.cell j) ≠ 0 → pick j ∈ cells.cell j ∧
            ∀ i, SpectralSeparated (R i (p,b+a • source (pick j))) ε) ∧
          (∀ j, μ (cells.cell j) = 0 → pick j = cells.origin j) ∧
          ∀ input chart, ∀ z ∈ A.window chart, ∀ k ≤ order,
            δ^k*‖iteratedFDeriv ℝ k
              (cells.sampled μ pick (A.atInput input chart)-(A.atInput input chart).mean μ) z‖ ≤ tol := by
  classical
  obtain ⟨Op,W,a₀,C,N,openP,baseP,openW,baseW,positive,prices,window⟩ :=
    exists_common_haar_sampling_windows m R p₀ x₀ d U openU inside regular direction compact
  refine ⟨Op,W,a₀,openP,baseP,openW,baseW,positive,?_⟩
  intro K hK hKK w «D» hw μ finite source measurable law A δ tol hδ htol
  letI : IsFiniteMeasure μ := finite
  obtain ⟨r,hr,cells,quadrature⟩ := exists_simultaneous_mean_sample A μ δ tol hδ htol
  refine ⟨r,hr,cells,?_⟩
  intro p hp b hb a ha haa
  obtain ⟨placement,read⟩ := window p hp b hb a ha haa
  refine ⟨placement,?_⟩
  let Φ : I → E → ℝ := fun i v ↦ R i (p,b+a • v)
  let factor : I → ℝ := fun i ↦ 4*(2*(N i : ℝ)+3)
  let price : I → ℝ := fun i ↦ («D» : ℝ)*(C i/a)*factor i
  have hf (i : I) : 0 ≤ factor i := by dsimp [factor]; positivity
  have hc (i : I) : 0 ≤ C i/a := div_nonneg (prices i).le ha.le
  have hprice (i : I) : 0 ≤ price i := mul_nonneg (mul_nonneg «D».coe_nonneg (hc i)) (hf i)
  have actual (ε : ℝ) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (i : I) :
      μ (spectralFailure (Φ i ∘ source) ε) ≤ ENNReal.ofReal (price i*ε) := by
    have event := (read K hK hKK w «D» hw i).2.2 ε he he₁
    have cost : («D» : ℝ≥0∞)*ENNReal.ofReal (C i/a)*ENNReal.ofReal (factor i*ε) =
        ENNReal.ofReal (price i*ε) := by
      rw [show price i*ε = ((«D» : ℝ)*(C i/a))*(factor i*ε) by dsimp only [price]; ring,
        ENNReal.ofReal_mul (mul_nonneg «D».coe_nonneg (hc i)),
        ENNReal.ofReal_mul «D».coe_nonneg,ENNReal.ofReal_coe_nnreal]
    exact spectral_failure_bound_of_source_law μ _ source measurable law (Φ i) ε _
      (event.trans_eq cost)
  obtain ⟨ε,he,he₁,pick,close,good,zero⟩ := cells.exists_spectral_nodes hr μ
    (fun i ↦ Φ i ∘ source) price hprice actual
  exact ⟨ε,he,he₁,pick,close,good,zero,quadrature pick close⟩

/-- The original Haar-law construction also retains a late property
holding almost everywhere for that same law. The material and centre
windows and the quadrature cells are unchanged; only representatives in
positive-mass cells are chosen in the full-measure set. -/
theorem exists_uniform_haar_spectral_mean_sample_ae
    (m : Measure E) [m.IsAddHaarMeasure] (R : I → P × E → ℝ)
    (p₀ : P) (x₀ : E) (d : I → E) (U : I → Set (P × E))
    (openU : ∀ i, IsOpen (U i)) (inside : ∀ i, (p₀,x₀) ∈ U i)
    (regular : ∀ i, ContDiffAt ℝ 1 (R i) (p₀,x₀))
    (direction : ∀ i, 0 < fderiv ℝ (R i) (p₀,x₀) (0,d i))
    {K₀ : Set E} (compact : IsCompact K₀) :
    ∃ (Op : Set P) (W : Set E) (a₀ : ℝ),
      IsOpen Op ∧ p₀ ∈ Op ∧ IsOpen W ∧ x₀ ∈ W ∧ 0 < a₀ ∧
      ∀ K : Set E, MeasurableSet K → K ⊆ K₀ →
      ∀ (w : E → ℝ≥0∞) («D» : ℝ≥0), (w ≤ᵐ[m.restrict K] fun _ ↦ («D» : ℝ≥0∞)) →
      ∀ (μ : Measure Θ) [IsFiniteMeasure μ] (source : Θ → E), Measurable source →
      μ.map source = (m.restrict K).withDensity w →
      ∀ (A : MaterialObservationFamily Γ «ι» Θ X B order) (δ tol : ℝ), 0 ≤ δ → 0 < tol →
      ∃ r > 0, ∃ cells : MeanSamplingCells Θ r,
      ∀ p ∈ Op, ∀ b ∈ W, ∀ a : ℝ, 0 < a → a ≤ a₀ →
        (∀ i, MapsTo (fun v : E ↦ (p,b+a • v)) K₀ (U i)) ∧
        ∀ (good : Θ → Prop), (∀ᵐ θ ∂μ, good θ) →
        ∃ ε > 0, ε ≤ 1 ∧ ∃ pick : Fin cells.count → Θ,
          (∀ j, dist (pick j) (cells.origin j) < r) ∧
          (∀ j, μ (cells.cell j) ≠ 0 → pick j ∈ cells.cell j ∧
            ∀ i, SpectralSeparated (R i (p,b+a • source (pick j))) ε) ∧
          (∀ j, μ (cells.cell j) ≠ 0 → good (pick j)) ∧
          (∀ j, μ (cells.cell j) = 0 → pick j = cells.origin j) ∧
          ∀ input chart, ∀ z ∈ A.window chart, ∀ k ≤ order,
            δ^k*‖iteratedFDeriv ℝ k
              (cells.sampled μ pick (A.atInput input chart)-(A.atInput input chart).mean μ) z‖ ≤ tol := by
  classical
  obtain ⟨Op,W,a₀,C,N,openP,baseP,openW,baseW,positive,prices,window⟩ :=
    exists_common_haar_sampling_windows m R p₀ x₀ d U openU inside regular direction compact
  refine ⟨Op,W,a₀,openP,baseP,openW,baseW,positive,?_⟩
  intro K hK hKK w «D» hw μ finite source measurable law A δ tol hδ htol
  letI : IsFiniteMeasure μ := finite
  obtain ⟨r,hr,cells,quadrature⟩ := exists_simultaneous_mean_sample A μ δ tol hδ htol
  refine ⟨r,hr,cells,?_⟩
  intro p hp b hb a ha haa
  obtain ⟨placement,read⟩ := window p hp b hb a ha haa
  refine ⟨placement,?_⟩
  intro good full
  let Φ : I → E → ℝ := fun i v ↦ R i (p,b+a • v)
  let factor : I → ℝ := fun i ↦ 4*(2*(N i : ℝ)+3)
  let price : I → ℝ := fun i ↦ («D» : ℝ)*(C i/a)*factor i
  have hf (i : I) : 0 ≤ factor i := by dsimp [factor]; positivity
  have hc (i : I) : 0 ≤ C i/a := div_nonneg (prices i).le ha.le
  have hprice (i : I) : 0 ≤ price i := mul_nonneg (mul_nonneg «D».coe_nonneg (hc i)) (hf i)
  have actual (ε : ℝ) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (i : I) :
      μ (spectralFailure (Φ i ∘ source) ε) ≤ ENNReal.ofReal (price i*ε) := by
    have event := (read K hK hKK w «D» hw i).2.2 ε he he₁
    have cost : («D» : ℝ≥0∞)*ENNReal.ofReal (C i/a)*ENNReal.ofReal (factor i*ε) =
        ENNReal.ofReal (price i*ε) := by
      rw [show price i*ε = ((«D» : ℝ)*(C i/a))*(factor i*ε) by dsimp only [price]; ring,
        ENNReal.ofReal_mul (mul_nonneg «D».coe_nonneg (hc i)),
        ENNReal.ofReal_mul «D».coe_nonneg,ENNReal.ofReal_coe_nnreal]
    exact spectral_failure_bound_of_source_law μ _ source measurable law (Φ i) ε _
      (event.trans_eq cost)
  obtain ⟨ε,he,he₁,pick,close,separated,kept,zero⟩ := cells.exists_spectral_nodes_ae hr μ
    (fun i ↦ Φ i ∘ source) price hprice actual good full
  exact ⟨ε,he,he₁,pick,close,separated,kept,zero,quadrature pick close⟩

end ActualHaarSource

end CriticalEmbedding.Endpoint
