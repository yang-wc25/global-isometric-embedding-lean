import CriticalEmbedding.Endpoint.MeanSamplingAssembly

/-! Finite angular quadrature with actual cell masses and simultaneous chart estimates. -/

noncomputable section
open Set Function Filter Manifold CriticalEmbedding.Installation
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

section OriginalAngularQuadrature

open MeasureTheory

/-- A finite collection of points of the original angular space. The
weights retain the total mass of the original measure exactly. Empty
angular spaces and zero measures produce an empty collection. -/
structure OriginalAngularAtoms {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) where
  count : ℕ
  point : Fin count → Θ
  weight : Fin count → ℝ
  positive : ∀ i, 0 < weight i
  mass : ∑ i, weight i = ν.real univ

def OriginalAngularAtoms.read {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (H : Θ → V) : V :=
  ∑ i, Q.weight i • H (Q.point i)

theorem OriginalAngularAtoms.read_add {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (H K : Θ → V) : Q.read (fun t => H t + K t) = Q.read H + Q.read K := by
  simp only [read, smul_add, Finset.sum_add_distrib]

theorem OriginalAngularAtoms.read_smul {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (a : ℝ) (H : Θ → V) : Q.read (fun t => a • H t) = a • Q.read H := by
  rw [read, read, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

theorem OriginalAngularAtoms.read_const {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (v : V) : Q.read (fun _ => v) = ν.real univ • v := by
  rw [read, ← Finset.sum_smul, Q.mass]

theorem OriginalAngularAtoms.read_clm {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (H : Θ → V) : T (Q.read H) = Q.read (fun t => T (H t)) := by
  simp only [read, map_sum, map_smul]

theorem OriginalAngularAtoms.read_norm {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : Θ → V) (C : ℝ) (price : ∀ i, ‖H (Q.point i)‖ ≤ C) :
    ‖Q.read H‖ ≤ ν.real univ * C := by
  calc
    _ ≤ ∑ i, ‖Q.weight i • H (Q.point i)‖ := norm_sum_le _ _
    _ = ∑ i, Q.weight i * ‖H (Q.point i)‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Q.positive i)]
    _ ≤ ∑ i, Q.weight i * C := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (price i) (Q.positive i).le
    _ = (∑ i, Q.weight i) * C := (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [Q.mass]

theorem OriginalAngularAtoms.sqrt_weight {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) :
    (∀ i, 0 < Real.sqrt (Q.weight i)) ∧
      (∀ i, (Real.sqrt (Q.weight i))^2 = Q.weight i) ∧
      ∑ i, (Real.sqrt (Q.weight i))^2 = ν.real univ := by
  refine ⟨fun i => Real.sqrt_pos.2 (Q.positive i),
    fun i => Real.sq_sqrt (Q.positive i).le, ?_⟩
  exact (Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (Q.positive i).le)).trans Q.mass


private theorem positive_angular_sum {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    {V : Type*} [AddCommMonoid V] [Module ℝ V] (H : Fin m → V) :
    (∑ i : (Finset.univ.filter (fun i => 0 < w i)), w i.val • H i.val) =
      ∑ i : Fin m, w i • H i := by
  classical
  rw [Finset.sum_coe_sort (Finset.univ.filter (fun i => 0 < w i)) (fun i => w i • H i)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi absent
  have zero : w i = 0 := le_antisymm
    (le_of_not_gt (fun positive => absent (Finset.mem_filter.mpr ⟨hi, positive⟩))) (hw i)
  rw [zero, zero_smul]

/-- Delete only zero weights from a specified original finite selection.
The remaining labels point back to that same finite selection. -/
def OriginalAngularAtoms.ofWeights {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (m : ℕ) (pick : Fin m → Θ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = ν.real univ) : OriginalAngularAtoms ν := by
  classical
  let keep := Finset.univ.filter (fun i => 0 < w i)
  let enum := Fintype.equivFin keep
  refine
    { count := Fintype.card keep
      point := fun j => pick (enum.symm j).val
      weight := fun j => w (enum.symm j).val
      positive := fun j => (Finset.mem_filter.mp (enum.symm j).property).2
      mass := ?_ }
  have same : (∑ i : keep, w i.val) = ∑ i : Fin m, w i := by
    simpa only [smul_eq_mul, mul_one] using positive_angular_sum w hw (fun _ => (1:ℝ))
  exact (enum.symm.sum_comp (fun i : keep => w i.val)).trans (same.trans mass)

theorem OriginalAngularAtoms.ofWeights_original {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (m : ℕ) (pick : Fin m → Θ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = ν.real univ)
    (j : Fin (OriginalAngularAtoms.ofWeights ν m pick w hw mass).count) :
    ∃ i : Fin m,
      (OriginalAngularAtoms.ofWeights ν m pick w hw mass).point j = pick i ∧
      (OriginalAngularAtoms.ofWeights ν m pick w hw mass).weight j = w i := by
  classical
  let keep := Finset.univ.filter (fun i => 0 < w i)
  let enum := Fintype.equivFin keep
  exact ⟨(enum.symm j).val, rfl, rfl⟩

theorem OriginalAngularAtoms.ofWeights_read {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (m : ℕ) (pick : Fin m → Θ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = ν.real univ) {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (H : Θ → V) :
    (OriginalAngularAtoms.ofWeights ν m pick w hw mass).read H =
      ∑ i : Fin m, w i • H (pick i) := by
  classical
  let keep := Finset.univ.filter (fun i => 0 < w i)
  let enum := Fintype.equivFin keep
  exact (enum.symm.sum_comp (fun i : keep => w i.val • H (pick i.val))).trans
    (positive_angular_sum w hw (fun i => H (pick i)))

private local instance angularFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

/-- Only the finite measurable partition is needed for conservation of mass. -/
private theorem angularCellMass {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    {r : ℝ} (P : Endpoint.MeanSamplingCells Θ r) (ν : Measure Θ) [IsFiniteMeasure ν] :
    ∑ i, P.weight ν i = ν.real univ := by
  classical
  let f := fun i => (P.cell i).indicator (fun _ => (1:ℝ))
  have one (x : Θ) : ∑ i, f i x = 1 := by
    obtain ⟨i,h,unique⟩ := P.partition x
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact indicator_of_mem h _
    · intro j _ ne
      exact indicator_of_notMem (fun hj => ne (unique j hj)) _
  have paid := integral_finsetSum (μ := ν) Finset.univ
    (fun i _ => (integrable_const (1:ℝ)).indicator (P.measurable i))
  change (∫ x, ∑ i, f i x ∂ν) = _ at paid
  simp only [one,integral_const,integral_indicator_const _ (P.measurable _),smul_eq_mul,mul_one] at paid
  exact paid.symm

/-- Use the already selected measurable angular cells and their original
masses. No new angular window, law or representative is chosen. -/
def OriginalAngularAtoms.ofCells {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    {r : ℝ} (P : Endpoint.MeanSamplingCells Θ r) (ν : Measure Θ) [IsFiniteMeasure ν]
    (pick : Fin P.count → Θ) : OriginalAngularAtoms ν :=
  .ofWeights ν P.count pick (P.weight ν) (fun _ => ENNReal.toReal_nonneg) (angularCellMass P ν)

theorem OriginalAngularAtoms.ofCells_read {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    {r : ℝ} (P : Endpoint.MeanSamplingCells Θ r) (ν : Measure Θ) [IsFiniteMeasure ν]
    (pick : Fin P.count → Θ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (H : Θ → V) :
    (OriginalAngularAtoms.ofCells P ν pick).read H = P.sum ν pick H :=
  OriginalAngularAtoms.ofWeights_read ν P.count pick (P.weight ν)
    (fun _ => ENNReal.toReal_nonneg) (angularCellMass P ν) H

theorem OriginalAngularAtoms.ofCells_original {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    {r : ℝ} (P : Endpoint.MeanSamplingCells Θ r) (ν : Measure Θ) [IsFiniteMeasure ν]
    (pick : Fin P.count → Θ) (j : Fin (OriginalAngularAtoms.ofCells P ν pick).count) :
    ∃ i : Fin P.count,
      (OriginalAngularAtoms.ofCells P ν pick).point j = pick i ∧
      (OriginalAngularAtoms.ofCells P ν pick).weight j = ν.real (P.cell i) :=
  OriginalAngularAtoms.ofWeights_original ν P.count pick (P.weight ν)
    (fun _ => ENNReal.toReal_nonneg) (angularCellMass P ν) j

section PhysicalAngularSampling

open Endpoint Convergence CriticalEmbedding.Phase1 Convergence.Smoothing Correction.Phase1

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}

/-- Positive scalar masses act on the actual two global positions by
constant square roots. Their derivatives keep every spatial cutoff term
that was already present in those positions. -/
def OriginalAngularAtoms.positions (Q : OriginalAngularAtoms ν)
    (G : GlobalSamplingPrimary Θ n M) : GlobalSamplingPrimary (Fin Q.count) n M :=
  (G.select Q.point).reweight Q.weight

def OriginalAngularAtoms.diagonal (Q : OriginalAngularAtoms ν)
    (G : GlobalSamplingPrimary Θ n M) (e : OpenPartialHomeomorph M Model) (z : Model) :
    ChartForm Model :=
  ∑ i, (Q.positions G).chartMean e i z

theorem OriginalAngularAtoms.diagonal_eq_read (Q : OriginalAngularAtoms ν)
    (G : GlobalSamplingPrimary Θ n M) (e : OpenPartialHomeomorph M Model) (z : Model) :
    Q.diagonal G e z = Q.read (fun θ => G.chartMean e θ z) := by
  apply Finset.sum_congr rfl
  intro i _
  exact (G.select Q.point).chartMean_reweight Q.weight (fun j => (Q.positive j).le) e i z

theorem OriginalAngularAtoms.diagonal_smooth (Q : OriginalAngularAtoms ν)
    (G : GlobalSamplingPrimary Θ n M) (e : OpenPartialHomeomorph M Model)
    (maximal : e ∈ IsManifold.maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (Q.diagonal G e) e.target :=
  ContDiffOn.sum (fun i _ => (Q.positions G).chartMean_smooth e maximal i)

theorem OriginalAngularAtoms.ofCells_diagonal [MetricSpace Θ]
    {r : ℝ} (P : MeanSamplingCells Θ r) (ν : Measure Θ) [IsFiniteMeasure ν]
    (pick : Fin P.count → Θ) (G : GlobalSamplingPrimary Θ n M)
    (e : OpenPartialHomeomorph M Model) :
    (OriginalAngularAtoms.ofCells P ν pick).diagonal G e =
      fun z => ∑ i, (P.positions ν pick G).chartMean e i z := by
  funext z
  rw [OriginalAngularAtoms.diagonal_eq_read]
  refine (OriginalAngularAtoms.ofCells_read P ν pick (fun θ => G.chartMean e θ z)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact ((G.select pick).chartMean_reweight (P.weight ν)
    (fun _ => ENNReal.toReal_nonneg) e i z).symm

def OriginalAngularAtoms.weightField (Q : OriginalAngularAtoms ν)
    (G : GlobalSamplingPrimary Θ n M) (wavelength : Fin Q.count → ℝ) : QuarticWeight n M :=
  let U := Q.positions G
  ⟨Q.count,0,U.realPosition,U.imagPosition,contMDiff_const,U.realSmooth,wavelength⟩

/-- The true Hermitian diagonal of the finite wave packet is precisely
the positive angular quadrature. All other Fourier interactions remain
in the original remainder. -/
theorem OriginalAngularAtoms.weighted_positions_Hermitian (Q : OriginalAngularAtoms ν)
    (G : GlobalSamplingPrimary Θ n M) (wavelength : Fin Q.count → ℝ)
    (carrier : WeightCarrierTable (Q.weightField G wavelength))
    (e : OpenPartialHomeomorph M Model) (z u v : Model) :
    let W := Q.weightField G wavelength
    (∑ i : Fin W.count, fourierHermitianPair
      (weightFourierVelocity W carrier.phase e (some i) z u)
      (weightFourierVelocity W carrier.phase e (some i) z v)) = Q.diagonal G e z u v := by
  intro W
  unfold OriginalAngularAtoms.diagonal
  simp only [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact hermitianPair_demodulated (carrier.phase i z) (carrier.unit i z)
    (weightChartVelocity e (W.realField i) z u) (weightChartVelocity e (W.imagField i) z u)
    (weightChartVelocity e (W.realField i) z v) (weightChartVelocity e (W.imagField i) z v)

variable {Γ κ : Type*} [MetricSpace Θ] [CompactSpace Θ] [BorelSpace Θ]
  [PseudoMetricSpace Γ] [CompactSpace Γ] [Fintype κ] {m₀ : ℕ}

/-- The existing native sampler is retained, with only its zero-mass
cells removed. One actual finite family then controls all admitted
inputs, all original chart windows, and every smaller observation width. -/
theorem exists_positive_global_primary_sample
    (A : GlobalPrimaryObservations Γ κ Θ n M m₀)
    (ν : Measure Θ) [IsFiniteMeasure ν] (vmax ε : ℝ) (hvmax : 0 ≤ vmax) (he : 0 < ε) :
    ∃ Q : OriginalAngularAtoms ν,
      (∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m₀, ∀ v, 0 ≤ v → v ≤ vmax →
        v^k * ‖iteratedFDeriv ℝ k
          (Q.diagonal (A.primary p) (A.chart b) - A.continuum ν p b) z‖ < ε) ∧
      ∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m₀, ∀ v, 0 ≤ v → v ≤ vmax → ∀ u w : Model,
        Nonempty (QuarticComponentJet (fun y =>
          Q.diagonal (A.primary p) (A.chart b) y u w - A.continuum ν p b y u w)
          z k v (ε * (‖u‖ * ‖w‖))) := by
  classical
  obtain ⟨r,hr,P,paid⟩ := exists_simultaneous_mean_sample A.family ν vmax (ε/2)
    hvmax (half_pos he)
  let Q := OriginalAngularAtoms.ofCells P ν P.origin
  have admissible : ∀ i, dist (P.origin i) (P.origin i) < r := by
    intro i
    simpa using hr
  have same (p : Γ) (b : κ) :
      Q.diagonal (A.primary p) (A.chart b) = P.sampled ν P.origin (A.family.atInput p b) := by
    calc
      _ = A.finiteDiagonal P ν P.origin p b :=
        OriginalAngularAtoms.ofCells_diagonal P ν P.origin (A.primary p) (A.chart b)
      _ = _ := A.finiteDiagonal_eq P ν P.origin p b
  have bound (p : Γ) (b : κ) (z : Model) (hz : z ∈ A.window b)
      (k : ℕ) (hk : k ≤ m₀) (v : ℝ) (hv : 0 ≤ v) (hmax : v ≤ vmax) :
      v^k * ‖iteratedFDeriv ℝ k
        (Q.diagonal (A.primary p) (A.chart b) - A.continuum ν p b) z‖ < ε := by
    rw [same]
    have upper := paid P.origin admissible p b z hz k hk
    calc
      _ ≤ vmax^k * ‖iteratedFDeriv ℝ k
          (P.sampled ν P.origin (A.family.atInput p b) - A.continuum ν p b) z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hmax k) (norm_nonneg _)
      _ ≤ ε/2 := upper
      _ < ε := by linarith
  refine ⟨Q,bound,?_⟩
  intro p b z hz k hk v hv hmax u w
  let obs := A.family.atInput p b
  have point : z ∈ (A.chart b).target := A.inside b hz
  have reg : ContDiffWithinAt ℝ k
      (Q.diagonal (A.primary p) (A.chart b) - A.continuum ν p b) (A.chart b).target z :=
    (((Q.diagonal_smooth (A.primary p) (A.chart b) (A.maximal b)).of_le (by simp)).sub
      ((obs.mean_regular ν).of_le (by exact_mod_cast hk))) z point
  exact quadrature_bilinear_jet (A.chart b).open_target point reg hv
    (bound p b z hz k hk v hv hmax).le u w

/-- A finite positive angular selection produces the same smooth
critical-dimensional global fields at every observer. Wavelengths and
unit carrier phases can still be supplied after that selection. -/
theorem exists_positive_global_primary_weight
    (A : GlobalPrimaryObservations Γ κ Θ n M m₀)
    (ν : Measure Θ) [IsFiniteMeasure ν] (vmax ε : ℝ) (hvmax : 0 ≤ vmax) (he : 0 < ε) :
    ∃ Q : OriginalAngularAtoms ν,
      (∀ i, 0 < Real.sqrt (Q.weight i)) ∧
      (∑ i, (Real.sqrt (Q.weight i))^2 = ν.real univ) ∧
      (∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m₀, ∀ v, 0 ≤ v → v ≤ vmax →
        v^k * ‖iteratedFDeriv ℝ k
          (Q.diagonal (A.primary p) (A.chart b) - A.continuum ν p b) z‖ < ε) ∧
      ∀ p (wavelength : Fin Q.count → ℝ)
        (carrier : WeightCarrierTable (Q.weightField (A.primary p) wavelength)),
        ∀ b z u w,
          (∑ i : Fin (Q.weightField (A.primary p) wavelength).count,
            fourierHermitianPair
              (weightFourierVelocity (Q.weightField (A.primary p) wavelength) carrier.phase
                (A.chart b) (some i) z u)
              (weightFourierVelocity (Q.weightField (A.primary p) wavelength) carrier.phase
                (A.chart b) (some i) z w)) =
            Q.diagonal (A.primary p) (A.chart b) z u w := by
  obtain ⟨Q,price,_⟩ := exists_positive_global_primary_sample A ν vmax ε hvmax he
  exact ⟨Q,Q.sqrt_weight.1,Q.sqrt_weight.2.2,price,
    fun p wavelength carrier b z u w =>
      Q.weighted_positions_Hermitian (A.primary p) wavelength carrier (A.chart b) z u w⟩

end PhysicalAngularSampling

#print axioms exists_positive_global_primary_sample
#print axioms exists_positive_global_primary_weight

end OriginalAngularQuadrature


#print axioms OriginalAngularAtoms.ofWeights_original
#print axioms OriginalAngularAtoms.ofCells_read
#print axioms OriginalAngularAtoms.ofCells_original
#print axioms OriginalAngularAtoms.weighted_positions_Hermitian

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
