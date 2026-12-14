import CriticalEmbedding.Feedback.PhysicalHistoryMean
import CriticalEmbedding.Feedback.HistoryNormalPlan

/-! Set the inverse offset radius at the chosen physical width. The
actual menu, plan tube, material law, normalization and Taylor history
are unchanged. The observed width need not fit the old square-root cap. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback
namespace SpatialGaussianFamily
local notation "Pos" => {s : ℝ // 0 < s}

/-- At the width d this has inverse radius R. Both the inverse radius
and the actual displacement tend to zero at zero. -/
def scheduledRadius (d : Pos) (R : ℝ) (t : ℝ) : ℝ := Real.sqrt t / Real.sqrt d * R

theorem scheduled_radius_at (d : Pos) (R : ℝ) : scheduledRadius d R d = R := by
  rw [scheduledRadius,div_self (Real.sqrt_pos.mpr d.property).ne',one_mul]

theorem scheduled_radius_shrinks (d : Pos) (R : ℝ) :
    Tendsto (scheduledRadius d R) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have reg : Continuous (scheduledRadius d R) :=
    (Real.continuous_sqrt.div_const _).mul continuous_const
  simpa only [scheduledRadius,Real.sqrt_zero,zero_div,zero_mul] using
    (reg.tendsto 0).mono_left nhdsWithin_le_nhds

theorem scheduled_radius_displacement (d : Pos) (R t : ℝ) :
    t / scheduledRadius d R t = Real.sqrt t * Real.sqrt d / R := by
  calc
    t / scheduledRadius d R t = t / Real.sqrt t * Real.sqrt d / R := by
      simp only [scheduledRadius,div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    _ = _ := by rw [Real.div_sqrt]

theorem scheduled_radius_le (d : Pos) {R : ℝ} (pos : 0 < R) {t : ℝ} (ht : t ∈ Ioc 0 (d:ℝ)) :
    scheduledRadius d R t ≠ 0 ∧ |t / scheduledRadius d R t| ≤ (d:ℝ)/R := by
  have hp : 0 < scheduledRadius d R t :=
    mul_pos (div_pos (Real.sqrt_pos.mpr ht.1) (Real.sqrt_pos.mpr d.property)) pos
  refine ⟨hp.ne',?_⟩
  rw [abs_of_pos (div_pos ht.1 hp),scheduled_radius_displacement]
  apply div_le_div_of_nonneg_right _ pos.le
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt d.property.le)

#print axioms scheduled_radius_at
#print axioms scheduled_radius_shrinks
#print axioms scheduled_radius_displacement
#print axioms scheduled_radius_le

variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => CriticalEmbedding.E n
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  (G : SpatialGaussianFamily A I)
  (d : Pos) (R : ℝ) (hr : R ∈ Ioc (0:ℝ) 1)
  (fit : ∀ a, (d:ℝ)/R ≤ (G.plan a).tube.cap)

/-- All physical tests are performed in the very same open tube.
The cap now equals the requested positive width. -/
def scheduledFamily : SpatialGaussianFamily A I where
  labels := G.labels
  haar := G.haar
  additiveHaar := G.additiveHaar
  compactAngle := G.compactAngle
  weights := G.weights
  weightsContinuous := G.weightsContinuous
  law := G.law
  jacobian := G.jacobian
  nonzeroJacobian := G.nonzeroJacobian
  transport := G.transport
  menu := G.menu
  measurableDamping := G.measurableDamping
  positiveDamping := G.positiveDamping
  centers := G.centers
  offsets := G.offsets
  radius := fun _ => scheduledRadius d R
  plan := fun a => {
    tube := (G.plan a).tube
    cap := d
    positive := d.property
    cutoffScale := fun _ ht => ⟨(scheduled_radius_le d hr.1 ht).1,
      (scheduled_radius_le d hr.1 ht).2.trans (fit a)⟩
    observeScale := ((le_div_iff₀ hr.1).mpr (mul_le_of_le_one_right d.property.le hr.2)).trans (fit a) }
  shrink := fun _ => scheduled_radius_shrinks d R
  order := G.order

local notation "G₁" => G.scheduledFamily d R hr fit
variable (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

include pol in
theorem scheduled_energy (a : I) :
    GaussianSourcePlan.EnergyAgreement ((G₁).plan a) ((G₁).measureData a) :=
  ⟨(pol a).active,(pol a).leading⟩

local notation "pol₁" => G.scheduled_energy d R hr fit pol

/-- The resolved Hermitian jets use the original zero-width mark.
The positive-width physical fields are those of the scheduled plan. -/
theorem scheduled_taylor (a : I) :
    ((G₁).mother pol₁ a).toTaylor = (G.mother pol a).toTaylor := rfl

theorem scheduled_operator :
    ((G₁).table pol₁).operator = (G.table pol).operator := by
  funext j t z
  unfold MaterialPrimaryTable.operator
  refine Finset.sum_congr rfl ?_
  intro b _
  refine Finset.sum_congr rfl ?_
  intro l _
  rfl

theorem scheduled_grades (target : «D».domain → StrongDual ℝ S) (C : ℝ) (j : ℕ) :
    constructedMeanGrade A target C ((G₁).table pol₁).operator j =
    constructedMeanGrade A target C (G.table pol).operator j := by
  rw [scheduled_operator]

/-- Reuse the original raw polynomial and density, with the same
cylinder, smooth extension, compact centres and damping proof. -/
def scheduled_coefficient {a : I} {t : MeanIntensityField A} (unit : G.Coefficients a t) :
    (G₁).Coefficients a t where
  buffer := unit.buffer
  openBuffer := unit.openBuffer
  centers := unit.centers
  inside := unit.inside
  placed := unit.placed
  raw := unit.raw
  smooth := unit.smooth
  marks := unit.marks
  density := unit.density
  smoothDensity := unit.smoothDensity
  certified := unit.certified
  compactCenters := unit.compactCenters
  compact := unit.compact
  contains := unit.contains
  definite := unit.definite

#print axioms scheduledFamily
#print axioms scheduled_energy
#print axioms scheduled_taylor
#print axioms scheduled_operator
#print axioms scheduled_grades
#print axioms scheduled_coefficient

/-- The common numerical entry is selected before the actual family.
The radius argument only needs the tube cap on the quarter-ball,
including when its old square-root admissible width is much smaller. -/
theorem scheduled_band_entry {stage : ℕ} (par : PhysicalFeedbackParameters n stage) :
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (limit:ℝ) →
      let e := blockExponent stage
      let u := 33 * h^(e/2-e/640)/128
      h^par.β ∈ Ioc (0:ℝ) 1 ∧ ∀ d : Pos, (d:ℝ) ≤ Real.sqrt (h^e) →
        (d:ℝ)*(2/h^par.β) ≤ u ∧ (d:ℝ)/h^par.β ≤ u := by
  obtain ⟨limit,run⟩ := PhysicalBand.history_normal_entry par 2
  refine ⟨limit,?_⟩
  intro h hp tiny small e u
  have hr := Real.rpow_pos_of_pos hp par.β
  refine ⟨⟨hr,Real.rpow_le_one hp.le tiny par.beta_pos.le⟩,?_⟩
  intro width narrow
  have pay := (run h hp small).2 width narrow
  refine ⟨pay,le_trans ?_ pay⟩
  rw [← mul_one_div (width:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by norm_num) hr.le) width.property.le

theorem scheduled_band_data :
    ∀ a, ((G₁).plan a).cap = (d:ℝ) ∧ (G₁).radius a d = R ∧
      ((G₁).plan a).tube.centerWindow = (G.plan a).tube.centerWindow ∧
      (G₁).menu a = G.menu a ∧ (G₁).law₀ = G.law₀ :=
  fun _ => ⟨rfl,scheduled_radius_at d R,rfl,rfl,rfl⟩

#print axioms scheduled_band_entry
#print axioms scheduled_band_data

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
