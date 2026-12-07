import CriticalEmbedding.Convergence.PhysicalEntryScale
import CriticalEmbedding.Installation.NativeMetricBounds

/-!
# Current physical ellipticity from the normalized standard class

The zeroth-order row controls the original residual of the actual map
F=Fstar+sμW. In a physical chart the two source-slot factors s² cancel the
same factor in the normalization by (sμ)², leaving μ⁻² times the original
coefficient. A finite physical metric lower bound converts this coefficient
bound into a relative estimate against g at every tangent vector.

The entrance allowance below is selected before the charts are dilated,
the slope is chosen or the current map is supplied. At an admitted amplitude
the actual map has metric between one half and three halves of g, hence has
injective manifold differential. The covering argument is pointwise and
includes empty and disconnected sources.
-/

noncomputable section
open Filter Manifold Bundle Set Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) standardEllipticFormSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]

local notation "X" => E n
local instance : NormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ))
local instance : NormedSpace ℝ (ChartForm X) :=
  inferInstanceAs (NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ))

local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

/-- The reduced chart comparison is taken in the prescribed metric itself.
The coefficient is selected on the pre-existing physical cutoff supports. -/
def PhysicalAtlasMetricFloor (A : BufferedScalarAtlas ι n M) (g : MetricData) (l : ℝ) : Prop :=
  ∀ i, ∀ z ∈ tsupport (A.cutoff i), ∀ v : X,
    let J := inverseChartTangent (A.chart i) z
    l^2 * ‖v‖^2 ≤ g.inner ((A.chart i).symm z) (J v) (J v)

theorem exists_physicalAtlasMetricFloor (A : BufferedScalarAtlas ι n M) (g : MetricData) :
    ∃ l : ℝ, 0 < l ∧ PhysicalAtlasMetricFloor A g l := by
  obtain ⟨_,_,l,hl,prices⟩ := exists_finite_native_metric_bounds g A.chart A.smoothChart
    (fun i ↦ tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff
  exact ⟨l,hl,fun i z hz v ↦ (prices i z hz v).1⟩

private theorem elliptic_real_norm_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) (v : V) : ‖a • v‖ = |a| * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs]

/-- On every true outer sampling window the complete physical chart
operator norm of μ⁻² times the original metric residual is at most h.
The proof only uses the k=0 standard row; the inherited width is arbitrary. -/
theorem StandardPhysicalClass.physical_history_zero (A : BufferedScalarAtlas ι n M)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (b : TransferBlock) (g : MetricData)
    (Fstar W : M → Y) (μ h u : ℝ) (hh : 0 < h)
    (standard : StandardPhysicalClass (TransferAtlas.ofBufferedScalarAtlas A c s hs) b g Fstar W ((s : ℝ)*μ) h u)
    (i : ι) (y : X) (hy : y ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius) :
    ‖chartHistoryTensor g μ (installedPosition Fstar W ((s : ℝ)*μ)) (A.chart i) (c i + (s : ℝ) • y)‖ ≤ h := by
  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let F := installedPosition Fstar W ((s : ℝ)*μ)
  have row := standard.tensor i y hy 0 (Nat.zero_le _)
  simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at row
  have target : y ∈ (nativeChart (A.chart i) (c i) s).target := (G).outer_window_subset_target i hy
  have eq : chartTensorField ((G).chart i) (originalTransferDemand g F ((s : ℝ)*μ) h).val y =
      h⁻¹ • chartHistoryTensor g μ F (A.chart i) (c i + (s : ℝ) • y) := by
    change chartTensorField ((G).chart i) (h⁻¹ • ((((s : ℝ)*μ)^2)⁻¹ • originalResidual g F)) y = _
    rw [chartTensorField_smul,chartTensorField_smul]
    change h⁻¹ • chartHistoryTensor g ((s : ℝ)*μ) F (nativeChart (A.chart i) (c i) s) y = _
    rw [physicalMultiplier_nativeHistory g F μ (A.chart i) (A.smoothChart i) (c i) s target]
  change ‖chartTensorField ((G).chart i) (originalTransferDemand g F ((s : ℝ)*μ) h).val y‖ ≤ 1 at row
  rw [eq, elliptic_real_norm_smul, abs_of_pos (inv_pos.mpr hh), ← div_eq_inv_mul] at row
  exact ((div_le_iff₀ hh).mp row).trans_eq (one_mul h)

/-- From the norm of the actual physical chart residual and its prescribed
ellipticity floor, obtain the relative residual estimate on every vector in
the tangent fiber over this very chart point. -/
theorem physical_relative_at_chart (g : MetricData) (F : M → Y) {μ h l : ℝ}
    (hμ : 0 < μ) (hh : 0 ≤ h) (hl : 0 < l) (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (z : X) (hz : z ∈ e.target)
    (row : ‖chartHistoryTensor g μ F e z‖ ≤ h)
    (floor : ∀ v : X, l^2 * ‖v‖^2 ≤ g.inner (e.symm z) (inverseChartTangent e z v) (inverseChartTangent e z v)) :
    ∀ p : TangentSpace IM (e.symm z), |originalResidual g F (e.symm z) p p| ≤
      ((l^2)⁻¹*μ^2*h) * g.inner (e.symm z) p p := by
  intro p
  obtain ⟨v,rfl⟩ := inverseChartTangent_surjective e he hz p
  let J := inverseChartTangent e z
  let B := chartHistoryTensor g μ F e z
  have point : |originalResidual g F (e.symm z) (J v) (J v) / μ^2| ≤ h * ‖v‖^2 := by
    have measured : ‖B v v‖ ≤ h * ‖v‖^2 := calc
      _ ≤ ‖B‖ * ‖v‖ * ‖v‖ := B.le_opNorm₂ v v
      _ ≤ h * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right row (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
    change |(μ^2)⁻¹ * originalResidual g F (e.symm z) (J v) (J v)| ≤ _ at measured
    simpa only [div_eq_inv_mul] using measured
  rw [abs_div,abs_of_nonneg (sq_nonneg μ)] at point
  have vcost : ‖v‖^2 ≤ (l^2)⁻¹ * g.inner (e.symm z) (J v) (J v) := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
    simpa only [mul_comm] using floor v
  calc
    _ ≤ (h * ‖v‖^2) * μ^2 := (div_le_iff₀ (sq_pos_of_pos hμ)).mp point
    _ = (μ^2*h)*‖v‖^2 := by ring
    _ ≤ (μ^2*h)*((l^2)⁻¹ * g.inner (e.symm z) (J v) (J v)) :=
      mul_le_mul_of_nonneg_left vcost (mul_nonneg (sq_nonneg _) hh)
    _ = _ := by ring

/-- The windows cover M pointwise. On each chosen physical chart the
inverse chart differential is onto, so the chart price applies to every
tangent vector at the given manifold point. -/
theorem StandardPhysicalClass.relative_original (A : BufferedScalarAtlas ι n M)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (b : TransferBlock) (g : MetricData)
    (Fstar W : M → Y) (μ h u : ℝ) (hμ : 0 < μ) (hh : 0 < h)
    (standard : StandardPhysicalClass (TransferAtlas.ofBufferedScalarAtlas A c s hs) b g Fstar W ((s : ℝ)*μ) h u)
    (l : ℝ) (hl : 0 < l) (floor : PhysicalAtlasMetricFloor A g l) :
    ∀ x p, |originalResidual g (installedPosition Fstar W ((s : ℝ)*μ)) x p p| ≤
      ((l^2)⁻¹*μ^2*h)*g.inner x p p := by
  intro x
  obtain ⟨i,hx,window⟩ := A.native_windows_cover c s x
  let y := A.nativeCharts c s i x
  let z := c i + (s : ℝ) • y
  have source : y ∈ A.observationSet c s i := A.native_window_subset_cutoff c s hs i (subset_closure window)
  have body : z ∈ tsupport (A.cutoff i) := by
    change y ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at source
    rwa [nativeOuterCutoff_tsupport] at source
  have same : (A.chart i).symm z = x := (A.nativeCharts c s i).left_inv hx
  have row := StandardPhysicalClass.physical_history_zero A c s hs b g Fstar W μ h u hh standard i y window
  have estimate := physical_relative_at_chart g (installedPosition Fstar W ((s : ℝ)*μ))
    hμ hh.le hl (A.chart i) (A.smoothChart i) z (A.supportCutoff i body) row (floor i z body)
  rwa [same] at estimate

/-- The amplitude that pays for the metric comparison is physical-atlas
data. It is independent of the native scale, current displacement, or grade. -/
def standardEllipticityCap (l : ℝ) : ℝ := min (1/2) (l^2/2)

theorem standardEllipticityCap_spec {l : ℝ} (hl : 0 < l) :
    0 < standardEllipticityCap l ∧ standardEllipticityCap l ≤ 1/2 ∧
      ∀ μ h : ℝ, 0 < μ → μ ≤ 1 → 0 < h → h ≤ standardEllipticityCap l →
        (l^2)⁻¹*μ^2*h ≤ 1/2 := by
  refine ⟨lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
  intro μ h hμ hμ1 hh hcap
  calc
    _ = (μ^2*h)/l^2 := by rw [div_eq_inv_mul]; ring
    _ ≤ 1/2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr
      exact (mul_le_of_le_one_left hh.le (pow_le_one₀ hμ.le hμ1)).trans
        ((hcap.trans (min_le_right _ _)).trans_eq (by ring))

/-- The true current Gram has both a lower and an upper bound. The
manifold differential in the immersion conclusion belongs to the same F. -/
structure CurrentPhysicalEllipticity (g : MetricData) (F : M → Y) : Prop where
  relative : ∀ x p, |originalResidual g F x p p| ≤ (1/2 : ℝ)*g.inner x p p
  gram : ∀ x p, (1/2 : ℝ)*g.inner x p p ≤ inducedMetric (I := IM) F x p p ∧
    inducedMetric (I := IM) F x p p ≤ (3/2 : ℝ)*g.inner x p p
  immersion : ∀ x, Function.Injective (mfderiv IM IY F x)

theorem currentPhysicalEllipticity_of_relative (g : MetricData) (F : M → Y)
    (relative : ∀ x p, |originalResidual g F x p p| ≤ (1/2 : ℝ)*g.inner x p p) :
    CurrentPhysicalEllipticity g F := by
  have gram (x : M) (p : TangentSpace IM x) :
      (1/2 : ℝ)*g.inner x p p ≤ inducedMetric (I := IM) F x p p ∧
      inducedMetric (I := IM) F x p p ≤ (3/2 : ℝ)*g.inner x p p := by
    have price := relative x p
    change |g.inner x p p - inducedMetric (I := IM) F x p p| ≤ _ at price
    obtain ⟨lower,upper⟩ := abs_le.mp price
    constructor <;> linarith
  refine ⟨relative,gram,?_⟩
  intro x p q heq
  by_contra hne
  have diff : p-q ≠ 0 := sub_ne_zero.mpr hne
  have zero : mfderiv IM IY F x (p-q) = 0 := by rw [map_sub,heq,sub_self]
  have vanish : inducedMetric (I := IM) F x (p-q) (p-q) = 0 := by
    change inner ℝ ((tangentSpaceCastModel IY (F x)) (mfderiv IM IY F x (p-q)))
      ((tangentSpaceCastModel IY (F x)) (mfderiv IM IY F x (p-q))) = 0
    simp [zero]
  have bound := (gram x (p-q)).1
  rw [vanish] at bound
  linarith only [bound,g.pos x (p-q) diff]

/-- The atlas and prescribed g elect one positive relative constant and
one common amplitude cap before every actual state. The unsmoothed relative
estimate holds at every positive amplitude. Below the cap it also supplies
the true current immersion on the whole manifold. -/
theorem exists_standard_physical_ellipticity (A : BufferedScalarAtlas ι n M) (g : MetricData) :
    ∃ C cap : ℝ, 0 < C ∧ 0 < cap ∧ cap ≤ 1/2 ∧
      ∀ (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (b : TransferBlock)
        (Fstar W : M → Y) (μ h u : ℝ), 0 < μ → 0 < h →
        StandardPhysicalClass (TransferAtlas.ofBufferedScalarAtlas A c s hs) b g Fstar W ((s : ℝ)*μ) h u →
        (∀ x p, |originalResidual g (installedPosition Fstar W ((s : ℝ)*μ)) x p p| ≤
          (C*μ^2*h)*g.inner x p p) ∧
        (μ ≤ 1 → h ≤ cap → CurrentPhysicalEllipticity g (installedPosition Fstar W ((s : ℝ)*μ))) := by
  obtain ⟨l,hl,floor⟩ := exists_physicalAtlasMetricFloor A g
  obtain ⟨hp,hhalf,small⟩ := standardEllipticityCap_spec hl
  refine ⟨(l^2)⁻¹,standardEllipticityCap l,inv_pos.mpr (sq_pos_of_pos hl),hp,hhalf,?_⟩
  intro c s hs b Fstar W μ h u hμ hh standard
  have relative := StandardPhysicalClass.relative_original A c s hs b g Fstar W μ h u hμ hh standard l hl floor
  refine ⟨relative,?_⟩
  intro hμ1 hcap
  apply currentPhysicalEllipticity_of_relative
  intro x p
  have ng : 0 ≤ g.inner x p p := by
    by_cases hz : p = 0
    · simp [hz]
    · exact (g.pos x p hz).le
  exact (relative x p).trans (mul_le_mul_of_nonneg_right (small μ h hμ hμ1 hh hcap) ng)

/-- Every actually admitted scheduler state inherits the half-relative
metric and immersion estimates if the original analytic allowances were
capped at the single physical metric threshold. -/
theorem exists_standard_elliptic_scheduler_cap (A : BufferedScalarAtlas ι n M) (g : MetricData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (analytic : ℕ → ℝ) (blocks : ℕ → TransferBlock)
      (ρ : ℝ) (hρ : 0 < ρ) (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
      (Fstar : M → Y) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ r (p : PhysicalIterationState (M := M) (n := n)),
        PhysicalIterationStandard A c s hs blocks g Fstar ((s : ℝ)*μ) r p →
        p.amplitude ≤ physicalUniformThreshold A blocks (fun j ↦ min (analytic j) cap) ρ hρ r →
        CurrentPhysicalEllipticity g (installedPosition Fstar p.position ((s : ℝ)*μ)) := by
  obtain ⟨C,cap,hC,hcap,_,guard⟩ := exists_standard_physical_ellipticity A g
  refine ⟨cap,hcap,?_⟩
  intro analytic blocks ρ hρ c s hs Fstar μ hμ hμ1 r p standard small
  have capped : p.amplitude ≤ cap :=
    (small.trans (show physicalUniformThreshold A blocks (fun j ↦ min (analytic j) cap) ρ hρ r
      ≤ min (analytic r) cap from min_le_left _ _)).trans (min_le_right _ _)
  exact (guard c s hs (blocks r) Fstar p.position μ p.amplitude p.width hμ p.positive standard.1).2 hμ1 capped

#print axioms StandardPhysicalClass.physical_history_zero
#print axioms StandardPhysicalClass.relative_original
#print axioms exists_standard_physical_ellipticity
#print axioms exists_standard_elliptic_scheduler_cap

end CriticalEmbedding.Convergence
end
