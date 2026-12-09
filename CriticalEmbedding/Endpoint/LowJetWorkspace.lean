import CriticalEmbedding.Convergence.PhysicalLowNeighbourhood
import CriticalEmbedding.Endpoint.MovingAtlasJets

/-!
# The scheduler's low position from moving finite velocity observations

The workspace here is the bounded-continuous-function jet space of the
smoothing atlas. A correction can be observed in a different material chart
at every point of each of its compact windows. Price all the compact physical
overlaps before choosing either set of centers, the common dilation, or the
actual operation. Then bound the distance of the two actual positions in
that workspace using only the placement and velocity of the realized germ.

The physical derivative of order k carries the inverse spatial power s⁻ᵏ.
In a native comparison of positions this is cancelled by the observation
coordinate. The two norms and the conversion factors are recorded below.
-/

noncomputable section

open Set Manifold Filter Topology
open scoped ContDiff BigOperators

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing

universe u v w

variable {n N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {ι : Type v} [Fintype ι]

local notation "X" => E n
local notation "Y" => E N
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- Physical coordinates of a point belonging both to the observing body's
outer support and to the body used by the chosen velocity germ. Both bodies
belong to the fixed atlas, independently of the eventual chart choice. -/
def lowJetOverlap (A : BufferedScalarAtlas ι n M) (i l : ι) : Set X :=
  A.chart l '' (A.observationBody l ∩ A.observationBody i)

theorem lowJetOverlap_compact [T2Space M] (A : BufferedScalarAtlas ι n M) (i l : ι) :
    IsCompact (lowJetOverlap A i l) := by
  apply ((A.compact_observationBody l).inter_right (A.compact_observationBody i).isClosed).image_of_continuousOn
  exact (A.chart l).continuousOn.mono (fun _ hx ↦ A.observationBody_subset_source l hx.1)

theorem lowJetOverlap_subset (A : BufferedScalarAtlas ι n M) (i l : ι) :
    lowJetOverlap A i l ⊆ (A.chart l).target ∩ (A.chart l).symm ⁻¹' (A.chart i).source := by
  rintro z ⟨p, ⟨hl, hi⟩, rfl⟩
  have hp := A.observationBody_subset_source l hl
  refine ⟨(A.chart l).map_source hp, ?_⟩
  change (A.chart l).symm (A.chart l p) ∈ (A.chart i).source
  rw [(A.chart l).left_inv hp]
  exact A.observationBody_subset_source i hi

theorem mem_lowJetOverlap (A : BufferedScalarAtlas ι n M) (c : ι → X) (s : {r : ℝ // 0 < r})
    {i l : ι} {z : X} (hz : z ∈ A.observationSet c s l)
    (hi : (A.nativeCharts c s l).symm z ∈ A.observationBody i) :
    c l + (s : ℝ) • z ∈ lowJetOverlap A i l := by
  have hk : c l + (s : ℝ) • z ∈ tsupport (A.cutoff l) := by
    change z ∈ tsupport (nativeOuterCutoff (A.cutoff l) (c l) s) at hz
    rwa [nativeOuterCutoff_tsupport] at hz
  exact ⟨(A.nativeCharts c s l).symm z, ⟨⟨_, hk, rfl⟩, hi⟩,
    (A.chart l).right_inv (A.supportCutoff l hk)⟩

/-- Transition derivatives on *every* permissible compact window, uniformly
over translated native origins. No derivative bound at a single preferred
center is used as a bound over the window. The zeroth transition value
contains the translation and does not enter the composition estimate. -/
def LowJetTransitionPrice (A : BufferedScalarAtlas ι n M) (J : ℝ) : Prop :=
  1 ≤ J ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
    ∀ (l i : ι) (center z : X), z ∈ A.observationSet c s l →
      (A.nativeCharts c s l).symm z ∈ A.observationBody i →
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        ‖iteratedFDeriv ℝ k
          ((nativeChart (A.chart i) center s) ∘ (A.nativeCharts c s l).symm) z‖ ≤ J ^ k

theorem exists_lowJetTransitionPrice [T2Space M] (A : BufferedScalarAtlas ι n M) :
    ∃ J : ℝ, LowJetTransitionPrice A J := by
  obtain ⟨J, hJ, price⟩ := exists_finite_nativeTransition_power_bound A.chart A.smoothChart
    (lowJetOverlap A) (lowJetOverlap_compact A) (lowJetOverlap_subset A) 3
  refine ⟨J, hJ, ?_⟩
  intro c s hs l i center z hz hbody k hk h3
  exact price i l center (c l) s hs k hk h3 z (mem_lowJetOverlap A c s hz hbody)

/-- A positive-order jet of the transition is priced by a power of J, and
only derivatives of the outer function through the requested order are
needed. Restrict to an open neighborhood where the composition is smooth.
This neighborhood can depend on the moving germ. -/
private theorem native_composite_jet_on_germ
    {actual native : X → Y} {transition : X → X} {z : X} {D Q : Set X}
    (hD : IsOpen D) (hQ : IsOpen Q) (hz : z ∈ Q) (hmem : transition z ∈ D)
    (hn : ContDiffOn ℝ ∞ native D) (hf : ContDiffOn ℝ ∞ transition Q)
    {a J t : ℝ} (ha : 0 ≤ a)
    (equal : actual =ᶠ[𝓝 z] fun y ↦ a • native (transition y))
    (k : ℕ) (outer : ∀ i ≤ k, ‖iteratedFDeriv ℝ i native (transition z)‖ ≤ t)
    (inner : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i transition z‖ ≤ J ^ i) :
    ‖iteratedFDeriv ℝ k actual z‖ ≤ a * ((k.factorial : ℝ) * t * J ^ k) := by
  have hpre : transition ⁻¹' D ∈ 𝓝 z :=
    (hf.continuousOn.continuousAt (hQ.mem_nhds hz)).preimage_mem_nhds (hD.mem_nhds hmem)
  obtain ⟨S, hsub, hS, hzS⟩ := mem_nhds_iff.mp (inter_mem (hQ.mem_nhds hz) hpre)
  have hfS := hf.mono (show S ⊆ Q from fun _ hy ↦ (hsub hy).1)
  have maps : MapsTo transition S D := fun _ hy ↦ (hsub hy).2
  have hc := (hn.comp hfS maps).contDiffAt (hS.mem_nhds hzS)
  rw [(equal.iteratedFDeriv ℝ k).eq_of_nhds]
  change ‖iteratedFDeriv ℝ k (fun x ↦ a • (native ∘ transition) x) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hc.of_le (by simp)), norm_smul, Real.norm_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [← iteratedFDerivWithin_of_isOpen k hS hzS]
  apply norm_iteratedFDerivWithin_comp_le (n := k) hn hfS (by simp) hD.uniqueDiffOn hS.uniqueDiffOn
    maps hzS
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hD hmem]
    exact outer i hi
  · intro i h1 hi
    rw [iteratedFDerivWithin_of_isOpen i hS hzS]
    exact inner i h1 hi

/-- Price one actual physical increment as seen from a possibly different
chart at the same point. The sμ factor is the displacement scale. There is
no negative power of s in the native observing coordinates. -/
theorem moving_lowJet_on_observation (A : BufferedScalarAtlas ι n M) {J : ℝ}
    (price : LowJetTransitionPrice A J) (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    {μ h C β : ℝ} (hμ : 0 ≤ μ) (r : ℕ) (hh : 0 < h) (h1 : h ≤ 1) (hC : 0 ≤ C)
    (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096)
    (U : M → Y) (l : ι) (z : X) (hz : z ∈ A.observationSet c s l)
    (G : MovingVelocityGerm A.chart A.observationBody U s μ r h C β ((A.nativeCharts c s l).symm z))
    (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (U ∘ (A.nativeCharts c s l).symm) z‖ ≤
      ((s : ℝ) * μ) * ((k.factorial : ℝ) * (C * h ^ (1 / 3 : ℝ)) * J ^ k) := by
  let d := A.nativeCharts c s l
  let e := nativeChart (A.chart G.chart) G.center s
  let trans := (e : M → X) ∘ d.symm
  have hzT : z ∈ d.target := nativeOuterCutoff_support_in_chart (A.supportCutoff l) (c l) s hz
  have hpoint : d.symm z ∈ e.source := A.observationBody_subset_source G.chart G.member
  have hd := nativeChart_mem_maximalAtlas (A.smoothChart l) (c l) s
  have he := nativeChart_mem_maximalAtlas (A.smoothChart G.chart) G.center s
  have changeSmooth : ContDiffOn ℝ ∞ trans (d.target ∩ d.symm ⁻¹' e.source) :=
    maximalTransition_contDiffOn he hd
  have back : ContinuousAt (d.symm : X → M) z :=
    d.symm.continuousOn.continuousAt (d.open_target.mem_nhds hzT)
  have eqGerm : U ∘ (d.symm : X → M) =ᶠ[𝓝 z]
      fun y ↦ ((s : ℝ) * μ) • G.native (trans y) := G.represents.comp_tendsto back.tendsto
  have normNative := native_placement_of_finite_velocity G.native (trans z) r hβ₀ hβ hh h1 hC
    G.placement G.velocity
  have hthree : 3 ≤ Checks.observedGrade (blockExponent r) := by
    first | exact le_max_left _ _ | exact le_max_right _ _ | simp [Checks.observedGrade]
  exact native_composite_jet_on_germ G.open_domain (d.isOpen_inter_preimage_symm e.open_source)
    ⟨hzT, hpoint⟩ G.observed G.smooth changeSmooth (mul_nonneg s.property.le hμ) eqGerm k
    (fun i hi ↦ normNative i (hi.trans (hk.trans hthree)))
    (fun i h1 hi ↦ price.2 c s hs l G.chart G.center z hz G.member i h1 (hi.trans hk))

/-- The largest three-jet chain-rule factor is 3! J³. It is elected entirely
from the compact atlas. In particular the price remains fixed when the number
of operations, the centers and the spatial scale are chosen. -/
def lowJetMovementFactor (J : ℝ) : ℝ := 6 * J ^ 3

theorem lowJetMovementFactor_nonneg {J : ℝ} (hJ : 1 ≤ J) : 0 ≤ lowJetMovementFactor J :=
  mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hJ) _)

private theorem low_order_factor_le {J : ℝ} (hJ : 1 ≤ J) (k : ℕ) (hk : k ≤ 3) :
    (k.factorial : ℝ) * J ^ k ≤ lowJetMovementFactor J := by
  have hf : (k.factorial : ℝ) ≤ 6 := by
    interval_cases k <;> norm_num [Nat.factorial]
  exact mul_le_mul hf (pow_le_pow_right₀ hJ hk) (pow_nonneg (zero_le_one.trans hJ) _) (by norm_num)

/-- Bound the genuine norm of the increment in the compact jet workspace.
The chosen observation witness may depend on both the operation and the point.
The compact overlaps supplied the one common J beforehand. -/
theorem lowPosition_norm_of_moving_velocity (A : BufferedScalarAtlas ι n M) {J : ℝ}
    (price : LowJetTransitionPrice A J) (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    {μ h C β : ℝ} (hμ : 0 ≤ μ) (r : ℕ) (hh : 0 < h) (h1 : h ≤ 1) (hC : 0 ≤ C)
    (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096)
    (U : M → Y) (hU : ContMDiff IM IY ∞ U)
    (germ : ∀ p, MovingVelocityGerm A.chart A.observationBody U s μ r h C β p) :
    ‖A.lowPosition c s U hU‖ ≤ ((s : ℝ) * μ) * (lowJetMovementFactor J * (C * h ^ (1 / 3 : ℝ))) := by
  have hscale := mul_nonneg s.property.le hμ
  have ht : 0 ≤ C * h ^ (1 / 3 : ℝ) := mul_nonneg hC (Real.rpow_nonneg hh.le _)
  apply (A.lowPosition_norm_le_iff c s U hU
    (mul_nonneg hscale (mul_nonneg (lowJetMovementFactor_nonneg price.1) ht))).mpr
  intro i k hk z hz
  have bound := moving_lowJet_on_observation A price c s hs hμ r hh h1 hC hβ₀ hβ
    U i z hz (germ _) k hk
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ hscale)
  calc
    (k.factorial : ℝ) * (C * h ^ (1 / 3 : ℝ)) * J ^ k =
        ((k.factorial : ℝ) * J ^ k) * (C * h ^ (1 / 3 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (low_order_factor_le price.1 k hk) ht

/-- The distance in the continuation workspace between two actual positions
is paid by the same physical U as in their update. -/
theorem dist_lowPosition_of_moving_velocity (A : BufferedScalarAtlas ι n M) {J : ℝ}
    (price : LowJetTransitionPrice A J) (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    {μ h C β : ℝ} (hμ : 0 ≤ μ) (r : ℕ) (hh : 0 < h) (h1 : h ≤ 1) (hC : 0 ≤ C)
    (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096)
    (F F' U : M → Y) (hF : ContMDiff IM IY ∞ F) (hF' : ContMDiff IM IY ∞ F')
    (hU : ContMDiff IM IY ∞ U) (step : F' = F + U)
    (germ : ∀ p, MovingVelocityGerm A.chart A.observationBody U s μ r h C β p) :
    dist (A.lowPosition c s F hF) (A.lowPosition c s F' hF') ≤
      ((s : ℝ) * μ) * (lowJetMovementFactor J * (C * h ^ (1 / 3 : ℝ))) := by
  rw [A.dist_lowPosition_update c s F F' U hF hF' hU step]
  exact lowPosition_norm_of_moving_velocity A price c s hs hμ r hh h1 hC hβ₀ hβ U hU germ

/-- The finite correction prices the actual state transition in the low
workspace. Booking its two small physical scales at one gives a block cost
independent of the scales; the sharper distance estimate above is available
when they have already been chosen. -/
theorem pricedBlockStep_of_moving_velocity {S : Type w}
    (A : BufferedScalarAtlas ι n M) {J : ℝ} (price : LowJetTransitionPrice A J)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (raw : ℕ → S → S → Prop) (standard : ℕ → S → Prop) (amp : S → ℝ)
    (F : S → M → Y) (smooth : ∀ x, ContMDiff IM IY ∞ (F x)) (C : ℕ → ℝ)
    (r : ℕ) (x y : S) (hraw : raw r x y) (hx : standard r x) (hy : standard r y)
    (next : amp y = amp x ^ (65 / 32 : ℝ))
    (U : M → Y) (hU : ContMDiff IM IY ∞ U) (update : F y = F x + U)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096)
    (hh : 0 < amp x) (h1 : amp x ≤ 1) (hC : 0 ≤ C r)
    (germ : ∀ p, MovingVelocityGerm A.chart A.observationBody U s μ r (amp x) (C r) β p) :
    PricedBlockStep raw standard amp (A.stateLowPosition c s F smooth)
      (fun r ↦ lowJetMovementFactor J * C r) r x y := by
  refine ⟨hraw, hx, hy, next, ?_⟩
  have hscale : (s : ℝ) * μ ≤ 1 := by
    calc
      _ ≤ 1 * μ := mul_le_mul_of_nonneg_right hs hμ
      _ ≤ 1 := by simpa only [one_mul] using hμ1
  have hfrac := Real.rpow_nonneg hh.le (1 / 3 : ℝ)
  have paid := dist_lowPosition_of_moving_velocity A price c s hs hμ r hh h1 hC hβ₀ hβ
    (F x) (F y) U (smooth x) (smooth y) hU update germ
  exact paid.trans ((mul_le_of_le_one_left
    (mul_nonneg (lowJetMovementFactor_nonneg price.1) (mul_nonneg hC hfrac)) hscale).trans_eq
      (mul_assoc _ _ _).symm)

/-- The derivative in the native observation chart is the physical derivative
at the very same point times sᵏ. Its center is the origin of that observation
chart and need not be the center used by the correction. -/
theorem lowPosition_native_jet_eq_physical (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (F : M → Y) (l : ι) (k : ℕ) (z : X) :
    iteratedFDeriv ℝ k (F ∘ (A.nativeCharts c s l).symm) z =
      (s : ℝ) ^ k • iteratedFDeriv ℝ k (F ∘ (A.chart l).symm) (c l + (s : ℝ) • z) := by
  let f := F ∘ ((A.chart l).symm : X → M)
  change iteratedFDeriv ℝ k (fun y ↦ f (c l + (s : ℝ) • y)) z = _
  simpa only [inv_inv] using GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    f (c l) (inv_ne_zero s.property.ne') k z

/-- Characterize a ball in the native low workspace by the zeroth through
third *actual physical* jets. All original cutoff supports are retained.
The nonnegative radius works even for an empty atlas or an empty support. -/
theorem lowPosition_dist_le_iff_physical_jets (A : BufferedScalarAtlas ι n M)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (F G : M → Y)
    (hF : ContMDiff IM IY ∞ F) (hG : ContMDiff IM IY ∞ G) {R : ℝ} (hR : 0 ≤ R) :
    dist (A.lowPosition c s F hF) (A.lowPosition c s G hG) ≤ R ↔
      ∀ l (k : Fin 4), ∀ z ∈ tsupport (A.cutoff l),
        (s : ℝ) ^ k.val * dist (iteratedFDeriv ℝ k.val (F ∘ (A.chart l).symm) z)
          (iteratedFDeriv ℝ k.val (G ∘ (A.chart l).symm) z) ≤ R := by
  rw [A.jetSpace_dist_le_iff c s _ _ hR]
  have same (l : ι) (k : Fin 4) (z : A.observationSet c s l) :
      dist (A.lowPosition c s F hF l k z) (A.lowPosition c s G hG l k z) =
        (s : ℝ) ^ k.val * dist
          (iteratedFDeriv ℝ k.val (F ∘ (A.chart l).symm) (c l + (s : ℝ) • z.val))
          (iteratedFDeriv ℝ k.val (G ∘ (A.chart l).symm) (c l + (s : ℝ) • z.val)) := by
    rw [A.lowPosition_apply, A.lowPosition_apply,
      lowPosition_native_jet_eq_physical, lowPosition_native_jet_eq_physical]
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg s.property.le _)]
  constructor
  · intro bound l k z hz
    let y := (s : ℝ)⁻¹ • (z - c l)
    have hy : c l + (s : ℝ) • y = z := by
      change c l + (s : ℝ) • ((s : ℝ)⁻¹ • (z - c l)) = z
      rw [smul_smul, mul_inv_cancel₀ s.property.ne', one_smul]
      abel
    have hyobs : y ∈ A.observationSet c s l := by
      change y ∈ tsupport (nativeOuterCutoff (A.cutoff l) (c l) s)
      rw [nativeOuterCutoff_tsupport]
      change c l + (s : ℝ) • y ∈ tsupport (A.cutoff l)
      rwa [hy]
    have h := bound l k ⟨y, hyobs⟩
    rw [same] at h
    simpa only [hy] using h
  · intro bound l k z
    rw [same]
    apply bound
    have hz := z.property
    change z.val ∈ tsupport (nativeOuterCutoff (A.cutoff l) (c l) s) at hz
    rwa [nativeOuterCutoff_tsupport] at hz

/-- In unscaled charts the bound on the kth derivative of the actual change
has the factor s μ / sᵏ. In particular it is pointwise on the whole original
cutoff support, not just at a chart center. -/
theorem physical_jet_step_of_moving_velocity (A : BufferedScalarAtlas ι n M) {J : ℝ}
    (price : LowJetTransitionPrice A J) (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    {μ h C β : ℝ} (hμ : 0 ≤ μ) (r : ℕ) (hh : 0 < h) (h1 : h ≤ 1) (hC : 0 ≤ C)
    (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096)
    (F F' U : M → Y) (hF : ContMDiff IM IY ∞ F) (hF' : ContMDiff IM IY ∞ F')
    (hU : ContMDiff IM IY ∞ U) (step : F' = F + U)
    (germ : ∀ p, MovingVelocityGerm A.chart A.observationBody U s μ r h C β p)
    (l : ι) (k : Fin 4) (z : X) (hz : z ∈ tsupport (A.cutoff l)) :
    dist (iteratedFDeriv ℝ k.val (F ∘ (A.chart l).symm) z)
      (iteratedFDeriv ℝ k.val (F' ∘ (A.chart l).symm) z) ≤
      ((s : ℝ) * μ / (s : ℝ) ^ k.val) * (lowJetMovementFactor J * (C * h ^ (1 / 3 : ℝ))) := by
  let D := lowJetMovementFactor J * (C * h ^ (1 / 3 : ℝ))
  have hD : 0 ≤ D := mul_nonneg (lowJetMovementFactor_nonneg price.1)
    (mul_nonneg hC (Real.rpow_nonneg hh.le _))
  have hdist := dist_lowPosition_of_moving_velocity A price c s hs hμ r hh h1 hC hβ₀ hβ
    F F' U hF hF' hU step germ
  have paid := (lowPosition_dist_le_iff_physical_jets A c s F F' hF hF'
    (mul_nonneg (mul_nonneg s.property.le hμ) hD)).mp hdist l k z hz
  calc
    _ ≤ (((s : ℝ) * μ) * D) / (s : ℝ) ^ k.val := by
      apply (le_div_iff₀ (pow_pos s.property _)).mpr
      rw [mul_comm (dist _ _) ((s : ℝ) ^ k.val)]
      exact paid
    _ = _ := by ring

/-- The uniform native three-jet fee becomes μ/s² at physical order three.
The scale dependence is exact, including the case of zero displacement price. -/
theorem physical_third_order_factor (s : {r : ℝ // 0 < r}) (μ : ℝ) :
    (s : ℝ) * μ / (s : ℝ) ^ 3 = μ / (s : ℝ) ^ 2 := by
  field_simp [s.property.ne'] <;> ring

/-- Convert a finite *raw* prefix to a prefix in the concrete metric space.
The witnesses below concern only raw edges actually taken in the current
standardized class. No distance or infinite path is assumed. -/
theorem continuing_priced_of_moving_velocity {S : Type w}
    (A : BufferedScalarAtlas ι n M) {J : ℝ} (price : LowJetTransitionPrice A J)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (raw : ℕ → S → S → Prop) (standard : ℕ → S → Prop) (amp : S → ℝ)
    (F : S → M → Y) (smooth : ∀ x, ContMDiff IM IY ∞ (F x)) (C : ℕ → ℝ)
    (r : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096) (hC : 0 ≤ C r)
    (valid : ∀ x y, raw r x y → standard r x → 0 < amp x → amp x < 1 →
      standard r y ∧ amp y = amp x ^ (65 / 32 : ℝ) ∧ ∃ U : M → Y,
        ContMDiff IM IY ∞ U ∧ F y = F x + U ∧ Nonempty
          (∀ p, MovingVelocityGerm A.chart A.observationBody U s μ r (amp x) (C r) β p))
    (test : S → Prop) (start : S) (hstart : standard r start)
    (hp : 0 < amp start) (hsmall : amp start < 1) {m : ℕ} {x : S}
    (history : Checks.Continuing (raw r) test start m x) :
    Checks.Continuing (PricedBlockStep raw standard amp (A.stateLowPosition c s F smooth)
      (fun r ↦ lowJetMovementFactor J * C r) r) test start m x ∧
      standard r x ∧ 0 < amp x ∧ amp x < 1 := by
  induction history with
  | zero => exact ⟨.zero, hstart, hp, hsmall⟩
  | @next m x y prev rawxy cont ih =>
    obtain ⟨hist, hx, hh, h1⟩ := ih
    obtain ⟨hy, next, U, hU, step, ⟨germs⟩⟩ := valid x y rawxy hx hh h1
    have paid := pricedBlockStep_of_moving_velocity A price c s hs hμ hμ1 raw standard
      amp F smooth C r x y rawxy hx hy next U hU step hβ₀ hβ hh h1.le hC germs
    refine ⟨.next hist paid cont, hy, ?_, ?_⟩
    · rw [next]
      exact Real.rpow_pos_of_pos hh _
    · rw [next]
      exact Real.rpow_lt_one hh.le h1 (by norm_num)

/-- Choose the whole-atlas price and finite-block entrance caps before
choosing the centers, scales, or the smooth maps. Every attained legal
prefix stays in the low neighbourhood of the supplied actual reference.
Every one of its physical coordinate derivatives satisfies the corresponding
scaled bound on the whole original observation body. -/
theorem exists_moving_lowJet_guard [T2Space M] {S : Type w}
    (A : BufferedScalarAtlas ι n M) (C analytic : ℕ → ℝ) (hC : ∀ r, 0 ≤ C r)
    (hanalytic : ∀ r, 0 < analytic r) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (J : ℝ) (cap : ℕ → ℝ), LowJetTransitionPrice A J ∧
      (∀ r, 0 < cap r ∧ cap r < 1 ∧ cap r ≤ analytic r) ∧
      ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (μ : ℝ), 0 ≤ μ → μ ≤ 1 →
      ∀ (raw : ℕ → S → S → Prop) (standard : ℕ → S → Prop) (amp : S → ℝ)
        (F : S → M → Y) (smooth : ∀ x, ContMDiff IM IY ∞ (F x))
        (Fref : M → Y) (href : ContMDiff IM IY ∞ Fref) (r : ℕ)
        (β : ℝ), 0 ≤ β → 2 * β ≤ blockExponent r / 4096 →
      (∀ x y, raw r x y → standard r x → 0 < amp x → amp x < 1 →
        standard r y ∧ amp y = amp x ^ (65 / 32 : ℝ) ∧ ∃ U : M → Y,
          ContMDiff IM IY ∞ U ∧ F y = F x + U ∧ Nonempty
            (∀ p, MovingVelocityGerm A.chart A.observationBody U s μ r (amp x) (C r) β p)) →
      ∀ (test : S → Prop) (start : S),
        BlockEntrance standard amp (A.stateLowPosition c s F smooth)
          (A.lowPosition c s Fref href) cap ρ r start →
      ∀ {m x}, Checks.Continuing (raw r) test start m x →
        standard r x ∧ 0 < amp x ∧ amp x < 1 ∧ amp x ≤ cap r ∧
        dist (A.lowPosition c s Fref href) (A.stateLowPosition c s F smooth x) < ρ / 4 ∧
        ∀ l (k : Fin 4), ∀ z ∈ tsupport (A.cutoff l), (s : ℝ) ^ k.val *
          dist (iteratedFDeriv ℝ k.val (Fref ∘ (A.chart l).symm) z)
            (iteratedFDeriv ℝ k.val (F x ∘ (A.chart l).symm) z) < ρ / 4 := by
  obtain ⟨J, hJ⟩ := exists_lowJetTransitionPrice A
  let cost := fun r ↦ lowJetMovementFactor J * C r
  have hcost (r : ℕ) : 0 ≤ cost r := mul_nonneg (lowJetMovementFactor_nonneg hJ.1) (hC r)
  obtain ⟨cap, hcap, paid⟩ := exists_paid_block_thresholds cost analytic hρ hanalytic
  refine ⟨J, cap, hJ, hcap, ?_⟩
  intro c s hs μ hμ hμ1 raw standard amp F smooth Fref href r β hβ₀ hβ valid test start enter m x hist
  have priced := continuing_priced_of_moving_velocity A hJ c s hs hμ hμ1 raw standard amp F smooth
    C r hβ₀ hβ (hC r) valid test start enter.1 enter.2.1 enter.2.2.1 hist
  let low := A.stateLowPosition c s F smooth
  let ref := A.lowPosition c s Fref href
  obtain ⟨hclass, hpos, hlt, hsmall, _, guard⟩ := continuing_inside_paid_neighbourhood
    raw standard amp low cost cap ref hρ hcost paid r test start enter priced.1
  refine ⟨hclass, hpos, hlt, hsmall, guard, ?_⟩
  intro l k z hz
  have physical := (lowPosition_dist_le_iff_physical_jets A c s Fref (F x) href (smooth x)
    (R := dist ref (low x)) dist_nonneg).mp le_rfl l k z hz
  exact physical.trans_lt guard

end CriticalEmbedding.Endpoint
