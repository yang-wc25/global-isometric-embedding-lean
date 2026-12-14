import CriticalEmbedding.Feedback.HarmonicModeBill

/-!
# Closed windows for the occupied harmonic cells

A lattice point gets its whole purchased ball precisely when the mask
has a source point. The empty masks need no window. This keeps inverse
chart evaluation inside the observation collar, and counts closed balls
at boundary points independently of the count of nonzero partition values.
-/

noncomputable section
open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

namespace RegisteredGridSpectrum

variable {κ idx Cut M : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  (site : MixedPhysicalSite κ idx n M)
  (o : idx → E n) (b : {r : ℝ // 0 < r})

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)

/-- This bound is fixed by the chart count and the dimension alone. -/
def nativeHarmonicMultiplicity (idx : Type*) [Fintype idx] (n : ℕ) : ℕ :=
  Fintype.card idx * (2 * ⌈Real.sqrt (n : ℝ) + 1⌉₊ + 3) ^ n

def nativeHarmonicBall (a : idx) (v : Fin n → ℤ) : Set M :=
  (site.chart a).symm '' Metric.closedBall (nativeGridCenter (o a) b v) (materialGridRadius n b)

set_option quotPrecheck false
local notation:max "sourceₕ" a:arg v:arg =>
  physicalGridSourceBody site.atlas site.center site.scale o b a v

def nativeHarmonicWindow (a : idx) (v : Fin n → ℤ) : Set M :=
  if (sourceₕ a v).Nonempty then nativeHarmonicBall site o b a v else ∅

private theorem native_harmonic_target (a : idx) (v : Fin n → ℤ)
    (collar : 2 * materialGridRadius n b ≤ site.atlas.radius)
    (active : (sourceₕ a v).Nonempty) :
    Metric.closedBall (nativeGridCenter (o a) b v) (materialGridRadius n b) ⊆
      (site.chart a).target :=
  fun _ hz ↦ nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _
    (physicalGrid_closedBall_observed site o b a v active collar hz)

theorem native_harmonic_closed (a : idx) (v : Fin n → ℤ)
    (collar : 2 * materialGridRadius n b ≤ site.atlas.radius) :
    IsClosed (nativeHarmonicWindow site o b a v) := by
  unfold nativeHarmonicWindow
  split
  · rename_i active
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      ((site.chart a).symm.continuousOn.mono
        (native_harmonic_target site o b a v collar active))).isClosed
  · exact isClosed_empty

theorem native_harmonic_covers (a : idx) (v : Fin n → ℤ) :
    tsupport (physicalGridMask site.atlas site.center site.scale o b a v) ⊆
      nativeHarmonicWindow site o b a v := by
  rw [← physicalGridSourceBody_inverse_image site o b a v]
  rintro _ ⟨z,hz,rfl⟩
  rw [nativeHarmonicWindow,if_pos (show (sourceₕ a v).Nonempty from ⟨z,hz⟩)]
  exact ⟨z,Metric.mem_closedBall.mpr (Metric.mem_ball.mp (physicalGridSourceBody_ball site o b a v hz)).le,rfl⟩

/-- Every charged ball admits the same observation coordinate, depending
only on the chart and the tested point. Thus different masks at that
point fit into one translated integer box per chart. -/
theorem native_harmonic_overlap (origin : Cut → idx) (index : Cut → Fin n → ℤ)
    (unique : Injective (fun c ↦ (origin c,index c)))
    (collar : 2 * materialGridRadius n b ≤ site.atlas.radius) (x : M) :
    (Finset.univ.filter (fun c ↦ x ∈ nativeHarmonicWindow site o b (origin c) (index c))).card ≤
      nativeHarmonicMultiplicity idx n := by
  let coord := fun a : idx ↦ ((b : ℝ)⁻¹ • (site.chart a x - o a) : X)
  apply primary_grid_card_of_coordinate_bounds _ origin index unique
    (fun a j ↦ coord a j) ⌈Real.sqrt (n : ℝ) + 1⌉₊
  intro c hc j
  have placed := (Finset.mem_filter.mp hc).2
  unfold nativeHarmonicWindow at placed
  split at placed
  · rename_i active
    obtain ⟨z,hz,rfl⟩ := placed
    have target := native_harmonic_target site o b (origin c) (index c) collar active hz
    unfold coord
    rw [(site.chart (origin c)).right_inv target]
    refine le_trans ?_ (Nat.le_ceil (Real.sqrt (n : ℝ) + 1))
    refine primaryGrid_coordinate_bound (o (origin c)) z b (index c) ?_ j
    intro k
    have h := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm,materialGridRadius,mul_comm] at h
    simpa only [Real.norm_eq_abs] using!
      (PiLp.norm_apply_le (z - nativeGridCenter (o (origin c)) b (index c)) k).trans h
  · exact False.elim placed

#print axioms native_harmonic_closed
#print axioms native_harmonic_covers
#print axioms native_harmonic_overlap

variable {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (phase : κ → M → ℝ) (wave : κ → ℝ)
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
  (index : Cut → Fin n → ℤ)

local notation "liveₕ" => (site.withMaterialPhases phase wave)
local notation:max "cellₕ" a:arg => mixedGridCell G.labels a
local notation:max "singleₕ" a:arg => ((mixedGridLabel G.labels a).support.card ≤ 1)
local notation:max "windowₕ" c:arg => nativeHarmonicWindow site o b (G.origin c) (index c)
local notation:max "ballₕ" c:arg => nativeHarmonicBall site o b (G.origin c) (index c)

/-- The source witness in the selected word ensures that no selected
slot is lost when the chart windows of empty masks are discarded. -/
theorem native_harmonic_label_window
    (body : ∀ c, G.body c = sourceₕ (G.origin c) (index c)) (a : Fin G.count) :
    windowₕ (cellₕ a) = ballₕ (cellₕ a) := by
  have selected : mixedGridLabel G.labels a ∈ selectedReturnWordSet
      (G.palette (cellₕ a)) (i.val+2) (G.body (cellₕ a))
      ((liveₕ).forcing U V Z i (G.origin (cellₕ a))) :=
    (mixedGridIndex G.labels a).2.property
  obtain ⟨_,_,_,z,hz,_⟩ := selectedReturnWordSet_spec selected
  rw [body] at hz
  unfold nativeHarmonicWindow
  exact if_pos ⟨z,hz⟩

/-- A common palette estimate at the original mask is enough on the
entire harmonic ball. Its anchor need not equal the point being tested. -/
theorem native_harmonic_palette
    (maskOn : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o b (G.origin c) (index c))
    (cover : MixedPrimaryCover liveₕ U) (rooms : roomPaletteBound site phase wave G cover)
    (palette : ℝ≥0) (loss : ℝ)
    (many : cover.countRate ≤ palette) (paid : (cover.loss : ℝ) ≤ loss)
    (c : Cut) {x : M} (visible : x ∈ windowₕ c) :
    ((G.palette c).card : ℝ) ≤ (palette : ℝ)*site.amplitude^(-loss) := by
  unfold nativeHarmonicWindow at visible
  split at visible
  · rename_i active
    obtain ⟨_,y,hy,_⟩ := active
    have anchor : y ∈ tsupport (G.partition c) := by
      rw [maskOn]
      exact hy
    obtain ⟨P,count,contains⟩ := rooms y
    have inc : ((G.palette c).card : ℝ) ≤ (P.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (contains c anchor))
    exact (inc.trans count).trans (mul_le_mul
      (show (cover.countRate : ℝ) ≤ (palette : ℝ) from many)
      (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg paid))
      (Real.rpow_nonneg site.positive.le _) palette.2)
  · exact False.elim visible

#print axioms native_harmonic_label_window
#print axioms native_harmonic_palette

/-- Price all single-letter modes on the same selected grid. The ceiling
uses only the ordered rates and the dimension and chart count. The
analytic inputs are confined to the purchased source balls. -/
theorem native_harmonic_observed_slots
    (body : ∀ c, G.body c = sourceₕ (G.origin c) (index c))
    (maskOn : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o b (G.origin c) (index c))
    (unique : Injective (fun c ↦ (G.origin c,index c)))
    (collar : 2 * materialGridRadius n b ≤ site.atlas.radius)
    (cover : MixedPrimaryCover liveₕ U) (rooms : roomPaletteBound site phase wave G cover)
    (palette : ℝ≥0) (loss : ℝ)
    (many : cover.countRate ≤ palette) (paid : (cover.loss : ℝ) ≤ loss)
    (p : Fin G.count → QuarticModeField n M)
    (freq : Fin G.count → ℝ) (m : ℕ) (bound growth decay : ℝ) (hb : 0 ≤ bound)
    (strict : 0 < registeredHarmonicSlack i.succ site.exponent loss growth decay)
    (tiny : site.amplitude ≤ registeredQuadraticCeiling
      ((nativeHarmonicMultiplicity idx n * 8 * (palette : ℝ)) * bound)
      (registeredHarmonicSlack i.succ site.exponent loss growth decay))
    (placed : ∀ a, singleₕ a →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ ballₕ (cellₕ a))
    (nonzero : ∀ a, singleₕ a → freq a ≠ 0)
    (localCost : ∀ a, singleₕ a → ∀ d z, z ∈ site.obs d →
      (site.chart d).symm z ∈ ballₕ (cellₕ a) →
      let fee := bound * site.amplitude^(-growth - site.exponent*(i.succ.val:ℝ))
      NativePacketBound (site.chart d) z (m+2) site.δ (p a).realField fee ∧
      NativePacketBound (site.chart d) z (m+2) site.δ (p a).imagField fee ∧
      ∀ k ≤ m, ∀ u v : X, Nonempty (QuarticComponentJet (fun y ↦
        deriv (fun t : ℝ ↦ quarticPacketComponent (site.chart d) u v
          (inducedMetric (I:=IM) (fun x ↦ site.reference x + t • (p a).realField x)) y) 0 / site.σ -
        (G.entry a d y u v + G.entry a d y v u)/2)
          z k site.δ ((bound * site.amplitude^decay) * (‖u‖*‖v‖)))) :
    ∃ harm : QuarticComponentData n idx G.count,
      harm.wavelength = freq ∧
      (∀ a, singleₕ a → G.reads harm a ∧
        harm.ModeReady site.chart site.obs site.reference site.σ site.δ m a (p a)) ∧
      quarticModeBill liveₕ i.succ m harm (fun a ↦ singleₕ a) ∧
      ∀ a, singleₕ a → ∀ d z, z ∈ site.obs d →
        NativePacketBound (site.chart d) z (m+2) site.δ (p a).imagField
          (harm.packetValue d z a) := by
  have atLabel := native_harmonic_label_window site o b phase wave G index body
  refine registered_harmonic_observed_slots G p freq m (fun c ↦ windowₕ c)
    (nativeHarmonicMultiplicity idx n) palette bound loss growth decay palette.2 hb strict tiny
    (fun c ↦ native_harmonic_closed site o b (G.origin c) (index c) collar)
    ?_ ?_ ?_ nonzero ?_
  · intro c
    rw [maskOn]
    exact native_harmonic_covers site o b (G.origin c) (index c)
  · intro d z _
    exact ⟨native_harmonic_overlap site o b G.origin index unique collar ((site.chart d).symm z),
      fun c h ↦ native_harmonic_palette site o b phase wave G index maskOn cover rooms
        palette loss many paid c h⟩
  · intro a ha
    change tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windowₕ (cellₕ a)
    rw [atLabel]
    exact placed a ha
  · intro a ha d z hz member
    change (site.chart d).symm z ∈ windowₕ (cellₕ a) at member
    rw [atLabel] at member
    exact localCost a ha d z hz member

#print axioms native_harmonic_observed_slots

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
