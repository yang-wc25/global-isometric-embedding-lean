import CriticalEmbedding.Feedback.HistoryOwnerClock
import CriticalEmbedding.Feedback.HistoryMeasuredVelocity
import CriticalEmbedding.Feedback.HistoryVelocityWidths
import CriticalEmbedding.Feedback.HistoryNativeObservation

/-! # The full paid velocity of the actual primary list

The cover is unchanged by installation of the integer clocks. The
original point, owner and signed frequency determine the clock. Both
weight factors and all profile prices belong to this same retained list.
The threshold only uses the numeric bills fixed before the failure state.
-/

noncomputable section
open Set Function Filter Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

variable {n stage levels : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)

def historyInstalledCover {site : MixedPhysicalSite Reg L n M}
    (φ : Reg → M → ℝ) (tune : Reg → ℝ) {U : MixedPhysicalWeight Reg n M}
    (cover : MixedPrimaryCover site U) :
    MixedPrimaryCover (site.withMaterialPhases φ tune) U where
  source := cover.source
  body := cover.body
  primary := cover.primary
  closed := cover.closed
  realBody := cover.realBody
  imagBody := cover.imagBody
  label := cover.label
  countRate := cover.countRate
  loss := cover.loss
  count := cover.count

#print axioms historyInstalledCover

theorem history_observed_primary (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (m : ℕ) (freq : ℝ) (base atom : Fin levels → ℝ) (an : ∀ t, 0 ≤ atom t) :
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackOrder m depth
    let τ := par.β+par.η
    let e := blockExponent stage
    ∃ limit : Pos, ∀ site : MixedPhysicalSite Reg L n M,
      site.amplitude ≤ (limit:ℝ) →
    ∀ (collar : MaterialPhaseCollar site.atlas site.window)
      (family : Fin levels → PhysicalBand n M),
    let h := site.amplitude
    let u := 33*h^(e/2-e/640)/128
    let s := fun t : Fin levels => (h^(e/4096))^t.val
    let width := fun t : Fin levels => (⟨bandWidth par levels h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let U := total family s
    (∀ t p, (family t).wavelength p = (width t:ℝ)^2) →
    ∀ (cover : MixedPrimaryCover site U)
      (center point : Fin (Fintype.card (Label family)) → X)
      (ξ : Fin (Fintype.card (Label family)) → StrongDual ℝ X),
    let owner := cover.source
    let offset := fun j => -(ξ j (point j))
    let φ := historyPad (fun j =>
      (collar.affine site.center site.scale (owner j) (ξ j) (offset j)).phase) 0
    let tune := historyPad (wave family) 1
    let live := site.withMaterialPhases φ tune
    ∀ (count : ForcingSeedRate) (mass intensity shape frequency : ℝ≥0),
    1 ≤ mass → 1 ≤ intensity → 1 ≤ shape →
    cover.countRate ≤ count.coefficient → (cover.loss:ℝ) ≤ (count.loss:ℝ)*τ →
    (∀ j : Fin (Fintype.card (Label family)),
      let t := (read family j).1
      let d := width t
      let ob := site.chart (owner j)
      let O := ball (center j) (8*u)
      point j ∈ closedBall (center j) (4*u) ∧
      (∀ x ∈ ob.symm '' cover.body j, x ∈ site.window (owner j) ∧
        ‖ob x-point j‖ ≤ (d:ℝ)*(2/h^par.β)) ∧
      O ⊆ ob.target ∧ 0 ≤ base t ∧ ‖ξ j‖ ≤ freq ∧
      ∃ (weight : ℝ) (f g : M → Y),
        weight ≤ (((d:ℝ)*h^par.β)/(d:ℝ))^n*atom t ∧
        U.weight.realField j = Real.sqrt (s t) • Real.sqrt weight • f ∧
        U.weight.imagField j = Real.sqrt (s t) • Real.sqrt weight • g ∧
        SlowPair J (registeredPrimaryWidth d) (point j) (ξ j) O
          (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t*h^(-par.η))) →
    let v : Pos := ⟨Real.sqrt (h^(e+2*par.β)),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    let chart := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth
    let price := sampledPrimarySeedRate count (mass*intensity) shape frequency chart J
    ∀ (i : Fin 3) b z, z ∈ site.obs b →
      live.observedVelocityWindow U b (quarticFeedbackSourceOrder m depth i) v price τ 0 z := by
  intro depth J τ e
  obtain ⟨low,_,velocity⟩ := history_measured_velocity (M:=M) par m depth freq base atom an
  obtain ⟨high,range⟩ := history_velocity_widths par pos
  refine ⟨⟨min (low:ℝ) (high:ℝ),lt_min low.property high.property⟩,?_⟩
  intro site entry collar family h u s width U scheduled cover center point ξ
    owner offset φ tune live count mass intensity shape frequency large thick strong amount loss
    retained v chart price
  have ready := le_min_iff.mp (show h ≤ min (low:ℝ) (high:ℝ) from entry)
  obtain ⟨unit,levelsPaid⟩ := range h site.positive ready.2
  let C := (mass*intensity)*shape*(1+(2:ℝ≥0)^J*frequency)
  have one : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le large thick) strong)
    (le_add_of_nonneg_right (by positivity))
  have placed (j) : (site.chart (owner j)).symm '' cover.body j ⊆ site.window (owner j) :=
    fun x hx => ((retained j).2.1 x hx).1
  refine history_native_observation site φ tune U (historyInstalledCover φ tune cover) rfl
    placed v unit τ count mass intensity shape frequency amount loss stage m ?_
  intro j ob Z tab fee
  let t := (read family j).1
  let d := width t
  let O := ball (center j) (8*u)
  obtain ⟨fit,small,amp,nearby⟩ := levelsPaid t d rfl
  obtain ⟨contact,body,target,bn,hf,weight,f,g,wc,re,im,pair⟩ := retained j
  have inside : Z ⊆ O := by
    rintro _ ⟨x,hx,rfl⟩
    exact nearby (center j) (point j) (ob x) contact (body x hx).2
  have germ : ∀ y ∈ Z, tab.phase j =ᶠ[𝓝 y]
      doubleVisitPhase (registeredPrimaryWidth d) (point j) (ξ j) := by
    rintro _ ⟨x,hx,rfl⟩
    have mem := placed j hx
    have src : x ∈ ob.source := site.inside (owner j) mem
    exact history_owner_clock site collar family s width scheduled owner point ξ j
      (ob x) (ob.map_source src) (by
        change ob.symm (ob x) ∈ site.window (owner j)
        rw [ob.left_inv src]
        exact mem)
  have ho := nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner j))
    (site.center (owner j)) site.scale
  exact velocity h site.positive ready.1 t d (s t) weight amp.2 wc bn C one
    U.weight tab ob ho j v (point j) (ξ j) O Z f g hf small fit isOpen_ball inside target
    germ re im pair

#print axioms history_observed_primary

end CriticalEmbedding.Feedback.PhysicalBand
