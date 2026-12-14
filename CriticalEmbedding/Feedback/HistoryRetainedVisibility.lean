import CriticalEmbedding.Feedback.HistoryLayerVisibility
import CriticalEmbedding.Feedback.HistoryRetainedWords

/-! # Common visible support after sampling and mass deletion

The registration sees the original lattice centres of all surviving
letters. The witness of a nonzero return supplies one point shared by
all their bodies. Use one comparison collar across all layers.
-/

noncomputable section
open Set Function Metric Manifold Bundle
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage levels : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

def historyVisibleZone {Key : Type*} [Fintype Key]
    (chart : L → OpenPartialHomeomorph M X) (owner : Key → L)
    (point : Key → X) (window : Key → Set X) (halo : ℝ) (a : Key) : Finset Key :=
  Finset.univ.filter fun b =>
    let ref := (chart (owner a)).symm (point a)
    ref ∈ (chart (owner b)).source ∧ chart (owner b) ref ∈ window b ∧
      dist (point b) (chart (owner b) ref) ≤ halo

#print axioms historyVisibleZone

theorem history_retained_visibility (par : PhysicalFeedbackParameters n stage)
    {δ A : ℝ} (dp : 0 < δ) (big : 1 ≤ A) :
    ∃ entry : Pos, ∀ site : MixedPhysicalSite (ℕ⊕ℕ) L n M, site.amplitude ≤ (entry:ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
      (site.scale:ℝ)*dist (site.chart i y) (site.chart i p) ≤ δ →
      y ∈ (site.chart j).source ∧
        dist (site.chart j y) (site.chart j p) ≤ A*dist (site.chart i y) (site.chart i p)) →
    let h := site.amplitude
    let e := blockExponent stage
    let halo := ((A+1)*2)*h^(e/2-par.β)
    ∀ u : Pos, (u:ℝ) = 33*h^(e/2-e/640)/128 →
    ∀ {levels : ℕ}, 0 < levels → ∀ (family : Fin levels → PhysicalBand n M)
      {Bank : Fin levels → Type*} [∀ t, Fintype (Bank t)]
      (slot : ∀ t, Fin (family t).count ↪ Bank t)
      (owner : (Σ t, Bank t) → L) (center point : (Σ t, Bank t) → X)
      (window : (Σ t, Bank t) → Set X),
    let idx := historyRetainedIndex family slot
    let width := fun a : Σ t, Bank t => bandWidth par levels h (a.1.val+1)
    let zone := historyVisibleZone site.chart owner point window halo
    (∀ a, closedBall (center a) (8*(u:ℝ)) ⊆ window a) →
    ∀ (p : M) (m : Fin (Fintype.card (Label family)) →₀ ℤ),
    2 ≤ m.support.card → (∑ i ∈ m.support, |(m i:ℝ)|) ≤ 4 →
    (∀ i ∈ m.support, let a := idx i
      point a ∈ (site.chart (owner a)).target ∧ point a ∈ closedBall (center a) (4*(u:ℝ)) ∧
      p ∈ site.window (owner a) ∧
      ‖site.chart (owner a) p - point a‖ ≤ width a*(2/h^par.β)) →
    let full := m.embDomain idx
    2 ≤ full.support.card ∧ (∑ a ∈ full.support, |(full a:ℝ)|) ≤ 4 ∧
    (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) ∧
    (∀ a ∈ full.support, ∃ i ∈ m.support, idx i = a) ∧
    (∀ i, full (idx i) = m i) := by
  obtain ⟨entry,gate⟩ := history_cluster_collar par dp A big
  refine ⟨entry,?_⟩
  intro site entered compare h e halo u scale levels positive family Bank finite slot owner center point
    window idx width zone inside p m multiple mass active
  obtain ⟨collar,room,identity,paid⟩ := gate h site.positive entered
  let reach := 2*h^(e/2-par.β)
  have fits : A*reach+reach ≤ (u:ℝ) := identity.symm.le.trans (room.trans_eq scale.symm)
  have close (i) (hi : i ∈ m.support) :
      dist (site.chart (owner (idx i)) p) (point (idx i)) ≤ reach := by
    have range := band_range par positive site.positive site.small ((idx i).1.val+1) (idx i).1.isLt
    rw [dist_eq_norm]
    exact (active i hi).2.2.2.trans (paid ⟨_,range.1⟩ range.2.2.1)
  apply history_retained_word family slot zone m multiple mass
  intro i hi j hj
  obtain ⟨src,seen,nearby⟩ := history_visible_pair site (zero_le_one.trans big) collar fits u.property
    compare (active i hi).1 (active i hi).2.2.1 (active j hj).2.2.1 (close i hi) (close j hj)
    (active j hj).2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,src,inside _ seen,nearby.trans_eq identity.symm⟩

#print axioms history_retained_visibility

end CriticalEmbedding.Feedback.PhysicalBand
