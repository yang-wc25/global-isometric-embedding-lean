import CriticalEmbedding.Feedback.SpatialObserverWindow
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-!
# Room geometry for the selected material observer

The flight length and both tube payments depend only on the original
stage parameters and the fixed collar. The whole doubled ball remains
in the observer chart, even at a point on the cutoff boundary.
-/

noncomputable section
open Set Filter Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Endpoint Installation Smoothing

variable {n stage : ℕ}

/-- The allowance for the true room radius and the angular offsets. -/
def materialRoomEntry (par : PhysicalFeedbackParameters n stage)
    (flight loss radius : ℝ) : ℝ :=
  min (fixedSourceThreshold ((1+flight)/2) (blockExponent stage/2-par.β-loss) (min 1 radius))
    (fixedSourceThreshold 32 par.η (1+flight))

/-- Allow the stronger, wider choices of flight used by radial rules.
The loss may equal the originally selected eta. -/
theorem materialRoomEntry_spec (par : PhysicalFeedbackParameters n stage)
    {flight loss radius : ℝ} (nonneg : 0 ≤ flight) (wide : par.η ≤ loss)
    (gain : 0 < blockExponent stage/2-par.β-loss) (rp : 0 < radius) :
    let entry := materialRoomEntry par flight loss radius
    0 < entry ∧ entry < 1 ∧ ∀ a : ℝ, 0 < a → a ≤ entry →
    let t := (1+flight)*a^(blockExponent stage/2-par.β-loss)
    0 < t/128 ∧ t/128 ≤ 1 ∧ t/2 ≤ radius ∧
      (1+flight)*a^(blockExponent stage/2-par.β-par.η)/128 ≤ t/128 ∧
      a ≤ fixedSourceThreshold 32 par.η (1+flight) := by
  intro entry
  have plus : 0 < 1+flight := add_pos_of_pos_of_nonneg one_pos nonneg
  have base := fixedSourceThreshold_spec (half_pos plus).le gain (lt_min one_pos rp)
  have offset := fixedSourceThreshold_spec (show (0:ℝ) ≤ 32 by norm_num) par.eta_pos plus
  have small : entry < 1 := lt_of_le_of_lt (min_le_left _ _) base.2.1
  refine ⟨lt_min base.1 offset.1,small,?_⟩
  intro a hp used t
  have paid : a^(blockExponent stage/2-par.β-loss)*((1+flight)/2) ≤ min 1 radius := by
    simpa only [one_mul,pow_one] using
      base.2.2 a 1 hp (used.trans (min_le_left _ _)) one_pos le_rfl 1 le_rfl _ (half_pos plus).le le_rfl
  have half : t/2 ≤ min 1 radius := by
    rw [show t/2 = a^(blockExponent stage/2-par.β-loss)*((1+flight)/2) by dsimp only [t]; ring]
    exact paid
  have high := Real.rpow_le_rpow_of_exponent_ge hp (used.trans small.le)
    (sub_le_sub_left wide (blockExponent stage/2-par.β))
  have tp : 0 < t := mul_pos plus (Real.rpow_pos_of_pos hp _)
  refine ⟨div_pos tp (by norm_num),?_,half.trans (min_le_right _ _),?_,used.trans (min_le_right _ _)⟩
  · linarith only [half.trans (min_le_left _ _)]
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left high plus.le) (by norm_num)

/-- The ordinary choice of flight has positive remaining exponent. -/
theorem materialRoomEntry_gain (par : PhysicalFeedbackParameters n stage) :
    0 < blockExponent stage/2-par.β-par.η := by
  have loss := par.determinant_loss
  have nonneg : 0 ≤ 2*(n:ℝ)*par.β :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) par.beta_pos.le
  unfold physicalFeedbackMargin at loss
  linarith only [loss,nonneg,par.fine_width,blockExponent_pos stage]

variable {M idx : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx]

/-- The cutoff center must be observed, but need not lie in the old
window's interior. The fixed collar supplies an open chart neighborhood
also at all points of the doubled closed ball. -/
theorem MixedPhysicalSite.closed_observer_ball
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (collar : MaterialPhaseCollar site.atlas site.window)
    (atBody : ∀ a, site.atlas.observationBody a ⊆ site.window a)
    {i : idx} {y : CriticalEmbedding.E n} (center : y ∈ site.obs i)
    {rad : ℝ} (small : 2*rad ≤ (collar.radius:ℝ)) :
    Metric.closedBall y (2*rad) ⊆ CenteredGaussianMenu.sourceInterior
      (site.onObserverWindow collar) i := by
  have body : (site.chart i).symm y ∈ site.atlas.observationBody i := by
    change y ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff i) (site.center i) site.scale) at center
    rw [nativeOuterCutoff_tsupport] at center
    exact ⟨site.center i + (site.scale:ℝ) • y,center,rfl⟩
  intro z hz
  have hit := collar.reach site.center site.scale site.smallScale i i y center
    (atBody i body) z ((Metric.mem_closedBall.mp hz).trans small)
  let e := site.chart i
  let O := e.target ∩ e.symm ⁻¹' interior (collar.body i)
  have opened : IsOpen O := e.symm.continuousOn.isOpen_inter_preimage e.open_target isOpen_interior
  have mem : z ∈ O := hit
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (opened.mem_nhds mem) ?_)
  intro y' hy
  have openBody : e.symm y' ∈ interior (collar.body i) := hy.2
  have inBody : e.symm y' ∈ collar.body i := interior_subset openBody
  exact ⟨hy.1,inBody⟩

#print axioms materialRoomEntry
#print axioms materialRoomEntry_spec
#print axioms materialRoomEntry_gain
#print axioms MixedPhysicalSite.closed_observer_ball

end CriticalEmbedding.Convergence
end
