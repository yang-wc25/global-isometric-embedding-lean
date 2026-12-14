import CriticalEmbedding.Convergence.PhysicalPrimaryPaletteCounts
import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-! Count the original grid rooms whose enlarged balls touch a
receiver. The transition collar is made from the fixed observation
bodies. This requires neither a support restriction on the returned
fields nor any assumption on an enlarged source window. -/

noncomputable section
open Set Metric Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology Classical BigOperators
namespace CriticalEmbedding.Convergence
open Endpoint Installation Smoothing Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}

variable {κ idx M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M]
  (ag : BufferedScalarAtlas idx n M)

def receiverCollar : MaterialPhaseCollar ag ag.observationBody :=
  Classical.choice (exists_materialPhaseCollar ag ag.observationBody
    (fun i ↦ (ag.compact_observationBody i).isClosed) ag.observationBody_subset_source)

def receiverCap (r : ℕ) : Pos :=
  let K := 2*(Real.sqrt (n:ℝ)+1)
  ⟨fixedSourceThreshold K (blockExponent r*(1/2)) (receiverCollar ag).radius,
    (fixedSourceThreshold_spec (show 0 ≤ K by unfold K; positivity)
      (mul_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 1/2)) (receiverCollar ag).radius.2).1⟩

theorem receiverCap_spec (r : ℕ) {h : ℝ} (hp : 0 < h)
    (b : Pos) (radial : (b:ℝ) = Real.sqrt (h^blockExponent r))
    (tiny : h ≤ (receiverCap ag r:ℝ)) :
    2*materialGridRadius n b ≤ (receiverCollar ag).radius := by
  let K := 2*(Real.sqrt (n:ℝ)+1)
  have fee : 0 ≤ K := by unfold K; positivity
  have safety := fixedSourceThreshold_spec fee
    (mul_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 1/2)) (receiverCollar ag).radius.2
  have paid := safety.2.2 h 1 hp tiny one_pos le_rfl 1 le_rfl K fee le_rfl
  rw [one_mul,pow_one,Real.rpow_mul hp.le,← Real.sqrt_eq_rpow,mul_comm] at paid
  rw [materialGridRadius,← mul_assoc,radial]
  exact paid

#print axioms receiverCap_spec

def receiverNeighbors : ℕ :=
  let T := (receiverCollar ag).exists_cell_transition_motion.choose
  let margin := (T+1)*(Real.sqrt (n:ℝ)+1)
  ⌈(Fintype.card idx:ℝ)*(2*margin+5)^n⌉₊

def touchingRooms {Cut : Type*} [Fintype Cut] (room outer : Cut → Set M) (c : Cut) :
    Finset Cut :=
  Finset.univ.filter (fun d ↦ (room d).Nonempty ∧ ∃ x ∈ room c, x ∈ outer d)

variable (L : MixedPhysicalSite κ idx n M)

/-- A contact with an active receiver always belongs to its own
observation body, even at a point where the partition is zero. -/
private theorem receiver_body (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ L.obs i) :
    z ∈ (L.chart i).target ∧ (L.chart i).symm z ∈ L.atlas.observationBody i := by
  change z ∈ tsupport (nativeOuterCutoff (L.atlas.cutoff i) (L.center i) L.scale) at hz
  refine ⟨nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff i) (L.center i) L.scale hz,?_⟩
  rw [nativeOuterCutoff_tsupport] at hz
  exact ⟨L.center i + (L.scale:ℝ) • z,hz,rfl⟩

/-- All positions use the same lattice and pitch, including its
signed indices. Empty rooms are excluded because they cannot supply
a primary label. -/
theorem touchingRooms_card {Cut : Type*} [Fintype Cut] (owner : Cut → idx)
    (index : Cut → Fin n → ℤ) (unique : Injective (fun c ↦ (owner c,index c)))
    (o : idx → CriticalEmbedding.E n) (b : Pos)
    (fit : 2*materialGridRadius n b ≤ L.atlas.radius)
    (safe : 2*materialGridRadius n b ≤ (receiverCollar L.atlas).radius) :
    let center := fun c ↦ nativeGridCenter (o (owner c)) b (index c)
    let room := fun c ↦ tsupport (physicalGridMask L.atlas L.center L.scale o b (owner c) (index c))
    let outer := fun c ↦ (L.chart (owner c)).symm '' closedBall (center c) (materialGridRadius n b)
    ∀ c, (touchingRooms room outer c).card ≤ receiverNeighbors L.atlas := by
  intro center room outer c
  let rim := receiverCollar L.atlas
  let T := rim.exists_cell_transition_motion.choose
  have positive : 0 ≤ T := zero_le_one.trans rim.exists_cell_transition_motion.choose_spec.1
  have travel := rim.exists_cell_transition_motion.choose_spec.2 L.center L.scale L.smallScale
  let rad := materialGridRadius n b
  let point := fun i ↦ L.chart i ((L.chart (owner c)).symm (center c))
  let margin := (T+1)*(Real.sqrt (n:ℝ)+1)
  have observed (d) (live : (room d).Nonempty) : closedBall (center d) rad ⊆ L.obs (owner d) :=
    physicalGrid_closedBall_observed L o b (owner d) (index d) (live.image (L.chart (owner d))) fit
  have close (d) (touched : d ∈ touchingRooms room outer c) :
      dist (point (owner d)) (center d) ≤ (b:ℝ)*margin := by
    obtain ⟨_,nonempty,x,here,z,hz,back⟩ := Finset.mem_filter.mp touched
    have right := receiver_body L (owner d) z (observed d nonempty hz)
    have home : x ∈ L.atlas.observationBody (owner d) := back ▸ right.2
    let y := L.chart (owner c) x
    have hy : y ∈ closedBall (center c) rad :=
      ball_subset_closedBall (physicalGridSourceBody_ball L o b (owner c) (index c) ⟨x,here,rfl⟩)
    have inverse : (L.chart (owner c)).symm y = x :=
      (L.chart (owner c)).left_inv (L.atlas.subordinate _
        (physicalGridMask_tsupport L.atlas L.center L.scale o b (owner c) (index c) here))
    have motion := travel (owner d) (owner c) (center c) rad
      (materialGridRadius_pos n b).le safe (observed c ⟨x,here⟩) ⟨y,hy,inverse.symm ▸ home⟩ y hy
    have backAt : L.chart (owner d) ((L.chart (owner c)).symm y) = z := by
      rw [inverse,← back]
      exact (L.chart (owner d)).right_inv right.1
    have shift : dist (point (owner d)) z ≤ T*rad := by
      rw [dist_comm,dist_eq_norm,← backAt]
      exact motion
    refine (dist_triangle _ z _).trans ((add_le_add shift (mem_closedBall.mp hz)).trans_eq ?_)
    change T*rad+rad = (b:ℝ)*margin
    unfold rad margin materialGridRadius
    ring
  let coord := fun t : idx ↦ fun j ↦ ((b:ℝ)⁻¹ • (point t - o t)) j
  have nonneg : 0 ≤ margin := by unfold margin; positivity
  have bound : ((touchingRooms room outer c).card:ℝ) ≤ (Fintype.card idx:ℝ)*(2*margin+5)^n := by
    apply primary_grid_card_of_real_coordinate_bounds _ owner index unique coord nonneg
    intro d hd
    apply primaryGrid_coordinate_bound (o (owner d)) (point (owner d)) b (index d)
    intro j
    have cost := close d hd
    rw [dist_eq_norm] at cost
    simpa only [Real.norm_eq_abs] using! (PiLp.norm_apply_le (point (owner d)-center d) j).trans cost
  exact Nat.cast_le.mp (bound.trans (Nat.le_ceil _))

#print axioms receiverNeighbors
#print axioms touchingRooms_card

end CriticalEmbedding.Convergence
end
