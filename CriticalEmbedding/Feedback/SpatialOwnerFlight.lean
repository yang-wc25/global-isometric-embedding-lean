import CriticalEmbedding.Feedback.SpatialOwnerSample
import CriticalEmbedding.Feedback.SpatialRadialMesh

/-! Place the measured owner's whole projection ball inside the
purchased visibility window. The cost uses the same atlas comparison
as the contact point, and the same radial fee as the common history. -/

noncomputable section
open Set Metric Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1

local notation "Pos" => {v : ℝ // 0 < v}

private theorem owner_flight_bound {n r : ℕ} (P : PhysicalFeedbackParameters n r)
    (B : ℝ≥0) {h : ℝ} (hp : 0 < h) (small : h ≤ (radialMeshLimit n r (max 2 B):ℝ)) :
    let w := 33*h^(blockExponent r/2-blockExponent r/640)/128
    ∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r+2*P.β →
      Real.sqrt (h^x)*(2/h^P.β) ≤ w := by
  intro w x hx
  let C := ((max 2 B : ℝ≥0):ℝ)*2*((n:ℝ)+1)
  have two : (2:ℝ) ≤ ((max 2 B : ℝ≥0):ℝ) := by
    simpa only [NNReal.coe_ofNat] using NNReal.coe_le_coe.mpr (le_max_left (2:ℝ≥0) B)
  have four : 4 ≤ C := by
    have base : (4:ℝ) ≤ ((max 2 B : ℝ≥0):ℝ)*2 := by linarith only [two]
    exact base.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have nn : 0 ≤ 1+C := by linarith only [four]
  have gain : 0 < blockExponent r/1280 := div_pos (blockExponent_pos r) (by norm_num)
  have gate := fixedSourceThreshold_spec nn gain (by norm_num : (0:ℝ) < 1/2)
  have unit : h ≤ 1 := small.trans gate.2.1.le
  have paid := gate.2.2 h 1 hp small one_pos le_rfl 1 le_rfl _ nn le_rfl
  rw [one_mul,pow_one] at paid
  have reserve : 2*h^(blockExponent r/1280) ≤ 33/128 := by
    have test := mul_le_mul_of_nonneg_left four (Real.rpow_nonneg hp.le (blockExponent r/1280))
    linarith only [test,paid]
  have high : blockExponent r ≤ x := by
    rcases hx with eq | eq
    · exact eq.ge
    · rw [eq]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) P.beta_pos.le)
  have space : blockExponent r/1280+(blockExponent r/2-blockExponent r/640) ≤ x*(1/2)-P.β := by
    linarith only [high,P.fine_width,blockExponent_pos r]
  calc
    _ = 2*h^(x*(1/2)-P.β) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,Real.rpow_sub hp,div_eq_mul_inv,div_eq_mul_inv]
      ring
    _ ≤ 2*h^(blockExponent r/1280+(blockExponent r/2-blockExponent r/640)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp unit space) (by norm_num)
    _ ≤ 33/128*h^(blockExponent r/2-blockExponent r/640) := by
      rw [Real.rpow_add hp,← mul_assoc]
      exact mul_le_mul_of_nonneg_right reserve (Real.rpow_nonneg hp.le _)
    _ = w := by unfold w; ring

variable {M idx S F J : Type*} {n q : ℕ} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

def ownerFlightCharge (B : ℝ≥0) : ℝ≥0 :=
  let A₀ := (original_charged_chart_displacement_near ag geometry).choose_spec.2.choose
  max B (4*A₀).toNNReal

/-- In the original room the lattice point is at distance at most
four widths and the physical contact costs one more. The sampled
projection costs at most two widths. All caps precede this contact. -/
theorem ChargedSamplingPrice.owner_terminal_window {Test : Type*} [Fintype Test]
    {orders : SamplingOrders} {loss : SamplingLosses Test} {plan : SpatialGridPriceBook}
    {price : SamplingPrices Test} {r : ℕ} (B : ℝ≥0)
    (paid : ChargedSamplingPrice (q:=q) j dual basis ag geometry collar orders loss r plan
      (price.forRadialMesh n r (max 2 (ownerFlightCharge ag geometry B))))
    {h : ℝ} (hp : 0 < h) (small : h ≤ fundedCap (q:=q) j dual basis ag geometry collar plan r) :
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    let A₀ := (original_charged_chart_displacement_near ag geometry).choose_spec.2.choose
    let w := 33*h^(blockExponent r/2-blockExponent r/640)/128
    let radius := 2*(A₀*((2*((n:ℝ)+1))*Real.sqrt (h^blockExponent r)))
    radius ≤ 2*w ∧
    ∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r+2*P.β →
      Real.sqrt (h^x)*(2/h^P.β) ≤ w ∧
      ∀ z c p : CriticalEmbedding.E n, c ∈ closedBall z (4*w) →
        ‖p-c‖ ≤ Real.sqrt (h^x)*(2/h^P.β) →
        ball p radius ⊆ closedBall z (7*w) ∧
        ∀ space : ℝ, 7*w ≤ space → c ∈ closedBall z space ∧ ball p radius ⊆ closedBall z space := by
  intro P A₀ w radius
  let charge := ownerFlightCharge ag geometry B
  let mesh := Real.sqrt (h^blockExponent r)
  have raw : 4*A₀ ≤ ((max 2 charge : ℝ≥0):ℝ) :=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
      ((le_max_right B (4*A₀).toNNReal).trans (le_max_right 2 charge)))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,limits⟩ := paid
  have entry : h ≤ (radialMeshLimit n r (max 2 charge):ℝ) :=
    (limits h hp small).1.1.trans (min_le_right _ _)
  have size := (radialMeshLimit_spec P (max 2 charge) hp entry).2.2 (blockExponent r) (Or.inl rfl)
  have cost : 2*radius ≤ 4*w := by
    have invoice := mul_le_mul_of_nonneg_right raw
      (show 0 ≤ 2*((n:ℝ)+1)*mesh by unfold mesh; positivity)
    unfold radius w
    unfold mesh at invoice
    linarith only [invoice,size]
  have radiusBound : radius ≤ 2*w := by linarith only [cost]
  refine ⟨radiusBound,?_⟩
  intro x hx
  have flight := owner_flight_bound P charge hp entry x hx
  refine ⟨flight,?_⟩
  intro z c p atLattice reach
  have atCenter := Metric.mem_closedBall.mp atLattice
  have movement : dist p c ≤ w := by rw [dist_eq_norm]; exact reach.trans flight
  have cover : ball p radius ⊆ closedBall z (7*w) := by
    intro y hy
    have short := Metric.mem_ball.mp hy
    exact Metric.mem_closedBall.mpr ((dist_triangle y p z).trans
      (by linarith only [short,radiusBound,dist_triangle p c z,movement,atCenter]))
  refine ⟨cover,?_⟩
  intro space ample
  have wp : 0 < w := by unfold w; positivity
  exact ⟨Metric.mem_closedBall.mpr (by linarith only [atCenter,ample,wp]),
    cover.trans (closedBall_subset_closedBall ample)⟩

#print axioms ChargedSamplingPrice.owner_terminal_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
