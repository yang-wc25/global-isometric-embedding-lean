import CriticalEmbedding.Feedback.SpatialCollaredPackets
import CriticalEmbedding.Feedback.SpatialRoomGateOrder
import CriticalEmbedding.Feedback.SpatialRoomGatePrice
import CriticalEmbedding.Feedback.SpatialOwnerFlight
import CriticalEmbedding.Feedback.SpatialProjectedMask

/-! Apply the common preorder of cutoffs to the actual selected room.
The point used here is the very same contact used in the physical
moment estimate.  The gate tariff only reads the original atlas,
collar and finite orders. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
open Coefficients.FlagStarRows.SmallPaths Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

namespace RegisteredGridSpectrum
variable {idx M Cut Test S F J : Type*} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Cut] [DecidableEq Cut] [Fintype Test]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)
  {L : MixedPhysicalSite Letter idx n M} {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum L U U U 0 Cut)

/-- The pullback of every gate lies in the closed grid ball used
in the palette count. Both folded rows keep their germ there. The estimate at
twice the mesh also pays for the widened clock, at the displayed
order-dependent price. -/
theorem funded_terminal_gates
    (rim : MaterialPhaseCollar L.atlas L.window)
    (depth : ℕ) (order : Fin (depth+1) → ℕ)
    {orders : SamplingOrders} {loss : SamplingLosses Test} {plan : SpatialGridPriceBook}
    {price : SamplingPrices Test} {r : ℕ} (B : ℝ≥0)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (radial : (mesh:ℝ) = Real.sqrt (L.amplitude^blockExponent r))
    (a : Fin G.count) (owner : idx) (row : Letter →₀ ℤ)
    (p : M) (x : ℝ) (d : Pos) (width : (d:ℝ) = Real.sqrt (L.amplitude^x))
    (center z : CriticalEmbedding.E n) (space : ℝ) (window : Set (CriticalEmbedding.E n)) :
    let geo : MixedPriceGeometry L.atlas := ⟨L.window,L.closed,L.inside⟩
    let P := samplingAt (q:=q) j dual basis L.atlas geo plan r
    let c := mixedGridCell G.labels a
    let grid := G.origin c
    let e := L.chart grid
    let u := L.chart owner
    let origin := nativeGridCenter (o grid) mesh (index c)
    let W := closedBall origin (materialGridRadius n mesh)
    let gate := receiverGate e u origin mesh
    let source := fun y ↦ G.partition c (u.symm y)
    let k := U.carriers (L.phase owner) (L.wavelength owner)
    let rows := quarticFoldedSourceRows j k k k u u row 0 source
    let f := G.ownerMask c owner
    let globalRows := quarticFoldedSourceRows j k k k u u row 0 f
    let A₀ := (original_charged_chart_displacement_near L.atlas geo).choose_spec.2.choose
    let R := 2*(A₀*((2*((n:ℝ)+1))*(mesh:ℝ)))
    let w := 33*L.amplitude^(blockExponent r/2-blockExponent r/640)/128
    let C := (rim.exists_receiver_gate_price depth order).choose
    ChargedSamplingPrice (q:=q) j dual basis L.atlas geo rim orders loss r plan
      (price.forRadialMesh n r (max 2 (ownerFlightCharge L.atlas geo B))) →
    L.amplitude ≤ fundedCap (q:=q) j dual basis L.atlas geo rim plan r →
    L.amplitude ≤ (ownerGridEntry L.atlas geo rim r:ℝ) →
    (x = blockExponent r ∨ x = blockExponent r+2*P.β) →
    center ∈ closedBall z (4*w) → ‖u p-center‖ ≤ (d:ℝ)*(2/L.amplitude^P.β) →
    7*w ≤ space → closedBall z space ⊆ window →
    G.body c = physicalGridSourceBody L.atlas L.center L.scale o mesh grid (index c) →
    (G.partition c : M → ℝ) = physicalGridMask L.atlas L.center L.scale o mesh grid (index c) →
    p ∈ tsupport (G.partition c) → p ∈ L.window owner →
    W ⊆ L.obs grid → e.symm '' W ⊆ rim.body owner →
    (∀ y ∈ e.symm '' W, u y ∈ ball (u p) R) →
    center ∈ closedBall z space ∧ ball (u p) R ⊆ closedBall z space ∧ (d:ℝ) ≤ mesh ∧
    (∀ i, ContDiff ℝ ∞ (gate i)) ∧ (∀ i, HasCompactSupport (gate i)) ∧
    (∀ i, tsupport (gate i) ⊆ window ∩ u.target) ∧
    (∀ i, tsupport (gate i) ⊆ ball (u p) R ∩ u.target) ∧
    (∀ i, u.symm '' tsupport (gate i) ⊆ e.symm '' W) ∧
    (∀ i, u.symm '' tsupport (gate i) ⊆ rim.body owner) ∧
    (∀ i, ∀ y ∈ tsupport (gate i), gate (i+1) y = 1) ∧
    (∀ y ∈ window ∩ u.target, y ∉ tsupport (gate 0) → rows.1 y = 0 ∧ rows.2 y = 0) ∧
    tsupport f = u '' tsupport (G.partition c) ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
    (∀ y ∉ u.target, f =ᶠ[𝓝 y] fun _ ↦ (0:ℝ)) ∧
    (∀ i, ∀ y ∈ tsupport f, gate i y = 1) ∧
    (∀ y, f y = 0 → globalRows.1 y = 0 ∧ globalRows.2 y = 0) ∧
    (∀ y ∈ u.target, globalRows.1 =ᶠ[𝓝 y] rows.1 ∧ globalRows.2 =ᶠ[𝓝 y] rows.2) ∧
    ∀ (i : Fin (depth+1)) (b : Pos),
      ((b:ℝ) ≤ mesh → ForcingJet (order i) b univ univ (gate i.val) C) ∧
      ((b:ℝ) ≤ 2*mesh → ForcingJet (order i) b univ univ (gate i.val) (2^(order i)*(C:ℝ))) := by
  intro geo P c grid e u origin W gate source k rows f globalRows A₀ R w C paid small entry band atLattice charged
    ample buffer same mask hp win obs shelter sample
  have travel := ChargedSamplingPrice.owner_terminal_window (q:=q)
    j dual basis L.atlas geo rim B paid L.positive small
  rw [width] at charged
  obtain ⟨arrived,inside⟩ := (((travel.2 x band).2 z center (u p) atLattice charged).2 space ample)
  have covers : ball (u p) R ⊆ closedBall z space := by
    unfold R
    rw [radial]
    exact inside
  have fine : (d:ℝ) ≤ mesh := by
    rw [width,radial]
    exact ((ChargedSamplingPrice.radial_limits (q:=q) j dual basis L.atlas geo rim
      paid L.positive small).2 x band).1
  have unit : (mesh:ℝ) ≤ 1 := by
    rw [radial]
    exact (Real.sqrt_le_sqrt
      (Real.rpow_le_one L.positive.le L.small (blockExponent_pos r).le)).trans_eq Real.sqrt_one
  obtain ⟨_,fit,reach⟩ := ownerGridEntry_spec L.atlas geo rim r L.positive mesh radial entry
  have prepare := selected_receiver_gates j G rim o mesh index fit reach a owner p row
  obtain ⟨regular,compact,held,nested,back,first,off⟩ :=
    prepare window same mask hp win (fun y hy ↦ buffer (covers (sample y hy)))
  have narrow := (prepare (ball (u p) R) same mask hp win sample).2.2.1
  have caught := (G.selected_receiver o mesh index fit a same mask).2.2.2
  have inChart : tsupport (G.partition c) ⊆ u.source :=
    fun _ h ↦ rim.inChart owner (shelter (caught h))
  obtain ⟨support,fin,smooth,_⟩ := G.ownerMask_geometry c owner inChart
  have exterior (y) (hy : y ∉ u.target) : f =ᶠ[𝓝 y] fun _ ↦ (0:ℝ) := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro yes
    change y ∈ tsupport (G.ownerMask c owner) at yes
    rw [support] at yes
    obtain ⟨v,hv,rfl⟩ := yes
    exact hy (u.map_source (inChart hv))
  obtain ⟨flat,foot,germs⟩ := G.owner_masked_pair j c owner row gate inChart first nested
  refine ⟨arrived,covers,fine,regular,compact,held,narrow,back,fun i ↦ (back i).trans shelter,
    nested,off,support,
    fin,smooth,exterior,flat,foot,germs,?_⟩
  intro i b
  have jet := (rim.exists_receiver_gate_price depth order).choose_spec L.center L.scale
    L.smallScale grid owner origin mesh unit obs shelter i
  exact ⟨jet b,fun compare ↦ (jet mesh le_rfl).change_width_of_le_mul
    (by norm_num : (1:ℝ) ≤ 2) compare⟩

#print axioms funded_terminal_gates
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
