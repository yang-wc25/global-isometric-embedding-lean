import CriticalEmbedding.Feedback.SpatialRoomGates
import CriticalEmbedding.Feedback.SpatialTerminalRooms

/-! Bind all terminal gates to the actual selected mask. The plateau is
checked on its closed support, including points where the mask is zero. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

variable {idx M Cut S : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]

private theorem first_receiver_core
    (L : MixedPhysicalSite Letter idx n M) (o : idx → CriticalEmbedding.E n)
    (mesh : Pos) (grid : idx) (index : Fin n → ℤ)
    {z : CriticalEmbedding.E n}
    (hz : z ∈ physicalGridSourceBody L.atlas L.center L.scale o mesh grid index) :
    let c := nativeGridCenter (o grid) mesh index
    GaussianPrimary.offset c mesh z ∈ closedBall (0:CriticalEmbedding.E n) (receiverBump n 0).rIn := by
  intro c
  let v := z-c
  have each (k : Fin n) : (v k)^2 ≤ (mesh:ℝ)^2 := by
    have bound := physicalGridSourceBody_coordinate L o mesh grid index hz k
    exact sq_le_sq.mpr (by rw [abs_of_pos mesh.2]; exact bound.trans (by linarith only [mesh.2.le]))
  have sum : ‖v‖^2 ≤ (n:ℝ)*(mesh:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ each k)
  have radius : ‖v‖ ≤ Real.sqrt (n:ℝ)*(mesh:ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) mesh.2.le)).mp
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] using sum
  rw [mem_closedBall,dist_zero_right]
  change ‖(mesh:ℝ)⁻¹ • v‖ ≤ Real.sqrt (n:ℝ)+1/2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr mesh.2),inv_mul_le_iff₀ mesh.2]
  exact radius.trans (by linarith only [mesh.2])

namespace RegisteredGridSpectrum

variable [Fintype Cut] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  {L : MixedPhysicalSite Letter idx n M} {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum L U U U 0 Cut)

/-- The same gates work at every finite depth and for either sign.
The room may be the Haar window. The support returned by the last
gate already lies in the grid ball used to count both quadratures. -/
theorem selected_receiver_gates
    (rim : MaterialPhaseCollar L.atlas L.window)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (fit : 2*materialGridRadius n mesh ≤ L.atlas.radius)
    (reach : 2*materialGridRadius n mesh ≤ rim.radius)
    (a : Fin G.count) (owner : idx) (p : M)
    (row : Letter →₀ ℤ) (room : Set (CriticalEmbedding.E n)) :
    let c := mixedGridCell G.labels a
    let grid := G.origin c
    let e := L.chart grid
    let u := L.chart owner
    let origin := nativeGridCenter (o grid) mesh (index c)
    let W := closedBall origin (materialGridRadius n mesh)
    let gate := receiverGate e u origin mesh
    let source := fun z ↦ G.partition c (u.symm z)
    let k := U.carriers (L.phase owner) (L.wavelength owner)
    let rows := quarticFoldedSourceRows j k k k u u row 0 source
    G.body c = physicalGridSourceBody L.atlas L.center L.scale o mesh grid (index c) →
    (G.partition c : M → ℝ) = physicalGridMask L.atlas L.center L.scale o mesh grid (index c) →
    p ∈ tsupport (G.partition c) → p ∈ L.window owner →
    (∀ x ∈ e.symm '' W, u x ∈ room) →
    (∀ i, ContDiff ℝ ∞ (gate i)) ∧ (∀ i, HasCompactSupport (gate i)) ∧
      (∀ i, tsupport (gate i) ⊆ room ∩ u.target) ∧
      (∀ i z, z ∈ tsupport (gate i) → gate (i+1) z = 1) ∧
      (∀ i, u.symm '' tsupport (gate i) ⊆ e.symm '' W) ∧
      (∀ z ∈ u.target, u.symm z ∈ tsupport (G.partition c) → gate 0 z = 1) ∧
      ∀ z ∈ room ∩ u.target, z ∉ tsupport (gate 0) → rows.1 z = 0 ∧ rows.2 z = 0 := by
  intro c grid e u origin W gate source k rows same mask hp win covered
  obtain ⟨_,inside,_,caught⟩ := G.selected_receiver o mesh index fit a same mask
  have member (x) (hx : x ∈ tsupport (G.partition c)) :
      e x ∈ physicalGridSourceBody L.atlas L.center L.scale o mesh grid (index c) := by
    rw [mask] at hx
    exact ⟨x,hx,rfl⟩
  have observed := physicalGrid_closedBall_observed L o mesh grid (index c)
    ⟨e p,member p hp⟩ fit
  have shelter : e.symm '' W ⊆ rim.body owner := by
    have old := caught hp
    change p ∈ e.symm '' W at old
    obtain ⟨v,hv,back⟩ := old
    have contact : e.symm v ∈ L.window owner := by rw [back]; exact win
    rintro _ ⟨y,hy,rfl⟩
    have dist0 : dist origin v ≤ materialGridRadius n mesh := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hv
    have step := (dist_triangle y origin v).trans
      (add_le_add (Metric.mem_closedBall.mp hy) dist0)
    rw [← two_mul] at step
    exact interior_subset (rim.reach L.center L.scale L.smallScale owner grid v (observed hv)
      contact y (step.trans reach)).2
  have safe : e.symm '' W ⊆ u.source := fun _ h ↦ rim.inChart owner (shelter h)
  have atlas (i) : L.chart i ∈ maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale
  obtain ⟨smooth,compact,held,back,nested⟩ :=
    receiverGate_geometry e u origin mesh (atlas grid) (atlas owner) inside safe
  have plateau (z) (target : z ∈ u.target) (h : u.symm z ∈ tsupport (G.partition c)) :
      gate 0 z = 1 := by
    have dom : u.symm z ∈ e.source := by
      obtain ⟨y,hy,eq⟩ := caught h
      exact eq ▸ e.map_target (inside hy)
    have flat := (receiverBump n 0).one_of_mem_closedBall
      (first_receiver_core L o mesh grid (index c) (member _ h))
    exact (receiverGate_germ e u origin mesh 0 ⟨target,dom⟩).eq_of_nhds.trans flat
  refine ⟨smooth,compact,?_,fun i z hz ↦ (nested i z hz).eq_of_nhds,back,plateau,?_⟩
  · intro i z hz
    obtain ⟨x,hx,rfl⟩ := held i hz
    exact ⟨covered x hx,u.map_source (safe hx)⟩
  · intro z hz off
    have zero : source z = 0 := by
      by_contra nz
      have one := plateau z hz.2 (subset_tsupport (G.partition c : M → ℝ) nz)
      exact off (subset_tsupport (gate 0) (one.trans_ne one_ne_zero))
    simp [rows,quarticFoldedSourceRows,zero]

#print axioms selected_receiver_gates

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
