import CriticalEmbedding.Feedback.ActualTerminalWindowCharge
import CriticalEmbedding.Feedback.SpatialRoomFee

/-! Restrict only the two numerical price columns of a terminal
response. The registered fields, principal, wavelength and observation
jets are the originals, and the velocity and error use the full mesh
ball even when the fields extend past the support of the partition. -/

noncomputable section
open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

namespace RegisteredGridSpectrum

variable {idx M Cut : Type*} {n : ℕ} [Fintype Cut] [DecidableEq Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  {L : MixedPhysicalSite Letter idx n M} {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum L U U U 0 Cut)

/-- The zeroth column of the harmonic allowance controls the entire
raw scalar error, including the first chart conversion. No active
count has been used at this point. -/
theorem terminal_residual_of_harmonic (site : MixedPhysicalSite Letter idx n M)
    (J : ℕ) (d : Pos) {total : ℝ} (nonneg : 0 ≤ total) (K : ℝ≥0) (enough : 1 ≤ K)
    (payment : ∀ k ≤ J, packetTransportPrice (site.transition J) k *
      ((max 1 (site.δ/(d:ℝ)^2))^k * total) ≤ site.amplitude^(5/4:ℝ)) :
    total ≤ (K:ℝ)*site.amplitude^(73/64:ℝ) := by
  let T := site.transition J
  have paid := payment 0 (Nat.zero_le _)
  rw [pow_zero,one_mul] at paid
  have transition : 1 ≤ T :=
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside J).1
  have factor : 1 ≤ packetTransportPrice T 0 := by
    have eq : packetTransportPrice T 0 = T*T := by simp [packetTransportPrice]
    rw [eq]
    exact one_le_mul_of_one_le_of_one_le transition transition
  have power : site.amplitude^(5/4:ℝ) ≤ site.amplitude^(73/64:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by norm_num)
  have reserve : (1:ℝ) ≤ K := by simpa only [NNReal.coe_one] using NNReal.coe_le_coe.mpr enough
  exact ((le_mul_of_one_le_left nonneg factor).trans paid).trans
    (power.trans (le_mul_of_one_le_left (Real.rpow_nonneg site.positive.le _) reserve))

#print axioms terminal_residual_of_harmonic

/-- A selected row provides an actual nonempty physical room.
Consequently its enlarged receiver is closed and lies inside the
same chart target. One and the same window is used at every sign. -/
theorem selected_receiver (o : idx → CriticalEmbedding.E n) (mesh : Pos)
    (index : Cut → Fin n → ℤ) (fit : 2*materialGridRadius n mesh ≤ L.atlas.radius)
    (a : Fin G.count) :
    let c := mixedGridCell G.labels a
    let e := L.chart (G.origin c)
    let body := physicalGridSourceBody L.atlas L.center L.scale o mesh (G.origin c) (index c)
    let ball := closedBall (nativeGridCenter (o (G.origin c)) mesh (index c)) (materialGridRadius n mesh)
    G.body c = body →
    (G.partition c : M → ℝ) = physicalGridMask L.atlas L.center L.scale o mesh (G.origin c) (index c) →
    (tsupport (G.partition c)).Nonempty ∧ ball ⊆ e.target ∧
      IsClosed (e.symm '' ball) ∧ tsupport (G.partition c) ⊆ e.symm '' ball := by
  intro c e body ball same actual
  have selected : mixedGridLabel G.labels a ∈ selectedReturnWordSet (G.palette c) 2
      (G.body c) (L.forcing U U U 0 (G.origin c)) := (mixedGridIndex G.labels a).2.property
  obtain ⟨_,_,_,z,hz,_⟩ := selectedReturnWordSet_spec selected
  have present : body.Nonempty := ⟨z,same ▸ hz⟩
  have inside := physicalGrid_closedBall_observed L o mesh (G.origin c) (index c) present fit
  have target : ball ⊆ e.target := inside.trans
    (nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff (G.origin c))
      (L.center (G.origin c)) L.scale)
  have closed : IsClosed (e.symm '' ball) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono target)).isClosed
  have paid : tsupport (G.partition c) = e.symm '' body := by
    rw [actual]
    exact (physicalGridSourceBody_inverse_image L o mesh (G.origin c) (index c)).symm
  rw [paid]
  exact ⟨present.image e.symm,target,closed,Set.image_mono
    ((physicalGridSourceBody_ball L o mesh (G.origin c) (index c)).trans ball_subset_closedBall)⟩

#print axioms selected_receiver

/-- The observer tariff needs no zero-price hypothesis outside
the room. Use the measured terminal germ to justify setting those
entries to zero there. Both quadratures are unchanged. -/
theorem terminal_room_price (o : idx → CriticalEmbedding.E n) (mesh : Pos)
    (index : Cut → Fin n → ℤ) (fit : 2*materialGridRadius n mesh ≤ L.atlas.radius)
    (m : ℕ) (K : ℝ≥0) (data : QuarticComponentData n idx G.count)
    (a : Fin G.count) (field : QuarticModeField n M) (y speed total : ℝ)
    (fine : y ≤ L.exponent) (clock : data.wavelength a = (Real.sqrt (L.amplitude^y))^2)
    (left : 0 ≤ speed) (right : 0 ≤ total)
    (motion : speed ≤ (K:ℝ)*L.amplitude^(-(1/64:ℝ)))
    (residual : total ≤ (K:ℝ)*L.amplitude^(73/64:ℝ))
    (read : G.reads data a)
    (ready : data.ModeReady L.chart L.obs L.reference L.σ L.δ m a field)
    (imag : ∀ b z, z ∈ L.obs b → NativePacketBound (L.chart b) z (m+2) L.δ
      field.imagField (data.packetValue b z a)) :
    let c := mixedGridCell G.labels a
    let W := fun d ↦ (L.chart (G.origin d)).symm '' closedBall
      (nativeGridCenter (o (G.origin d)) mesh (index d)) (materialGridRadius n mesh)
    let d₀ := (Real.sqrt (L.amplitude^y))^2
    let paid := G.windowPrices data W
    G.body c = physicalGridSourceBody L.atlas L.center L.scale o mesh (G.origin c) (index c) →
    (G.partition c : M → ℝ) = physicalGridMask L.atlas L.center L.scale o mesh (G.origin c) (index c) →
    tsupport field.realField ∪ tsupport field.imagField ⊆ W c →
    (∀ b z, z ∈ L.obs b → (L.chart b).symm z ∈ W c →
      (data.packetValue b z a = 0 ∧ ∀ k ≤ m, data.packetError b z k a = 0) ∨
      (data.packetValue b z a = packetTransitionPrice (L.transition m) (m+2)*
        ((max 1 (L.δ/d₀))^(m+2)*((max 1 (d₀/d₀))^(m+3)*speed/d₀)) ∧
       ∀ k ≤ m, data.packetError b z k a =
         packetTransportPrice (L.transition m) k*(max 1 ((L.δ/d₀)^k)*total))) →
    (G.reads paid a ∧ paid.ModeReady L.chart L.obs L.reference L.σ L.δ m a field ∧
      (∀ b z, z ∈ L.obs b → NativePacketBound (L.chart b) z (m+2) L.δ
        field.imagField (paid.packetValue b z a)) ∧
      tsupport field.realField ∪ tsupport field.imagField ⊆ W c) ∧
    G.expandedPacketPrice o mesh index m K paid a := by
  intro c W d₀ paid same actual placed invoice
  obtain ⟨present,target,closed,mask⟩ := G.selected_receiver o mesh index fit a same actual
  obtain ⟨reading,germ,imaginary⟩ :=
    G.terminal_window_mode data W a field m closed mask placed read ready imag
  have wide : L.δ ≤ d₀ := by
    unfold d₀
    rw [Real.sq_sqrt (Real.rpow_nonneg L.positive.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge L.positive L.small fine
  refine ⟨⟨reading,germ,imaginary,placed⟩,d₀,speed,total,clock,wide,left,right,motion,residual,?_⟩
  intro b z hz
  by_cases live : (L.chart b).symm z ∈ W (mixedGridCell G.labels a)
  · rcases invoice b z hz live with off | fee
    · exact Or.inl (by simpa only [paid,windowPrices,if_pos live] using off)
    right
    have inside : L.chart (G.origin c) ((L.chart b).symm z) ∈ closedBall
        (nativeGridCenter (o (G.origin c)) mesh (index c)) (materialGridRadius n mesh) := by
      obtain ⟨p,hp,back⟩ := live
      rw [← back,(L.chart (G.origin c)).right_inv (target hp)]
      exact hp
    refine ⟨present,inside,?_⟩
    simpa only [paid,windowPrices,if_pos live] using fee
  · left
    constructor
    · simp only [paid,windowPrices,if_neg live]
    · intro k _
      simp only [paid,windowPrices,if_neg live]

#print axioms terminal_room_price

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
