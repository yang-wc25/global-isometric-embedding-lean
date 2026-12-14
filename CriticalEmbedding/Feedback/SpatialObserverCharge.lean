import CriticalEmbedding.Feedback.SpatialObserverWindow

/-! The collar was chosen with the original chart windows. Its
transition constants can be larger. Use one finite multiplier on the
two raw columns and retain the original transport coefficients. -/

noncomputable section
open Set Function Metric Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

private theorem positive_packet_transport {T : ℝ} (hT : 0 < T) (k : ℕ) :
    0 < packetTransportPrice T k := by
  unfold packetTransportPrice
  apply Finset.sum_pos'
  · intro i _
    positivity
  · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), ?_⟩
    simp only [Nat.choose_zero_right, Nat.cast_one, zero_add, Finset.range_one,
      Finset.sum_singleton, Nat.factorial_zero, pow_zero, one_mul, Nat.sub_zero]
    positivity

/-- No selected center, mesh, failure state or physical field enters
this multiplier. The numerator and denominator are computed for the
same order m but on their respective original chart bodies. -/
def packetObserverFactor (T U : ℝ) (m : ℕ) : ℝ≥0 :=
  max 1 (max (packetTransitionPrice U (m+2) / packetTransitionPrice T (m+2)).toNNReal
    (∑ k ∈ Finset.range (m+1), (packetTransportPrice U k / packetTransportPrice T k).toNNReal))

theorem packetObserverFactor_covers {T : ℝ} (ht : 1 ≤ T) (U : ℝ) (m : ℕ) :
    let C := packetObserverFactor T U m
    1 ≤ C ∧ packetTransitionPrice U (m+2) ≤ (C:ℝ) * packetTransitionPrice T (m+2) ∧
      ∀ k ≤ m, packetTransportPrice U k ≤ (C:ℝ) * packetTransportPrice T k := by
  intro C
  have hp : 0 < T := zero_lt_one.trans_le ht
  refine ⟨le_max_left _ _,?_,?_⟩
  · have pos : 0 < packetTransitionPrice T (m+2) := by
      unfold packetTransitionPrice
      positivity
    apply (div_le_iff₀ pos).mp
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
      ((le_max_left _ _).trans (le_max_right _ _)))
  · intro k hk
    apply (div_le_iff₀ (positive_packet_transport hp k)).mp
    let charge := fun i ↦ (packetTransportPrice U i / packetTransportPrice T i).toNNReal
    have one : charge k ≤ ∑ i ∈ Finset.range (m+1), charge i :=
      Finset.single_le_sum (f:=charge) (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
      (one.trans ((le_max_right _ _).trans (le_max_right _ _))))

#print axioms packetObserverFactor_covers

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx]

def MaterialPhaseCollar.observerFactor {ag : BufferedScalarAtlas idx n M} (win : MixedPriceGeometry ag)
    (rim : MaterialPhaseCollar ag win.window) (m : ℕ) : ℝ≥0 :=
  packetObserverFactor (ag.integerPacketTransitionCost win.window win.closed win.inside m)
    (ag.integerPacketTransitionCost rim.body (fun i ↦ (rim.compact i).isClosed) rim.inChart m) m

/-- Compute the price before the centers and fields, then read it at
the same scale and clock, using the original division by the wavelength. -/
theorem MixedPhysicalSite.observer_factor_covers
    (L : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M) (rim : MaterialPhaseCollar L.atlas L.window)
    (m : ℕ) (w : {v : ℝ // 0 < v}) {speed total : ℝ}
    (motion : 0 ≤ speed) (error : 0 ≤ total) :
    let C := MaterialPhaseCollar.observerFactor (ag:=L.atlas) ⟨L.window,L.closed,L.inside⟩ rim m
    let U := (L.onObserverWindow rim).transition m
    let T := L.transition m
    1 ≤ C ∧
      packetTransitionPrice U (m+2) * ((max 1 (L.δ/(w:ℝ)))^(m+2)*(speed/(w:ℝ))) ≤
        packetTransitionPrice T (m+2) * ((max 1 (L.δ/(w:ℝ)))^(m+2)*((C:ℝ)*speed/(w:ℝ))) ∧
      ∀ k ≤ m, packetTransportPrice U k * (max 1 ((L.δ/(w:ℝ))^k)*total) ≤
        packetTransportPrice T k * (max 1 ((L.δ/(w:ℝ))^k)*((C:ℝ)*total)) := by
  intro C U T
  obtain ⟨one,left,right⟩ := packetObserverFactor_covers
    (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1 U m
  refine ⟨one,?_,?_⟩
  · have wp := w.property
    have comp : packetTransitionPrice U (m+2) ≤ (C:ℝ)*packetTransitionPrice T (m+2) := left
    refine (mul_le_mul_of_nonneg_right comp (by positivity :
      0 ≤ (max 1 (L.δ/(w:ℝ)))^(m+2)*(speed/(w:ℝ)))).trans_eq ?_
    ring
  · intro k hk
    have comp : packetTransportPrice U k ≤ (C:ℝ)*packetTransportPrice T k := right k hk
    refine (mul_le_mul_of_nonneg_right comp (by positivity :
      0 ≤ max 1 ((L.δ/(w:ℝ))^k)*total)).trans_eq ?_
    ring

#print axioms MixedPhysicalSite.observer_factor_covers

end CriticalEmbedding.Convergence
end
