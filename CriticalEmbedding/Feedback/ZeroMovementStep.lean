import CriticalEmbedding.Endpoint.QuarticWeightEndpoint

/-!
# Zero movement prices on the actual installed map

A vanishing movement price forces the corresponding global field to
vanish everywhere. The finite step selected with all four movement
prices zero therefore preserves the installed position, with its actual
comparison budget and its actual change of amplitude.
-/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1

variable {n r : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

variable {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {b : ℕ → TransferBlock}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ : ℝ}

theorem PricedQuarticWeights.zero_field
    {p : State} {β : ℝ} {K fee : Fin 4 → ℝ≥0} {W : Fin 4 → QuarticWeight n M}
    (prices : PricedQuarticWeights ag c s hs b g Fstar σ r β p K fee W)
    (i : Fin 4) (zero : K i = 0) :
    (QuarticPacketFamily.ofWeights W).field i = 0 := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let Q := QuarticPacketFamily.ofWeights W
  let v := p.amplitude^(blockExponent r+2*β)
  funext x
  obtain ⟨a,hx,hw⟩ := ag.native_windows_cover c s x
  let e := atlas.chart a
  have hz : e x ∈ ag.observationSet c s a :=
    ag.native_window_subset_cutoff c s hs a (subset_closure hw)
  have target : e x ∈ e.target := (atlas.regular a).2.2 hz
  obtain ⟨ticket⟩ := prices i a (e x) hz
  have value := (Q.native_bound i e (atlas.maximal a) (e x) target ((b (r+1)).grade+2) v
    (Real.rpow_nonneg p.positive.le _) ticket.meanPrice ticket.packetPrice ticket.mean ticket.packet).1
  rw [e.left_inv hx] at value
  have bound : ticket.meanPrice + ∑ j, ticket.packetPrice j ≤ 0 := by
    apply le_of_mul_le_mul_left _ (pow_pos (abs_pos.mpr (Real.sqrt_pos.mpr p.positive).ne') (i.val+1))
    rw [mul_zero]
    exact ticket.degree.trans_eq (by rw [zero,NNReal.coe_zero,zero_mul])
  exact norm_le_zero_iff.mp (value.trans bound)

theorem PricedQuarticWeights.zero_displacement
    {p : State} {β : ℝ} {K fee : Fin 4 → ℝ≥0} {W : Fin 4 → QuarticWeight n M}
    (prices : PricedQuarticWeights ag c s hs b g Fstar σ r β p K fee W)
    (zero : ∀ i, K i = 0) (t : ℝ) :
    (QuarticPacketFamily.ofWeights W).displacement t = 0 := by
  have vanish (i : Fin 4) := prices.zero_field i (zero i)
  simp only [QuarticPacketFamily.displacement,quarticPosition,vanish,smul_zero,add_zero]

/-- The same zero-price family executes a physical edge with no
position change. No claim about the stage of the following state is
made before its exit measurements have been taken. -/
theorem exists_zero_movement_step
    (smooth : ContMDiff IM IY ∞ Fstar) (scale : σ ≠ 0)
    (β cap : ℕ → ℝ) (guard : ℝ) (r : ℕ) (p : State)
    (hβ : 0 ≤ β r) (fine : 2 * β r ≤ blockExponent r / 4096)
    (grow : (b r).grade ≤ (b (r+1)).grade)
    (fee : Fin 4 → ℝ≥0) (comparison : 4 * (∑ i, fee i) ≤ (b r).comparisonPrice)
    (standard : PhysicalIterationStandard ag c s hs b g Fstar σ r p)
    (entry : p.amplitude ≤ cap r) (near : ‖p.low ag c s‖ < guard)
    {W : Fin 4 → QuarticWeight n M}
    (prices : PricedQuarticWeights ag c s hs b g Fstar σ r (β r) p (fun _ => 0) fee W) :
    ∃ q : State, PhysicalFiniteStep ag c s hs b g Fstar σ β cap guard r p q ∧
      p.move q = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt p.amplitude) ∧
      q.position = p.position ∧ q.amplitude = p.amplitude^(65/32:ℝ) := by
  let K : Fin 4 → ℝ≥0 := fun _ => 0
  have empty : ∑ i, K i = 0 := by simp only [K,Finset.sum_const_zero]
  have velocity : quarticBlockVelocityPrice K ≤ (b r).velocityPrice := by
    rw [quarticBlockVelocityPrice,empty,mul_zero]
    positivity
  have charge : quarticBlockComparisonPrice (b (r+1)).grade K fee ≤ (b r).comparisonPrice := by
    simpa only [quarticBlockComparisonPrice,empty,pow_two,mul_zero,add_zero] using comparison
  obtain ⟨q,step,move⟩ := exists_step_of_priced_quartic_weights ag c s hs b g Fstar σ
    smooth scale β cap guard (fun _ => K) (fun _ => fee) r p hβ fine grow velocity charge
      standard entry near (W:=W) prices
  have noMove : p.move q = 0 := move.trans (prices.zero_displacement (fun _ => rfl) _)
  have same : q.position - p.position = 0 := noMove
  exact ⟨q,step,move,sub_eq_zero.mp same,step.amplitude⟩

end CriticalEmbedding.Endpoint
end
