import CriticalEmbedding.Feedback.RecordedPacketContinuation

/-!
# Narrow the exit width of a recorded packet

The incoming state and its smoothing pair remain fixed. A narrower
outgoing width decreases every weighted jet and increases the allowed
degree bound. This gives a one-sided comparison of complete receipts
on the original family. At the maximal allowed run exponent a failed
solve therefore excludes every purchase exponent. For each proposed
family a single native observation detects all these failures.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "Y" => CriticalEmbedding.E (CriticalEmbedding.criticalDim n)

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

variable {Q : QuarticPacketFamily n M}
  {T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M)}
  {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
  {z : CriticalEmbedding.E n} {σ h w δ : ℝ}

/-- Keep the original window, carrier, principal and transport terms,
including their separate charges and demodulation on the whole window. -/
def QuarticPacketSlot.at_finer_width {i : Fin 4} {a d : CriticalEmbedding.E n} {k : ℕ} {price : ℝ}
    (slot : QuarticPacketSlot Q T F σ δ e i a d z k price)
    (pos : 0 < w) (fit : w ≤ δ) : QuarticPacketSlot Q T F σ w e i a d z k price :=
  ⟨slot.window,slot.isOpen,slot.mem,slot.carrier,slot.principal,slot.transport,
   slot.nonzero,slot.demodulated,slot.meanFee,slot.transportFee,slot.meanRegular,
   slot.transportRegular,
   (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le fit k) (norm_nonneg _)).trans
     slot.meanBound,
   fun j ↦ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le fit k) (norm_nonneg _)).trans
     (slot.transportBound j),
   slot.total⟩

/-- Use exactly the four previously priced families. No new carrier
identity, movement budget or comparison budget is chosen. -/
def QuarticPacketPrices.at_finer_width {b : TransferBlock} {m : ℕ} {t : ℝ}
    (paid : QuarticPacketPrices Q T F e z b m t σ h δ)
    (hh : 0 ≤ h) (pos : 0 < w) (fit : w ≤ δ) :
    QuarticPacketPrices Q T F e z b m t σ h w := by
  have native {f : M → Y} {price : ℝ} (bound : NativePacketBound e z (m+2) δ f price) :
      NativePacketBound e z (m+2) w f price :=
    ⟨bound.1,fun j jt ↦
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le fit j) (norm_nonneg _)).trans
        (bound.2 j jt)⟩
  refine ⟨paid.K,paid.L,paid.nonnegative,paid.meanPrice,paid.packetPrice,paid.errorPrice,
    paid.velocityPrice,paid.comparisonPrice,fun i ↦ native (paid.mean i),
    fun i j ↦ native (paid.packet i j),?_,paid.error,?_⟩
  · intro i
    have grow : δ^(-3*(i.val:ℝ)/2) ≤ w^(-3*(i.val:ℝ)/2) := by
      rw [neg_mul,neg_div,Real.rpow_neg pos.le,Real.rpow_neg (pos.le.trans fit)]
      exact inv_anti₀ (Real.rpow_pos_of_pos pos _)
        (Real.rpow_le_rpow pos.le fit (by positivity))
    exact (paid.degree i).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left grow (Real.rpow_nonneg hh _)) paid.nonnegative)
  intro k hk i a d
  obtain ⟨slot⟩ := paid.slot k hk i a d
  exact ⟨slot.at_finer_width pos fit⟩

end CriticalEmbedding.Convergence

namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1

variable {idx : Type v} [Fintype idx] {ag : BufferedScalarAtlas idx n M}
  {c : idx → CriticalEmbedding.E n} {s : {x : ℝ // 0 < x}} {hs : (s:ℝ) ≤ 1}
  {b : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
  {Fstar : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {r : ℕ}
  {p : PhysicalIterationState (n:=n) (M:=M)}

private theorem width_order (p : PhysicalIterationState (n:=n) (M:=M))
    {β other : ℝ} (order : β ≤ other) (r : ℕ) :
    p.amplitude^(blockExponent r+2*other) ≤ p.amplitude^(blockExponent r+2*β) :=
  Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by linarith only [order])

/-- A change of the outgoing exponent does not alter the incoming
width used to smooth the reference and demand. -/
theorem PricedPacketFamily.at_larger_exponent {β other : ℝ} {Q : QuarticPacketFamily n M}
    (paid : PricedPacketFamily ag c s hs b g Fstar σ r β p Q) (order : β ≤ other) :
    PricedPacketFamily ag c s hs b g Fstar σ r other p Q := by
  unfold PricedPacketFamily
  intro w d pair i z seen
  obtain ⟨cost⟩ := paid i z seen
  exact ⟨cost.at_finer_width p.positive.le (Real.rpow_pos_of_pos p.positive _)
    (width_order p order r)⟩

/-- Choose the run exponent once, before the state is known. If that
run fails, every allowed purchase at the same state fails as well.
The move and the incoming state are never replayed at another width. -/
theorem packet_failure_at_all_purchase_exponents
    (missing : ¬ PhysicalQuarticPacketSolve ag c s hs b g Fstar σ r (blockExponent r/8192) p)
    (β : ℝ) (fine : 2*β ≤ blockExponent r/4096) :
    ¬ PhysicalQuarticPacketSolve ag c s hs b g Fstar σ r β p := by
  rintro ⟨Q,paid⟩
  have original : PricedPacketFamily ag c s hs b g Fstar σ r β p Q := paid
  exact missing ⟨Q,original.at_larger_exponent (by linarith only [fine] : β ≤ blockExponent r/8192)⟩

/-- The observation depends on the proposed family, but is chosen
before the purchase exponent. The same demanded tensor and installed
reference appear in all the failed receipts at that observation. -/
theorem packet_observation_blocked_at_all_widths
    (missing : ¬ PhysicalQuarticPacketSolve ag c s hs b g Fstar σ r (blockExponent r/8192) p)
    (Q : QuarticPacketFamily n M) :
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let d := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    let pair := smoothedCorrectionPair (b r).grade (p.width*p.amplitude^(b r).ε)
      atlas.part atlas.chart atlas.cutoff p.position d
    ∃ i z, z ∈ ag.observationSet c s i ∧
      ∀ β : ℝ, 2*β ≤ blockExponent r/4096 →
        ¬ Nonempty (QuarticPacketPrices Q pair.2 (installedPosition Fstar pair.1 σ)
          (atlas.chart i) z (b r) (b (r+1)).grade (Real.sqrt p.amplitude) σ p.amplitude
          (p.amplitude^(blockExponent r+2*β))) := by
  intro atlas d pair
  by_contra absent
  apply missing
  refine ⟨Q,?_⟩
  intro i z seen
  by_contra denied
  apply absent
  refine ⟨i,z,seen,?_⟩
  rintro β fine ⟨paid⟩
  have order : β ≤ blockExponent r/8192 := by linarith only [fine]
  exact denied ⟨paid.at_finer_width p.positive.le (Real.rpow_pos_of_pos p.positive _)
    (width_order p order r)⟩

#print axioms CriticalEmbedding.Convergence.QuarticPacketSlot.at_finer_width
#print axioms CriticalEmbedding.Convergence.QuarticPacketPrices.at_finer_width
#print axioms PricedPacketFamily.at_larger_exponent
#print axioms packet_failure_at_all_purchase_exponents
#print axioms packet_observation_blocked_at_all_widths

end CriticalEmbedding.Endpoint
end
