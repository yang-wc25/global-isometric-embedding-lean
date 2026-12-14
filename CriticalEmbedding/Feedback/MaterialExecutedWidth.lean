import CriticalEmbedding.Feedback.MaterialObserverWidth

/-!
# The radial flight on the actual incoming edge

The time spent in a block does not affect the ratio of the flight
scale to the smoothing width. Even immediately after advancing, before
any test at the higher order is supplied, the predecessor exponent
gives a full additional factor of a^(e/640).
-/

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

variable {n t r : ℕ}

/-- Compare powers before expanding any of the physical objects. -/
private theorem radial_width_gain {a x ε e : ℝ} (pos : 0 < a) (small : a ≤ 1)
    (exponent : 0 < e) (base : x ≤ e*((64/129)*(1+1/4096))) (installed : ε = e/2048) :
    a^(e/2-e/640) ≤ a^(e/640)*(a^x*a^ε) := by
  rw [← Real.rpow_add pos,← Real.rpow_add pos]
  exact Real.rpow_le_rpow_of_exponent_ge pos small (by linarith only [base,installed,exponent])

variable {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
  {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : ℕ → TransferBlock}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ guard : ℝ} {β cap : ℕ → ℝ}
  {prev p : PhysicalIterationState (n:=n) (M:=M)}

/-- Both the repeated and advancing edge use the very same buffer.
The bound depends on the preceding fine exit and the new block exponent. -/
theorem PhysicalFiniteStep.executed_radial_width
    (step : PhysicalFiniteStep ag c s hs blocks g Fstar σ β cap guard t prev p)
    (whereAt : r = t ∨ r = t+1) (fine : 2*β t ≤ blockExponent t/4096)
    (exp : (blocks r).ε = blockExponent r/2048) :
    let w := 33*p.amplitude^(blockExponent r/2-blockExponent r/640)/128
    let width := p.width*p.amplitude^(blocks r).ε
    0 < w ∧ w ≤ p.amplitude^(blockExponent r/640)*width ∧ w ≤ width := by
  intro w width
  have inherited : p.incomingExponent ≤ blockExponent r*((64/129)*(1+1/4096)) :=
    step.exponent.trans_le (previousExponentBound whereAt fine)
  have gain : p.amplitude^(blockExponent r/2-blockExponent r/640) ≤
      p.amplitude^(blockExponent r/640)*width :=
    radial_width_gain p.positive p.small.le (blockExponent_pos r) inherited exp
  have pos := Real.rpow_pos_of_pos p.positive (blockExponent r/2-blockExponent r/640)
  have shrunk : w ≤ p.amplitude^(blockExponent r/2-blockExponent r/640) := by
    dsimp only [w]
    linarith only [pos]
  have factor : p.amplitude^(blockExponent r/640) ≤ 1 :=
    Real.rpow_le_one p.positive.le p.small.le (div_nonneg (blockExponent_pos r).le (by norm_num))
  have nonneg : 0 ≤ width :=
    mul_nonneg p.width_pos.le (Real.rpow_nonneg p.positive.le _)
  exact ⟨div_pos (mul_pos (by norm_num) pos) (by norm_num),shrunk.trans gain,
    (shrunk.trans gain).trans (mul_le_of_le_one_left nonneg factor)⟩

#print axioms PhysicalFiniteStep.executed_radial_width

end CriticalEmbedding.Convergence
end
