import CriticalEmbedding.Feedback.SamePointTaylorValue
import CriticalEmbedding.Feedback.FailedGridSecondForcing

/-!
# The signed second forcing at a failed Taylor direction

The zeroth moment keeps the sign of the prescribed metric error on the
direction selected from the smoothed demand. The sign decision precedes
the choice of the first field. On a long direction its entire Gram term
only makes the second forcing more negative.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance signedTaylorFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance signedTaylorFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u w
variable {n r : ℕ} {idx : Type w} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}
local notation "SymTensor" => SymmetricTensorSection (I := IM) (M := M)

/-- The two alternatives compare the true demands, the prescribed
metric and the speed of the installed map on one tangent vector. -/
def SamePointTaylorSign (g : Reference.Draft.Metric n M)
    (Fn : M → CriticalEmbedding.E (criticalDim n)) (σ h : ℝ)
    (T : SymTensor) (e : OpenPartialHomeomorph M X) (z v : X) (L : ℝ) : Prop :=
  let x := e.symm z
  let u := inverseChartTangent e z v
  let S := chartTensorField e T.val z v v
  let Q := chartTensorField e (originalTransferDemand g Fn σ h).val z v v
  let R := g.inner x u u - ‖mvfderiv IM Fn x u‖^2
  0 < L ∧ u ≠ 0 ∧
    ((L < S ∧ L/2 < Q ∧ σ^2*h*(L/2) < R ∧
      ∀ A : QuarticWeight n M,
        L/2 < |quarticPacketComponent e v v (quarticSecondForcing T A) z| ∨
        L/2 < ‖mvfderiv IM A.field x u‖^2) ∨
      (S < -L ∧ Q < -(L/2) ∧ R < -(σ^2*h*(L/2)) ∧
        ∀ A : QuarticWeight n M, quarticPacketComponent e v v (quarticSecondForcing T A) z < -L))

private theorem signed_readings {L S Q : ℝ} (heavy : L < |S|) (close : |Q-S| ≤ L/2) :
    (L < S ∧ L/2 < Q) ∨ (S < -L ∧ Q < -(L/2)) := by
  by_cases pos : 0 ≤ S
  · rw [abs_of_nonneg pos] at heavy
    exact Or.inl ⟨heavy,by linarith only [heavy,(abs_le.mp close).1]⟩
  rw [abs_of_neg (lt_of_not_ge pos)] at heavy
  exact Or.inr ⟨by linarith only [heavy],by linarith only [heavy,(abs_le.mp close).2]⟩

/-- Read the original metric by removing the two normalizations. In
the positive case the second row and the full Gram share the threshold.
In the negative case the second row retains the entire threshold. -/
theorem same_point_sign_of_direction (g : Reference.Draft.Metric n M)
    (Fn : M → CriticalEmbedding.E (criticalDim n)) {σ h : ℝ} (slope : 0 < σ) (amp : 0 < h)
    (T : SymTensor) (e : OpenPartialHomeomorph M X) (z v : X)
    {B : ℝ} (positive : 0 < B) (live : v ≠ 0)
    (heavy : B*‖v‖^2 < |chartTensorField e T.val z v v|)
    (error : ‖chartTensorField e (originalTransferDemand g Fn σ h).val z -
      chartTensorField e T.val z‖ ≤ B/2) :
    SamePointTaylorSign g Fn σ h T e z v (B*‖v‖^2) := by
  let P := chartTensorField e (originalTransferDemand g Fn σ h).val z
  let smoothForm := chartTensorField e T.val z
  let L := B*‖v‖^2
  have strict : 0 < L := mul_pos positive (sq_pos_of_pos (norm_pos_iff.mpr live))
  unfold SamePointTaylorSign
  intro x u S Q R
  have tangent : u ≠ 0 := by
    intro zero
    have vanish : S = 0 := by
      change T.val x u u = 0
      simpa only [zero] using map_zero (T.val x 0)
    exact (not_lt_of_ge (show |S| ≤ L by rw [vanish,abs_zero]; exact strict.le)) heavy
  have close : |Q-S| ≤ L/2 := by
    calc
      _ = ‖(P-smoothForm) v v‖ := by
        rw [Real.norm_eq_abs,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply]
      _ ≤ ‖P-smoothForm‖*‖v‖*‖v‖ := (P-smoothForm).le_opNorm₂ v v
      _ ≤ B/2*‖v‖*‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right error (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by dsimp only [L]; ring
  have identity : R = σ^2*h*Q := by
    have actual : originalResidual g Fn x u u = R :=
      congrArg (fun a : ℝ ↦ g.inner x u u - a)
        (real_inner_self_eq_norm_sq (mvfderiv IM Fn x u))
    change R = σ^2*h*(h⁻¹*((σ^2)⁻¹*originalResidual g Fn x u u))
    rw [actual,mul_assoc (σ^2) h,← mul_assoc h,mul_inv_cancel₀ amp.ne',one_mul,
      ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 slope.ne'),one_mul]
  have scale : 0 < σ^2*h := mul_pos (sq_pos_of_pos slope) amp
  refine ⟨strict,tangent,?_⟩
  rcases signed_readings (L:=L) (S:=S) (Q:=Q) heavy close with ⟨short,raw⟩ | ⟨long,raw⟩
  · refine Or.inl ⟨short,raw,(mul_lt_mul_of_pos_left raw scale).trans_eq identity.symm,?_⟩
    intro A
    have read : L < |1 * quarticPacketComponent e v v T.val z| := by
      rw [one_mul]
      exact short.trans_le (le_abs_self S)
    simpa only [one_mul] using
      second_forcing_split_of_weighted_direction T e z v zero_lt_one read A
  · have bound := mul_lt_mul_of_pos_left raw scale
    rw [mul_neg,← identity] at bound
    refine Or.inr ⟨long,raw,bound,?_⟩
    intro A
    have second : quarticPacketComponent e v v (quarticSecondForcing T A) z =
        S - ‖mvfderiv IM A.field x u‖^2 :=
      congrArg (fun a : ℝ ↦ S - a) (real_inner_self_eq_norm_sq (mvfderiv IM A.field x u))
    rw [second]
    exact (sub_le_self S (sq_nonneg _)).trans_lt long

variable [Fintype idx] [T2Space M] {ag : BufferedScalarAtlas idx n M}
  {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : Pos} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}

/-- The sign and the tangent are chosen at the actual failed state
before any trial first field. The observations use the next paid grade. -/
theorem PhysicalIterationStandard.same_point_sign_of_packet_failure
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (K fee : ℕ → Fin 4 → ℝ≥0)
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
        (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)))
    (observe : ∀ i z, z ∈ ag.observationSet c s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block r)
        (blocks.block (r+1)).grade (ag.nativeCharts c s i) z)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ))
    (slot : (ε:ℝ) ≤ (fee r 1:ℝ))
    (missing : ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p) :
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    let σ := (s:ℝ)*μ
    let Fn := installedPosition Fstar p.position σ
    let B := (demandValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ)
    ∃ i z v, z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧ v ≠ 0 ∧
      SamePointTaylorSign g Fn σ p.amplitude site.demand (site.chart i) z v (B*‖v‖^2) := by
  intro site σ Fn B
  have unpriced : ¬ ∃ W : Fin 4 → QuarticWeight n M,
      PricedQuarticWeights ag c s hs blocks.block g Fstar σ r β p (K r) (fee r) W := by
    rintro ⟨W,paid⟩
    have speed : quarticBlockVelocityPrice (K r) ≤ (blocks.block r).velocityPrice :=
      (prices r).2.2.2.ge
    have compare : quarticBlockComparisonPrice (blocks.block (r+1)).grade (K r) (fee r) ≤
        (blocks.block r).comparisonPrice := by
      rw [(prices (r+1)).1]
      exact (prices r).2.2.1.ge
    exact missing ⟨QuarticPacketFamily.ofWeights W,
      PricedQuarticWeights.packet ag c s hs blocks.block g Fstar σ (W:=W) paid speed compare⟩
  obtain ⟨i,z,v,inside,live,loud,_⟩ := PhysicalIterationStandard.same_point_direction_of_unpriced_weights
    (budget:=budget) (hg:=hg) prices observe smooth hμ hμ₁ std entry β positive fine
    windows ε small (K r) (fee r) slot unpriced
  have close : ‖chartTensorField (site.chart i) (originalTransferDemand g Fn σ p.amplitude).val z -
      chartTensorField (site.chart i) site.demand.val z‖ ≤ B/2 := by
    have bound := PhysicalIterationStandard.same_point_taylor_difference
      (budget:=budget) (hg:=hg) prices observe smooth std entry ε small i z inside
    change ‖chartTensorField (site.chart i) (originalTransferDemand g Fn σ p.amplitude).val z -
      chartTensorField (site.chart i) site.demand.val z‖ ≤
      ((demandValueAllowance ag r ε:ℝ)/2)*p.amplitude^(9/8:ℝ) at bound
    exact bound.trans_eq (by dsimp only [B]; ring)
  have strict : 0 < B := mul_pos (demandValueAllowance ag r ε).property
    (Real.rpow_pos_of_pos p.positive _)
  exact ⟨i,z,v,inside,live,same_point_sign_of_direction g Fn (mul_pos s.property hμ) p.positive
    site.demand (site.chart i) z v strict live loud close⟩

#print axioms SamePointTaylorSign
#print axioms same_point_sign_of_direction
#print axioms PhysicalIterationStandard.same_point_sign_of_packet_failure

end CriticalEmbedding.Convergence
end
