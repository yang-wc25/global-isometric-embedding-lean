import CriticalEmbedding.Feedback.SamePointTaylorSign
import CriticalEmbedding.Feedback.BandResidual

/-!
# The actual finite normal mean on a long Taylor direction

Every primary energy is nonnegative on the selected direction. A negative
reading of the smoothed demand is therefore visible in the linear strain
of the installed normal mean or in the final discounted residual. The
refinement depth supplies the positive exponent for an early allowance.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal Classical

namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

universe u w
variable {n depth : ℕ} {idx : Type w} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {x : ℝ // 0 < x}
local notation "SymTensor" => SymmetricTensorSection (I := IM) (M := M)

/-- Both actual velocity slots contribute squares, including when the
selected primary is zero. -/
theorem energy_diagonal_nonneg (P : PhysicalBand n M) (e : OpenPartialHomeomorph M X)
    (z v : X) : 0 ≤ P.energy e z v v := by
  let x := e.symm z
  let u := inverseChartTangent e z v
  have nonneg (F : M → CriticalEmbedding.E (criticalDim n)) :
      0 ≤ inducedMetric (I := IM) F x u u := by
    change 0 ≤ inner ℝ (mvfderiv IM F x u) (mvfderiv IM F x u)
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  unfold energy
  apply Finset.sum_nonneg
  intro j _
  change 0 ≤ (1/2:ℝ) * (inducedMetric (I := IM) (P.primary.realPosition j) x u u +
    inducedMetric (I := IM) (P.primary.imagPosition j) x u u)
  exact mul_nonneg (by norm_num)
    (add_nonneg (nonneg (P.primary.realPosition j)) (nonneg (P.primary.imagPosition j)))

private theorem negative_sum {a g t f L : ℝ}
    (negative : a < -L) (gram : 0 ≤ g) (balance : a-(g+t) = f) :
    t+f < -L ∧ (t < -(L/2) ∨ f < -(L/2)) := by
  have both : t+f < -L := by linarith only [negative,gram,balance]
  refine ⟨both,?_⟩
  by_cases first : t < -(L/2)
  · exact Or.inl first
  exact Or.inr (by linarith only [both,le_of_not_gt first])

/-- Use the very sequence of tensors and bands, with its actual last
price. The estimate preserves the complete sum of the normal fields. -/
theorem long_mean_alternative [Fintype idx] (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (rate : ℝ) (pos : 0 < rate) (i : idx) (z v : X) (seen : z ∈ site.obs i)
    {L : ℝ} (negative : quarticPacketComponent (site.chart i) v v site.demand.val z < -L)
    (T : Fin (depth+1) → SymTensor) (family : Fin depth → PhysicalBand n M)
    (first : T 0 = site.demand)
    (next : ∀ j : Fin depth,
      T j.succ = renormalize ((family j).defect site (T j.castSucc)) rate)
    (N : ℕ) (d : Pos) (paid : Priced site (T (Fin.last depth)) N d 1) :
    let e := site.chart i
    let mean := finiteNormalMean Finset.univ (means family (fun j ↦ rate^j.val))
    let normalRead := quarticPacketComponent e v v
      (linearStrain (I:=IM) site.slope site.G mean.field) z
    let lastRead := rate^depth * quarticPacketComponent e v v (T (Fin.last depth)).val z
    |lastRead| ≤ rate^depth * ‖v‖^2 ∧ normalRead+lastRead < -L ∧
      (normalRead < -(L/2) ∨ lastRead < -(L/2)) := by
  intro e mean normalRead lastRead
  let entry := fun j : Fin (depth+1) ↦ quarticPacketComponent e v v (T j).val z
  let primary := fun j : Fin depth ↦ (family j).energy e z v v
  let linear := fun j : Fin depth ↦ (family j).strain site.G site.slope e z v v
  have pay (j : Fin depth) : entry j.castSucc =
      primary j + linear j + rate * entry j.succ := by
    dsimp only [entry]
    rw [next j]
    exact update (family j) site (T j.castSucc) rate pos i z v v
  have balance := residual_telescope rate entry (fun j ↦ primary j + linear j) pay
  simp only [mul_add,Finset.sum_add_distrib] at balance
  have start : entry 0 < -L := by
    dsimp only [entry]
    rw [first]
    exact negative
  have gram : 0 ≤ ∑ j : Fin depth, rate^j.val * primary j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg pos.le _)
      (energy_diagonal_nonneg (family j) e z v)
  have strainSum : normalRead = ∑ j : Fin depth, rate^j.val * linear j :=
    normal_sum family (fun j ↦ rate^j.val) site.G site.slope e z v v
  have cost : |entry (Fin.last depth)| ≤ ‖v‖^2 := by
    have last := (final_price site (T (Fin.last depth)) N d paid i z seen 0
      (Nat.zero_le _) v v).2
    simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at last
    rw [sq]
    exact last
  have final : |lastRead| ≤ rate^depth * ‖v‖^2 := by
    change |rate^depth * entry (Fin.last depth)| ≤ _
    rw [abs_mul,abs_of_nonneg (pow_nonneg pos.le _)]
    exact mul_le_mul_of_nonneg_left cost (pow_nonneg pos.le _)
  refine ⟨final,?_⟩
  rw [strainSum]
  exact negative_sum start gram balance

#print axioms energy_diagonal_nonneg
#print axioms long_mean_alternative

end CriticalEmbedding.Feedback.PhysicalBand

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Feedback Feedback.PhysicalBand

universe u w
variable {n r : ℕ} {idx : Type w} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

/-- The depth itself fixes the positive gap. The allowance can be
included in the request before the first weight or any later state. -/
def longTaylorMeanEntry (ag : BufferedScalarAtlas idx n M) (r : ℕ) (ε : Pos) : Pos :=
  let depth := (refinement_depth r).choose
  let gap := (blockExponent r/4096)*(depth:ℝ) - 9/8
  let half := (demandValueAllowance ag r ε:ℝ)/2
  ⟨min (demandValueEntry ag r ε:ℝ) (half^(gap⁻¹)),lt_min (demandValueEntry ag r ε).property
    (Real.rpow_pos_of_pos (half_pos (demandValueAllowance ag r ε).property) _)⟩

theorem longTaylorMeanEntry_spec (ag : BufferedScalarAtlas idx n M) (r : ℕ) (ε : Pos)
    {h : ℝ} (positive : 0 < h) (small : h ≤ (longTaylorMeanEntry ag r ε:ℝ)) :
    h ≤ (demandValueEntry ag r ε:ℝ) ∧
    (h^(blockExponent r/4096))^(refinement_depth r).choose ≤
      ((demandValueAllowance ag r ε:ℝ)*h^(9/8:ℝ))/2 := by
  let depth := (refinement_depth r).choose
  let value := (demandValueAllowance ag r ε:ℝ)
  let gap := (blockExponent r/4096)*(depth:ℝ) - 9/8
  have slack : 0 < gap := sub_pos.mpr (refinement_depth r).choose_spec.2
  change h ≤ min (demandValueEntry ag r ε:ℝ) ((value/2)^(gap⁻¹)) at small
  refine ⟨small.trans (min_le_left _ _),?_⟩
  have gain := Real.rpow_le_rpow positive.le (small.trans (min_le_right _ _)) slack.le
  rw [Real.rpow_inv_rpow (half_pos (demandValueAllowance ag r ε).property).le slack.ne'] at gain
  rw [← Real.rpow_mul_natCast positive.le]
  calc
    _ = h^gap * h^(9/8:ℝ) := by
      rw [← Real.rpow_add positive]
      exact congrArg (fun a : ℝ ↦ h^a)
        (sub_add_cancel ((blockExponent r/4096)*(depth:ℝ)) (9/8:ℝ)).symm
    _ ≤ (value/2)*h^(9/8:ℝ) :=
      mul_le_mul_of_nonneg_right gain (Real.rpow_nonneg positive.le _)
    _ = _ := by dsimp only [value]; ring

#print axioms longTaylorMeanEntry
#print axioms longTaylorMeanEntry_spec

variable {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : Pos} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}

/-- The first alternative is a genuine positive demand. In the negative
alternative the direction precedes all candidate bands. The exact
discounted last reading remains available even without the extra gate. -/
theorem PhysicalIterationStandard.long_mean_of_packet_failure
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
    let depth := (refinement_depth r).choose
    let rate := p.amplitude^(blockExponent r/4096)
    ∃ i z v, z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧ v ≠ 0 ∧
      let e := site.chart i
      let L := B*‖v‖^2
      SamePointTaylorSign g Fn σ p.amplitude site.demand e z v L ∧
        (L < quarticPacketComponent e v v site.demand.val z ∨
          (quarticPacketComponent e v v site.demand.val z < -L ∧
           ∀ (T : Fin (depth+1) → SymmetricTensorSection (I:=IM) (M:=M))
             (family : Fin depth → PhysicalBand n M),
             T 0 = site.demand →
             (∀ j : Fin depth, T j.succ = renormalize ((family j).defect site (T j.castSucc)) rate) →
             ∀ (N : ℕ) (d : Pos), Priced site (T (Fin.last depth)) N d 1 →
               let mean := finiteNormalMean Finset.univ (means family (fun j ↦ rate^j.val))
               let normalRead := quarticPacketComponent e v v
                 (linearStrain (I:=IM) site.slope site.G mean.field) z
               let lastRead := rate^depth * quarticPacketComponent e v v (T (Fin.last depth)).val z
               |lastRead| ≤ rate^depth * ‖v‖^2 ∧ normalRead+lastRead < -L ∧
                 (normalRead < -(L/2) ∨ lastRead < -(L/2)) ∧
                 (p.amplitude ≤ (longTaylorMeanEntry ag r ε:ℝ) → normalRead < -(L/2)))) := by
  intro site σ Fn B depth rate
  obtain ⟨i,z,v,inside,live,signed⟩ := PhysicalIterationStandard.same_point_sign_of_packet_failure
    (budget:=budget) (hg:=hg) K fee prices observe smooth hμ hμ₁ std entry β positive fine
    windows ε small slot missing
  refine ⟨i,z,v,inside,live,?_⟩
  intro e L
  refine ⟨signed,?_⟩
  rcases signed.2.2 with short | long
  · exact Or.inl short.1
  have negative : quarticPacketComponent e v v site.demand.val z < -L := long.1
  refine Or.inr ⟨negative,?_⟩
  intro T family first next N d paid mean normalRead lastRead
  have seen : z ∈ site.obs i := ag.native_window_subset_cutoff c s hs i (subset_closure inside)
  have pos : 0 < rate := Real.rpow_pos_of_pos p.positive _
  obtain ⟨cost,both,choice⟩ :=
    long_mean_alternative site rate pos i z v seen negative T family first next N d paid
  refine ⟨cost,both,choice,?_⟩
  intro early
  have discount : rate^depth ≤ B/2 := (longTaylorMeanEntry_spec ag r ε p.positive early).2
  have bound : |lastRead| ≤ L/2 := cost.trans
    ((mul_le_mul_of_nonneg_right discount (sq_nonneg ‖v‖)).trans_eq (by dsimp only [L]; ring))
  exact choice.resolve_right (not_lt_of_ge (abs_le.mp bound).1)

#print axioms PhysicalIterationStandard.long_mean_of_packet_failure

end CriticalEmbedding.Convergence
end
