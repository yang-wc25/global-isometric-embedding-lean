import CriticalEmbedding.Feedback.RecordedPacketWidth
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-!
# A single obstructed weight across the purchase widths

First fix a proposed family and the aggregate movement and comparison
budgets. At one observation, one of its four weights cannot be paid
at any admissible width. For a registered split prefix the first three
weights already have prices at this observation, on their actual
smoothed reference. The obstructed weight must be the proposed fourth.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))

/-- Narrow the weighted derivatives of the very same proposed weight,
with its actual earlier forcing and all original slot witnesses. -/
def QuarticWeightPrices.at_finer_width
    {i : Fin 4} {H : TensorSection (I:=IM) (M:=M)} {W : QuarticWeight n M}
    {F : M → Y} {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ} {t σ h δ w K L : ℝ}
    (paid : QuarticWeightPrices i H W F e z m t σ h δ K L)
    (hh : 0 ≤ h) (pos : 0 < w) (fit : w ≤ δ) (kn : 0 ≤ K) :
    QuarticWeightPrices i H W F e z m t σ h w K L := by
  have jet {j : ℕ} {a b : ℝ} (ha : 0 ≤ a) (bound : δ^j * a ≤ b) : w^j * a ≤ b :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le fit j) ha).trans bound
  have native {f : M → Y} {price : ℝ} (bound : NativePacketBound e z (m+2) δ f price) :
      NativePacketBound e z (m+2) w f price :=
    ⟨bound.1,fun j jt ↦ jet (norm_nonneg _) (bound.2 j jt)⟩
  have grow : δ^(-3*(i.val:ℝ)/2) ≤ w^(-3*(i.val:ℝ)/2) := by
    rw [neg_mul,neg_div,Real.rpow_neg pos.le,Real.rpow_neg (pos.le.trans fit)]
    exact inv_anti₀ (Real.rpow_pos_of_pos pos _)
      (Real.rpow_le_rpow pos.le fit (by positivity))
  refine ⟨paid.meanPrice,paid.packetPrice,paid.errorPrice,native paid.mean,
    fun j ↦ native (paid.packet j),?_,paid.error,?_⟩
  · exact paid.degree.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left grow (Real.rpow_nonneg hh _)) kn)
  intro k hk a d
  obtain ⟨slot⟩ := paid.slot k hk a d
  exact ⟨⟨slot.window,slot.isOpen,slot.mem,slot.carrier,slot.principal,slot.transport,
    slot.nonzero,slot.demodulated,slot.meanFee,slot.transportFee,slot.meanRegular,
    slot.transportRegular,jet (norm_nonneg _) slot.meanBound,
    fun j ↦ jet (norm_nonneg _) (slot.transportBound j),slot.total⟩⟩

variable {idx : Type v} [Fintype idx] {ag : BufferedScalarAtlas idx n M}
  {c : idx → CriticalEmbedding.E n} {s : {x : ℝ // 0 < x}} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}

/-- The two sums are fixed numerical budgets. Choose the observer and
the obstructed weight before varying the purchase exponent. -/
theorem blocked_weight_at_all_widths {b : ℕ → TransferBlock} {σ : ℝ}
    (K fee : Fin 4 → ℝ≥0)
    (speed : 4*((∑ j, K j : ℝ≥0):ℝ) ≤ (b r).velocityPrice)
    (compare : 4*((∑ j, fee j : ℝ≥0):ℝ) +
      2^(b (r+1)).grade*(10*((∑ j, K j : ℝ≥0):ℝ)^2) ≤ (b r).comparisonPrice)
    (missing : ¬ PhysicalQuarticPacketSolve ag c s hs b g Fstar σ r (blockExponent r/8192) p)
    (W : Fin 4 → QuarticWeight n M) :
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let d := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    let pair := smoothedCorrectionPair (b r).grade (p.width*p.amplitude^(b r).ε)
      atlas.part atlas.chart atlas.cutoff p.position d
    let Q := QuarticPacketFamily.ofWeights W
    ∃ i z, z ∈ ag.observationSet c s i ∧ ∃ j : Fin 4,
      ∀ β : ℝ, 2*β ≤ blockExponent r/4096 →
        ¬ Nonempty (QuarticWeightPrices j (Q.forcing pair.2 j) (W j)
          (installedPosition Fstar pair.1 σ) (atlas.chart i) z (b (r+1)).grade
          (Real.sqrt p.amplitude) σ p.amplitude (p.amplitude^(blockExponent r+2*β))
          (∑ a, K a : ℝ≥0) (∑ a, fee a : ℝ≥0)) := by
  intro atlas d pair Q
  obtain ⟨i,z,seen,blocked⟩ := packet_observation_blocked_at_all_widths missing Q
  refine ⟨i,z,seen,?_⟩
  by_contra none
  let w := p.amplitude^(blockExponent r+2*(blockExponent r/8192))
  have pos : 0 < w := Real.rpow_pos_of_pos p.positive _
  have kn : 0 ≤ ((∑ j, K j : ℝ≥0):ℝ) := (∑ j, K j : ℝ≥0).property
  have each (j : Fin 4) : Nonempty (QuarticWeightPrices j (Q.forcing pair.2 j) (W j)
      (installedPosition Fstar pair.1 σ) (atlas.chart i) z (b (r+1)).grade
      (Real.sqrt p.amplitude) σ p.amplitude w (∑ a, K a : ℝ≥0) (∑ a, fee a : ℝ≥0)) := by
    by_contra denied
    apply none
    refine ⟨j,?_⟩
    rintro β fine ⟨paid⟩
    have fit : w ≤ p.amplitude^(blockExponent r+2*β) :=
      Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by linarith only [fine])
    exact denied ⟨paid.at_finer_width p.positive.le pos fit kn⟩
  apply blocked (blockExponent r/8192) (by linarith)
  exact ⟨quarticPacketPrices_of_weightPrices W pair.2 (installedPosition Fstar pair.1 σ)
    (atlas.chart i) z (b r) (b (r+1)).grade (Real.sqrt p.amplitude) σ p.amplitude w
    (∑ a, K a : ℝ≥0) (∑ a, fee a : ℝ≥0) kn speed compare (fun j ↦ (each j).some)⟩

section Split
variable {κ : Type*} [DecidableEq κ]

private theorem paid_split_observation {site : MixedPhysicalSite κ idx n M}
    {j : Fin 4} {H : TensorSection (I:=IM) (M:=M)} {W : QuarticWeight n M}
    {m : ℕ} {cost : ℝ}
    (raw : QuarticComponentSolve site.chart site.obs j H site.reference m
      (Real.sqrt site.amplitude) site.σ site.amplitude site.δ cost cost {W})
    {i : idx} {z : X} (seen : z ∈ site.obs i) (cap : cost ≤ 16) :
    Nonempty (QuarticWeightPrices j H W site.reference (site.chart i) z m
      (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 16 16) := by
  obtain ⟨W',member,paid⟩ := QuarticComponentSolve.exists_weight raw
  have eq : W' = W := member
  subst W'
  exact ⟨(paid i z seen).some.enlarge site.positive.le
    (Real.rpow_nonneg site.positive.le _) cap cap⟩

variable [DecidableEq idx] [T2Space M] [CompactSpace M]
  {J S F C₂ C₃ : Type*} {q : ℕ} [Fintype J] [DecidableEq J] [Fintype C₂] [Fintype C₃]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Test a proposed fourth weight on the actual split prefix. The
second and third stages can have different seed costs. Their actual
outputs determine the next forcing. The aggregate budget is the one
in physicalPacket_of_split_exit, with charges one, five, five, five. -/
theorem blocked_fourth_after_registered_split
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (phase : κ → M → ℝ) (wave : κ → ℝ) (raw : Fin 3 → MixedInverseRates)
    (cost₂ cost₃ : NativeGridSeedCosts)
    (budget : 4*(16:ℝ) ≤ (blocks.block r).velocityPrice ∧
      4*16+(2:ℝ)^(blocks.block (r+1)).grade*(10*16^2) ≤ (blocks.block r).comparisonPrice)
    (missing : ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r
      (blockExponent r/8192) p) :
    let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let m := (blocks.block (r+1)).grade
    let live := site.withMaterialPhases phase wave
    ∀ (primary : PrimaryFeedbackComponents live m 1 1)
      (second : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost₂
        primary.selected primary.selected primary.selected 0 C₂)
      (third : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost₃
        primary.selected second.output primary.selected 1 C₃)
      (last : QuarticWeight n M),
      ∃ i z, z ∈ live.obs i ∧ ∀ β : ℝ, 2*β ≤ blockExponent r/4096 →
        ¬ Nonempty (QuarticWeightPrices 3
          (quarticFourthForcing primary.selected.weight second.output.weight third.output.weight)
          last live.reference (live.chart i) z m (Real.sqrt live.amplitude) live.σ live.amplitude
          (live.amplitude^(blockExponent r+2*β)) 16 16) := by
  intro site m live primary second third last
  let tariff : Fin 4 → ℝ≥0 := ![1,5,5,5]
  have amount : ((∑ j, tariff j : ℝ≥0):ℝ) = 16 := by
    rw [Fin.sum_univ_four]
    norm_num [tariff]
  let W := ![primary.selected.weight,second.output.weight,third.output.weight,last]
  obtain ⟨i,z,seen,j,denied⟩ := blocked_weight_at_all_widths
    (b:=blocks.block) (r:=r) tariff tariff
    (by rw [amount]; exact budget.1) (by rw [amount]; exact budget.2) missing W
  refine ⟨i,z,seen,?_⟩
  rw [amount] at denied
  fin_cases j
  · exact False.elim ((denied sampling.β sampling.fine_width)
      (paid_split_observation (site:=live) (i:=i) (z:=z) primary.componentSolve seen (by norm_num)))
  · exact False.elim ((denied sampling.β sampling.fine_width)
      (paid_split_observation (site:=live) (i:=i) (z:=z) second.solve seen (by norm_num)))
  · exact False.elim ((denied sampling.β sampling.fine_width)
      (paid_split_observation (site:=live) (i:=i) (z:=z) third.solve seen (by norm_num)))
  exact denied

end Split

#print axioms QuarticWeightPrices.at_finer_width
#print axioms blocked_weight_at_all_widths
#print axioms blocked_fourth_after_registered_split

end CriticalEmbedding.Convergence
end
