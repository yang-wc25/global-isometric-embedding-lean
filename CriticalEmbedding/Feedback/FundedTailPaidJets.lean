import CriticalEmbedding.Feedback.FundedTailPurchase

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedTailPaidJets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M idx κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E n) M] [Fintype idx] [DecidableEq κ]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "Pos" => {v : ℝ // 0 < v}

variable {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → X} {s : Pos} {g : Reference.Draft.Metric n M} {F : M → Y}
  {μ L α guard : ℝ} {r Q : ℕ} {u t : Pos}
  {hg : 0 < guard} {hs : (s:ℝ) ≤ 1} {price σ ε K d : ℝ} {p : State}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U Z : Set X} {f : X → V}

/-- The purchase may include other charges. Only the actual jet cost
has to fit inside the posted bill. The first width gain pays that bill
and each derivative beyond the first retains a further width gain. -/
theorem FundedTailPaid.jet_gain
    (paid : FundedTailPaid ag blocks r Q c s F L hg u t price σ ε)
    (std : PhysicalIterationStandard ag c s hs blocks.block g F ((s:ℝ)*μ) r p)
    (exp : (blocks.block r).ε = blockExponent r/2048)
    (small : p.amplitude ≤ (u:ℝ)) (σ₀ : 0 ≤ σ) (σmargin : σ ≤ physicalFeedbackMargin r)
    (cost : K ≤ |price|) (jet : ForcingJet Q (fundedTailWidth p (blocks.block r)) U Z f K)
    (hd : 0 ≤ d) (band : d ≤ Real.sqrt (p.amplitude^(blockExponent r)))
    (k : ℕ) (hk : 1 ≤ k) (kn : k ≤ Q) (x : X) (hx : x ∈ Z) :
    d^k * ‖iteratedFDeriv ℝ k f x‖ <
      (p.amplitude^(physicalFeedbackMargin r))^(k-1) * ε := by
  let b := fundedTailWidth p (blocks.block r)
  let R := p.amplitude^(physicalFeedbackMargin r)
  have rp : 0 < R := Real.rpow_pos_of_pos p.positive _
  have ratio : d/(b:ℝ) ≤ R :=
    (div_le_div_of_nonneg_right band b.property.le).trans
      (std.funded_tail_width (blocks:=blocks) exp).2
  have cap : R ≤ (u:ℝ)^σ :=
    (Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le σmargin).trans
      (Real.rpow_le_rpow p.positive.le small σ₀)
  have first : R*K < ε :=
    (mul_le_mul cap cost jet.budget.2.1 (Real.rpow_nonneg u.property.le _)).trans_lt paid.1
  calc
    _ = (d/(b:ℝ))^k * ((b:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖) := by
      rw [div_pow]; field_simp [b.property.ne'] <;> ring
    _ ≤ R^k * K :=
      mul_le_mul (pow_le_pow_left₀ (div_nonneg hd b.property.le) ratio k)
        (jet.budget.2.2 k kn x hx)
        (mul_nonneg (pow_nonneg b.property.le _) (norm_nonneg _)) (pow_nonneg rp.le k)
    _ = R^(k-1) * (R*K) := by rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hk]
    _ < _ := mul_lt_mul_of_pos_left first (pow_pos rp _)

/-- Strict uniform estimate for all paid positive orders and for
every observation band no wider than the coarse one. -/
theorem FundedTailPaid.jet
    (paid : FundedTailPaid ag blocks r Q c s F L hg u t price σ ε)
    (std : PhysicalIterationStandard ag c s hs blocks.block g F ((s:ℝ)*μ) r p)
    (exp : (blocks.block r).ε = blockExponent r/2048)
    (small : p.amplitude ≤ (u:ℝ)) (σ₀ : 0 ≤ σ) (σmargin : σ ≤ physicalFeedbackMargin r)
    (cost : K ≤ |price|) (jet : ForcingJet Q (fundedTailWidth p (blocks.block r)) U Z f K)
    (hd : 0 ≤ d) (band : d ≤ Real.sqrt (p.amplitude^(blockExponent r)))
    (k : ℕ) (hk : 1 ≤ k) (kn : k ≤ Q) (x : X) (hx : x ∈ Z) :
    d^k * ‖iteratedFDeriv ℝ k f x‖ < ε := by
  have ep : 0 ≤ ε :=
    (mul_nonneg (Real.rpow_nonneg u.property.le σ) (abs_nonneg price)).trans paid.1.le
  refine (paid.jet_gain std exp small σ₀ σmargin cost jet hd band k hk kn x hx).trans_le ?_
  exact mul_le_of_le_one_left ep (pow_le_one₀ (Real.rpow_nonneg p.positive.le _)
    (Real.rpow_le_one p.positive.le p.small.le (physicalFeedbackMargin_pos r).le))

#print axioms FundedTailPaid.jet_gain
#print axioms FundedTailPaid.jet
end FundedTailPaidJets
end CriticalEmbedding.Convergence
end
