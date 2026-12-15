import CriticalEmbedding.Feedback.FourthExitOrders
import CriticalEmbedding.Feedback.FourthSecondaryModes

/-! The clock carried by the same physical packet on entering the fourth chamber. -/

noncomputable section
namespace CriticalEmbedding.Convergence
open Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff

/-- The exit width changes only the observer. The material amplitude is
still the one at which the first two corrections were bought. -/
def MixedPhysicalSite.fourthExit {n : ℕ} {κ «ι» M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] (site : MixedPhysicalSite κ «ι» n M)
    (stage : ℕ) : MixedPhysicalSite κ «ι» n M :=
  { site with
    exponent := blockExponent stage + 2*fourthExitSlope stage
    exponent_nonneg := by linarith only [blockExponent_pos stage,(fourthExitSlope_spec stage).1]
    exponent_small := by linarith only [blockExponent_le stage,(fourthExitSlope_spec stage).2] }


open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

private theorem fourth_weight_width {x y fee : ℝ} (hx : 0 ≤ x) (xy : x ≤ y)
    (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (buy : y^k*a ≤ fee) : x^k*a ≤ fee :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx xy k) ha).trans buy

private theorem fourth_weight_degree {x y : ℝ} (hx : 0 < x) (xy : x ≤ y) (k : ℕ) :
    y^(-3*(k:ℝ)/2) ≤ x^(-3*(k:ℝ)/2) := by
  rw [neg_mul,neg_div,Real.rpow_neg hx.le,Real.rpow_neg (hx.le.trans xy)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le xy (by positivity))

section
variable {M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => TensorSection (I:=IM) (M:=M)
/-- Keep every actual carrier, changing only the price of the derivative
width. This can be done separately for each of the old paid stages. -/
def QuarticWeightPrices.atNarrowerWidth {i : Fin 4} {H : Tensor} {W : QuarticWeight n M}
    {F : M → Y} {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {t σ h x y K L : ℝ} (P : QuarticWeightPrices i H W F e z m t σ h y K L)
    (hp : 0 < h) (xp : 0 < x) (xy : x ≤ y) (kn : 0 ≤ K) :
    QuarticWeightPrices i H W F e z m t σ h x K L := by
  have narrow {f : M → Y} {B : ℝ} (old : NativePacketBound e z (m+2) y f B) :
      NativePacketBound e z (m+2) x f B :=
    ⟨old.1,fun k hk ↦ fourth_weight_width xp.le xy k (norm_nonneg _) (old.2 k hk)⟩
  refine ⟨P.meanPrice,P.packetPrice,P.errorPrice,narrow P.mean,fun i ↦ narrow (P.packet i),
    P.degree.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (fourth_weight_degree xp xy i.val) (Real.rpow_nonneg hp.le _)) kn),P.error,?_⟩
  intro k hk a b
  obtain ⟨q⟩ := P.slot k hk a b
  exact ⟨⟨q.window,q.isOpen,q.mem,q.carrier,q.principal,q.transport,q.nonzero,q.demodulated,
    q.meanFee,q.transportFee,q.meanRegular,q.transportRegular,
    fourth_weight_width xp.le xy k (norm_nonneg _) q.meanBound,
    fun j ↦ fourth_weight_width xp.le xy k (norm_nonneg _) (q.transportBound j),q.total⟩⟩
end

end CriticalEmbedding.Convergence

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open scoped ContDiff Topology BigOperators NNReal Classical
set_option maxHeartbeats 2800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

/-- The outgoing site changes only the observer. Its clock is the actual
square of the fresh primary width, even after re-applying fourthExit. -/
theorem selected_exit_width (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (width : site.exponent = blockExponent stage + 2*par.β) (g : ℕ) :
    let base := site.fourthExit stage
    let d := Real.sqrt (site.amplitude^(blockExponent stage + 2*fourthExitSlope stage))
    base.fourthExit stage = base ∧ base.δ = d^2 ∧ base.δ ≤ site.δ ∧
      (max 1 (base.δ/d^2))^g = 1 := by
  intro base d
  have exactWidth : base.δ = d^2 := (Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)).symm
  have hp : 0 < base.δ := Real.rpow_pos_of_pos site.positive _
  refine ⟨rfl,exactWidth,?_,?_⟩
  · change site.amplitude ^ (blockExponent stage + 2*fourthExitSlope stage) ≤ site.amplitude^site.exponent
    rw [width]
    exact fourthExitSlope_width par site.positive site.small
  · rw [←exactWidth,div_self hp.ne',max_self,one_pow]

/-- Exactly the last continuation of the registered terminal solve, once
its mode lists have been chosen. W and C are bought on the fine square;
only U,V,Z are repriced, on unchanged fields and unchanged supports. -/
theorem selected_exit_receiver (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (width : site.exponent = blockExponent stage + 2*par.β)
    (m : ℕ) (U V Z W C Y₄ : Weight) :
    let baseSite := site.fourthExit stage
    let base := baseSite.fourthExit stage
    let d := Real.sqrt (site.amplitude^(blockExponent stage + 2*fourthExitSlope stage))
    let V' := V.appendModes W
    let Z' := Z.appendModes C
    (∀ (block : TransferBlock) (K : ℝ), 5 ≤ K →
    (4*K ≤ block.velocityPrice ∧ 4*K + 2^m*(10*K^2) ≤ block.comparisonPrice) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 0 0 U.weight
      baseSite.reference (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ
        baseSite.amplitude baseSite.δ 1 1)) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 1
      (quarticSecondForcing baseSite.demand U.weight) V.weight baseSite.reference
      (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ baseSite.amplitude baseSite.δ 5 5)) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 2
      (quarticThirdForcing U.weight V.weight) Z.weight baseSite.reference
      (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ baseSite.amplitude baseSite.δ 5 5)) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      baseSite.reference (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ
        baseSite.amplitude base.δ (K-5) (K-5))) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 2
      (quarticThirdForcing U.weight W.weight) C.weight baseSite.reference
      (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ baseSite.amplitude base.δ (K-5) (K-5))) →
    let ws : Fin 4 → QuarticWeight n M := ![U.weight,V'.weight,Z'.weight,Y₄.weight]
    ∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws)
      baseSite.demand baseSite.reference (baseSite.chart b) z block m (Real.sqrt baseSite.amplitude)
      baseSite.σ baseSite.amplitude base.δ)) →
    ∀ (block : TransferBlock) (K : ℝ), 5 ≤ K →
    (4*K ≤ block.velocityPrice ∧ 4*K + 2^m*(10*K^2) ≤ block.comparisonPrice) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 U.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ
        site.amplitude site.δ 1 1)) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 1
      (quarticSecondForcing site.demand U.weight) V.weight site.reference
      (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5)) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2
      (quarticThirdForcing U.weight V.weight) Z.weight site.reference
      (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5)) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ
        site.amplitude (d^2) (K-5) (K-5))) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2
      (quarticThirdForcing U.weight W.weight) C.weight site.reference
      (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude (d^2) (K-5) (K-5))) →
    let ws : Fin 4 → QuarticWeight n M := ![U.weight,V'.weight,Z'.weight,Y₄.weight]
    ∀ b z, z ∈ site.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws)
      site.demand site.reference (site.chart b) z block m (Real.sqrt site.amplitude)
      site.σ site.amplitude (d^2)) := by
  intro baseSite base d V' Z' read₀ block K enough budget p₁ p₂ p₃ pW pC
  have clocks := selected_exit_width site par width m
  have fit : baseSite.δ ≤ site.δ := clocks.2.2.1
  have hp : 0 < baseSite.δ := Real.rpow_pos_of_pos site.positive _
  have same : base.δ = d^2 := clocks.2.1
  rw [←same] at pW pC ⊢
  exact read₀ block K enough budget
    (fun b x hx ↦ ⟨(p₁ b x hx).some.atNarrowerWidth site.positive hp fit (by norm_num)⟩)
    (fun b x hx ↦ ⟨(p₂ b x hx).some.atNarrowerWidth site.positive hp fit (by norm_num)⟩)
    (fun b x hx ↦ ⟨(p₃ b x hx).some.atNarrowerWidth site.positive hp fit (by norm_num)⟩)
    pW pC

#print axioms selected_exit_width
#print axioms selected_exit_receiver

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
