import CriticalEmbedding.Feedback.OwnerGram
import CriticalEmbedding.Feedback.OwnerPullback
import CriticalEmbedding.Feedback.LayerOccupancy

/-! From local Hermite data to an intrinsic bound on the new physical
tensor. The chart of each atom is fixed before any observation. -/

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000


namespace PhysicalBand
variable {m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
local notation "Site" => MixedPhysicalSite Key idx n M


local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096


variable [T2Space M] [CompactSpace M]
local notation "Raw" => TensorSection (I:=IM) (M:=M)


open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers
variable [BoundarylessManifold 𝓘(ℝ,E n) M] {stage ℓ : ℕ}

theorem owner_defect_of_columns (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000)
    (J : ℕ) (K : ℝ)
    (site : Site) (T : Tensor) (A : PhysicalBand n M)
    (W U : QuarticWeight n M) (j : Fin A.count → Fin W.count) (l : Fin A.count → Fin U.count)
    (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (j i)))
    (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField (l i)))
    (mass : Fin A.count → ℝ) (nn : ∀ i, 0 ≤ mass i)
    (owner : Fin A.count → idx) (S : Fin A.count → Set M)
    (closed : ∀ i, IsClosed (S i)) (inside : ∀ i, S i ⊆ site.window (owner i))
    (old : ∀ i, tsupport (W.realField (j i)) ⊆ S i ∧ tsupport (W.imagField (j i)) ⊆ S i)
    (live : ∀ i, tsupport (U.realField (l i)) ⊆ S i ∧ tsupport (U.imagField (l i)) ⊆ S i)
    (d : Pos) (short : (d:ℝ) ≤ 1) (B C : ℝ) (bn : 0 ≤ B) :
    let h := site.amplitude
    let r := h^(3*blockExponent stage/8192)
    let H := visitOrderMass J K
    let charge := B * (forcingTransitionPrice (site.transition J) J * H)
    let before := A.measured W j sw mass
    let after := A.measured U l su mass
    (∀ x, (∑ i : Fin A.count with x ∈ S i, |mass i|) ≤ B*h^(-(n:ℝ)*par.β)) →
    (∀ i, let e := site.chart (owner i)
          ForcingJet J d e.target (e '' S i)
            (chartTensorField e (gramChange (W:=W) (U:=U) (j i) (l i)))
            (H * h^incomingExponent par)) →
    Priced site (before.defect site T) J d (C*r) →
    Priced site (after.defect site T) J d ((C+charge)*r) := by
  intro h r H charge before after occupancy input entry a
  let changeAt := fun i => gramChange (W:=W) (U:=U) (j i) (l i)
  have maximal (b : idx) : site.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have chart (i : Fin A.count) (b : idx) :=
    gram_change_chart (j i) (l i) (sw i) (su i) (site.chart b) (maximal b)
      (S i) (closed i) (old i) (live i)
  have hp : 0 < h := site.positive
  have hn : 0 ≤ H := by unfold H visitOrderMass visitGramPrice; positivity
  let F := forcingTransitionPrice (site.transition J) J
  have fn : 0 ≤ F := transport_price_nn site _
  have billed := observer_sum site owner changeAt S inside mass (N:=J) short
    (mul_nonneg hn (Real.rpow_nonneg hp.le (incomingExponent par)))
    (mul_nonneg bn (Real.rpow_nonneg hp.le (-(n:ℝ)*par.β)))
    (fun i b => (chart i b).1) (fun i b => (chart i b).2) input occupancy a
  have upper : B*h^(-(n:ℝ)*par.β) * (F*(H*h^incomingExponent par)) ≤ charge*r := by
    have n0 := mul_nonneg bn (mul_nonneg fn hn)
    calc
      _ = B*(F*H)*(h^incomingExponent par * h^(-(n:ℝ)*par.β)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hp]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hp site.small (visit_sum_margin par smallAngle)) n0
  have seen := billed.increase upper
  have sub : site.obs a ⊆ (site.chart a).target :=
    fun _ hx => nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hx
  have changeEq (x : X) (i : Fin A.count) :
      chartTensorField (site.chart a) (changeAt i) x =
      bandGram U (l i) (site.chart a) x - bandGram W (j i) (site.chart a) x :=
    congrFun (gram_change_formula (W:=W) (U:=U) (j i) (l i) (site.chart a)) x
  unfold after
  rw [measured_difference A site T W U j l sw su mass nn (site.chart a),add_mul]
  simp only [changeEq] at seen
  exact ForcingJet.sub (site.chart a).open_target sub (entry a) seen

#print axioms owner_defect_of_columns

theorem owner_defect (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000)
    (J : ℕ) (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial P freq : ℝ) (start : 0 ≤ initial) (np : 0 ≤ P) (fq : 0 ≤ freq)
    (site : Site) (T : Tensor) (A : PhysicalBand n M)
    (W U : QuarticWeight n M) (j : Fin A.count → Fin W.count) (l : Fin A.count → Fin U.count)
    (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (j i)))
    (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField (l i)))
    (mass : Fin A.count → ℝ) (nn : ∀ i, 0 ≤ mass i)
    (owner : Fin A.count → idx) (S : Fin A.count → Set M)
    (closed : ∀ i, IsClosed (S i)) (inside : ∀ i, S i ⊆ site.window (owner i))
    (old : ∀ i, tsupport (W.realField (j i)) ⊆ S i ∧ tsupport (W.imagField (j i)) ⊆ S i)
    (live : ∀ i, tsupport (U.realField (l i)) ⊆ S i ∧ tsupport (U.imagField (l i)) ⊆ S i)
    (d : Pos) (short : (d:ℝ) ≤ 1) (B C : ℝ) (bn : 0 ≤ B) :
    let h := site.amplitude
    let r := h^(3*blockExponent stage/8192)
    let K := unweightedVisitPrice par J fee solution initial P freq
    let H := visitOrderMass J K
    let charge := B * (forcingTransitionPrice (site.transition J) J * H)
    let before := A.measured W j sw mass
    let after := A.measured U l su mass
    (∀ x, (∑ i : Fin A.count with x ∈ S i, |mass i|) ≤ B*h^(-(n:ℝ)*par.β)) →
    (∀ i, VisitRows (W:=W) (U:=U) par J fee solution initial P freq h d (site.chart (owner i))
      (j i) (l i) (S i)) →
    Priced site (before.defect site T) J d (C*r) →
    Priced site (after.defect site T) J d ((C+charge)*r) := by
  intro h r K H charge before after occupancy rows entry
  refine owner_defect_of_columns par smallAngle J K site T A W U j l sw su mass nn owner S closed
    inside old live d short B C bn occupancy ?_ entry
  intro i
  have maximal (b : idx) : site.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  exact priced_owner_column par smallAngle J fee solution nf ns initial P freq start np fq
    site.positive site.small d short (site.chart (owner i)) (maximal _) (j i) (l i)
    (sw i) (su i) (S i) (closed i) ((inside i).trans (site.inside _))
    (old i) (live i) (rows i)

#print axioms owner_defect

end PhysicalBand
end CriticalEmbedding.Feedback
