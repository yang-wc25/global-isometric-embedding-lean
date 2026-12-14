import CriticalEmbedding.Feedback.LayerEnvelopes
import CriticalEmbedding.Feedback.HistoryFineFlight
import CriticalEmbedding.Feedback.SlowVisits

/-! # The slow pair of the actual retained Hermite visits

At the requested velocity order, use the same normal profiles, mask
sequence and assigned fields. The initial pair and the complete sum
have one common price. Their difference uses the tail gain only.
-/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary CriticalEmbedding.Feedback

variable {n r : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

@[reducible] private local instance historyChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance historyChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

variable {M ι₀ κ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E n) M] [T2Space M] [CompactSpace M]
  [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k ℓ : ℕ}

/-- All numeric inputs are independent of the point and the state. The
input order for a velocity of order J is J+1 on the profiles and J+2
on the normal geometry. -/
theorem history_visit_envelope
    (par : PhysicalFeedbackParameters n r) (smallAngle : par.η < blockExponent r/400000)
    (J order need : ℕ) (ord : J+1+1 ≤ order)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (cG G₀ row inverse freq right : ℝ) (cg : 0 < cG) (hg : 0 ≤ G₀)
    (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ)
    (nf : ∀ p, 0 ≤ fee p) (ns : ∀ p, 0 ≤ solution p) (start : 0 ≤ initial)
    (grade : ℕ → ℕ) (hi : ∀ p, J+1 ≤ grade p) (low : ∀ p, grade p ≤ need) :
    let Cχ := (history_fine_masks n ℓ need).choose
    let P := registeredFineSlowLiftPrice stress k (J+1) cG G₀ Cχ freq right row inverse
    let base := revisitBase par fee solution initial P
    ∀ (site : MixedPhysicalSite κ ι₀ n M) (i : ι₀)
      (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (met : S ≃L[ℝ] StrongDual ℝ S) (Z O : Set X) (τ : ℝ)
      (z : X) (w : Pos) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X),
    let h := site.amplitude
    let ob := site.chart i
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let d := registeredPrimaryWidth w
    let χ := historyFineMask ℓ z w (h^par.β)
    let carrier := doubleVisitPhase d z ξ
    let vals := registeredFineValues fee h par.η (7*(blockExponent r/5120)) initial
    N.stress = stress → N.metric z = met → IsOpen O → z ∈ O → O ⊆ Z → Z ⊆ N.domain →
    (d:ℝ) ≤ 1 → (d:ℝ) ≤ 2*τ → ‖ξ‖ ≤ freq → ‖β‖ ≤ right →
    PurchasedNormalRowBounds N met order Z τ row inverse →
    ∀ {R₀ R_B F₀ E₀ : ℝ},
    PhysicalSourceRowGeometry N.stress site.slope (site.G ∘ (ob.symm : X → M))
      N.frame str O O d 1 order cG G₀ R₀ R_B F₀ E₀ →
    ∀ (A D₁ : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X)),
    (∀ p : Fin (ℓ+1), ∀ j ≤ grade p.val, RegisteredProfileCosts (grade p.val) j
      (A p.val) (D₁ p.val) (a p.val) (b p.val)
      (solution p*h^(-par.η)*((d:ℝ)^3*vals p.val))) →
    ∀ (U V : Unit → ℕ → M → Y),
    (∀ j, ∀ p : Fin (ℓ+1),
      RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob O (χ p.val)
        (ordinaryReturnCovectors z d β carrier (A p.val) (D₁ p.val) (a p.val) (b p.val))
        carrier 0 0 (U j p.val) (V j p.val)) →
    let F := fun p => (1:ℝ) • ∑ j, U j p
    let H := fun p => (1:ℝ) • ∑ j, V j p
    let u := ∑ p ∈ Finset.range (ℓ+1), F p
    let v := ∑ p ∈ Finset.range (ℓ+1), H p
    let cost := base*h^(-par.η)
    0 ≤ base ∧
    SlowPair J d z ξ O (u ∘ (ob.symm : X → M)) (v ∘ (ob.symm : X → M)) cost ∧
    SlowPair J d z ξ O (F 0 ∘ (ob.symm : X → M)) (H 0 ∘ (ob.symm : X → M)) cost ∧
    ∀ x ∈ O,
      ‖u (ob.symm x) - F 0 (ob.symm x)‖ ≤ (d:ℝ)^2*(2*base*h^(blockExponent r/1024)) ∧
      ‖v (ob.symm x) - H 0 (ob.symm x)‖ ≤ (d:ℝ)^2*(2*base*h^(blockExponent r/1024)) := by
  intro Cχ P base site i N met Z O τ z w ξ β h ob G str d χ carrier vals tensor metric
    op hit room inside short within hf hb rows R₀ R_B F₀ E₀ geo A D₁ a b profiles U V
    saved F H u v cost
  have hp : 0 < h := site.positive
  have unit : h ≤ 1 := site.small
  have np : 0 ≤ P := abs_nonneg _
  have positive := Real.rpow_pos_of_pos hp par.β
  have small := Real.rpow_le_one hp.le unit par.beta_pos.le
  obtain ⟨_,_,_,_,jets,_⟩ :=
    (history_fine_masks n ℓ need).choose_spec.2 grade low z w _ positive small
  let bill := revisitBill par fee solution h initial
  obtain ⟨bn,_,total,_⟩ :=
    registered_fine_tail_sharp par smallAngle fee solution nf ns h initial hp unit start
  have each (p : Fin (ℓ+1)) : SlowPair J d z ξ O (F p.val ∘ (ob.symm : X → M))
      (H p.val ∘ (ob.symm : X → M)) (P*bill p) := by
    have few (x : X) (_ : x ∈ O) :
        (Finset.univ.filter fun _ : Unit => x ∈ tsupport (χ p.val)).card ≤ 1 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_unique)
    have paid := layer_slow_envelopes (J:=J) (site:=site) (o:=i) (h₀:=h) (η:=par.η)
      (d₀:=d) (freq:=freq) (Bβ:=right) (Cχ:=Cχ) (ord:=order) (mesh:=d)
      N stress met z (inside (room hit)) tensor metric geo op Subset.rfl Subset.rfl
      (room.trans inside) room ord le_rfl le_rfl short within cg hg rows β ξ hb hf
      (fun _ : Unit => A) (fun _ => D₁) (fun _ => a) (fun _ => b) (fun _ => χ)
      grade solution vals p (hi _) (fun _ => jets p.val O) (fun _ => profiles p)
      (fun j => U j p.val) (fun j => V j p.val) 1 1 (by norm_num) few (bn p) (fun j => saved j p)
    simpa only [Nat.cast_one,one_mul] using! paid
  obtain ⟨nonneg,final,tail⟩ := slow_visits (J:=J) par smallAngle fee solution nf ns
    initial P start np hp unit ob F H d z ξ op each
  refine ⟨nonneg,final,(each 0).increase ?_,tail⟩
  have first : bill 0 ≤ ∑ p, bill p :=
    Finset.single_le_sum (f:=bill) (fun p _ => bn p) (Finset.mem_univ _)
  unfold cost base revisitBase
  dsimp only
  rw [mul_assoc P]
  exact mul_le_mul_of_nonneg_left (first.trans total) np

#print axioms history_visit_envelope

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
