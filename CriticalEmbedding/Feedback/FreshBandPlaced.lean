import CriticalEmbedding.Feedback.FreshBandMotion
import CriticalEmbedding.Feedback.PhysicalPlacedHermite

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


local notation "Pos₀" => {v : ℝ // 0 < v}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)



open CriticalEmbedding.Endpoint.SpatialGaussianFamily CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch08 CriticalEmbedding.NewBatch06

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k ℓ ord : ℕ}

abbrev BroadTrace (n : ℕ) :=
  (Fin 2 → StrongDual ℝ (CriticalEmbedding.E n)) →
    (ℕ → SchwartzMap (CriticalEmbedding.E n) ℂ) → (ℕ → SchwartzMap (CriticalEmbedding.E n) ℂ) →
    (ℕ → SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n))) →
    (ℕ → SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n))) → Prop

/-- Retain the prices for the actual returned trajectory.  They occur on
the same side of the existential as the original trace in the menu. -/
def broadChargedTrace (par : PhysicalFeedbackParameters n stage) (h : ℝ)
    (d : Pos₀) (mk : PolynomialMark (Fin 1) n (criticalDim n))
    (freq right : ℝ) (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ)
    (grade : ℕ → ℕ) (trace : BroadTrace n) : BroadTrace n :=
  fun β A B a b =>
    let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
    trace β A B a b ∧ ‖mk.frequency‖ ≤ freq ∧ ‖β‖ ≤ right ∧
      ∀ p : Fin (ℓ+1), ∀ j ≤ grade p.val,
        RegisteredProfileCosts (grade p.val) j (A p.val) (B p.val) (a p.val) (b p.val)
          (solution p*h^(-par.η)*(((registeredPrimaryWidth d:ℝ))^3*vals p.val))

/-- Strengthen the original menu line without changing a profile, the
discrete label, the physical field or its target. -/
theorem broad_charge_before_placement
    (par : PhysicalFeedbackParameters n stage) (h : ℝ) (d : Pos₀)
    (mk : PolynomialMark (Fin 1) n (criticalDim n))
    (freq right : ℝ) (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ)
    (grade : ℕ → ℕ) (trace : BroadTrace n)
    (β : Fin 2 → StrongDual ℝ X₀)
    (tuple : ‖(mk.frequency,(mk.damping,(mk.chirp,(mk.realCoeff 0,mk.imagCoeff 0))))‖ ≤ freq)
    (rb : ‖β‖ ≤ right) :
    let d₀ := registeredPrimaryWidth d
    let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
    ∀ (A B : ℕ → SchwartzMap X₀ ℂ) (a b : ℕ → SchwartzMap X₀ (StrongDual ℝ X₀)),
      trace β A B a b →
      (∀ p : Fin (ℓ+1), ∀ j ≤ grade p.val,
        RegisteredProfileCosts (grade p.val) j (A p.val) (B p.val) (a p.val) (b p.val)
          (solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val))) →
      broadChargedTrace par h d mk freq right fee solution initial grade trace β A B a b := by
  intro d₀ vals A B a b ok paid
  exact ⟨ok,(norm_fst_le _).trans tuple,rb,paid⟩

#print axioms broad_charge_before_placement

/-- The original registered placement supplies exactly the functions
appearing in both sides of the measured band.  Forgetting the trace and
choosing profiles after the fact would not prove this estimate. -/
theorem broad_placed_motion (par : PhysicalFeedbackParameters n stage)
    (fee solution : Fin (ℓ+1) → ℝ)
    (nf : ∀ p, 0 ≤ fee p) (ns : ∀ p, 0 ≤ solution p)
    (initial freq right : ℝ) (start : 0 ≤ initial)
    (site : Site₀) (i : idx) (layer : PhysicalBand n M) (pt : Fin layer.count)
    (g need : ℕ) (grade : ℕ → ℕ)
    (lo : ∀ p, g+1 ≤ grade p) (hi : ∀ p, grade p ≤ need)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X₀) (hc : c ∈ N.domain) (tensor : N.stress = j) (metric : N.metric c = met)
    {O : Set X₀} (op : IsOpen O) (dom : O ⊆ N.domain)
    {v Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice : ℝ}
    (geo : PhysicalSourceRowGeometry N.stress site.slope (site.G ∘ ((site.chart i).symm : X₀ → M))
      N.frame (fun _ : X₀ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))
      O O v Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : g+1+1 ≤ ord) (fit : v ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N met ord N.domain τ B₁ invoice)
    (d : Pos₀) (narrow : (registeredPrimaryWidth d:ℝ) ≤ v)
    (small : (registeredPrimaryWidth d:ℝ) ≤ 1) (thin : site.δ ≤ (registeredPrimaryWidth d:ℝ)^2)
    (mass : ℝ) (body : Set M)
    (win : body ⊆ site.window i)
    (whereAt : ∀ p ∈ body,site.chart i p ∈ O)
    (rr : tsupport (layer.primary.realPosition pt) ⊆ body)
    (ii : tsupport (layer.primary.imagPosition pt) ⊆ body)
    (mk : PolynomialMark (Fin 1) n (criticalDim n))
    (trace : BroadTrace n) (f f' : M → Y₀)
    (re : layer.primary.realPosition pt = Real.sqrt mass • f)
    (im : layer.primary.imagPosition pt = Real.sqrt mass • f') :
    let d₀ := registeredPrimaryWidth d
    let Cχ := (history_fine_masks n ℓ need).choose
    let P := registeredFineSlowLiftPrice j k (g+1) cG G₀ Cχ freq right B₁ invoice
    let h := site.amplitude
    let unit := registeredFineValues fee 1 par.η (7*(blockExponent stage/5120)) initial
    let base := ∑ p, solution p*unit p.val
    let cost := packetTransitionPrice (site.transition (g-2)) g *
      (broadHarmonicCost (g+1) freq * (P*base))
    ∀ actual : BroadTrace n,
      (∀ β A B a b, actual β A B a b →
        broadChargedTrace par h d mk freq right fee solution initial grade trace β A B a b) →
    PlacedReturn (site:=site) (i:=i) N ℓ (h^par.β) O c d mk actual f f' →
    ∀ b z, z ∈ site.obs b →
      let value := if (site.chart b).symm z ∈ body then Real.sqrt mass * (cost*h^(-par.η)) else 0
      NativePacketBound (site.chart b) z g site.δ (layer.primary.realPosition pt) value ∧
      NativePacketBound (site.chart b) z g site.δ (layer.primary.imagPosition pt) value := by
  intro d₀ Cχ P h unit base cost actual prices placed
  obtain ⟨β,A,B,a,b,record,_,_,_,_,U,V,left,rightEq,pieces⟩ := placed
  obtain ⟨_,hf,rb,profiles⟩ := prices β A B a b record
  let ρ := h^par.β
  let χ := historyFineMask ℓ c d ρ
  have rp : 0 < ρ := Real.rpow_pos_of_pos site.positive _
  have ru : ρ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have masks := ((history_fine_masks n ℓ need).choose_spec.2 grade hi c d ρ rp ru).2.2.2.2.1
  refine broad_visit_motion par fee solution nf ns initial P freq start (abs_nonneg _)
    site i layer pt g d₀ small thin op c mk.frequency hf mass body win whereAt rr ii U V
    (by rw [re,left]) (by rw [im,rightEq]) ?_
  intro p
  exact registered_fine_slow_fields (J:=g+1) (site:=site) (o:=i) (h₀:=h) (η:=par.η)
    (d₀:=d₀) (mesh:=d₀) (Bβ:=right) (Cχ:=Cχ) (freq:=freq) (ord:=ord)
    N j met c hc tensor metric geo op Subset.rfl Subset.rfl dom dom order le_rfl narrow
    small fit cg hg rows β mk.frequency rb hf A B a b χ grade solution
    (registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial)
    p (lo p.val) (masks p.val O) (profiles p) (U () p.val) (V () p.val)
    (pieces () p).2.2.2.2

#print axioms broad_placed_motion
end CriticalEmbedding.Feedback.PhysicalBand
end
