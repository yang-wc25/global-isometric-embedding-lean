import CriticalEmbedding.Feedback.HistoryVisitEnvelope
import CriticalEmbedding.Feedback.PhysicalPlacedHermite
import CriticalEmbedding.Feedback.PhysicalColumnOrder

/-! # Read the Hermite envelope from the measured, occupied slot

The price uses the divided geometry of the same correction. The
observation is made on that slot's own open room with the registered
reference representatives. Every profile and both first fields are
returned along with their full sum.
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

variable {M ι₀ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E n) M] [T2Space M] [CompactSpace M]
  [Fintype ι₀] [DecidableEq ι₀]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k ℓ : ℕ}

open Endpoint.SpatialGaussianFamily CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.PolarGap Installation.NativeAccelerationJets

def historyOwnerPrice (par : PhysicalFeedbackParameters n r)
    (J need k : ℕ) (stress : S ≃ₗ[ℝ] SymmetricSquare X) (L α row inverse freq right : ℝ)
    (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ) : ℝ :=
  let Cχ := (history_fine_masks n ℓ need).choose
  revisitBase par fee solution initial
    (registeredFineSlowLiftPrice stress k (J+1) (α^2) (max L 1) Cχ freq right row inverse)

#print axioms historyOwnerPrice

theorem history_owner_envelope
    (par : PhysicalFeedbackParameters n r) (angle : par.η < blockExponent r/400000)
    (J order need : ℕ) (ord : J+1+1 ≤ order)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (L α row inverse freq right : ℝ) (floor : 0 < α)
    (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ)
    (nf : ∀ a, 0 ≤ fee a) (ns : ∀ a, 0 ≤ solution a) (start : 0 ≤ initial)
    (grade : ℕ → ℕ) (hi : ∀ a, J+1 ≤ grade a) (low : ∀ a, grade a ≤ need) :
    let base := historyOwnerPrice par J need k stress L α row inverse freq right fee solution initial
    ∃ limit : Pos,
    ∀ (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
      (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : ι₀ → (ℕ⊕ℕ) → X → ℝ) (tune : ι₀ → (ℕ⊕ℕ) → ℝ),
    ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ r Q p →
    order ≤ Q → PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale:ℝ)*μ) r p →
    (blocks r).ε = blockExponent r/2048 → p.amplitude ≤ (limit:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ mp unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let τ := 33*h^(blockExponent r/2-blockExponent r/640)
    ∀ (i : ι₀) (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (met : S ≃L[ℝ] StrongDual ℝ S) (Z : Set X) (c z : X) (w : Pos),
    let O := ball c (8*(τ/128))
    let ob := site.chart i
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let d := registeredPrimaryWidth w
    let χ := historyFineMask ℓ z w (h^par.β)
    let vals := registeredFineValues fee h par.η (7*(blockExponent r/5120)) initial
    N.stress = stress → N.metric z = met → z ∈ closedBall c (4*(τ/128)) →
    O ⊆ Z → Z ⊆ N.domain → O ⊆ site.obs i → (w:ℝ) ≤ Real.sqrt (h^blockExponent r) →
    PurchasedNormalRowBounds N met order Z τ row inverse →
    ∀ (mark : PolynomialMark (Fin 1) n (criticalDim n))
      (trace : (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
        (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop)
      (u v : M → Y),
    let ξ := mark.frequency
    let carrier := doubleVisitPhase d z ξ
    let price := base*h^(-par.η)
    ‖broadEntries 0 mark‖ ≤ freq →
    PlacedReturn (site:=site) (i:=i) N ℓ (h^par.β) O z w mark trace u v →
    (∀ β A D₁ a b, trace β A D₁ a b → ‖β‖ ≤ right ∧
      ∀ l : Fin (ℓ+1), ∀ j ≤ grade l.val, RegisteredProfileCosts (grade l.val) j
        (A l.val) (D₁ l.val) (a l.val) (b l.val)
        (solution l*h^(-par.η)*((d:ℝ)^3*vals l.val))) →
    0 ≤ base ∧ ‖ξ‖ ≤ freq ∧ O ⊆ ob.target ∧
    SlowPair J d z ξ O (u ∘ (ob.symm : X → M)) (v ∘ (ob.symm : X → M)) price ∧
    ∃ β A D₁ a b, trace β A D₁ a b ∧
      mark.realCoeff 0 = N.groundVector z ξ (β 0) ∧
      mark.imagCoeff 0 = N.groundVector z ξ (β 1) ∧
      D₁ 0 = 0 ∧ (∀ y, A 0 y = registeredPrimaryScale d *
        (physicalSchwartzChirp 2 0 mark.chirp y * (Real.exp (-mark.damping y y) : ℂ))) ∧
      ∃ U V : Unit → ℕ → M → Y,
      let F := fun l => (1:ℝ) • ∑ j, U j l
      let H := fun l => (1:ℝ) • ∑ j, V j l
      u = (∑ l ∈ Finset.range (ℓ+1), F l) ∧ v = (∑ l ∈ Finset.range (ℓ+1), H l) ∧
      (∀ j, ∀ l : Fin (ℓ+1),
        RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob O (χ l.val)
          (ordinaryReturnCovectors z d β carrier (A l.val) (D₁ l.val) (a l.val) (b l.val))
          carrier 0 0 (U j l.val) (V j l.val)) ∧
      SlowPair J d z ξ O (U () 0 ∘ (ob.symm : X → M)) (V () 0 ∘ (ob.symm : X → M)) price ∧
      ∀ x ∈ O,
        ‖u (ob.symm x) - U () 0 (ob.symm x)‖ ≤ (d:ℝ)^2*(2*base*h^(blockExponent r/1024)) ∧
        ‖v (ob.symm x) - V () 0 (ob.symm x)‖ ≤ (d:ℝ)^2*(2*base*h^(blockExponent r/1024)) := by
  intro base
  obtain ⟨a₀,window⟩ := installed_draw_width (M:=M) par
  obtain ⟨b₀,radius⟩ := history_fine_radius par
  refine ⟨⟨min (a₀:ℝ) (b₀:ℝ),lt_min a₀.property b₀.property⟩,?_⟩
  intro atlas win centers scale hs blocks g F₀ sm μ ρ mp unit p phase tune Q source le std exp
    small site h τ i N met Z c z w O ob G str d χ vals tensor metric contact sub inside seen
    width rows mark trace u v ξ carrier price tuple placed paid
  have bounds : h ≤ (a₀:ℝ) ∧ h ≤ (b₀:ℝ) := le_min_iff.mp small
  obtain ⟨within,fit⟩ := window p _ std.2 exp bounds.1 w width
  obtain ⟨_,up,us,below,above,_,_⟩ := radius h site.positive bounds.2 w width
  have short : (d:ℝ) ≤ 1 := below.trans (above.trans us)
  have hit : z ∈ O := by
    have size : 0 < τ/128 := up
    exact mem_ball.mpr ((mem_closedBall.mp contact).trans_lt (by linarith only [size]))
  have geo := reached_owner_geometry_at (S:=S) (k:=k) atlas win centers scale hs blocks g F₀
    sm μ L α ρ mp unit floor r p par phase tune Q source order le i N met Z O
    isOpen_ball sub inside seen τ row inverse rows d within fit
  have hf : ‖ξ‖ ≤ freq := (norm_fst_le (broadEntries 0 mark)).trans tuple
  rcases placed with ⟨β,A,D₁,a,b,saved,realEq,imagEq,noImag,lead,U,V,realSum,imagSum,pieces⟩
  obtain ⟨hb,profiles⟩ := paid β A D₁ a b saved
  have slots := fun j l => (pieces j l).2.2.2.2
  obtain ⟨nn,final,first,tail⟩ := history_visit_envelope par angle J order need ord
    stress (α^2) (max L 1) row inverse freq right (sq_pos_of_pos floor)
    (zero_le_one.trans (le_max_right ..)) fee solution initial nf ns start grade hi low
    site i N met Z O τ z w ξ β tensor metric isOpen_ball hit sub inside short within hf hb
    rows geo A D₁ a b profiles U V slots
  subst u
  subst v
  refine ⟨nn,hf,(sub.trans inside).trans N.inside,final,β,A,D₁,a,b,saved,
    realEq,imagEq,noImag,lead,U,V,rfl,rfl,slots,?_,?_⟩
  · simpa only [Fintype.sum_unique,one_smul] using! first
  · simpa only [Fintype.sum_unique,one_smul] using! tail

#print axioms history_owner_envelope

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
