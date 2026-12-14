import CriticalEmbedding.Feedback.PhysicalOwnerInitial
import CriticalEmbedding.Feedback.PhysicalOwnerChange
import CriticalEmbedding.Feedback.PhysicalNominalCompanion
import CriticalEmbedding.Feedback.HistorySolvedColumn

/-! Compare a retained nominal pair to its actual return. The first
registered slot is read with the same masks, coefficients and chart.
The resulting velocity price does not depend on a live label. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]


private abbrev pairMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pairMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pairMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] pairMapNorm pairMapSeminorm pairMapSpace

private abbrev pairMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pairMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := pairMapNorm A B
  infer_instance

attribute [local instance 2300] pairMapOpNorm pairMapTopology

private abbrev pairDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] pairDualSeminorm

private abbrev pairFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev pairFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] pairFormNorm pairFormSeminorm

private abbrev pairFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] pairFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 3900000



variable {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
variable {r : ℕ}

open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand

open Endpoint.SpatialGaussianFamily
variable {ℓ : ℕ}

def ownerPairPrice (J moments : ℕ) (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (base B c : ℝ) (cp : 0 < c) :=
  let E₀ := symbolErrorCost ‖integerFeedbackStressRead stress‖ (max B (complementaryPrice B))
  let err := positionGatePrice moments c (1/4) 1 E₀ B B B
  let nominal := nominalSlowPrice J (fixedMarkPrice n (J+1) c B B cp)
  matchedVelocityPrice J (max nominal base) (2*base+err) B

#print axioms ownerPairPrice

theorem physical_owner_pair (par : PhysicalFeedbackParameters n r)
    (angle : par.η < blockExponent r/400000) (J order need moments : ℕ) (ord : 1 ≤ order)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (L α row inverse freq right c : ℝ)
    (floor : 0 < α) (cp : 0 < c) (base solution initial : ℝ)
    (ns : 0 ≤ solution) (start : 0 ≤ initial)
    (grade : ℕ → ℕ) (low : ∀ p, grade p ≤ need)
    (many : blockExponent r/1024 ≤ 2*par.β*(moments:ℝ)) :
    let Cχ := (history_fine_masks n ℓ need).choose
    let B := historyVisitBound L α row inverse freq right Cχ
    let price := ownerPairPrice J moments stress base B c cp
    ∃ gate : Pos,
    ∀ (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
      (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : ι₀ → κ → X → ℝ) (tune : ι₀ → κ → ℝ) (Q : ℕ),
    PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ r Q p →
    p.amplitude ≤ (gate:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ mp unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let τ := 33*h^(blockExponent r/2-blockExponent r/640)
    let γ := h^(blockExponent r/1024)
    ∀ (i : ι₀) (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (center z : X) (w : Pos),
    let ob := site.chart i
    let O := ball center (8*(τ/128))
    let d := registeredPrimaryWidth w
    let χ := historyFineMask ℓ z w (h^par.β)
    let loc := (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let shape := fun y => physicalGroundCutoff n (h^par.β • y)
    let body := ob.symm '' primaryCutoffBody shape z w
    N.stress = stress → z ∈ closedBall center (4*(τ/128)) →
    O ⊆ N.domain → O ⊆ site.obs i → (w:ℝ) ≤ Real.sqrt (h^blockExponent r) →
    (w:ℝ)*(2/h^par.β) ≤ τ/128 → (d:ℝ) ≤ 1 →
    PurchasedNormalRowBounds N (N.metric z) order O τ row inverse →
    ∀ (m : PolynomialMark (Fin 1) n (criticalDim n))
      (coord : Fin n → StrongDual ℝ X) (f₀ g₀ u v : M → Y)
      (β : Fin 2 → StrongDual ℝ X),
    let carrier := doubleVisitPhase d z m.frequency
    NominalCompanion ob (site.window i) z w (h^par.β) c freq m coord f₀ g₀ u v →
    ‖β‖ ≤ right → m.realCoeff 0 = N.groundVector z m.frequency (β 0) →
    m.imagCoeff 0 = N.groundVector z m.frequency (β 1) →
    0 ≤ base → SlowPair J d z m.frequency O (u ∘ loc) (v ∘ loc) (base*h^(-par.η)) →
    ∀ (A : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (U V : M → Y),
    RegisteredProfileCosts (grade 0) 0 A 0 a b (solution*h^(-par.η)*((d:ℝ)^3*initial)) →
    (∀ y, A y = registeredPrimaryScale d *
        (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) →
    RegisteredSlotRepresentatives N.stress (N.metric z) site.σ (site.reference ∘ loc) N.frame
      str ob O (χ 0) (ordinaryReturnCovectors z d β carrier A 0 a b) carrier 0 0 U V →
    (∀ x ∈ O, ‖u (ob.symm x) - U (ob.symm x)‖ ≤ (d:ℝ)^2*(2*base*γ) ∧
       ‖v (ob.symm x) - V (ob.symm x)‖ ≤ (d:ℝ)^2*(2*base*γ)) →
    ∀ x ∈ ob '' body, ‖x-z‖ ≤ (w:ℝ)*(2/h^par.β) ∧
      ‖fderiv ℝ (u ∘ loc) x-fderiv ℝ (f₀ ∘ loc) x‖ ≤ price*γ ∧
      ‖fderiv ℝ (v ∘ loc) x-fderiv ℝ (g₀ ∘ loc) x‖ ≤ price*γ := by
  intro Cχ B price
  obtain ⟨gate,first⟩ := physical_owner_initial (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) (k:=k)
    par angle (solution*initial) (mul_nonneg ns start)
  refine ⟨gate,?_⟩
  intro atlas win centers scale hs blocks g F₀ sm μ ρ mp unit p phase tune Q source small
    site h τ γ i N center z w ob O d χ loc str shape body tensor nearby inside seen width flight
    short rows m coord f₀ g₀ u v β carrier companion pair left rightEq bn slow A a b U V
    profile lead saved tail x hx
  have hp : 0 < h := site.positive
  have hu : h ≤ 1 := site.small
  have up : 0 < τ/128 := by unfold τ; positivity
  have pos := Real.rpow_pos_of_pos hp par.β
  have smallρ := Real.rpow_le_one hp.le hu par.beta_pos.le
  have target : O ⊆ ob.target := inside.trans N.inside
  obtain ⟨here,_,domain,close⟩ := history_column_region ob z center w pos up nearby flight target
  have active := domain hx
  have dist := close x hx
  obtain ⟨tuple,damp,_,_,_,_,_,_,fr,fi⟩ := companion
  obtain ⟨one,alpha,force,reserve,frequency,beta,forms,vectors,cut⟩ :=
    history_visit_bound L α row inverse freq right Cχ m β tuple pair
  obtain ⟨_,_,_,smooth,jet,_,_,_,flat,centered⟩ :=
    (history_fine_masks n ℓ need).choose_spec.2 grade low z w _ pos smallρ
  let q := solution*h^(-par.η)*((d:ℝ)^3*initial)
  have qn : 0 ≤ q := by have pd := d.property; unfold q; positivity
  have bound : q ≤ solution*initial*h^(-par.η)*(d:ℝ)^3 := by unfold q; exact le_of_eq (by ring)
  have match₀ := first atlas win centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p
    phase tune Q source small i z x w (seen active) width dist N O inside
    (convex_ball _ _) here active order ord row inverse rows B one alpha force reserve m β
    frequency beta forms c moments cp many damp vectors left rightEq coord (χ 0) U V
    (smooth 0) centered flat A a b (grade 0) q ((jet 0 O).increase cut) qn bound profile lead saved
  dsimp only at match₀
  rw [tensor] at match₀
  let E₀ := symbolErrorCost ‖integerFeedbackStressRead stress‖ (max B (complementaryPrice B))
  let err := positionGatePrice moments c (1/4) 1 E₀ B B B
  have en : 0 ≤ err := by
    have nonneg : 0 ≤ B := zero_le_one.trans one
    have val : 0 ≤ E₀ := by
      unfold E₀ symbolErrorCost
      have positive : 0 ≤ max B (complementaryPrice B) := nonneg.trans (le_max_left ..)
      positivity
    unfold err positionGatePrice gaussianCutPrice
    positivity
  obtain ⟨tu,tv⟩ := tail x active
  exact ⟨dist,(owner_return_velocity (J:=J) par angle c B base err cp one bn en hp hu w
    width short z m damp frequency forms vectors coord O isOpen_ball (f₀ ∘ loc) (g₀ ∘ loc)
    (u ∘ loc) (v ∘ loc) x active (U (ob.symm x)) (V (ob.symm x)) (fr.mono target)
    (fi.mono target) slow tu tv match₀.1 match₀.2).2⟩

#print axioms physical_owner_pair
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
