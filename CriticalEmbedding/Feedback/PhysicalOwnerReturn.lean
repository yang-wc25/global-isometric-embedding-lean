import CriticalEmbedding.Feedback.HistoryOwnerEnvelope
import CriticalEmbedding.Feedback.PhysicalOwnerPair
import CriticalEmbedding.Feedback.PhysicalOwnerDelta

/-! A return and its original nominal companion are read from the
same profile record. All prices and the entry gate precede the state.
The original mass multiplies both real fields and both imaginary fields. -/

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


private abbrev returnMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev returnMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev returnMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] returnMapNorm returnMapSeminorm returnMapSpace

private abbrev returnMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev returnMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := returnMapNorm A B
  infer_instance

attribute [local instance 2300] returnMapOpNorm returnMapTopology

private abbrev returnDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] returnDualSeminorm

private abbrev returnFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev returnFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] returnFormNorm returnFormSeminorm

private abbrev returnFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] returnFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 3900000



variable {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
variable {r : ℕ}

open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand

open Endpoint.SpatialGaussianFamily CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.PolarGap Installation.NativeAccelerationJets
variable {ℓ : ℕ}

theorem physical_owner_return
    (par : PhysicalFeedbackParameters n r) (angle : par.η < blockExponent r/400000)
    (J order need moments : ℕ) (ord : J+1+1 ≤ order)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (L α row inverse freq right : ℝ) (floor : 0 < α)
    (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ)
    (nf : ∀ a, 0 ≤ fee a) (ns : ∀ a, 0 ≤ solution a) (start : 0 ≤ initial)
    (grade : ℕ → ℕ) (hi : ∀ a, J+1 ≤ grade a) (low : ∀ a, grade a ≤ need)
    (damping atom : ℝ) (cp : 0 < damping) (nn : 0 ≤ atom)
    (many : blockExponent r/1024 ≤ 2*par.β*(moments:ℝ)) :
    let base := historyOwnerPrice par J need k stress L α row inverse freq right fee solution initial
    let Cχ := (history_fine_masks n ℓ need).choose
    let B := historyVisitBound L α row inverse freq right Cχ
    let price := ownerPairPrice J moments stress base B damping cp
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
      (coord : Fin n → StrongDual ℝ X) (f₀ g₀ u v : M → Y),
    let ξ := mark.frequency
    let carrier := doubleVisitPhase d z ξ
    NominalCompanion ob (site.window i) z w (h^par.β) damping freq mark coord f₀ g₀ u v →
    PlacedReturn (site:=site) (i:=i) N ℓ (h^par.β) O z w mark trace u v →
    (∀ β A D₁ a b, trace β A D₁ a b → ‖β‖ ≤ right ∧
      ∀ l : Fin (ℓ+1), ∀ j ≤ grade l.val, RegisteredProfileCosts (grade l.val) j
        (A l.val) (D₁ l.val) (a l.val) (b l.val)
        (solution l*h^(-par.η)*((d:ℝ)^3*vals l.val))) →
    z ∈ N.domain ∧
    ∃ β : Fin 2 → StrongDual ℝ X,
      mark.realCoeff 0 = N.groundVector z ξ (β 0) ∧
      mark.imagCoeff 0 = N.groundVector z ξ (β 1) ∧
      ∀ (step : Pos) (mass : ℝ), (step:ℝ) ≤ w →
        mass ∈ Ioc (0:ℝ) (((step:ℝ)/w)^n * atom) →
      ∀ x ∈ ob.target, ∀ e : X, ‖e‖ ≤ 1 →
      let vel := fun F : M → Y => fderiv ℝ ((Real.sqrt mass • F) ∘ (ob.symm : X → M)) x e
      let bill := Real.sqrt atom * price * h^(blockExponent r/1024)
      (¬ ‖x-z‖ ≤ (w:ℝ)*(2/h^par.β) → vel u = vel f₀ ∧ vel v = vel g₀) ∧
      ‖vel u-vel f₀‖ ≤ bill ∧ ‖vel v-vel g₀‖ ≤ bill := by
  intro base Cχ B price
  obtain ⟨g₀,first⟩ := physical_owner_pair (M:=M) (ι₀:=ι₀) (κ:=ℕ⊕ℕ) (k:=k) (ℓ:=ℓ)
    par angle J order need moments (by omega) stress L α row inverse freq right damping
    floor cp base (solution 0) initial (ns 0) start grade low many
  obtain ⟨g₁,envelope⟩ := history_owner_envelope (M:=M) (ι₀:=ι₀) (k:=k) par angle J order
    need ord stress L α row inverse freq right floor fee solution initial nf ns start grade hi low
  obtain ⟨g₂,draw⟩ := draw_room_entry par 2
  refine ⟨⟨min (g₀:ℝ) (min (g₁:ℝ) (g₂:ℝ)),
    lt_min g₀.property (lt_min g₁.property g₂.property)⟩,?_⟩
  intro atlas win centers scale hs blocks g F₀ sm μ ρ mp unit p phase tune Q source le std exp
    small site h τ i N met Z c z w O ob G str d χ vals tensor metric contact sub inside seen
    width rows mark trace coord f₀ g₀' u v ξ carrier companion placed paid
  have limits : h ≤ (g₀:ℝ) ∧ h ≤ (g₁:ℝ) ∧ h ≤ (g₂:ℝ) :=
    ⟨small.trans (min_le_left ..), (small.trans (min_le_right ..)).trans (min_le_left ..),
      (small.trans (min_le_right ..)).trans (min_le_right ..)⟩
  have hp : 0 < h := site.positive
  obtain ⟨_,up,_,gp,gs,room⟩ := draw h hp limits.2.2
  obtain ⟨short,_,held⟩ := room w width
  have flight : (w:ℝ)*(2/h^par.β) ≤ τ/128 :=
    (div_le_one up).mp ((held _ le_rfl).1.trans gs)
  have hit : z ∈ O := by
    have size : 0 < τ/128 := up
    exact mem_ball.mpr ((mem_closedBall.mp contact).trans_lt (by linarith only [size]))
  have purchase : PurchasedNormalRowBounds N (N.metric z) order O τ row inverse := by
    rw [metric]
    exact ⟨fun x hx => rows.1 x (sub hx), fun a ha A incl => rows.2 a ha A (incl.trans sub)⟩
  obtain ⟨bn,_,_,slow,β,A,D₁,a,b,saved,left,rightEq,noImag,lead,U,V,_,_,slots,_,tail⟩ :=
    envelope atlas win centers scale hs blocks g F₀ sm μ ρ mp unit p phase tune Q source le std
      exp limits.2.1 i N met Z c z w tensor metric contact sub inside seen width rows mark trace
      u v companion.1 placed paid
  obtain ⟨pair,profiles⟩ := paid β A D₁ a b saved
  have profile := profiles 0 0 (Nat.zero_le _)
  have rep := slots () 0
  simp only [Fin.val_zero,noImag] at profile rep
  have actual := first atlas win centers scale hs blocks g F₀ sm μ ρ mp unit p phase tune Q
    source limits.1 i N c z w tensor contact (sub.trans inside) seen width flight short purchase
    mark coord f₀ g₀' u v β companion pair left rightEq bn slow (A 0) (a 0) (b 0) (U () 0)
    (V () 0) profile lead rep tail
  refine ⟨inside (sub hit),β,left,rightEq,?_⟩
  intro step mass narrow charged x hx e he vel bill
  have pn : 0 ≤ price := zero_le_one.trans (le_max_left ..)
  have close := owner_companion_delta ob hx e he step w narrow atom mass nn charged companion
    pn gp.le (fun h' => (actual x h').2)
  exact ⟨fun no => close.1 (fun h' => no (actual x h').1),close.2⟩

#print axioms physical_owner_return
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
