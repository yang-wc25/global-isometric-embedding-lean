import CriticalEmbedding.Feedback.PhysicalOwnerReturn
import CriticalEmbedding.Feedback.PhysicalOwnerRows
import CriticalEmbedding.Feedback.DivideNormalChart
import CriticalEmbedding.Feedback.BandPacket

/-! A complete label fibre of an actual installed layer. The only
choice of chart is its own room. The divided chart retains the original
frame, row, metric and stress, so the two nominal vectors are unchanged. -/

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


private abbrev rowMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev rowMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev rowMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] rowMapNorm rowMapSeminorm rowMapSpace

private abbrev rowMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev rowMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := rowMapNorm A B
  infer_instance

attribute [local instance 2300] rowMapOpNorm rowMapTopology

private abbrev rowDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] rowDualSeminorm

private abbrev rowFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev rowFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] rowFormNorm rowFormSeminorm

private abbrev rowFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] rowFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 3900000



variable {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
variable {r : ℕ}

open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand

open Endpoint.SpatialGaussianFamily CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.PolarGap Installation.NativeAccelerationJets
variable {ℓ : ℕ}

theorem physical_owner_layer
    (par : PhysicalFeedbackParameters n r) (angle : par.η < blockExponent r/400000)
    (J order need moments : ℕ) (ord : J+1+1 ≤ order)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (L α row inverse freq right : ℝ) (floor : 0 < α)
    (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ)
    (nf : ∀ a, 0 ≤ fee a) (ns : ∀ a, 0 ≤ solution a) (start : 0 ≤ initial)
    (grade : ℕ → ℕ) (hi : ∀ a, J+1 ≤ grade a) (low : ∀ a, grade a ≤ need)
    (damping atom : ℝ) (cp : 0 < damping) (nn : 0 ≤ atom)
    (many : blockExponent r/1024 ≤ 2*par.β*(moments:ℝ))
    (first second : ℕ) :
    let base := historyOwnerPrice par J need k stress L α row inverse freq right fee solution initial
    let Cχ := (history_fine_masks n ℓ need).choose
    let B := historyVisitBound L α row inverse freq right Cχ
    let price := ownerPairPrice J moments stress base B damping cp
    let cost := 2*(64*max L 1/α)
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
      (met : S ≃L[ℝ] StrongDual ℝ S) (Z : Set X) (c : X) (u w step : Pos),
    let O := ball c (8*(τ/128))
    let ob := site.chart i
    let loc := (ob.symm : X → M)
    let d := registeredPrimaryWidth w
    let vals := registeredFineValues fee h par.η (7*(blockExponent r/5120)) initial
    let sites := physicalLatticeSites (tsupport (flightWindow c u)) (flight_window_compact c u) step
    (u:ℝ) = τ/128 → (w:ℝ) ≤ Real.sqrt (h^blockExponent r) →
    (step:ℝ) = (w:ℝ)*h^par.β → N.stress = stress →
    O ⊆ Z → Z ⊆ N.domain → O ⊆ site.obs i →
    PurchasedNormalRowBounds N met order Z τ row inverse →
    ∀ {I : Type*} [Fintype I] {sheets slots : ℕ}, sheets ≤ first → slots ≤ second →
    ∀ (tag : I ↪ Fin sheets × ↥sites × Fin slots) (layer : PhysicalBand n M)
      (place : I → Fin layer.count) (mass : I → ℝ)
      (mark : I → PolynomialMark (Fin 1) n (criticalDim n))
      (coord : I → Fin n → StrongDual ℝ X) (f₀ g₀ f g' : I → M → Y)
      (trace : I → (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) →
        (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X (StrongDual ℝ X)) →
        (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop),
    let z := fun j => physicalLatticeSite (step:ℝ) (tag j).2.1.val
    (∀ j, N.metric (z j) = met ∧ z j ∈ closedBall c (4*(u:ℝ)) ∧
      mass j ∈ Ioc (0:ℝ) (((step:ℝ)/w)^n * atom) ∧
      layer.primary.realPosition (place j) = Real.sqrt (mass j) • f j ∧
      layer.primary.imagPosition (place j) = Real.sqrt (mass j) • g' j ∧
      NominalCompanion ob (site.window i) (z j) w (h^par.β) damping freq (mark j) (coord j)
        (f₀ j) (g₀ j) (f j) (g' j) ∧
      PlacedReturn (site:=site) (i:=i) N ℓ (h^par.β) O (z j) w (mark j) (trace j) (f j) (g' j)) →
    (∀ j β A D₁ a b, trace j β A D₁ a b → ‖β‖ ≤ right ∧
      ∀ l : Fin (ℓ+1), ∀ q ≤ grade l.val, RegisteredProfileCosts (grade l.val) q
        (A l.val) (D₁ l.val) (a l.val) (b l.val)
        (solution l*h^(-par.η)*((d:ℝ)^3*vals l.val))) →
    ∀ (K : Submodule ℝ Y),
    (∀ z' ∈ ball c (32*(u:ℝ)),
      ‖(firstJetNormal (fderiv ℝ (site.G ∘ loc) z')).starProjection-K.starProjection‖ ≤
        cost*h^(blockExponent r/640)) →
    ∀ x ∈ ob.target, ∀ e : X, ‖e‖ ≤ 1 →
    ∀ a b : I → ℝ, (∀ j, |a j| ≤ h^(-par.η)) → (∀ j, |b j| ≤ h^(-par.η)) →
    let vel := fun F : M → Y => fderiv ℝ (F ∘ loc) x e
    let out := ∑ j, (a j • vel (layer.primary.realPosition (place j)) +
      b j • vel (layer.primary.imagPosition (place j)))
    ‖out-K.starProjection out‖ ≤ 2*h^(blockExponent r/8192) := by
  intro base Cχ B price cost
  have pn : 0 ≤ price := zero_le_one.trans (le_max_left ..)
  have cn : 0 ≤ cost := by
    have up : 0 ≤ max L 1 := zero_le_one.trans (le_max_right ..)
    unfold cost
    positivity
  obtain ⟨g₁,read⟩ := physical_owner_return (M:=M) (ι₀:=ι₀) (k:=k)
    par angle J order need moments ord stress L α row inverse freq right floor fee solution
    initial nf ns start grade hi low damping atom cp nn many
  obtain ⟨g₂,rows⟩ := owner_paired_rows (M:=M) (S:=S) (k:=k) par damping freq atom
    cost price cp nn cn pn first second
  refine ⟨⟨min (g₁:ℝ) (g₂:ℝ),lt_min g₁.property g₂.property⟩,?_⟩
  intro atlas win centers scale hs blocks g F₀ sm μ ρ mp unit p phase tune Q source le std exp
    small site h τ i N met Z c u w step O ob loc d vals sites size width mesh tensor sub inside
    seen purchase I _ sheets slots nsheet nslot tag layer place mass mark coord f₀ g₀ f g'
    trace z records paid K gap x hx e he a b ha hb vel out
  have hp : 0 < h := site.positive
  have hu : h ≤ 1 := site.small
  have short : (w:ℝ) ≤ 1 := width.trans (Real.sqrt_le_one.mpr
    (Real.rpow_le_one hp.le hu (blockExponent_pos _).le))
  have narrow : (step:ℝ) ≤ w := mesh.trans_le (mul_le_of_le_one_right w.property.le
    (Real.rpow_le_one hp.le hu par.beta_pos.le))
  have reference : site.reference = (scale:ℝ) • site.G := by
    funext a
    exact (smul_inv_smul₀ scale.property.ne' (site.reference a)).symm
  let divided := divideNormalChart (G:=site.G) (τ:=site.slope) N (scale:ℝ)
    scale.property.ne' reference rfl
  have column (j : I) := read atlas win centers scale hs blocks g F₀ sm μ ρ mp unit
    p phase tune Q source le std exp (small.trans (min_le_left ..)) i N met Z c (z j) w
    tensor (records j).1 (by rw [← size]; exact (records j).2.1) sub inside seen width purchase
    (mark j) (trace j) (coord j) (f₀ j) (g₀ j) (f j) (g' j) (records j).2.2.2.2.2.1
    (records j).2.2.2.2.2.2 (paid j)
  have replaced : out = ∑ j, (a j • vel (Real.sqrt (mass j) • f j) +
      b j • vel (Real.sqrt (mass j) • g' j)) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [(records j).2.2.2.1,(records j).2.2.2.2.1]
  rw [replaced]
  refine rows h hp (small.trans (min_le_right ..)) step w mesh short c u site.G ob site.slope
    divided K gap nsheet nslot tag (site.window i) mass f₀ g₀ f g' (fun j => (records j).2.2.1)
    ?_ x hx e he ?_ a b ha hb
  · intro j
    obtain ⟨here,β,left,rightEq,_⟩ := column j
    exact ⟨here,mark j,β,coord j,left,rightEq,(records j).2.2.2.2.2.1⟩
  · intro j
    obtain ⟨_,_,_,_,delta⟩ := column j
    exact delta step (mass j) narrow (records j).2.2.1 x hx e he

#print axioms physical_owner_layer
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
