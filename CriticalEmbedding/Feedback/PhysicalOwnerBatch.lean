import CriticalEmbedding.Feedback.PhysicalOwnerLayer
import CriticalEmbedding.Feedback.PhysicalOwnerLabels
import CriticalEmbedding.Feedback.HistoryLayerNeighbors

/-! Read the exact fibres of the layer's injection into the original
room, sheet, lattice and angular labels. No label need be chosen to
replace a zero-mass slot, and no position is installed a second time. -/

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


private abbrev batchMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev batchMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev batchMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] batchMapNorm batchMapSeminorm batchMapSpace

private abbrev batchMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev batchMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := batchMapNorm A B
  infer_instance

attribute [local instance 2300] batchMapOpNorm batchMapTopology

private abbrev batchDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] batchDualSeminorm

private abbrev batchFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev batchFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] batchFormNorm batchFormSeminorm

private abbrev batchFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] batchFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 3900000



variable {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
variable {r : ℕ}

open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand

open Endpoint.SpatialGaussianFamily CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.PolarGap Installation.NativeAccelerationJets
variable {ℓ : ℕ}

theorem physical_owner_batch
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
    ∀ {Room : Type*} [Fintype Room] (owner : Room → ι₀) (center : Room → X) (u w step : Pos)
      (N : ∀ i, NormalMeanChart S k site.reference (site.chart (owner i)) site.σ)
      (met : S ≃L[ℝ] StrongDual ℝ S) (Z : Room → Set X),
    let O := fun i => ball (center i) (8*(τ/128))
    let ob := fun i => site.chart (owner i)
    let d := registeredPrimaryWidth w
    let vals := registeredFineValues fee h par.η (7*(blockExponent r/5120)) initial
    let support := fun i => tsupport (flightWindow (center i) u)
    let compact := fun i => flight_window_compact (center i) u
    (u:ℝ) = τ/128 → (w:ℝ) ≤ Real.sqrt (h^blockExponent r) → (step:ℝ) = (w:ℝ)*h^par.β →
    (∀ i, (N i).stress = stress) → (∀ i, O i ⊆ Z i) → (∀ i, Z i ⊆ (N i).domain) →
    (∀ i, O i ⊆ site.obs (owner i)) →
    (∀ i, PurchasedNormalRowBounds (N i) met order (Z i) τ row inverse) →
    ∀ (sheets slots : Room → ℕ), (∀ i, sheets i ≤ first) → (∀ i, slots i ≤ second) →
    let Label := HistoryLayerLabels support compact sheets slots step
    ∀ (layer : PhysicalBand n M) (locate : Fin layer.count ↪ Label)
      (mass : Fin layer.count → ℝ) (mark : Fin layer.count → PolynomialMark (Fin 1) n (criticalDim n))
      (coord : Fin layer.count → Fin n → StrongDual ℝ X)
      (f₀ g₀ f g' : Fin layer.count → M → Y)
      (trace : Fin layer.count → (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) →
        (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X (StrongDual ℝ X)) →
        (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop),
    let room := fun j => (locate j).1
    let read := fun j (label : Label) =>
      let i := label.1
      let z := physicalLatticeSite (step:ℝ) label.2.2.1.val
      (N i).metric z = met ∧ z ∈ closedBall (center i) (4*(u:ℝ)) ∧
      mass j ∈ Ioc (0:ℝ) (((step:ℝ)/w)^n * atom) ∧
      layer.primary.realPosition j = Real.sqrt (mass j) • f j ∧
      layer.primary.imagPosition j = Real.sqrt (mass j) • g' j ∧
      NominalCompanion (ob i) (site.window (owner i)) z w (h^par.β) damping freq (mark j)
        (coord j) (f₀ j) (g₀ j) (f j) (g' j) ∧
      PlacedReturn (site:=site) (i:=owner i) (N i) ℓ (h^par.β) (O i) z w (mark j)
        (trace j) (f j) (g' j)
    (∀ j, read j (locate j)) →
    (∀ j β A D₁ a b, trace j β A D₁ a b → ‖β‖ ≤ right ∧
      ∀ l : Fin (ℓ+1), ∀ q ≤ grade l.val, RegisteredProfileCosts (grade l.val) q
        (A l.val) (D₁ l.val) (a l.val) (b l.val)
        (solution l*h^(-par.η)*((d:ℝ)^3*vals l.val))) →
    ∀ (i : Room) (K : Submodule ℝ Y),
    let loc := ((ob i).symm : X → M)
    (∀ z ∈ ball (center i) (32*(u:ℝ)),
      ‖(firstJetNormal (fderiv ℝ (site.G ∘ loc) z)).starProjection-K.starProjection‖ ≤
        cost*h^(blockExponent r/640)) →
    ∀ x ∈ (ob i).target, ∀ e : X, ‖e‖ ≤ 1 →
    ∀ a b : {p : Fin layer.count // room p = i} → ℝ,
      (∀ j, |a j| ≤ h^(-par.η)) → (∀ j, |b j| ≤ h^(-par.η)) →
    let vel := fun F : M → Y => fderiv ℝ (F ∘ loc) x e
    let out := ∑ j, (a j • vel (layer.primary.realPosition j.val) +
      b j • vel (layer.primary.imagPosition j.val))
    ‖out-K.starProjection out‖ ≤ 2*h^(blockExponent r/8192) := by
  intro base Cχ B price cost
  obtain ⟨limit,rows⟩ := physical_owner_layer (M:=M) (ι₀:=ι₀) (k:=k)
    par angle J order need moments ord stress L α row inverse freq right floor fee solution
    initial nf ns start grade hi low damping atom cp nn many first second
  refine ⟨limit,?_⟩
  intro atlas win centers scale hs blocks g F₀ sm μ ρ mp unit p phase tune Q source le std exp
    small site h τ Room _ owner center u w step N met Z O ob d vals support compact size width mesh
    tensor sub inside seen purchase sheets slots count cap Label layer locate mass mark coord
    f₀ g₀ f g' trace room read records paid i K loc gap x hx e he a b ha hb
  obtain ⟨tag,hit⟩ := owner_room_labels support compact sheets slots step locate i
  let fibre := {p : Fin layer.count // room p = i}
  have column (j : fibre) : read j.val ⟨i,tag j⟩ := by
    rw [← hit j]
    exact records j.val
  exact rows atlas win centers scale hs blocks g F₀ sm μ ρ mp unit p phase tune Q source le std
    exp small (owner i) (N i) met (Z i) (center i) u w step size width mesh (tensor i) (sub i)
    (inside i) (seen i) (purchase i) (count i) (cap i) tag layer (fun j => j.val)
    (fun j => mass j.val) (fun j => mark j.val) (fun j => coord j.val)
    (fun j => f₀ j.val) (fun j => g₀ j.val) (fun j => f j.val) (fun j => g' j.val)
    (fun j => trace j.val) column (fun j => paid j.val) K gap x hx e he a b ha hb

#print axioms physical_owner_batch
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
