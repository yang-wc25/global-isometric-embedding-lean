import CriticalEmbedding.Feedback.ConnectionPrice
import CriticalEmbedding.Feedback.DrawScale

/-! The first visit on the attained physical site, throughout the
entire occupied ball, at any width in the finite refinement. -/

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


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 3900000



variable {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
variable {r : ℕ}

abbrev FirstVisitAt (par : PhysicalFeedbackParameters n r) (radius : ℝ)
    (limit : Pos) (k : ℕ) : Prop :=
    ∀ (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
      (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : ι₀ → κ → X → ℝ) (tune : ι₀ → κ → ℝ),
    PhysicalAnalyticState atlas centers scale blocks g F₀ μ L α ρ r p →
    p.amplitude ≤ (limit:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ positive unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let t := 33*h^(blockExponent r/2-blockExponent r/640)
    let γ := h^(blockExponent r/1024)
    ∀ (i : ι₀) (z x : X) (w : Pos), x ∈ site.obs i →
      (w:ℝ) ≤ Real.sqrt (h^blockExponent r) →
      ‖x-z‖ ≤ (w:ℝ)*(radius/h^par.β) →
    let ob := site.chart i
    ∀ (N : NormalMeanChart S k site.reference ob site.σ)
      (Z : Set X), Z ⊆ N.domain → Convex ℝ Z → z ∈ Z → x ∈ Z →
    ∀ order : ℕ, 1 ≤ order → ∀ rowCost inverseCost : ℝ,
      PurchasedNormalRowBounds N (N.metric z) order Z t rowCost inverseCost →
    ∀ B : ℝ, 1 ≤ B → α⁻¹ ≤ B → α⁻¹*L ≤ B → 2*inverseCost*(1+rowCost) ≤ B →
    ∀ (m : PolynomialMark (Fin 1) n (criticalDim n)) (β : Fin 2 → StrongDual ℝ X),
      ‖m.frequency‖ ≤ B → (∀ j, ‖β j‖ ≤ B) → (∀ y, 0 ≤ m.damping y y) →
      ‖m.damping‖+‖m.chirp‖ ≤ B →
    ∀ (χ : X → ℝ) (Ω : Set X), x ∈ Ω → DifferentiableAt ℝ χ x →
      WeightedJetBound 1 w {x} χ B →
    ∀ (A : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (U V : M → Y)
      (degree ℓ : ℕ) (bill : Fin (ℓ+1) → ℝ),
      (∀ i, 0 ≤ bill i) → RegisteredProfileCosts degree 0 A 0 a b (bill 0) →
      (∀ y, A y = registeredPrimaryScale (registeredPrimaryWidth w) *
        (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) →
    let d₀ := registeredPrimaryWidth w
    let φ := fun _ : Unit => fun y => m.frequency (y-z)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let cov := ordinaryReturnCovectors z d₀ β carrier A 0 a b
    let c := registeredGroundCarrier m (fun _ => 1) 0 w z false
    let s := registeredGroundCarrier m (fun _ => 1) 0 w z true
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let δ := (w:ℝ)^2
    let P := fun f g y => registeredSymbolLift N z z (registeredSymbolFast N.stress m.frequency β f g y)
    RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob Ω χ
      cov carrier 0 0 U V →
    let E₀ := symbolErrorCost ‖integerFeedbackStressRead N.stress‖ (max B (complementaryPrice B))
    (d₀:ℝ)*bill 0 + (∑ i : Fin (ℓ+1) with 0 < i.val, bill i) ≤ (d₀:ℝ)^3*γ →
      ‖U (ob.symm x) - χ x • P c s x‖ ≤ E₀*δ*γ ∧
      ‖V (ob.symm x) - χ x • P s (-c) x‖ ≤ E₀*δ*γ

theorem uniform_reached_first_visit (par : PhysicalFeedbackParameters n r)
    (radius : ℝ) :
    ∃ limit : Pos, ∀ (k : ℕ),
      FirstVisitAt (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par radius limit k := by
  obtain ⟨limit,entered⟩ := draw_room_entry par radius
  refine ⟨limit,?_⟩
  intro k atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p phase tune analytic
    small site h t γ i z x w active width dist ob N Z inside convex hz hit order grade
    rowCost inverseCost purchase B one lift curvature reserve m β freq norms damp form χ Ω hx dχ mask
    A a b U V degree ℓ bill nn profile lead d₀ φ wave carrier cov c s G str δ P fields E₀ paid
  obtain ⟨_,vp,_,gp,gs,run⟩ := entered p.amplitude p.positive small
  obtain ⟨short,thin,nearby⟩ := run w width
  obtain ⟨distance,close⟩ := nearby _ dist
  let v : Pos := ⟨t/128,vp⟩
  have fit : (v:ℝ) ≤ 2*t := by
    change 0 < t/128 at vp
    change t/128 ≤ 2*t
    linarith
  have regular (y : X) (hy : y ∈ Z) : ContDiffAt ℝ ∞ G y :=
    ((site.smooth _).comp y (contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale)
      (N.inside (inside hy)))).contDiffAt
  obtain ⟨_,tangent,connection⟩ := actual_tangent_geometry atlas win centers scale hs blocks g F₀ sm
    μ L α ρ positive unit floor r p par phase tune analytic i x active
  have bn := zero_le_one.trans one
  have shrink : (w:ℝ)^2 ≤ γ := by
    rw [sq]
    exact (mul_le_of_le_one_right w.property.le (thin.trans gs)).trans thin
  have slope : ‖fderiv ℝ χ x‖*(w:ℝ)^2 ≤ B*γ := by
    have read := mask.2 1 le_rfl x (mem_singleton _)
    rw [pow_one,norm_iteratedFDeriv_one] at read
    rw [sq,← mul_assoc,mul_comm ‖fderiv ℝ χ x‖ (w:ℝ)]
    exact mul_le_mul read thin w.property.le bn
  have mag : |χ x| ≤ B := by
    simpa only [Real.norm_eq_abs] using reader_zero_le mask x (mem_singleton _)
  have cost : registeredCenterConnectionPrice G x * δ ≤ B*γ :=
    mul_le_mul (connection.trans curvature) shrink (sq_nonneg _) bn
  exact purchased_draw_comparison N m z x w β A a b χ Ω U V Z inside convex regular grade
    purchase v fit hz hit distance bill nn profile reserve one shrink gs freq norms damp
    (mul_le_mul form close (norm_nonneg _) bn) dχ mag slope hx lead fields cost
    (tangent.trans lift) short paid

#print axioms uniform_reached_first_visit

theorem reached_first_visit (par : PhysicalFeedbackParameters n r)
    (radius : ℝ) :
    ∃ limit : Pos,
      FirstVisitAt (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par radius limit k := by
  obtain ⟨limit,ready⟩ := uniform_reached_first_visit (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par radius
  exact ⟨limit,ready k⟩

#print axioms reached_first_visit

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
