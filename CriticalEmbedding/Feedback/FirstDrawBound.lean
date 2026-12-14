import CriticalEmbedding.Feedback.ComplementProfiles
import CriticalEmbedding.Feedback.CarrierSlope

/-! The first actual ordinary Hermite fields on the full moving cutoff.
Take both real positions from the same two-row solution. -/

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

structure CarrierSlopes (c s : X → ℝ) (ξ : StrongDual ℝ X) (δ B γ : ℝ) (x : X) : Prop where
  cosine : |c x| ≤ B*δ
  sine : |s x| ≤ B*δ
  real : ‖δ • fderiv ℝ s x - c x • ξ‖ ≤ B*δ*γ
  imag : ‖δ • fderiv ℝ c x + s x • ξ‖ ≤ B*δ*γ

theorem CarrierSlopes.rotate {c s : X → ℝ} {ξ : StrongDual ℝ X} {δ B γ : ℝ} {x : X}
    (p : CarrierSlopes c s ξ δ B γ x) :
    CarrierSlopes s (-c) ξ δ B γ x := by
  refine ⟨p.sine,by rw [Pi.neg_apply,abs_neg];exact p.cosine,?_,?_⟩
  · have eq : δ • fderiv ℝ (-c) x - s x • ξ = -(δ • fderiv ℝ c x + s x • ξ) := by
      rw [fderiv_neg]
      apply ContinuousLinearMap.ext
      intro u
      change δ * (-(fderiv ℝ c x u)) - s x * ξ u = -(δ * (fderiv ℝ c x u) + s x * ξ u)
      ring
    rw [eq,norm_neg]
    exact p.imag
  · have eq : δ • fderiv ℝ s x + (-c) x • ξ = δ • fderiv ℝ s x - c x • ξ := by
      apply ContinuousLinearMap.ext
      intro u
      change δ * (fderiv ℝ s x u) + (-c x) * ξ u = δ * (fderiv ℝ s x u) - c x * ξ u
      ring
    rw [eq]
    exact p.real

#print axioms CarrierSlopes.rotate

theorem actual_carrier_slopes (m : PolynomialMark (Fin 1) n (criticalDim n)) (z x : X) (w : Pos)
    {B γ : ℝ} (one : 1 ≤ B) (positive : ∀ y, 0 ≤ m.damping y y)
    (size : (‖m.damping‖ + ‖m.chirp‖)*‖x-z‖ ≤ B*γ) :
    CarrierSlopes (registeredGroundCarrier m (fun _ => 1) 0 w z false)
      (registeredGroundCarrier m (fun _ => 1) 0 w z true) m.frequency ((w:ℝ)^2) B γ x := by
  obtain ⟨c,s,re,im⟩ := gaussian_carrier_slopes m w z x positive
  have amount : (w:ℝ)^2 ≤ B*(w:ℝ)^2 := le_mul_of_one_le_left (sq_nonneg _) one
  have bound := (mul_le_mul_of_nonneg_left size (sq_nonneg (w:ℝ))).trans_eq
    (by ring : (w:ℝ)^2*(B*γ) = B*(w:ℝ)^2*γ)
  exact ⟨c.trans amount,s.trans amount,re.trans bound,im.trans bound⟩

#print axioms actual_carrier_slopes

/-- On either quadrature, all hypotheses are in the original slow
fields, with no derivative of the unknown output position. -/
theorem priced_draw_symbol (N : NormalMeanChart (n:=n) S k F ob σ)
    (z x : X) (ξ : StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X)
    (c s χ : X → ℝ) (cut : X → X)
    {B δ γ : ℝ} (dp : 0 ≤ δ) (bn : 0 ≤ B) (dg : δ ≤ γ)
    (freq : ‖ξ‖ ≤ B) (norms : ∀ i, ‖b i‖ ≤ B)
    (carrier : CarrierSlopes c s ξ δ B γ x)
    (mask : |χ x| ≤ B) (slope : ‖fderiv ℝ χ x‖ * δ ≤ B*γ) :
    let G := F ∘ (ob.symm : X → M)
    let L := fun y => (registeredSymbolLift N z y).toContinuousLinearMap
    let low := registeredSymbolCut δ b c s
    let extra := fun y => cut y - χ y • low y
    let R := ‖integerFeedbackStressRead N.stress‖
    registeredCenterConnectionPrice G x * δ ≤ B*γ →
    ‖freeGramRightInverse (fderiv ℝ G x)‖ * |σ| ≤ B →
    ‖L x‖ ≤ B → ‖L x-L z‖ ≤ B*γ →
    ‖extra x‖ ≤ complementaryPrice B*δ^2 → ‖fderiv ℝ extra x‖ ≤ complementaryPrice B*δ*γ →
      ‖registeredSlotTail N z δ ξ b c s χ cut x‖ ≤
        symbolErrorCost R (max B (complementaryPrice B)) * δ * γ := by
  intro G L low extra R connection tangent bounded shift value deriv
  let C := max B (complementaryPrice B)
  have bc : B ≤ C := le_max_left ..
  have cc : complementaryPrice B ≤ C := le_max_right ..
  have gn := dp.trans dg
  have ds := mul_le_mul_of_nonneg_right bc dp
  have gs := mul_le_mul_of_nonneg_right bc gn
  have full := mul_le_mul_of_nonneg_right ds gn
  exact symbol_error_bound N z x ξ b c s χ cut dp (bn.trans bc) dg
    (freq.trans bc) (fun i => (norms i).trans bc)
    (carrier.cosine.trans ds) (carrier.sine.trans ds) (carrier.real.trans full)
    (carrier.imag.trans full) (mask.trans bc) (slope.trans gs) (connection.trans gs)
    (tangent.trans bc) (bounded.trans bc) (shift.trans gs)
    (value.trans (mul_le_mul_of_nonneg_right cc (sq_nonneg _)))
    (deriv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc dp) gn))

#print axioms priced_draw_symbol

/-- Error of the first placed position relative to its intended fast
symbol. The estimate holds at every point of the actual chart window. -/
theorem initial_draw_comparison (N : NormalMeanChart (n:=n) S k F ob σ)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (z x : X) (w : Pos)
    (β : Fin 2 → StrongDual ℝ X) (A : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ) (Ω : Set X)
    (U V : M → Y) {B γ : ℝ}
    (one : 1 ≤ B) (scale : (w:ℝ)^2 ≤ γ) (gs : γ ≤ 1)
    (freq : ‖m.frequency‖ ≤ B) (norms : ∀ j, ‖β j‖ ≤ B)
    (positive : ∀ y, 0 ≤ m.damping y y)
    (size : (‖m.damping‖ + ‖m.chirp‖)*‖x-z‖ ≤ B*γ)
    (dχ : DifferentiableAt ℝ χ x) (mask : |χ x| ≤ B) (slope : ‖fderiv ℝ χ x‖ * (w:ℝ)^2 ≤ B*γ)
    (hx : x ∈ Ω)
    (lead : ∀ y, A y = registeredPrimaryScale (registeredPrimaryWidth w) *
      (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) :
    let d₀ := registeredPrimaryWidth w
    let φ := fun _ : Unit => fun x => m.frequency (x-z)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let cov := ordinaryReturnCovectors z d₀ β carrier A 0 a b
    let sharp := (InnerProductSpace.toDual ℝ X).symm
    let c := registeredGroundCarrier m (fun _ => 1) 0 w z false
    let s := registeredGroundCarrier m (fun _ => 1) 0 w z true
    let y := GaussianPrimary.offset z d₀
    let p := fun x => (carrier x).re • a (y x) - (carrier x).im • b (y x)
    let q := fun x => (carrier x).re • b (y x) + (carrier x).im • a (y x)
    let J := fun x => χ x • (cov x).1
    let K := fun x => χ x • (cov x).2
    let G := F ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let δ := (w:ℝ)^2
    let P := fun r t x => registeredSymbolLift N z z (registeredSymbolFast N.stress m.frequency β r t x)
    let T := registeredSlotTail N z δ m.frequency β
    RegisteredSlotRepresentatives N.stress (N.metric z) σ G N.frame str ob Ω χ
      cov carrier 0 0 U V →
    let L := fun y => (registeredSymbolLift N z y).toContinuousLinearMap
    let E₀ := symbolErrorCost ‖integerFeedbackStressRead N.stress‖ (max B (complementaryPrice B))
    registeredCenterConnectionPrice G x * δ ≤ B*γ →
    ‖freeGramRightInverse (fderiv ℝ G x)‖ * |σ| ≤ B →
    ‖L x‖ ≤ B → ‖L x-L z‖ ≤ B*γ →
    (d₀:ℝ) ≤ 1 →
    ‖a (y x)‖ ≤ (d₀:ℝ)^2*(B*γ) → ‖fderiv ℝ a (y x)‖ ≤ (d₀:ℝ)^2*(B*γ) →
    ‖b (y x)‖ ≤ (d₀:ℝ)^2*(B*γ) → ‖fderiv ℝ b (y x)‖ ≤ (d₀:ℝ)^2*(B*γ) →
      ‖U (ob.symm x) - χ x • P c s x‖ ≤ E₀*δ*γ ∧
      ‖V (ob.symm x) - χ x • P s (-c) x‖ ≤ E₀*δ*γ := by
  intro d₀ φ wave carrier cov sharp c s y p q J K G str δ P T fields L E₀
    conn lift normL drift short va da vb db
  have draw := registered_fine_draw m m.frequency z w (fun _ => 1)
    contDiff_const (fun _ _ => rfl) β A a b rfl lead
  obtain ⟨first,second,total⟩ :=
    registered_first_draw_position N draw χ Ω U V fields
  obtain ⟨right,left⟩ := total x hx dχ
  have bn := zero_le_one.trans one
  have dp := sq_nonneg (w:ℝ)
  have gn := dp.trans scale
  obtain ⟨r,t⟩ := complementary_pair_at w χ a b m.frequency z x bn gn gs freq dχ mask slope
    short va da vb db
  have shapes := actual_carrier_slopes m z x w one positive size
  have compare (f g : X → ℝ) (cut : X → X) (u : X → StrongDual ℝ X)
      (slopes : CarrierSlopes f g m.frequency δ B γ x)
      (same : ∀ y, cut y - χ y • registeredSymbolCut δ β f g y =
        χ y • ((d₀:ℝ)^2 • sharp (u y)))
      (amount : let diff := fun y => χ y • ((d₀:ℝ)^2 • sharp (u y))
        ‖diff x‖ ≤ complementaryPrice B*δ^2 ∧ ‖fderiv ℝ diff x‖ ≤ complementaryPrice B*δ*γ) :
      ‖T f g χ cut x‖ ≤ E₀*δ*γ := by
    have eq := funext same
    apply priced_draw_symbol N z x m.frequency β f g χ cut dp bn scale freq norms slopes
      mask slope conn lift normL drift
    · rw [eq]
      exact amount.1
    · rw [eq]
      exact amount.2
  rw [right,left,add_sub_cancel_left,add_sub_cancel_left]
  exact ⟨compare c s J p shapes first r,compare s (-c) K q shapes.rotate second t⟩

#print axioms initial_draw_comparison

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
