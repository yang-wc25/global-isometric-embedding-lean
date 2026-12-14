import CriticalEmbedding.Feedback.NormalPriceRows
import CriticalEmbedding.Feedback.FirstDrawBound

/-! Substitute the actual purchased normal rows and the first Hermite
rectangle into the two first-position estimates. -/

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


/-- The four solved profiles at a single spatial weight. The total
includes all derivatives from zero through the last extra derivative. -/
def RegisteredProfileCosts (J w : ℕ) (A B : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) (bill : ℝ) : Prop :=
  let amount := fun l => (SchwartzMap.seminorm ℂ w l A + SchwartzMap.seminorm ℂ w l B) +
    (SchwartzMap.seminorm ℝ w l a + SchwartzMap.seminorm ℝ w l b)
  (∑ l ∈ Finset.range (J+2), amount l) ≤ bill ∧
    ∀ l ≤ J+1, amount l ≤ bill ∧
      SchwartzMap.seminorm ℂ w l A ≤ bill ∧ SchwartzMap.seminorm ℂ w l B ≤ bill ∧
      SchwartzMap.seminorm ℝ w l a ≤ bill ∧ SchwartzMap.seminorm ℝ w l b ≤ bill

theorem RegisteredProfileCosts.mono {J w : ℕ} {A B : SchwartzMap X ℂ}
    {a b : SchwartzMap X (StrongDual ℝ X)} {bill cap : ℝ}
    (paid : RegisteredProfileCosts J w A B a b bill) (le : bill ≤ cap) :
    RegisteredProfileCosts J w A B a b cap := by
  refine ⟨paid.1.trans le,?_⟩
  intro l hl
  obtain ⟨row,hA,hB,ha,hb⟩ := paid.2 l hl
  exact ⟨row.trans le,hA.trans le,hB.trans le,ha.trans le,hb.trans le⟩

theorem RegisteredProfileCosts.first_order {J : ℕ} {A B : SchwartzMap X ℂ}
    {a b : SchwartzMap X (StrongDual ℝ X)} {C : ℝ}
    (paid : RegisteredProfileCosts J 0 A B a b C) (x : X) :
    ‖a x‖ ≤ C ∧ ‖fderiv ℝ a x‖ ≤ C ∧ ‖b x‖ ≤ C ∧ ‖fderiv ℝ b x‖ ≤ C := by
  obtain ⟨_,_,_,av,bv⟩ := paid.2 0 (Nat.zero_le _)
  obtain ⟨_,_,_,ad,bd⟩ := paid.2 1 (Nat.succ_le_succ (Nat.zero_le _))
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using (SchwartzMap.le_seminorm ℝ 0 0 a x).trans av
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_one] using (SchwartzMap.le_seminorm ℝ 0 1 a x).trans ad
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using (SchwartzMap.le_seminorm ℝ 0 0 b x).trans bv
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_one] using (SchwartzMap.le_seminorm ℝ 0 1 b x).trans bd

theorem registered_first_charge {ℓ : ℕ} (d : Pos) (bill : Fin (ℓ+1) → ℝ)
    (nn : ∀ i, 0 ≤ bill i) {γ : ℝ}
    (paid : (d:ℝ)*bill 0 + (∑ i : Fin (ℓ+1) with 0 < i.val, bill i) ≤ (d:ℝ)^3*γ) :
    bill 0 ≤ (d:ℝ)^2*γ := by
  have remaining := Finset.sum_nonneg
    (s := Finset.univ.filter (fun i : Fin (ℓ+1) => 0 < i.val)) (f:=bill) (fun i _ => nn i)
  exact le_of_mul_le_mul_left
    (((le_add_of_nonneg_right remaining).trans paid).trans_eq (by ring)) d.property

#print axioms RegisteredProfileCosts.first_order
#print axioms registered_first_charge
theorem purchased_draw_comparison {degree ℓ order : ℕ} (N : NormalMeanChart (n:=n) S k F ob σ)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (z x : X) (w : Pos)
    (β : Fin 2 → StrongDual ℝ X) (A : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ) (Ω : Set X)
    (U V : M → Y) {B γ : ℝ}
    (Z : Set X) (inside : Z ⊆ N.domain) (convex : Convex ℝ Z)
    (reg : ∀ p ∈ Z, ContDiffAt ℝ ∞ (F ∘ (ob.symm : X → M)) p)
    (grade : 1 ≤ order) {rowCost inverseCost t : ℝ}
    (purchase : PurchasedNormalRowBounds N (N.metric z) order Z t rowCost inverseCost)
    (v : Pos) (fit : (v:ℝ) ≤ 2*t) (hz : z ∈ Z) (hit : x ∈ Z)
    (distance : ‖x-z‖/v ≤ γ)
    (bill : Fin (ℓ+1) → ℝ) (nn : ∀ i, 0 ≤ bill i)
    (profile : RegisteredProfileCosts degree 0 A 0 a b (bill 0))
    (reserve : 2*inverseCost*(1+rowCost) ≤ B)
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
    let c := registeredGroundCarrier m (fun _ => 1) 0 w z false
    let s := registeredGroundCarrier m (fun _ => 1) 0 w z true
    let G := F ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let δ := (w:ℝ)^2
    let P := fun r t x => registeredSymbolLift N z z (registeredSymbolFast N.stress m.frequency β r t x)
    RegisteredSlotRepresentatives N.stress (N.metric z) σ G N.frame str ob Ω χ
      cov carrier 0 0 U V →
    let E₀ := symbolErrorCost ‖integerFeedbackStressRead N.stress‖ (max B (complementaryPrice B))
    registeredCenterConnectionPrice G x * δ ≤ B*γ →
    ‖freeGramRightInverse (fderiv ℝ G x)‖ * |σ| ≤ B →
    (d₀:ℝ) ≤ 1 →
    (d₀:ℝ)*bill 0 + (∑ i : Fin (ℓ+1) with 0 < i.val, bill i) ≤ (d₀:ℝ)^3*γ →
      ‖U (ob.symm x) - χ x • P c s x‖ ≤ E₀*δ*γ ∧
      ‖V (ob.symm x) - χ x • P s (-c) x‖ ≤ E₀*δ*γ := by
  intro d₀ φ wave carrier cov c s G str δ P fields E₀ conn lift short paid
  have nr : 0 ≤ rowCost := (purchase.2 v fit Z Subset.rfl).1.1
  have ni : 0 ≤ inverseCost :=
    (norm_nonneg (metricRowRightInverse (N.metric z) (N.row z))).trans (purchase.1 z hz).2.2.1
  have bounds := purchase.symbol_displacement grade inside convex reg v fit hz hit rfl
  have cap : 2*inverseCost ≤ B :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ 2*inverseCost)
      (le_add_of_nonneg_right nr : 1 ≤ 1+rowCost)).trans reserve
  have delta := bounds.2.trans (mul_le_mul reserve distance
    (div_nonneg (norm_nonneg _) v.property.le) (zero_le_one.trans one))
  have first := registered_first_charge d₀ bill nn paid
  have allowed : bill 0 ≤ (d₀:ℝ)^2*(B*γ) :=
    first.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left ((sq_nonneg _).trans scale) one) (sq_nonneg _))
  obtain ⟨va,da,vb,db⟩ := (profile.mono allowed).first_order (GaussianPrimary.offset z d₀ x)
  exact initial_draw_comparison N m z x w β A a b χ Ω U V one scale gs freq norms
    positive size dχ mask slope hx lead fields conn lift (bounds.1.trans cap) delta short va da vb db

#print axioms purchased_draw_comparison

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
