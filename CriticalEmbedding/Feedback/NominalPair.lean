import CriticalEmbedding.Feedback.DrawScale
import CriticalEmbedding.Feedback.SlotPayments
import CriticalEmbedding.Convergence.PhysicalPrimaryVelocityTables

/-! Read a physical Gaussian placement on the double clock of the Hermite fields. -/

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
open Endpoint.GaussianPrimary

theorem double_visit_phase_eq (w : Pos) (z : X) (ξ : StrongDual ℝ X) (x : X) :
    doubleVisitPhase (registeredPrimaryWidth w) z ξ x =
      Complex.exp (((GaussianPrimary.phase ξ z x / (w:ℝ)^2 : ℝ):ℂ)*Complex.I) := by
  let d := registeredPrimaryWidth w
  let m := Finsupp.single () (2:ℤ)
  let φ := fun _ : Unit => fun y => ξ (y-z)
  let wave := fun _ : Unit => (d:ℝ)^2
  have a := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp m φ wave) x
  have eq : doubleVisitPhase d z ξ x =
      Complex.exp (Complex.I*(((2:ℝ)*ξ (x-z)/(d:ℝ)^2:ℝ):ℂ)) := by
    simpa [doubleVisitPhase,m,materialIntegerPhase,Finsupp.prod,φ,wave] using a
  rw [eq,mul_comm Complex.I]
  congr 3
  unfold d GaussianPrimary.phase
  rw [registeredPrimaryWidth_sq]
  field_simp

#print axioms double_visit_phase_eq

def nominalSlowPrice (J : ℕ) (C : ℝ) := (2:ℝ)^(J+1)*C

theorem nominal_amplitude (J : ℕ) (w : Pos) (z : X) (O : Set X) (A : X → Y) {C : ℝ}
    (jet : ForcingJet (J+1) (⟨1,one_pos⟩:Pos) univ univ (fun y => GaussianPrimary.envelope y • A y) C) :
    let d := registeredPrimaryWidth w
    ForcingJet (J+1) d O O (positionAmplitude A z w) ((d:ℝ)^2*nominalSlowPrice J C) := by
  intro d
  have localJet : ForcingJet (J+1) (⟨1,one_pos⟩:Pos) univ (GaussianPrimary.offset z w '' O)
      (fun y => GaussianPrimary.envelope y • A y) C :=
    ⟨jet.smooth,jet.budget.1,jet.budget.2.1,fun i hi x _ => jet.budget.2.2 i hi x (mem_univ _)⟩
  have raw := gaussianPrimary_positionAmplitude_slow (J+1) w z A O univ O isOpen_univ
    (fun _ _ => mem_univ _) Subset.rfl C localJet
  have cn := jet.budget.2.1
  have hi : (d:ℝ) ≤ 2*(w:ℝ) := by
    nlinarith only [show (d:ℝ)^2 = 2*(w:ℝ)^2 from registeredPrimaryWidth_sq w,
      w.property,sq_nonneg (w:ℝ)]
  have fit := raw.change_width (v:=d) (le_refl _) Subset.rfl Subset.rfl
  refine fit.increase ?_
  calc
    _ ≤ (2:ℝ)^(J+1)*((w:ℝ)^2*C) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (max_le (by norm_num) ((div_le_iff₀ w.property).mpr hi)) _) (mul_nonneg (sq_nonneg _) cn)
    _ = (w:ℝ)^2*nominalSlowPrice J C := by unfold nominalSlowPrice; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by rw [show (d:ℝ)^2 = 2*(w:ℝ)^2 from registeredPrimaryWidth_sq w];nlinarith)
      (by unfold nominalSlowPrice;positivity)

#print axioms nominal_amplitude

theorem nominal_pair (J : ℕ) (w : Pos) (z : X) (ξ : StrongDual ℝ X)
    (A B F H : X → Y) (O : Set X) {C : ℝ}
    (re : ForcingJet (J+1) (⟨1,one_pos⟩:Pos) univ univ (fun y => GaussianPrimary.envelope y • A y) C)
    (im : ForcingJet (J+1) (⟨1,one_pos⟩:Pos) univ univ (fun y => GaussianPrimary.envelope y • B y) C)
    (fr : EqOn F (GaussianPrimary.realPosition ξ A B z w) O)
    (hi : EqOn H (GaussianPrimary.imagPosition ξ A B z w) O) :
    SlowPair J (registeredPrimaryWidth w) z ξ O F H (nominalSlowPrice J C) := by
  refine ⟨positionAmplitude A z w,positionAmplitude B z w,nominal_amplitude J w z O A re,
    nominal_amplitude J w z O B im,?_⟩
  intro x hx
  rw [fr hx,hi hx,double_visit_phase_eq]
  constructor <;> ext i <;>
    simp [GaussianPrimary.realPosition,GaussianPrimary.imagPosition,PiLp.smul_apply,
      Complex.mul_re,Complex.mul_im,smul_eq_mul] <;> ring

#print axioms nominal_pair

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
