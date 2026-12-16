import CriticalEmbedding.Feedback.CarrierDifference
import CriticalEmbedding.Feedback.VisitColumn

/-! Compare two positions on the open set of their common chart.
The real and imaginary positions are kept separate, and neither
representative is differentiated at another chart's phase. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000

section EnvelopeComparison
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}


def doubleVisitPhase (d : Pos) (c : X) (ξ : StrongDual ℝ X) :=
  materialIntegerPhase (Finsupp.single () (2:ℤ))
    (fun _ : Unit => fun y => ξ (y-c)) (fun _ => (d:ℝ)^2)

def SlowPair (J : ℕ) (d : Pos) (c : X) (ξ : StrongDual ℝ X) (O : Set X)
    (F H : X → Y) (K : ℝ) : Prop :=
  ∃ A B : X → Y,
    ForcingJet (J+1) d O O A ((d:ℝ)^2*K) ∧
    ForcingJet (J+1) d O O B ((d:ℝ)^2*K) ∧
    ∀ x ∈ O, F x = (doubleVisitPhase d c ξ x).re • A x + (-(doubleVisitPhase d c ξ x).im) • B x ∧
      H x = (doubleVisitPhase d c ξ x).im • A x + (doubleVisitPhase d c ξ x).re • B x

namespace SlowPair
variable {J : ℕ} {d : Pos} {c : CriticalEmbedding.E n} {ξ : StrongDual ℝ (CriticalEmbedding.E n)}
  {O : Set (CriticalEmbedding.E n)}
  {F H P Q : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n)} {K E₀ freq : ℝ}

theorem increase (paid : SlowPair J d c ξ O F H K) (le : K ≤ E₀) :
    SlowPair J d c ξ O F H E₀ := by
  rcases paid with ⟨A,B,ca,cb,eq⟩
  have cap := mul_le_mul_of_nonneg_left le (sq_nonneg (d:ℝ))
  exact ⟨A,B,ForcingJet.increase ca cap,ForcingJet.increase cb cap,eq⟩

/-- Read fewer derivatives of the two already paid slow profiles.
Their carrier, width, coefficient functions and original charge stay fixed. -/
theorem lower_order (paid : SlowPair J d c ξ O F H K) {N : ℕ} (le : N ≤ J) :
    SlowPair N d c ξ O F H K := by
  rcases paid with ⟨A,B,ca,cb,eq⟩
  have fixed : max 1 ((d:ℝ)/(d:ℝ))=1 :=
    max_eq_left ((div_le_one d.property).mpr le_rfl)
  have lo : N+1 ≤ J+1 := Nat.succ_le_succ le
  refine ⟨A,B,?_,?_,eq⟩
  · simpa only [fixed,one_pow,one_mul] using
      (ca.change_width (v:=d) lo (Subset.rfl : O⊆O) (Subset.rfl : O⊆O))
  · simpa only [fixed,one_pow,one_mul] using
      (cb.change_width (v:=d) lo (Subset.rfl : O⊆O) (Subset.rfl : O⊆O))

theorem absent (nn : 0 ≤ K) : SlowPair J d c ξ O 0 0 K := by
  have cost : ‖(0:Y)‖ ≤ (d:ℝ)^2*K := by rw [norm_zero]; positivity
  have z : ForcingJet (J+1) d O O (0 : X → Y) ((d:ℝ)^2*K) :=
    (ForcingJet.const (0:Y)).increase cost
  exact ⟨0,0,z,z,fun _ _ => by simp only [Pi.zero_apply,smul_zero,zero_add,and_self]⟩

theorem positions (paid : SlowPair J d c ξ O F H K) {x : X} (hx : x ∈ O) :
    ‖F x‖ ≤ (d:ℝ)^2*(2*K) ∧ ‖H x‖ ≤ (d:ℝ)^2*(2*K) := by
  rcases paid with ⟨A,B,ca,cb,eq⟩
  let phase := doubleVisitPhase d c ξ
  have unit : ‖phase x‖ = 1 := materialIntegerPhase_unit _ _ _ x
  have u := (Complex.abs_re_le_norm (phase x)).trans_eq unit
  have v := (Complex.abs_im_le_norm (phase x)).trans_eq unit
  have bound₀ (u : X → Y) (cost : ForcingJet (J+1) d O O u ((d:ℝ)^2*K)) :
      ‖u x‖ ≤ (d:ℝ)^2*K := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using cost.budget.2.2 0 (Nat.zero_le _) x hx
  have price (a b : ℝ) (na : |a| ≤ 1) (nb : |b| ≤ 1) :
      ‖a • A x + b • B x‖ ≤ (d:ℝ)^2*(2*K) := by
    have bound (t : ℝ) (nt : |t| ≤ 1) (z : Y) : ‖t • z‖ ≤ ‖z‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) nt
    rw [two_mul,mul_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((bound a na _).trans (bound₀ _ ca))
      ((bound b nb _).trans (bound₀ _ cb)))
  rw [(eq x hx).1,(eq x hx).2]
  exact ⟨price _ _ u (by rw [abs_neg];exact v),price _ _ v u⟩

theorem velocity_change (later : SlowPair J d c ξ O F H K)
    (older : SlowPair J d c ξ O P Q K) (hf : ‖ξ‖ ≤ freq)
    (op : IsOpen O) {x : X} (hx : x ∈ O) (nn : 0 ≤ E₀)
    (gap : ‖F x-P x‖ ≤ (d:ℝ)^2*E₀ ∧ ‖H x-Q x‖ ≤ (d:ℝ)^2*E₀) :
    let price := 4*((d:ℝ)*K) + 2*freq*E₀
    ‖fderiv ℝ (F-P) x‖ ≤ price ∧ ‖fderiv ℝ (H-Q) x‖ ≤ price := by
  obtain ⟨A,B,ca,cb,a⟩ := later
  obtain ⟨C,D₁,cc,cd,b⟩ := older
  exact carrier_value_to_velocity d c ξ hf O op x hx F H P Q A B C D₁ nn ca cb cc cd
    (materialIntegerPhase_unit _ _ _ x) (fun y hy => ⟨(a y hy).1,(a y hy).2,b y hy⟩)
    gap.1 gap.2

theorem velocity (paid : SlowPair J d c ξ O F H K) (hf : ‖ξ‖ ≤ freq)
    (op : IsOpen O) {x : X} (hx : x ∈ O) (nn : 0 ≤ K) :
    let price := 4*((d:ℝ)*K) + 2*freq*(2*K)
    ‖fderiv ℝ F x‖ ≤ price ∧ ‖fderiv ℝ H x‖ ≤ price := by
  have result := paid.velocity_change (absent nn) hf op hx (E₀:=2*K) (by positivity)
    (by simpa only [Pi.zero_apply,sub_zero] using paid.positions hx)
  simpa only [sub_zero] using result

#print axioms positions
#print axioms velocity_change
#print axioms velocity

end SlowPair
end EnvelopeComparison

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
