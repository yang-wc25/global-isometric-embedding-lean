import CriticalEmbedding.Feedback.GaussianGate
import CriticalEmbedding.Feedback.FrozenPair
import CriticalEmbedding.Feedback.ReachedFirstVisit

/-! Match a sum of first Hermite visits to the original spatially masked
Gaussian positions. The real and imaginary fields use a common divisor,
including when the target vanishes at a centre. -/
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


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 3900000


open CriticalEmbedding.Feedback
variable {I : Type*} [Fintype I]

def positionGatePrice (N : ℕ) (α ρ : ℝ) (count : ℕ) (E₀ B C L : ℝ) : ℝ :=
  (count:ℝ)*E₀ + (B+((count:ℝ)*L+1)*gaussianCutPrice N α ρ)*C

theorem match_gate_value
    (w : Pos) (c x : X) (A cut : X → ℝ)
    {h ρ β : ℝ} (hp : 0 < h) (rs : ρ ≤ 1)
    (plateau : ∀ y : X, ‖y‖ < 1 → cut y = 1) :
    let α := fun y => A (c+(w:ℝ) • y) * cut (h^β • y)
    let y := GaussianPrimary.offset c w x
    α y = A x * cut (h^β • y) ∧
      (x ∈ ball c ((w:ℝ)*(ρ*h^(-β))) → α y = A x) := by
  intro α y
  have along : c+(w:ℝ) • y = x := by
    unfold y GaussianPrimary.offset
    rw [smul_smul,mul_inv_cancel₀ w.property.ne',one_smul,add_sub_cancel]
  have eq : α y = A x * cut (h^β • y) := by unfold α;rw [along]
  refine ⟨eq,?_⟩
  intro inside
  have unit : ‖h^β • y‖ < 1 := by
    have bp := Real.rpow_pos_of_pos hp β
    rw [mem_ball,dist_eq_norm] at inside
    have bound : ‖y‖ < ρ*h^(-β) := by
      rw [show y = (w:ℝ)⁻¹ • (x-c) from rfl,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr w.property.le),
        ← div_eq_inv_mul,div_lt_iff₀ w.property,mul_comm]
      exact inside
    rw [norm_smul,Real.norm_of_nonneg bp.le]
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,lt_div_iff₀ bp,mul_comm] at bound
    exact bound.trans_le rs
  rw [eq,plateau _ unit,mul_one]

#print axioms match_gate_value

theorem masked_first_sum (N : NormalMeanChart S k F ob σ)
    (m : PolynomialMark (Fin 1) n (criticalDim n))
    (z x : X) (w : Pos) (β : Fin 2 → StrongDual ℝ X)
    (hz : z ∈ N.domain) (reg : ContDiffAt ℝ ∞ (F ∘ (ob.symm : X → M)) z)
    (left : m.realCoeff 0 = N.groundVector z m.frequency (β 0))
    (right : m.imagCoeff 0 = N.groundVector z m.frequency (β 1))
    (coord : Fin n → StrongDual ℝ X)
    (A cut : X → ℝ) (mask : ∀ x, |A x| ≤ 1) (unitCut : ∀ y, |cut y| ≤ 1)
    (flat : ∀ y : X, ‖y‖ < 1 → cut y = 1)
    (χ : I → X → ℝ) (U V : I → M → Y)
    {α ρ h κ γ : ℝ} (degree : ℕ) (ap : 0 < α)
    (rp : 0 < ρ) (rs : ρ ≤ 1) (hp : 0 < h) (hs : h ≤ 1)
    (high : γ ≤ 2*κ*(degree:ℝ)) (damp : ∀ y, α*‖y‖^2 ≤ m.damping y y)
    (smooth : ∀ i, Continuous (χ i))
    (plateau : ∀ i, ∀ y : X, z + (w:ℝ) • y ∈ tsupport (χ i) → ‖y‖ < ρ*h^(-κ) →
      χ i =ᶠ[𝓝 (z + (w:ℝ) • y)] fun _ => 1)
    (hit : A z ≠ 0 → ∃ i, z ∈ tsupport (χ i))
    {E₀ B C L : ℝ} (en : 0 ≤ E₀) (bn : 0 ≤ B) (cn : 0 ≤ C) (ln : 0 ≤ L)
    (magnitude : ‖m.realCoeff 0‖+‖m.imagCoeff 0‖ ≤ C)
    (live : Finset I) (count : ℕ) (card : live.card ≤ count)
    (edge : ∀ i ∈ live, |χ i x| ≤ L)
    (off : ∀ i, i ∉ live → χ i x = 0 ∧ U i (ob.symm x) = 0 ∧ V i (ob.symm x) = 0)
    (close : |A z-A x| ≤ B*h^γ) :
    let δ := (w:ℝ)^2
    let c := registeredGroundCarrier m (fun _ => 1) 0 w z false
    let s := registeredGroundCarrier m (fun _ => 1) 0 w z true
    let P := fun f g => registeredSymbolLift N z z (registeredSymbolFast N.stress m.frequency β f g x)
    let shape := fun y => A (z+(w:ℝ) • y) * cut (h^κ • y)
    let amp := fun side => shape • m.chartAmplitude shape coord (fun _ => 0) (fun _ _ => 0) false side 0
    let re := GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w
    let im := GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w
    let gain := visitGain χ z (A z)
    let price := positionGatePrice degree α ρ count E₀ B C L
    (∀ i ∈ live, ‖U i (ob.symm x) - χ i x • P c s‖ ≤ E₀*δ*h^γ ∧
          ‖V i (ob.symm x) - χ i x • P s (-c)‖ ≤ E₀*δ*h^γ) →
    ‖(gain • ∑ i, U i) (ob.symm x) - re x‖ ≤ price*δ*h^γ ∧
      ‖(gain • ∑ i, V i) (ob.symm x) - im x‖ ≤ price*δ*h^γ := by
  intro δ c s P shape amp re im gain price visits
  let y := GaussianPrimary.offset z w x
  have gate := match_gate_value (β:=κ) w z x A cut hp rs flat
  have target : |shape y| ≤ 1 := by
    rw [show shape y = A x * cut (h^κ • y) from gate.1,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mask x)).trans (unitCut _)
  have control (inside : x ∈ ball z ((w:ℝ)*(ρ*h^(-κ)))) :
      |A z-shape y| ≤ B*h^γ := by rw [show shape y = A x from gate.2 inside]; exact close
  obtain ⟨ur,vi,pr,pi⟩ := frozen_pair_symbols N m β z w hz reg left right shape coord x
  have applyOne (f : I → M → Y) (value : Y)
      (size : ‖value‖ ≤ (‖m.realCoeff 0‖+‖m.imagCoeff 0‖)*δ*Real.exp (-(m.damping y y)/2))
      (step : ∀ i ∈ live, ‖f i (ob.symm x)-χ i x • value‖ ≤ E₀*δ*h^γ)
      (dead : ∀ i, i ∉ live → f i (ob.symm x) = 0) :
      ‖(gain • ∑ i, f i) (ob.symm x) - shape y • value‖ ≤ price*δ*h^γ := by
    have raw := size.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right magnitude (sq_nonneg _)) (Real.exp_pos _).le)
    rw [Pi.smul_apply,Finset.sum_apply]
    exact local_visit_average χ w z x degree ap rp hp hs high smooth plateau (A z) (mask _) hit
      (m.damping y y) (damp y) (shape y) target bn cn en ln live count card edge control value
      (fun i => f i (ob.symm x)) raw step (fun i hi => ⟨(off i hi).1,dead i hi⟩)
  rw [show re x = shape y • P c s from ur,show im x = shape y • P s (-c) from vi]
  exact ⟨applyOne U _ pr (fun i hi => (visits i hi).1) (fun i hi => (off i hi).2.1),
    applyOne V _ pi (fun i hi => (visits i hi).2) (fun i hi => (off i hi).2.2)⟩

#print axioms masked_first_sum

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
