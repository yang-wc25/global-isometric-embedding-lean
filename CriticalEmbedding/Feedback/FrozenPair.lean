import CriticalEmbedding.Feedback.FirstDrawBound

/-! Actual uncorrected Gaussian position with a mask in physical coordinates. -/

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



/-- Moving the sine column at half its tangent speed preserves *both*
central velocities. -/
def registeredMovingPosition (a b : X → ℝ) (z : X) (A B : Y)
    («D» : X →L[ℝ] Y) (x : X) : Y :=
  a x • A + b x • (B + (1/2:ℝ) • «D» (x-z))

set_option maxHeartbeats 1800000 in
/-- Zero transport recovers the old Fin 1 packet on the entire chart,
including the original cutoff outside the carrier. -/
theorem registered_moving_frozen (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (coord : Fin n → StrongDual ℝ X)
    (ρ : ℝ) (d : {s:ℝ // 0<s}) (z : X) :
    let c := registeredGroundCarrier m χ ρ d z false
    let s := registeredGroundCarrier m χ ρ d z true
    let amp := fun side => (fun y : X => χ (ρ • y)) •
      m.chartAmplitude χ coord (fun _ => 0) (fun _ _ => 0) false side 0
    GaussianPrimary.realPosition m.frequency (amp false) (amp true) z d =
      registeredMovingPosition c (-s) z (m.realCoeff 0) (m.imagCoeff 0) 0 ∧
    GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z d =
      registeredMovingPosition c s z (m.imagCoeff 0) (m.realCoeff 0) 0 := by
  intro c s amp
  have value (x : X) (side : Bool) :
      let y := GaussianPrimary.offset z d x
      GaussianPrimary.positionAmplitude (amp side) z d x =
        ((d:ℝ)^2 * χ (ρ • y) * Real.exp (-(m.damping y y)/2)) •
          m.chirped coord (fun _ => 0) (fun _ _ => 0) side y := by
    intro y
    have fac : GaussianPrimary.envelope y * relativeFactor (fun t => m.damping t t) y =
        Real.exp (-(m.damping y y)/2) := by
      unfold GaussianPrimary.envelope relativeFactor
      rw [← Real.exp_add]
      congr 1
      ring
    change (d:ℝ)^2 • (GaussianPrimary.envelope y • (χ (ρ • y) •
      m.chartAmplitude χ coord (fun _ => 0) (fun _ _ => 0) false side 0 y)) = _
    rw [← fac]
    simp only [PolynomialMark.chartAmplitude,Bool.false_eq_true,if_false,smul_smul]
    congr 1
    ring
  have poly (w : Fin 1 → Y) (y : X) :
      m.polynomial coord (fun _ => 0) (fun _ _ => 0) w y = w 0 := by
    simp [PolynomialMark.polynomial,Fin.sum_univ_one]
  constructor
  · funext x
    rw [(GaussianPrimary.position_rotation m.frequency (amp false) (amp true) z d x).1,
      value x false,value x true]
    simp only [c,s,registeredMovingPosition,registeredGroundCarrier,GaussianPrimary.phase,
      PolynomialMark.chirped,poly,Bool.false_eq_true,if_true,if_false,Pi.neg_apply,
      ContinuousLinearMap.zero_apply,smul_zero,add_zero,Real.sin_add,Real.cos_add]
    module
  · funext x
    rw [(GaussianPrimary.position_rotation m.frequency (amp false) (amp true) z d x).2,
      value x false,value x true]
    simp only [c,s,registeredMovingPosition,registeredGroundCarrier,GaussianPrimary.phase,
      PolynomialMark.chirped,poly,Bool.false_eq_true,if_true,if_false,
      ContinuousLinearMap.zero_apply,smul_zero,add_zero,Real.sin_add,Real.cos_add]
    module

#print axioms registered_moving_frozen

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}

theorem frozen_pair_symbols (N : NormalMeanChart S k F ob σ)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (β : Fin 2 → StrongDual ℝ X)
    (z : X) (w : Pos) (hz : z ∈ N.domain)
    (reg : ContDiffAt ℝ ∞ (F ∘ (ob.symm : X → M)) z)
    (left : m.realCoeff 0 = N.groundVector z m.frequency (β 0))
    (right : m.imagCoeff 0 = N.groundVector z m.frequency (β 1))
    (cut : X → ℝ) (coord : Fin n → StrongDual ℝ X) (x : X) :
    let y := GaussianPrimary.offset z w x
    let amp := fun side => cut • m.chartAmplitude cut coord (fun _ => 0) (fun _ _ => 0) false side 0
    let c := registeredGroundCarrier m (fun _ => 1) 0 w z false
    let s := registeredGroundCarrier m (fun _ => 1) 0 w z true
    let P := fun a b => registeredSymbolLift N z z (registeredSymbolFast N.stress m.frequency β a b x)
    let bound := (‖m.realCoeff 0‖+‖m.imagCoeff 0‖)*(w:ℝ)^2*Real.exp (-(m.damping y y)/2)
    GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w x = cut y • P c s ∧
    GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w x = cut y • P s (-c) ∧
    ‖P c s‖ ≤ bound ∧ ‖P s (-c)‖ ≤ bound := by
  intro y amp c s P bound
  let f := fun side => registeredGroundCarrier m cut 1 w z side
  let E₀ := Real.exp (-(m.damping y y)/2)
  let B := (w:ℝ)^2*E₀
  have size (angle : ℝ) (price : |angle| ≤ 1) : |B*angle| ≤ B := by
    have bn : 0 ≤ B := by unfold B E₀;positivity
    rw [abs_mul,abs_of_nonneg bn]
    exact mul_le_of_le_one_right bn price
  have cosine : |c x| ≤ B := by
    simp only [c, registeredGroundCarrier, mul_one, Bool.false_eq_true,ite_false]
    exact size _ (Real.abs_cos_le_one _)
  have sine : |s x| ≤ B := by
    simp only [s, registeredGroundCarrier, mul_one,ite_true]
    exact size _ (Real.abs_sin_le_one _)
  have polar (a b : X → ℝ) :
      P a b = a x • m.realCoeff 0 - b x • m.imagCoeff 0 := by
    rw [left,right]
    exact registered_symbol_ground N z hz reg m.frequency β a b x
  have scale (side : Bool) : f side x = cut y * registeredGroundCarrier m (fun _ => 1) 0 w z side x := by
    simp only [f,y,registeredGroundCarrier,one_smul,mul_one]
    ring
  let mask := fun side => (fun y : X => cut ((1:ℝ) • y)) •
    m.chartAmplitude cut coord (fun _ => 0) (fun _ _ => 0) false side 0
  have eq : amp = mask := by
    funext side
    simp only [amp,mask,one_smul]
  have both := registered_moving_frozen m cut coord 1 w z
  have pair (a b : X → ℝ) (aa : |a x| ≤ B) (bb : |b x| ≤ B) :
      ‖P a b‖ ≤ bound := by
    rw [polar]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul_of_nonneg_right aa (norm_nonneg _))
      (mul_le_mul_of_nonneg_right bb (norm_nonneg _))).trans_eq (by unfold B E₀ bound;ring)
  refine ⟨?_,?_,pair c s cosine sine,pair s (-c) sine (by rw [Pi.neg_apply,abs_neg];exact cosine)⟩
  · rw [eq,polar]
    change GaussianPrimary.realPosition _ (mask false) (mask true) _ _ _ = _
    have read : GaussianPrimary.realPosition m.frequency (mask false) (mask true) z w x =
        registeredMovingPosition (f false) (-(f true)) z (m.realCoeff 0) (m.imagCoeff 0) 0 x :=
      congrFun both.1 x
    rw [read]
    simp only [registeredMovingPosition,Pi.neg_apply,scale,ContinuousLinearMap.zero_apply,
      smul_zero,add_zero,c,s]
    module
  · rw [eq,polar]
    have read : GaussianPrimary.imagPosition m.frequency (mask false) (mask true) z w x =
        registeredMovingPosition (f false) (f true) z (m.imagCoeff 0) (m.realCoeff 0) 0 x :=
      congrFun both.2 x
    rw [read]
    simp only [registeredMovingPosition,Pi.neg_apply,scale,ContinuousLinearMap.zero_apply,
      smul_zero,add_zero,c,s]
    module

#print axioms frozen_pair_symbols

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
