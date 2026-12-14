import CriticalEmbedding.Endpoint.RegisteredReturnCovectors
import CriticalEmbedding.Endpoint.PhysicalPrimaryMetricSum
import CriticalEmbedding.Endpoint.PhysicalPrimaryStressBudget
import CriticalEmbedding.Endpoint.SpatialPrimaryPolarization
import CriticalEmbedding.Endpoint.PrimaryWaveStress
import CriticalEmbedding.Feedback.CarrierDifference

/-! The first actual Hermite position, including both complementary
covectors and its exact pointwise remainder in the native chart. -/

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

/-- Native phase and damping are kept together.  Only the coefficient
multiplying the sine will be transported. -/
def registeredGroundCarrier (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (ρ : ℝ) (d : {s : ℝ // 0<s}) (z : X) (sine : Bool) (x : X) : ℝ :=
  let y := GaussianPrimary.offset z d x
  let t := m.frequency (x-z)/(d:ℝ)^2 + m.chirp y y/2
  ((d:ℝ)^2 * χ (ρ • y) * Real.exp (-(m.damping y y)/2)) *
    (if sine then Real.sin t else Real.cos t)

set_option maxHeartbeats 2500000 in
theorem registered_ground_carrier (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ) (unit : ∀ x : X, ‖x‖ < 1 → χ x = 1)
    (ρ : ℝ) (d : {s : ℝ // 0<s}) (z : X) :
    let c := registeredGroundCarrier m χ ρ d z false
    let s := registeredGroundCarrier m χ ρ d z true
    ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ s ∧ c z = (d:ℝ)^2 ∧ s z = 0 ∧
      fderiv ℝ c z = 0 ∧ fderiv ℝ s z = m.frequency := by
  intro c s
  let y := GaussianPrimary.offset z d
  let g := fun x => χ (ρ • y x)
  let q := fun (B : X →L[ℝ] StrongDual ℝ X) (x : X) => B (y x) (y x)
  let a := fun x => (d:ℝ)^2 * g x * Real.exp (-(q m.damping x)/2)
  let t := fun x => m.frequency (x-z)/(d:ℝ)^2 + q m.chirp x/2
  have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have sg : ContDiff ℝ ∞ g := smooth.comp (sy.const_smul ρ)
  have sq (B : X →L[ℝ] StrongDual ℝ X) : ContDiff ℝ ∞ (q B) :=
    (B.contDiff.comp sy).clm_apply sy
  have sa : ContDiff ℝ ∞ a :=
    (contDiff_const.mul sg).mul (((sq m.damping).neg.div_const 2).exp)
  have st : ContDiff ℝ ∞ t :=
    ((m.frequency.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _).add
      ((sq m.chirp).div_const 2)
  have yz : y z = 0 := by simp [y,GaussianPrimary.offset]
  have eq : g =ᶠ[𝓝 z] (fun _ => 1) := by
    have small : ∀ᶠ x in 𝓝 z, ‖ρ • y x‖ < 1 :=
      (sy.continuous.const_smul ρ).norm.continuousAt.eventually
        (gt_mem_nhds (by simp [yz] : ‖ρ • y z‖ < 1))
    filter_upwards [small] with x hx using unit _ hx
  have dg : HasFDerivAt g (0 : StrongDual ℝ X) z :=
    (hasFDerivAt_const (1:ℝ) z).congr_of_eventuallyEq eq
  have dq (B : X →L[ℝ] StrongDual ℝ X) : HasFDerivAt (q B) (0 : StrongDual ℝ X) z := by
    have deriv := (sq B).differentiable (by simp) z
    suffices h : fderiv ℝ (q B) z = 0 by exact h ▸ deriv.hasFDerivAt
    ext u
    change (fderiv ℝ (fun t => (B ∘ y) t (y t)) z) u = _
    rw [fderiv_clm_apply ((B.contDiff.comp sy).differentiable (by simp) z)
      (sy.differentiable (by simp) z)]
    simp [yz]
  have da : HasFDerivAt a (0 : StrongDual ℝ X) z := by
    unfold a
    simp only [div_eq_inv_mul]
    have paid := (dg.const_mul ((d:ℝ)^2)).mul ((dq m.damping).neg.const_mul (2:ℝ)⁻¹).exp
    simp at paid ⊢
    exact paid
  have dt : HasFDerivAt t (((d:ℝ)^2)⁻¹ • m.frequency) z := by
    unfold t
    simp only [div_eq_inv_mul]
    have paid := ((m.frequency.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)).const_mul
        ((d:ℝ)^2)⁻¹).add ((dq m.chirp).const_mul (2:ℝ)⁻¹)
    simp [Function.comp_def] at paid ⊢
    exact paid
  have az : a z = (d:ℝ)^2 := by simp [a,eq.eq_of_nhds,q,yz]
  have tz : t z = 0 := by simp [t,q,yz]
  change ContDiff ℝ ∞ (fun x => a x * Real.cos (t x)) ∧
    ContDiff ℝ ∞ (fun x => a x * Real.sin (t x)) ∧ a z * Real.cos (t z) = _ ∧
    a z * Real.sin (t z) = _ ∧ fderiv ℝ (fun x => a x * Real.cos (t x)) z = _ ∧
      fderiv ℝ (fun x => a x * Real.sin (t x)) z = _
  refine ⟨sa.mul st.cos,sa.mul st.sin,by simp [az,tz],by simp [tz],?_,?_⟩
  · refine (da.mul dt.cos).fderiv.trans ?_
    simp [tz]
  · refine (da.mul dt.sin).fderiv.trans ?_
    simp [tz,az,smul_smul,pow_ne_zero 2 d.property.ne']

#print axioms registered_ground_carrier

/-- The ordinary two-row solver differentiates a carrier at frequency
two. This width converts it to the original first harmonic. -/
def registeredPrimaryWidth (w : Pos) : Pos :=
  ⟨Real.sqrt (2*(w:ℝ)^2),Real.sqrt_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos w.property))⟩

theorem registeredPrimaryWidth_sq (w : Pos) :
    (registeredPrimaryWidth w : ℝ)^2 = 2*(w:ℝ)^2 := Real.sq_sqrt (by positivity)

#print axioms registeredPrimaryWidth_sq

/-- Read the leading coefficient at the width of the actual draw.
The two complementary covectors retain their relative signs. -/
def RegisteredFineDraw (m : PolynomialMark (Fin 1) n (criticalDim n))
    (ξ : StrongDual ℝ X) (c : X) (w : Pos) (χ : X → ℝ)
    (β : Fin 2 → StrongDual ℝ X) (A : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) : Prop :=
  let d₀ := registeredPrimaryWidth w
  let φ := fun _ : Unit => fun u => ξ (u-c)
  let wave := fun _ : Unit => (d₀:ℝ)^2
  let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
  let cov := ordinaryReturnCovectors c d₀ β carrier A 0 a b
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  m.frequency = ξ ∧ ∀ ρ : ℝ,
    let re := registeredGroundCarrier m χ ρ w c false
    let im := registeredGroundCarrier m χ ρ w c true
    re c = (w:ℝ)^2 ∧ im c = 0 ∧ fderiv ℝ re c = 0 ∧ fderiv ℝ im c = ξ ∧
    ∀ x : X,
      let y := GaussianPrimary.offset c d₀ x
      let g := χ (ρ • GaussianPrimary.offset c w x)
      let r := (carrier x).re • a y - (carrier x).im • b y
      let s := (carrier x).re • b y + (carrier x).im • a y
      (g:ℂ)*(Complex.I*(2/((d₀:ℝ):ℂ)) * (carrier x * A y)) =
        (re x:ℂ) + Complex.I*(im x:ℂ) ∧
      g • (cov x).1 = (w:ℝ)^2 • (im x • sharp (β 0) + re x • sharp (β 1)) +
        (d₀:ℝ)^2 • (g • sharp r) ∧
      g • (cov x).2 = (w:ℝ)^2 • (-(re x • sharp (β 0)) + im x • sharp (β 1)) +
        (d₀:ℝ)^2 • (g • sharp s)

#print axioms RegisteredFineDraw

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
