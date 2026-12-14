import CriticalEmbedding.Feedback.PhysicalOwnerAngles
import CriticalEmbedding.Feedback.PhysicalOwnerGram

/-! The probe coefficients here are scalars on a fixed pair of
derivatives. They do not alter the phases, the carrier labels or
either of the two fields. In particular they need not extend to
characters on the group of labels. -/
noncomputable section
open Set Function IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

theorem owner_paid_direction {k : ℕ} {I : Type*} [Fintype I]
    (K : Submodule ℝ (CriticalEmbedding.E k)) {B : ℝ} (pos : 0 ≤ B)
    (f g : I → CriticalEmbedding.E k) :
    let term := fun (a b : I → ℝ) i => a i • f i + b i • g i
    (∀ a b : I → ℝ, (∀ i, |a i| ≤ 1) → (∀ i, |b i| ≤ 1) →
      let x := term a b
      |∑ i, ∑ j, (inner ℝ (x i) (x j) -
        inner ℝ (K.starProjection (x i)) (K.starProjection (x j)))| ≤ B) →
    ∀ a b : I → ℝ, (∀ i, |a i| ≤ 1) → (∀ i, |b i| ≤ 1) →
    ∀ δ : I → ℝ, (∀ i, |δ i| ≤ 1) →
      let y := ∑ i, δ i • term a b i
      ‖y-K.starProjection y‖ ≤ Real.sqrt B := by
  intro term paid a b ha hb δ hd y
  let test := fun (p : I → ℝ) i => δ i*p i
  have cap (p : I → ℝ) (h : ∀ i, |p i| ≤ 1) (i : I) : |test p i| ≤ 1 := by
    simp only [test,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hd i)).trans (h i)
  have bill := paid (test a) (test b) (cap a ha) (cap b hb)
  have same : y = ∑ i, term (test a) (test b) i := by
    simp only [y,test,term,smul_add,smul_smul]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg B)).mp
  rw [Real.sq_sqrt pos,← real_inner_self_eq_norm_sq,← owner_projection_remainder,same]
  apply (le_abs_self _).trans
  simp only [map_sum,sum_inner]
  simpa only [inner_sum,Finset.sum_sub_distrib] using bill

#print axioms owner_paid_direction

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

theorem owner_residual_quadratures {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (ob : OpenPartialHomeomorph M X) (atlas : ob ∈ maximalAtlas IM ∞ M)
    (z : X) (seen : z ∈ ob.target)
    (smooth : ∀ j, ContMDiff IM IY ∞ (W.imagField j))
    (e : X) (K : Submodule ℝ Y) {B : ℝ} (pos : 0 ≤ B) :
    let vel := fun f : M → Y => fderiv ℝ (f ∘ (ob.symm : X → M)) z e
    (∀ a b : Fin W.count → ℝ, (∀ j, |a j| ≤ 1) → (∀ j, |b j| ≤ 1) →
      let v := fun j => a j • vel (W.realField j) + b j • vel (W.imagField j)
      |∑ i, ∑ j, (inner ℝ (v i) (v j) -
        inner ℝ (K.starProjection (v i)) (K.starProjection (v j)))| ≤ B) →
    let row := fun j => realVelocityCoefficients T ob z e (some j)
    let charge := fun q : Fin W.count → Y =>
      ∀ δ : Fin W.count → ℝ, (∀ i, |δ i| ≤ 1) →
      let y := ∑ i, δ i • q i
      ‖y-K.starProjection y‖ ≤ Real.sqrt B
    charge (fun j => (row j).1) ∧ charge (fun j => (row j).2) := by
  intro vel paid row charge
  let c := fun j => (T.phase j z)⁻¹
  let f := fun j => vel (W.realField j)
  let g := fun j => vel (W.imagField j)
  have unit (j) : ‖c j‖ = 1 := by simp only [c,norm_inv,T.unit,inv_one]
  have re (j) : |(c j).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (unit j)
  have im (j) : |(c j).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (unit j)
  have same (j) : row j =
      ((c j).re • f j-(c j).im • g j,(-(c j).im) • f j-(c j).re • g j) := by
    have real : f j = weightChartVelocity ob (W.realField j) z e :=
      fderiv_chart_repr_apply _ ob atlas seen ((W.realSmooth j).contMDiffAt.mdifferentiableAt (by simp)) e
    have imag : g j = weightChartVelocity ob (W.imagField j) z e :=
      fderiv_chart_repr_apply _ ob atlas seen ((smooth j).contMDiffAt.mdifferentiableAt (by simp)) e
    rw [real,imag]
    exact (fullIntegerVelocityOperators_apply T ob z e (some j)).symm
  have test := owner_paid_direction K pos f g paid
  constructor
  · have first := test (fun j => (c j).re) (fun j => -(c j).im) re
      (fun j => by rw [abs_neg]; exact im j)
    intro δ hd
    simpa only [same,neg_smul,sub_eq_add_neg] using first δ hd
  · have second := test (fun j => -(c j).im) (fun j => -(c j).re)
      (fun j => by rw [abs_neg]; exact im j) (fun j => by rw [abs_neg]; exact re j)
    intro δ hd
    simpa only [same,neg_smul,sub_eq_add_neg] using second δ hd

#print axioms owner_residual_quadratures
end CriticalEmbedding.Feedback.PhysicalBand
