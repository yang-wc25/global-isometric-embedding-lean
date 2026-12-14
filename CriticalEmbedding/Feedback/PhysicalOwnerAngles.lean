import CriticalEmbedding.Feedback.BandPacket
import CriticalEmbedding.Convergence.PhysicalReturnWords
import CriticalEmbedding.Endpoint.CubicPrimaryMean

/-! Read the same full position derivatives at every lifted angle.
The actual material carriers rotate the two real slots, even for
multiple active frequencies. Each resulting scalar coefficient
has absolute value at most one. -/
noncomputable section
open Set Function Metric Filter IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M G : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [AddCommGroup G]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
variable {W : QuarticWeight n M} {T : WeightCarrierTable W}

theorem owner_angle_rows (C : LiftedWeightCarriers T G)
    (ob : OpenPartialHomeomorph M X) (atlas : ob ∈ maximalAtlas IM ∞ M)
    (z : X) (seen : z ∈ ob.target)
    (smooth : ∀ j, ContMDiff IM IY ∞ (W.imagField j)) (θ : G →+ ℝ) :
    let vel := fun (e : X) (f : M → Y) => fderiv ℝ (f ∘ (ob.symm : X → M)) z e
    ∃ a b : Fin W.count → ℝ, (∀ j, |a j| ≤ 1) ∧ (∀ j, |b j| ≤ 1) ∧
      ∀ (e : X) (j : Fin W.count),
        let v := realVelocityCoefficients T ob z e (some j)
        Real.cos (θ (C.label j)) • v.1 + Real.sin (θ (C.label j)) • v.2 =
          a j • vel e (W.realField j) + b j • vel e (W.imagField j) := by
  intro vel
  let c := fun j => Complex.exp ((θ (C.label j) : ℂ)*Complex.I) * (T.phase j z)⁻¹
  have unit (j) : ‖c j‖ = 1 := by
    unfold c
    rw [norm_mul,norm_inv,T.unit,inv_one,mul_one]
    simp [Complex.norm_exp,Complex.mul_re]
  refine ⟨fun j => (c j).re,fun j => -(c j).im,
    fun j => (Complex.abs_re_le_norm _).trans_eq (unit j),
    fun j => by rw [abs_neg]; exact (Complex.abs_im_le_norm _).trans_eq (unit j),?_⟩
  intro e j v
  have real : vel e (W.realField j) = weightChartVelocity ob (W.realField j) z e :=
    fderiv_chart_repr_apply _ ob atlas seen ((W.realSmooth j).contMDiffAt.mdifferentiableAt (by simp)) e
  have imag : vel e (W.imagField j) = weightChartVelocity ob (W.imagField j) z e :=
    fderiv_chart_repr_apply _ ob atlas seen ((smooth j).contMDiffAt.mdifferentiableAt (by simp)) e
  let a := (T.phase j z)⁻¹
  let r := weightChartVelocity ob (W.realField j) z e
  let s := weightChartVelocity ob (W.imagField j) z e
  have same : v = (a.re • r-a.im • s,(-a.im) • r-a.re • s) :=
    (fullIntegerVelocityOperators_apply T ob z e (some j)).symm
  rw [same,real,imag]
  change Real.cos (θ (C.label j)) • (a.re • r-a.im • s) +
    Real.sin (θ (C.label j)) • ((-a.im) • r-a.re • s) = (c j).re • r + (-(c j).im) • s
  simp only [c,a,Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  module

#print axioms owner_angle_rows

/-- Both copies of the zero slot in the literal Fourier construction
vanish. All ordered interactions of the remaining slots persist. -/
theorem owner_angle_gram (C : LiftedWeightCarriers T G) (zero : W.mean = 0)
    (ob : OpenPartialHomeomorph M X) (z u v : X) (θ : G →+ ℝ) :
    let row := fun (e : X) (j : Fin W.count) =>
      let w := realVelocityCoefficients T ob z e (some j)
      Real.cos (θ (C.label j)) • w.1 + Real.sin (θ (C.label j)) • w.2
    trigRealize θ (physicalGramCoefficients C C ob z u v) =
      inner ℝ (∑ j, row u j) (∑ j, row v j) := by
  intro row
  have empty (e : X) := realVelocityCoefficients_none_of_zero_mean T zero ob z e
  unfold physicalGramCoefficients
  rw [trigRealize_gram]
  simp only [trigWave,Fintype.sum_sum_type,jointVelocityLabels,jointLeftVelocity,jointRightVelocity,
    Sum.elim_inl,Sum.elim_inr,Prod.fst_zero,Prod.snd_zero,smul_zero,add_zero,zero_add,
    Finset.sum_const_zero,Fintype.sum_option,empty,LiftedWeightCarriers.slotLabel,row]

#print axioms owner_angle_gram
end CriticalEmbedding.Feedback.PhysicalBand
