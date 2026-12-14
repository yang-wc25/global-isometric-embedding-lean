import CriticalEmbedding.Feedback.PhysicalOwnerAngles
import CriticalEmbedding.Feedback.PhysicalOwnerGram

/-! Remove only the two zero mean slots in the original register.
Both surviving quadratures are recovered from the same additive
angle family on sampled primary labels. -/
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

theorem owner_physical_register (C : LiftedWeightCarriers T G) (zero : W.mean = 0)
    (ob : OpenPartialHomeomorph M X) (z u v : X) :
    let row := fun (e : X) (j : Fin W.count) => realVelocityCoefficients T ob z e (some j)
    physicalGramCoefficients C C ob z u v =
      trigGramCoefficients Finset.univ C.label (fun j => (row u j).1) (fun j => (row u j).2)
        (fun j => (row v j).1) (fun j => (row v j).2) := by
  intro row
  have empty (e : X) := realVelocityCoefficients_none_of_zero_mean T zero ob z e
  have pair : ((0,0) : (G →₀ ℝ) × (G →₀ ℝ)) = 0 := rfl
  simp only [physicalGramCoefficients,trigGramCoefficients,Fintype.sum_sum_type,
    jointVelocityLabels,jointLeftVelocity,jointRightVelocity,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_option,empty,LiftedWeightCarriers.slotLabel,row,Prod.fst_zero,Prod.snd_zero,
    inner_zero_left,inner_zero_right,zero_add,add_zero,sub_zero,zero_div,
    Finsupp.single_zero,pair,Finset.sum_const_zero]

#print axioms owner_physical_register

local notation "Register" => ((ℕ⊕ℕ) →₀ ℤ)

theorem owner_sampled_injective (N : ℕ) : Injective (sampledPrimaryLabel (N:=N)) := by
  intro i j h
  by_contra ne
  have diff : (Sum.inl j.val : ℕ⊕ℕ) ≠ Sum.inl i.val :=
    fun same => ne (Fin.ext (Sum.inl.inj same).symm)
  have one := DFunLike.congr_fun h (Sum.inl i.val)
  simp only [sampledPrimaryLabel,Finsupp.single_apply,if_pos rfl,if_neg diff] at one
  exact one_ne_zero one

#print axioms owner_sampled_injective

theorem owner_physical_energy (C : LiftedWeightCarriers T Register)
    (labels : C.label = sampledPrimaryLabel)
    (ob : OpenPartialHomeomorph M X) (atlas : ob ∈ maximalAtlas IM ∞ M)
    (z : X) (seen : z ∈ ob.target)
    (smooth : ∀ j, ContMDiff IM IY ∞ (W.imagField j))
    (e : X) (K : Submodule ℝ Y) {B : ℝ} :
    let vel := fun f : M → Y => fderiv ℝ (f ∘ (ob.symm : X → M)) z e
    (∀ a b : Fin W.count → ℝ, (∀ j, |a j| ≤ 1) → (∀ j, |b j| ≤ 1) →
      let v := fun j => a j • vel (W.realField j) + b j • vel (W.imagField j)
      (∑ j, |inner ℝ (v j) (v j)-inner ℝ (K.starProjection (v j)) (K.starProjection (v j))|) ≤ B) →
    let row := fun j => realVelocityCoefficients T ob z e (some j)
    (∑ j, ‖(row j).1-K.starProjection (row j).1‖^2) ≤ B ∧
    (∑ j, ‖(row j).2-K.starProjection (row j).2‖^2) ≤ B := by
  intro vel paid row
  have test (θ : Register →+ ℝ) :
      let w := fun j => Real.cos (θ (C.label j)) • (row j).1 +
        Real.sin (θ (C.label j)) • (row j).2
      (∑ j, ‖w j-K.starProjection (w j)‖^2) ≤ B := by
    intro w
    obtain ⟨a,b,ha,hb,turn⟩ := owner_angle_rows C ob atlas z seen smooth θ
    refine le_trans (le_of_eq ?_) (paid a b ha hb)
    refine Finset.sum_congr rfl ?_
    intro j _
    have same : w j = a j • vel (W.realField j) + b j • vel (W.imagField j) := turn e j
    rw [same,owner_projection_remainder,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)]
  constructor
  · simpa using test 0
  · let turn := materialIntegerAngle (fun (_ : ℕ⊕ℕ) (_ : X) => Real.pi/2) (fun _ => 1) z
    have phase (j : Fin W.count) : turn (C.label j) = Real.pi/2 := by
      rw [labels]
      simp [turn,materialIntegerAngle,sampledPrimaryLabel]
    simpa only [phase,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_smul,one_smul,zero_add]
      using test turn

#print axioms owner_physical_energy
end CriticalEmbedding.Feedback.PhysicalBand
