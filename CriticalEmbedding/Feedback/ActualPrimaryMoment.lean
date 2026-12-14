import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Manifold IsManifold Convergence
open scoped Classical ContDiff Topology

variable {n : ℕ} {M L : Type*} [Fintype L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Site" => MixedPhysicalSite (ℕ⊕ℕ) L n M

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8000

/-- The projection ball uses the small chart comparison. The distance
to the lattice uses the comparison for the enlarged palette. Both costs
are fixed independently of the anchor and the moment order. -/
abbrev RegisteredActualSlotMomentBound (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (A x : ℝ) (c z : X) : Prop :=
    let h₀ := site.amplitude
    let mesh := Real.sqrt (h₀^(blockExponent stage))
    let d := Real.sqrt (h₀^x)
    let A₀ := (original_charged_chart_displacement_near site.atlas
      ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let radius := 2*(A₀*((2*((n:ℝ)+1))*mesh))
    let R := max 1 ((radius+dist z c)/d)
    let H := 1+(4*A₀+2*A*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    1 ≤ H ∧ radius+dist z c ≤ H*d*h₀^(-par.β) ∧
      ∀ k : ℕ, R^k ≤ H^k*h₀^(-((k:ℝ)*par.β))

/-- The charged letter supplies the anchor distance directly. At either
band the small mesh is bounded by the sampled width times the same loss. -/
theorem registered_actual_slot_moment_bound (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (A : ℝ) (hA : 1 ≤ A) (b : Pos)
    (bigEq : (b:ℝ) = 4*((n:ℝ)+1)*(1+A*(A*2+2))*Real.sqrt (site.amplitude^(blockExponent stage)))
    (c z : X)
    (toLattice : dist z c ≤ A*((2*((n:ℝ)+1))*(b:ℝ)) +
      Real.sqrt (n:ℝ)*(Real.sqrt (site.amplitude^x)*(2/site.amplitude^par.β))) :
    RegisteredActualSlotMomentBound site par A x c z := by
  unfold RegisteredActualSlotMomentBound
  intro h₀ mesh d A₀ factor radius R H
  have hp : 0 < h₀ := site.positive
  have hd : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have ha : 1 ≤ A₀ := (original_charged_chart_displacement_near site.atlas
    ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose_spec.1
  have na := zero_le_one.trans ha
  have nb := zero_le_one.trans hA
  have nf : 0 ≤ factor := by unfold factor; positivity
  have large : 1 ≤ H := by
    unfold H
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have small : h₀^par.β ≤ 1 := Real.rpow_le_one hp.le site.small par.beta_pos.le
  have branch : mesh ≤ d*h₀^(-par.β) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
    rcases band with lo|hi
    · have eq : d = mesh := by unfold d mesh; rw [lo]
      rw [eq]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) small
    · unfold d mesh
      rw [hi,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
        ← Real.rpow_mul hp.le,← Real.rpow_add hp]
      exact le_of_eq (by congr 1; ring)
  have size : (b:ℝ) = factor*mesh := bigEq
  have sub : radius+dist z c ≤ H*d*h₀^(-par.β) := by
    have pos := Real.rpow_pos_of_pos hp (-par.β)
    calc
      _ ≤ radius+(A*((2*((n:ℝ)+1))*(b:ℝ)) + Real.sqrt (n:ℝ)*(d*(2/h₀^par.β))) :=
        add_le_add le_rfl toLattice
      _ = (4*A₀+2*A*factor)*((n:ℝ)+1)*mesh + 2*Real.sqrt (n:ℝ)*(d*h₀^(-par.β)) := by
        unfold radius
        rw [size,Real.rpow_neg hp.le,div_eq_mul_inv]
        ring
      _ ≤ (4*A₀+2*A*factor)*((n:ℝ)+1)*(d*h₀^(-par.β)) + 2*Real.sqrt (n:ℝ)*(d*h₀^(-par.β)) :=
        add_le_add (mul_le_mul_of_nonneg_left branch (by positivity)) le_rfl
      _ ≤ H*d*h₀^(-par.β) := by
        have enough : (4*A₀+2*A*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ) ≤ H :=
          add_le_add (le_add_of_nonneg_left zero_le_one) le_rfl
        rw [← add_mul,mul_assoc H]
        exact mul_le_mul_of_nonneg_right enough (mul_pos hd pos).le
  refine ⟨large,sub,?_⟩
  have loss : 1 ≤ h₀^(-par.β) := by
    rw [Real.rpow_neg hp.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp _)).mpr small
  have cap : R ≤ H*h₀^(-par.β) := by
    unfold R
    apply max_le (one_le_mul_of_one_le_of_one_le large loss)
    rw [div_le_iff₀ hd]
    exact sub.trans_eq (by ring)
  intro k
  apply (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) cap k).trans_eq
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,show -par.β*(k:ℝ) = -((k:ℝ)*par.β) by ring]

#print axioms registered_actual_slot_moment_bound

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
