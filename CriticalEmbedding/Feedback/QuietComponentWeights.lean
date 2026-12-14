import CriticalEmbedding.Endpoint.MixedStageFeedbackEndpoint

/-!
# The demand test at the purchased component price

With all four displacement fields zero, the second forcing is precisely
the actual smoothed demand. It suffices to test its jets up to the output
order. No spatial grid, higher return order or amplitude cutoff enters this
construction.
-/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers

variable {n : ℕ} {M «ι» κ : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype «ι»] [DecidableEq κ]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => TensorSection (I:=IM) (M:=M)
local notation "Site" => MixedPhysicalSite κ «ι» n M

private theorem quiet_cross (F : M → Y) :
    metricCrossTerm (I:=IM) F (0 : M → Y) = 0 := by
  funext x
  ext u v
  have vanish : actualVelocity (I:=IM) (0 : M → Y) x = 0 := by
    unfold actualVelocity
    simp only [Pi.zero_def,mfderiv_const,ContinuousLinearMap.comp_zero]
  change inner ℝ _ (actualVelocity (I:=IM) (0 : M → Y) x v) +
    inner ℝ (actualVelocity (I:=IM) (0 : M → Y) x u) _ = 0
  simp only [vanish,ContinuousLinearMap.zero_apply,inner_zero_right,inner_zero_left,add_zero]

private theorem quiet_forcing (site : Site) (Q : QuarticPacketFamily n M)
    (zero : ∀ i, Q.field i = 0) (i : Fin 4) :
    Q.forcing site.demand i = if i = 1 then site.demand.val else (0 : Tensor) := by
  have gram : inducedMetric (I:=IM) (0 : M → Y) = 0 := by
    funext x
    ext u v
    have vanish : actualVelocity (I:=IM) (0 : M → Y) x = 0 := by
      unfold actualVelocity
      simp only [Pi.zero_def,mfderiv_const,ContinuousLinearMap.comp_zero]
    change inner ℝ (actualVelocity (I:=IM) (0 : M → Y) x u)
      (actualVelocity (I:=IM) (0 : M → Y) x v) = 0
    rw [vanish,ContinuousLinearMap.zero_apply,inner_zero_left]
  fin_cases i
  · rfl
  · change site.demand.val - inducedMetric (I:=IM) (Q.field 0) = site.demand.val
    rw [zero,gram]
    funext x
    ext u v
    change site.demand.val x u v - (0 : ℝ) = site.demand.val x u v
    exact sub_zero _
  · change -metricCrossTerm (I:=IM) (Q.field 0) (Q.field 1) = 0
    rw [zero 1,quiet_cross]
    funext x
    ext u v
    change -(0 : ℝ) = 0
    exact neg_zero
  · change -(metricCrossTerm (I:=IM) (Q.field 0) (Q.field 2) +
      inducedMetric (I:=IM) (Q.field 1)) = 0
    rw [zero 2,zero 1,quiet_cross,gram]
    funext x
    ext u v
    change -((0 : ℝ) + 0) = 0
    simp only [add_zero,neg_zero]

/-- Supply all the actual components at the original output grade. The
full second fee can be used since every modal contribution is zero. -/
theorem quiet_feedback_components (site : Site) (m : ℕ) (K fee : Fin 4 → ℝ≥0)
    (quiet : ∀ b z, z ∈ site.obs b → ∀ k ≤ m, ∀ a d : X,
      Nonempty (QuarticComponentJet (quarticPacketComponent (site.chart b) a d site.demand.val)
        z k site.δ (((fee 1:ℝ) * site.amplitude^(9/8:ℝ)) * (‖a‖ * ‖d‖)))) :
    Nonempty (FeedbackComponentWeights site m K fee) := by
  let mean : QuarticMeanField n M := ⟨0,contMDiff_const⟩
  let modes : Fin 0 → QuarticModeField n M := fun j ↦ Fin.elim0 j
  let data (i : Fin 4) : QuarticComponentData n «ι» 0 := {
    wavelength := fun j ↦ Fin.elim0 j
    carrier := fun _ j ↦ Fin.elim0 j
    principal := fun _ j ↦ Fin.elim0 j
    meanValue := fun _ _ ↦ 0
    packetValue := fun _ _ _ ↦ 0
    meanError := fun _ _ _ ↦ if i = 1 then (fee 1:ℝ) * site.amplitude^(9/8:ℝ) else 0
    packetError := fun _ _ _ _ ↦ 0 }
  let W := fun i ↦ QuarticWeight.fromComponents (data i).wavelength mean modes
  let Q := QuarticPacketFamily.ofWeights W
  have zero (i : Fin 4) : Q.field i = 0 := by
    change (0 : M → Y) + (∑ j : Fin 0, (modes j).realField) = 0
    rw [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  have strain : linearStrain (I:=IM) site.σ site.reference mean.field = 0 := by
    change site.σ⁻¹ • metricCrossTerm (I:=IM) site.reference (0 : M → Y) = 0
    rw [quiet_cross,smul_zero]
  have ready (i : Fin 4) : (data i).MeanReady site.chart site.obs (Q.forcing site.demand i)
      site.reference site.σ site.δ m mean := by
    intro b z hz
    refine ⟨⟨?_,?_⟩,?_⟩
    · change ‖(0:Y)‖ ≤ (0:ℝ)
      rw [norm_zero]
    · intro j _
      change site.δ^j * ‖iteratedFDerivWithin ℝ (j+1) (0 : X → Y) (site.chart b).target z‖ ≤ 0
      rw [iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero,mul_zero]
    intro k hk a d
    have void (y : X) : quarticPacketComponent (site.chart b) a d (0 : Tensor) y = 0 := rfl
    rw [quiet_forcing site Q zero i,strain]
    by_cases one : i = 1
    · simp only [one,if_pos rfl,void,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,data]
      exact quiet b z hz k hk a d
    · simp only [if_neg one,void,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,data,zero_mul]
      refine ⟨⟨Set.univ,isOpen_univ,Set.mem_univ _,contDiffWithinAt_const,?_⟩⟩
      change site.δ^k * ‖iteratedFDerivWithin ℝ k (0 : X → ℝ) Set.univ z‖ ≤ 0
      rw [iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero,mul_zero]
  refine ⟨⟨fun _ ↦ 0,data,fun _ ↦ mean,fun _ ↦ modes,ready,fun _ j ↦ Fin.elim0 j,?_,?_⟩⟩
  · intro i b z _
    simp only [data,Finset.sum_const_zero,add_zero,mul_zero]
    exact mul_nonneg (K i).property (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _))
  · intro i b z _ k _
    simp only [data,Finset.sum_const_zero,add_zero]
    by_cases one : i = 1
    · subst i
      change |Real.sqrt site.amplitude|^2 * ((fee 1:ℝ)*site.amplitude^(9/8:ℝ)) ≤
        (fee 1:ℝ)*site.amplitude^(2+1/8:ℝ)
      rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt site.positive.le,
        show (2+1/8:ℝ) = 1+9/8 by norm_num,Real.rpow_add site.positive,Real.rpow_one]
      exact le_of_eq (mul_left_comm _ _ _)
    · rw [if_neg one,mul_zero]
      exact mul_nonneg (fee i).property (Real.rpow_nonneg site.positive.le _)

/-- A missing response has a definite slot at or below the actual grade
that the entire second fee cannot pay. -/
theorem unpaid_demand_jet_of_missing {site : Site} {m : ℕ} {K fee : Fin 4 → ℝ≥0}
    (missing : ¬ Nonempty (FeedbackComponentWeights site m K fee)) :
    ∃ b, ∃ z ∈ site.obs b, ∃ k ≤ m, ∃ a d : X,
      ¬ Nonempty (QuarticComponentJet (quarticPacketComponent (site.chart b) a d site.demand.val)
        z k site.δ (((fee 1:ℝ) * site.amplitude^(9/8:ℝ)) * (‖a‖ * ‖d‖))) := by
  classical
  by_contra none
  apply missing
  apply quiet_feedback_components
  intro b z hz k hk a d
  by_contra fails
  exact none ⟨b,z,hz,k,hk,a,d,fails⟩

#print axioms quiet_feedback_components
#print axioms unpaid_demand_jet_of_missing

end CriticalEmbedding.Endpoint
end
