import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Metric
open scoped ContDiff Topology InnerProductSpace

section FundedTailSystem
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {Y X S : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

abbrev FundedTailInputs (Y X S : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] :=
  (Y →L[ℝ] StrongDual ℝ X) × (Y →L[ℝ] StrongDual ℝ S) × (S →L[ℝ] StrongDual ℝ S)

local notation "Inputs" => FundedTailInputs Y X S
local notation "Primal" => (Y × X × S)
local notation "Duals" => (StrongDual ℝ Y × StrongDual ℝ X × StrongDual ℝ S)

/-- The first column is the tangent reading and the second is the raw
Hessian reading. The metric acts on the stress slack only. -/
def fundedTailSystem (P : Inputs) : Primal →L[ℝ] Duals :=
  let v := ContinuousLinearMap.fst ℝ Y (X × S)
  let z := ContinuousLinearMap.snd ℝ Y (X × S)
  let u := (ContinuousLinearMap.fst ℝ X S).comp z
  let t := (ContinuousLinearMap.snd ℝ X S).comp z
  ((P.1.flip.comp u) + (P.2.1.flip.comp t)).prod
    ((P.1.comp v).prod (P.2.1.comp v + P.2.2.comp t))

theorem fundedTailSystem_apply (P : Inputs) (v : Y) (u : X) (t : S) :
    fundedTailSystem P (v,u,t) =
      (P.1.flip u + P.2.1.flip t, P.1 v, P.2.1 v + P.2.2 t) := rfl

/-- In particular, making the system costs a single fixed linear map
on the three input fields at every derivative order. -/
def fundedTailAssembly : Inputs →L[ℝ] Primal →L[ℝ] Duals :=
  LinearMap.toContinuousLinearMap
    { toFun := fundedTailSystem
      map_add' := by
        intro P Q
        apply ContinuousLinearMap.ext
        rintro ⟨v,u,t⟩
        ext <;> simp [fundedTailSystem_apply] <;> abel
      map_smul' := by
        intro a P
        apply ContinuousLinearMap.ext
        rintro ⟨v,u,t⟩
        ext <;> simp [fundedTailSystem_apply,smul_add,mul_add] }

private theorem fundedTail_finrank (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] : Module.finrank ℝ (StrongDual ℝ U) = Module.finrank ℝ U := by
  calc
    _ = Module.finrank ℝ (Module.Dual ℝ U) :=
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ U ≃ₗ[ℝ] StrongDual ℝ U).symm.finrank_eq
    _ = _ := Subspace.dual_finrank_eq

/-- Testing the equilibrium equation against v first removes the
metric slack. The two remaining equations separately kill v and u. -/
theorem fundedTailSystem_invertible (P : Inputs)
    (tangent : Injective P.1.flip)
    (separate : ∀ v : Y, P.1 v = 0 → P.2.1 v = 0 → v = 0)
    (positive : ∀ t : S, t ≠ 0 → 0 < P.2.2 t t) :
    (fundedTailSystem P).IsInvertible := by
  have inj : Injective (fundedTailSystem P) := by
    apply (injective_iff_map_eq_zero (fundedTailSystem P)).2
    rintro ⟨v,u,t⟩ zero
    have balance : P.1.flip u + P.2.1.flip t = 0 := congrArg Prod.fst zero
    have normal : P.1 v = 0 := congrArg (fun x : Duals ↦ x.2.1) zero
    have test : P.2.1 v + P.2.2 t = 0 := congrArg (fun x : Duals ↦ x.2.2) zero
    have orth : P.1 v u + P.2.1 v t = 0 :=
      congrArg (fun f : StrongDual ℝ Y ↦ f v) balance
    rw [normal,ContinuousLinearMap.zero_apply,zero_add] at orth
    have energy : P.2.1 v t + P.2.2 t t = 0 :=
      congrArg (fun f : StrongDual ℝ S ↦ f t) test
    rw [orth,zero_add] at energy
    have ht : t = 0 := by
      by_contra ne
      exact (ne_of_gt (positive t ne)) energy
    rw [ht,map_zero,add_zero] at balance test
    have hu : u = 0 := tangent (balance.trans (map_zero P.1.flip).symm)
    have hv := separate v normal test
    rw [ht,hv,hu]
    rfl
  have dim : Module.finrank ℝ Primal = Module.finrank ℝ Duals := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_prod,Module.finrank_prod,
      fundedTail_finrank Y,fundedTail_finrank X,fundedTail_finrank S]
  let E := (fundedTailSystem P).toLinearMap.linearEquivOfInjective inj dim
  exact ⟨E.toContinuousLinearEquiv,rfl⟩

/-- The inverse is uniformly bounded on this closed set of block
matrices. Neither the shape frame nor its gauge enters the compact set. -/
theorem exists_fundedTailSystem_bound (D R c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Inputs, ‖P‖ ≤ D →
      (∀ u : X, ‖u‖ ≤ R*‖P.1.flip u‖) →
      (∀ v : Y, ‖v‖ ≤ R*(‖P.1 v‖+‖P.2.1 v‖)) →
      (∀ t : S, c*‖t‖^2 ≤ P.2.2 t t) →
      (fundedTailSystem P).IsInvertible ∧ ‖(fundedTailSystem P).inverse‖ ≤ C := by
  let K := closedBall (0 : Inputs) D ∩
    (⋂ u : X, {P : Inputs | ‖u‖ ≤ R*‖P.1.flip u‖}) ∩
    (⋂ v : Y, {P : Inputs | ‖v‖ ≤ R*(‖P.1 v‖+‖P.2.1 v‖)}) ∩
    (⋂ t : S, {P : Inputs | c*‖t‖^2 ≤ P.2.2 t t})
  have a : Continuous (fun P : Inputs ↦ P.1) := continuous_fst
  have b : Continuous (fun P : Inputs ↦ P.2.1) := continuous_fst.comp continuous_snd
  have m : Continuous (fun P : Inputs ↦ P.2.2) := continuous_snd.comp continuous_snd
  have compact : IsCompact K := by
    have tan : IsClosed (⋂ u : X, {P : Inputs | ‖u‖ ≤ R*‖P.1.flip u‖}) := by
      apply isClosed_iInter
      intro u
      have swap : Continuous (fun P : Inputs ↦ P.1.flip) :=
        (ContinuousLinearMap.flipₗᵢ ℝ Y X ℝ).continuous.comp a
      exact isClosed_le continuous_const (continuous_const.mul
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ Y) u).continuous.comp swap).norm)
    have sep : IsClosed (⋂ v : Y, {P : Inputs | ‖v‖ ≤ R*(‖P.1 v‖+‖P.2.1 v‖)}) := by
      apply isClosed_iInter
      intro v
      exact isClosed_le continuous_const (continuous_const.mul
        (((ContinuousLinearMap.apply ℝ (StrongDual ℝ X) v).continuous.comp a).norm.add
         ((ContinuousLinearMap.apply ℝ (StrongDual ℝ S) v).continuous.comp b).norm))
    have pos : IsClosed (⋂ t : S, {P : Inputs | c*‖t‖^2 ≤ P.2.2 t t}) := by
      apply isClosed_iInter
      intro t
      exact isClosed_le continuous_const ((ContinuousLinearMap.apply ℝ ℝ t).continuous.comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ S) t).continuous.comp m))
    exact (((isCompact_closedBall (0 : Inputs) D).inter_right tan).inter_right sep).inter_right pos
  have inv (P : Inputs) (hp : P ∈ K) : (fundedTailSystem P).IsInvertible := by
    apply fundedTailSystem_invertible
    · apply (injective_iff_map_eq_zero P.1.flip).2
      intro u hu
      have bound : ‖u‖ ≤ R*‖P.1.flip u‖ := Set.mem_iInter.mp hp.1.1.2 u
      rw [hu,norm_zero,mul_zero] at bound
      exact norm_le_zero_iff.mp bound
    · intro v av bv
      have bound : ‖v‖ ≤ R*(‖P.1 v‖ + ‖P.2.1 v‖) := Set.mem_iInter.mp hp.1.2 v
      rw [av,bv,norm_zero,norm_zero,add_zero,mul_zero] at bound
      exact norm_le_zero_iff.mp bound
    · intro t ne
      have bound : c*‖t‖^2 ≤ P.2.2 t t := Set.mem_iInter.mp hp.2 t
      exact (mul_pos hc (pow_pos (norm_pos_iff.mpr ne) 2)).trans_le bound
  have regular : ContinuousOn (fun P : Inputs ↦ (fundedTailSystem P).inverse) K := by
    intro P hp
    exact ((inv P hp).contDiffAt_map_inverse (n:=∞)).continuousAt.comp_continuousWithinAt
      (fundedTailAssembly.continuous.continuousWithinAt)
  obtain ⟨C,bound⟩ := compact.exists_bound_of_continuousOn regular
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro P norm tan sep pos
  have hp : P ∈ K :=
    ⟨⟨⟨mem_closedBall_zero_iff.mpr norm,Set.mem_iInter.mpr tan⟩,Set.mem_iInter.mpr sep⟩,
      Set.mem_iInter.mpr pos⟩
  exact ⟨inv P hp,(bound P hp).trans (le_max_right _ _)⟩

#print axioms fundedTailSystem_invertible
#print axioms exists_fundedTailSystem_bound
end FundedTailSystem
end CriticalEmbedding.Convergence
end
