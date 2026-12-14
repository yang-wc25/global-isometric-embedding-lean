import CriticalEmbedding.Feedback.SlowPair

/-! Work on the open owner chart. Only the number of active
visits at one point enters a price, even after demodulation. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 26000

section EnvelopeComparison
variable {n : ℕ} {I : Type*} [Fintype I]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}


theorem active_slow_jet {J : ℕ} {d : Pos} {O : Set X} (op : IsOpen O)
    {K : ℝ} (kn : 0 ≤ K) (count : ℕ) (f : I → X → Y)
    (cost : ∀ i, ForcingJet J d O O (f i) K)
    (few : ∀ x ∈ O, ∃ live : Finset I, live.card ≤ count ∧
      ∀ i, i ∉ live → f i =ᶠ[𝓝 x] 0) :
    ForcingJet J d O O (fun y => ∑ i, f i y) ((count:ℝ)*K) := by
  have all (s : Finset I) : ForcingJet J d O O (fun y => ∑ i ∈ s, f i y) ((s.card:ℝ)*K) := by
    have t := ForcingJet.sum op Subset.rfl s f (fun _ => K) (fun i _ => cost i)
    rw [Finset.sum_const,nsmul_eq_mul] at t
    exact t
  have jet := all Finset.univ
  refine ⟨jet.smooth,jet.budget.1,mul_nonneg (Nat.cast_nonneg _) kn,?_⟩
  intro j hj x hx
  obtain ⟨s,number,away⟩ := few x hx
  have hit : ∀ᶠ y in 𝓝 x, ∀ i, i ∉ s → f i y = 0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases h : i ∈ s
    · exact Eventually.of_forall (fun _ hi => (hi h).elim)
    · filter_upwards [away i h] with y hy
      exact fun _ => hy
  have eq : (fun y => ∑ i, f i y) =ᶠ[𝓝 x] (fun y => ∑ i ∈ s, f i y) := by
    filter_upwards [hit] with y hy
    exact (Finset.sum_subset (Finset.subset_univ s) (fun i _ h => hy i h)).symm
  rw [(eq.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  exact ((all s).budget.2.2 j hj x hx).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast number) kn)

#print axioms active_slow_jet

theorem unrotate_absent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : ℂ) (unit : ‖u‖ = 1) (a b : V)
    (re : 0 = u.re • a + (-u.im) • b) (im : 0 = u.im • a + u.re • b) :
    a = 0 ∧ b = 0 := by
  have one : u.re*u.re + u.im*u.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,unit,one_pow]
  constructor
  · calc
      a = (u.re*u.re + u.im*u.im) • a := by rw [one,one_smul]
      _ = u.re • (u.re • a + (-u.im) • b) + u.im • (u.im • a + u.re • b) := by module
      _ = 0 := by rw [← re,← im,smul_zero,smul_zero,zero_add]
  · calc
      b = (u.re*u.re + u.im*u.im) • b := by rw [one,one_smul]
      _ = u.re • (u.im • a + u.re • b) - u.im • (u.re • a + (-u.im) • b) := by module
      _ = 0 := by rw [← re,← im,smul_zero,smul_zero,sub_zero]

#print axioms unrotate_absent


theorem active_slow_pair {J : ℕ} {d : Pos} {c : X} {ξ : StrongDual ℝ X}
    {O : Set X} (op : IsOpen O) {K : ℝ} (kn : 0 ≤ K)
    (count : ℕ) (gain : ℝ) (ok : |gain| ≤ 1)
    (F H : I → X → Y)
    (paid : ∀ i, SlowPair J d c ξ O (F i) (H i) K)
    (few : ∀ x ∈ O, ∃ live : Finset I, live.card ≤ count ∧
      ∀ i, i ∉ live → F i =ᶠ[𝓝 x] 0 ∧ H i =ᶠ[𝓝 x] 0) :
    SlowPair J d c ξ O (fun x => gain • ∑ i, F i x) (fun x => gain • ∑ i, H i x)
      ((count:ℝ)*K) := by
  unfold SlowPair at paid
  choose A B ha hb rep using paid
  let phase := doubleVisitPhase d c ξ
  have active (x : X) (hx : x ∈ O) :
      ∃ s : Finset I, s.card ≤ count ∧
        ∀ i, i ∉ s → A i =ᶠ[𝓝 x] 0 ∧ B i =ᶠ[𝓝 x] 0 := by
    obtain ⟨s,num,off⟩ := few x hx
    refine ⟨s,num,?_⟩
    intro i hi
    have both : ∀ᶠ y in 𝓝 x, A i y = 0 ∧ B i y = 0 := by
      filter_upwards [op.mem_nhds hx,(off i hi).1,(off i hi).2] with y h fy gy
      have zero := rep i y h
      rw [fy,gy,Pi.zero_apply] at zero
      exact unrotate_absent (phase y) (materialIntegerPhase_unit _ _ _ y) _ _ zero.1 zero.2
    exact ⟨both.mono (fun _ h => h.1),both.mono (fun _ h => h.2)⟩
  let sum := fun f : I → X → Y => fun x => gain • ∑ i, f i x
  have bill (f : I → X → Y) (jets : ∀ i, ForcingJet (J+1) d O O (f i) ((d:ℝ)^2*K))
      (dead : ∀ x ∈ O, ∃ s : Finset I, s.card ≤ count ∧ ∀ i, i ∉ s → f i =ᶠ[𝓝 x] 0) :
      ForcingJet (J+1) d O O (sum f) ((d:ℝ)^2*((count:ℝ)*K)) := by
    have q := active_slow_jet op (mul_nonneg (sq_nonneg _) kn) count f jets dead
    refine (ForcingJet.scale op Subset.rfl gain q).increase ?_
    rw [mul_left_comm ((d:ℝ)^2) (count:ℝ)]
    exact mul_le_of_le_one_left q.budget.2.1 ok
  refine ⟨sum A,sum B,bill A ha ?_,bill B hb ?_,?_⟩
  · intro x hx
    obtain ⟨s,num,h⟩ := active x hx
    exact ⟨s,num,fun i hi => (h i hi).1⟩
  · intro x hx
    obtain ⟨s,num,h⟩ := active x hx
    exact ⟨s,num,fun i hi => (h i hi).2⟩
  · intro x hx
    have r (i) := (rep i x hx).1
    have s (i) := (rep i x hx).2
    simp only [r,s,Finset.sum_add_distrib,← Finset.smul_sum,sum]
    constructor <;> module

#print axioms active_slow_pair

end EnvelopeComparison
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
