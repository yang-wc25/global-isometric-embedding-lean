import CriticalEmbedding.Feedback.SparseVisits

/-! The true observation can be cut out in its own open chart. The
extension is used only to take finite differences across its boundary.
All reported estimates are restricted to the original observations. -/

noncomputable section
namespace CriticalEmbedding.Feedback
open Set Function Filter Metric Convergence Installation
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped Classical ContDiff Topology BigOperators
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 200000
variable {n stage : ℕ} {I : Type*} [Fintype I] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n
local notation "Pos" => {t : ℝ // 0 < t}

theorem occupied_extension {J : ℕ} (d : Pos) {O K : Set X}
    (opened : IsOpen O) (closed : IsClosed K) (inside : K ⊆ O)
    (f : X → V) (off : ∀ x ∈ O, x ∉ K → f x = 0)
    {C A : ℝ} (nn : 0 ≤ A) (low : ∀ x ∈ K, ‖f x‖ ≤ A)
    (paid : ForcingJet J d O K f C) :
    tsupport (O.indicator f) ⊆ K ∧
    (∀ x, ‖O.indicator f x‖ ≤ A) ∧
    ForcingJet J d univ univ (O.indicator f) C := by
  classical
  have dead (x : X) (hx : x ∉ K) : O.indicator f x = 0 := by
    by_cases ho : x ∈ O
    · rw [indicator_of_mem ho,off x ho hx]
    · exact indicator_of_notMem ho _
  have supp : tsupport (O.indicator f) ⊆ K :=
    closure_minimal (fun x hx => by_contra fun bad => hx (dead x bad)) closed
  have localEq (x : X) (hx : x ∈ K) : O.indicator f =ᶠ[𝓝 x] f := by
    filter_upwards [opened.mem_nhds (inside hx)] with y hy
    exact indicator_of_mem hy _
  have smooth : ContDiff ℝ ∞ (O.indicator f) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ K
    · exact (paid.smooth.contDiffAt (opened.mem_nhds (inside hx))).congr_of_eventuallyEq (localEq x hx)
    · exact (contDiffAt_const (c:=(0:V))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (supp h)))
  refine ⟨supp,?_,smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),paid.budget.2.1,?_⟩
  · intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem (inside hx)]
      exact low x hx
    · rw [dead x hx,norm_zero]
      exact nn
  intro k hk x _
  by_cases hx : x ∈ K
  · rw [((localEq x hx).iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
    exact paid.budget.2.2 k hk x hx
  · have eq : O.indicator f =ᶠ[𝓝 x] (fun _ => (0:V)) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (supp h))
    rw [(eq.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds,iteratedFDeriv_fun_zero,
      Pi.zero_apply,norm_zero,mul_zero]
    exact paid.budget.2.1

#print axioms occupied_extension

/-- Arbitrary open guards may be used to bound the individual fields.
The output estimate holds on the original observation set. -/
theorem occupied_visit_comparison (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000) (J : ℕ)
    {C B h : ℝ} (cp : 0 < C) (bn : 0 ≤ B) (hp : 0 < h) (unit : h ≤ 1)
    (d : Pos) (f : I → X → V) (mass : I → ℝ) (O K : I → Set X)
    (op : ∀ i, IsOpen (O i)) (closed : ∀ i, IsClosed (K i)) (inside : ∀ i, K i ⊆ O i)
    (away : ∀ i, ∀ x ∈ O i, x ∉ K i → f i x = 0)
    (charge : ∀ x, (∑ i : I with x ∈ K i, |mass i|) ≤ B*h^(-(n:ℝ)*par.β))
    (low : ∀ i x, x ∈ K i → ‖f i x‖ ≤ C * h^primaryVisitExponent par)
    (high : ∀ i, ForcingJet (8*(J+1)) d (O i) (K i) (f i) (C*h^(-(2*par.η))))
    {U Z : Set X} (opened : IsOpen U) (obs : Z ⊆ U)
    (off : ∀ i, ∀ x ∈ U, x ∉ K i → f i x = 0) :
    ForcingJet J d U Z (fun y => ∑ i, mass i • f i y)
      (B*(C*(32^(8*(J+1)))^J)*h^(3*blockExponent stage/8192)) := by
  let g := fun i => (O i).indicator (f i)
  have good (i : I) := occupied_extension d (op i) (closed i) (inside i) (f i) (away i)
    (mul_nonneg cp.le (Real.rpow_nonneg hp.le _)) (low i) (high i)
  have paid := visit_signal_jet par smallAngle J cp bn hp unit d g mass K (fun i => (good i).1)
    charge (fun i => (good i).2.1) (fun i => (good i).2.2)
  refine ForcingJet.congr opened obs (f:=fun y => ∑ i, mass i • g i y)
    ⟨paid.smooth.mono (subset_univ _),paid.budget.1.mono (subset_univ _),paid.budget.2.1,
      fun k hk x _ => paid.budget.2.2 k hk x (mem_univ _)⟩ ?_
  intro x hx
  apply Finset.sum_congr rfl
  intro i _
  by_cases hit : x ∈ O i
  · rw [show g i x = f i x from indicator_of_mem hit _]
  · rw [off i x hx (fun m => hit (inside i m)),show g i x = 0 from indicator_of_notMem hit _]

#print axioms occupied_visit_comparison

end CriticalEmbedding.Feedback
