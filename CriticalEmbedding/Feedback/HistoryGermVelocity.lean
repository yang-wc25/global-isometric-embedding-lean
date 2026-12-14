import CriticalEmbedding.Feedback.SlotPayments

/-! # Charge one weighted slot at its installed phase

The envelope is first multiplied by its true scalar weight. A pointwise
germ of agreement suffices on the closed body. Both slow derivatives
are taken on the common open set supplied by those same germs.
-/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

variable {n J : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_weighted_slow {O : Set X} (op : IsOpen O)
    {d : Pos} {c : X} {ξ : StrongDual ℝ X} {F H : X → Y} {K : ℝ}
    (pair : SlowPair J d c ξ O F H K) {g : ℝ} (ng : 0 ≤ g) :
    SlowPair J d c ξ O (g • F) (g • H) (g*K) := by
  obtain ⟨A,B,pa,pb,rep⟩ := pair
  have scale (f : X → Y) (jet : ForcingJet (J+1) d O O f ((d:ℝ)^2*K)) :
      ForcingJet (J+1) d O O (g • f) ((d:ℝ)^2*(g*K)) := by
    have reg : ContDiffOn ℝ ∞ (g • f) O := jet.smooth.const_smul g
    refine ⟨reg,reg.of_le (by simp),?_,?_⟩
    · rw [mul_left_comm]
      exact mul_nonneg ng jet.budget.2.1
    · intro k hk z hz
      have smooth : ContDiffAt ℝ k f z :=
        (jet.smooth.contDiffAt (op.mem_nhds hz)).of_le (by simp)
      rw [iteratedFDeriv_const_smul_apply smooth,norm_smul,Real.norm_eq_abs,abs_of_nonneg ng,
        mul_left_comm,mul_left_comm ((d:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left (jet.budget.2.2 k hk z hz) ng
  refine ⟨g • A,g • B,scale A pa,scale B pb,?_⟩
  intro x hx
  obtain ⟨re,im⟩ := rep x hx
  simp only [Pi.smul_apply,re,im,smul_add,smul_comm g,and_self]

#print axioms history_weighted_slow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

theorem history_velocity_germ {W : QuarticWeight n M} (tab : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas 𝓘(ℝ,X) ∞ M)
    (j : Fin W.count) {d v : Pos} {c : X} {ξ : StrongDual ℝ X}
    {freq K : ℝ} (hf : ‖ξ‖ ≤ freq) (nn : 0 ≤ K)
    (small : (d:ℝ) ≤ 1) (fit : (v:ℝ) ≤ d)
    {O Z : Set X} (op : IsOpen O) (hit : Z ⊆ O) (target : O ⊆ e.target)
    (germ : ∀ z ∈ Z, tab.phase j =ᶠ[𝓝 z] doubleVisitPhase d c ξ)
    (pair : SlowPair J d c ξ O (W.realField j ∘ (e.symm : X → M))
      (W.imagField j ∘ (e.symm : X → M)) K) :
    let fee := (1+(2:ℝ)^J*(2*freq))*K
    ∀ N ≤ J, ∃ V : Set X, IsOpen V ∧ Z ⊆ V ∧ V ⊆ e.target ∧
      ForcingJet N v V Z (fun y => (fullIntegerVelocityOperators tab e y (some j)).1) fee ∧
      ForcingJet N v V Z (fun y => (fullIntegerVelocityOperators tab e y (some j)).2) fee := by
  intro fee N lower
  let E₀ := {x | tab.phase j x = doubleVisitPhase d c ξ x}
  let V := O ∩ interior E₀
  have sub : V ⊆ O := inter_subset_left
  have opened : IsOpen V := op.inter isOpen_interior
  have inside : Z ⊆ V := fun z hz => ⟨hit hz, mem_interior_iff_mem_nhds.mpr (germ z hz)⟩
  have eq : EqOn (tab.phase j) (doubleVisitPhase d c ξ) V :=
    fun x hx => show x ∈ E₀ from interior_subset hx.2
  obtain ⟨A,B,left,right,rotate⟩ := pair
  have restrict (f : X → Y) (jet : ForcingJet (J+1) d O O f ((d:ℝ)^2*K)) :
      ForcingJet (J+1) d V V f ((d:ℝ)^2*K) := by
    simpa only [div_self d.property.ne',max_self,one_pow,one_mul] using!
      jet.change_width (v:=d) le_rfl sub sub
  obtain ⟨re,im⟩ := registered_fine_slow_table tab e he j c d ξ hf nn small opened
    (sub.trans target) A B (restrict A left) (restrict B right) eq
    (fun x hx => rotate x (sub hx))
  refine ⟨V,opened,inside,sub.trans target,?_,?_⟩
  · simpa only [max_eq_left ((div_le_one d.property).mpr fit),one_pow,one_mul] using!
      re.change_width (v:=v) lower Subset.rfl inside
  · simpa only [max_eq_left ((div_le_one d.property).mpr fit),one_pow,one_mul] using!
      im.change_width (v:=v) lower Subset.rfl inside

#print axioms history_velocity_germ

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
