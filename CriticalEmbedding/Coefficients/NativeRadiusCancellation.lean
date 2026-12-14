import CriticalEmbedding.Installation.NativeJets
import Mathlib.Tactic.FieldSimp

/-! The stage and terminal dilations always compare the same chart point.
A single family of initial-graph bounds is chosen before all later scales. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold CriticalEmbedding.Installation
open scoped Classical ContDiff Topology BigOperators

/-- Positive native dilation and subtraction of the fixed target origin
preserve and reflect regularity, even when that origin is outside the window. -/
theorem contDiffAt_nativePosition_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {order : ℕ∞ω} (F : X → Y) (c : X)
    (r : {u : ℝ // 0 < u}) (y : X) :
    ContDiffAt ℝ order (nativePosition F c r) y ↔ ContDiffAt ℝ order F (c + (r:ℝ) • y) := by
  let x := c + (r:ℝ) • y
  constructor
  · intro smooth
    let back : X → X := fun z => (r:ℝ)⁻¹ • (z-c)
    have left : back x = y := by
      simp only [back,x,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ r.property.ne',one_smul]
    have affine : ContDiffAt ℝ order back x :=
      (contDiffAt_id.sub contDiffAt_const).const_smul _
    have here : ContDiffAt ℝ order (nativePosition F c r) (back x) := by
      rw [left]
      exact smooth
    have identity : F = fun z => (r:ℝ) • nativePosition F c r (back z) + F c := by
      funext z
      simp only [nativePosition,back,smul_smul,mul_inv_cancel₀ r.property.ne',one_smul]
      rw [add_comm c,sub_add_cancel,sub_add_cancel]
    rw [identity]
    exact ((here.comp x affine).const_smul _).add contDiffAt_const
  · intro smooth
    have affine : ContDiffAt ℝ order (fun z : X => c + (r:ℝ) • z) y :=
      contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)
    exact ((smooth.comp y affine).sub contDiffAt_const).const_smul _

/-- A paid displacement with slope `L * r` at radius `r` is read at the final
radius `s` with slope `L * s`. The second derivative has factor one.
Every further derivative contributes one factor `s / r`. The array is
the full ambient derivative of the maps on their common physical chart. -/
theorem normalized_native_increment_at_terminal {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (before after:X→Y) (c y:X)
    (s r:{u:ℝ // 0<u}) (L μ:ℝ) (pos:0<L) (slope:μ=L*(s:ℝ)) (k:ℕ)
    (Z:ContinuousMultilinearMap ℝ (fun _:Fin (k+2)=>X) Y)
    (old:ContDiffAt ℝ (k+2:ℕ) before (c+(s:ℝ) • y))
    (next:ContDiffAt ℝ (k+2:ℕ) after (c+(s:ℝ) • y))
    (increment : let x:=c+(s:ℝ) • y
      iteratedFDeriv ℝ (k+2) (nativePosition after x r) 0-
        iteratedFDeriv ℝ (k+2) (nativePosition before x r) 0=(L*(r:ℝ)) • Z) :
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition after c s) y-
        iteratedFDeriv ℝ (k+2) (nativePosition before c s) y)=((s:ℝ)/(r:ℝ))^k • Z := by
  let x:=c+(s:ℝ) • y
  let gap:=iteratedFDeriv ℝ (k+2) after x-iteratedFDeriv ℝ (k+2) before x
  have atRadius (f:X→Y) (reg:ContDiffAt ℝ (k+2:ℕ) f x) :
      iteratedFDeriv ℝ (k+2) (nativePosition f x r) 0=
        (r:ℝ)^(k+1) • iteratedFDeriv ℝ (k+2) f x := by
    have reg₀:ContDiffAt ℝ (k+2:ℕ) f (x+(r:ℝ) • (0:X)):=by simpa only [smul_zero,add_zero] using reg
    simpa only [smul_zero,add_zero] using iteratedFDeriv_nativePosition_succ f x r (k+1) 0 reg₀
  have fromStage : (r:ℝ)^(k+1) • gap=(L*(r:ℝ)) • Z := by
    change iteratedFDeriv ℝ (k+2) (nativePosition after x r) 0-
      iteratedFDeriv ℝ (k+2) (nativePosition before x r) 0=_ at increment
    simpa only [atRadius after next,atRadius before old,←smul_sub,gap] using increment
  rw [iteratedFDeriv_nativePosition_succ after c s (k+1) y next,
    iteratedFDeriv_nativePosition_succ before c s (k+1) y old,←smul_sub,smul_smul]
  change (μ⁻¹*(s:ℝ)^(k+1)) • gap=_
  have factor: μ⁻¹*(s:ℝ)^(k+1)=(((s:ℝ)/(r:ℝ))^k*(L*(r:ℝ))⁻¹)*(r:ℝ)^(k+1):=by
    rw [slope,pow_succ (s:ℝ) k,pow_succ (r:ℝ) k,div_pow]
    field_simp [pos.ne',s.property.ne',r.property.ne']
    <;> ring
  rw [factor,mul_smul,fromStage,smul_smul]
  simp only [mul_assoc,inv_mul_cancel₀ (mul_pos pos r.property).ne',mul_one]

/-- Fix the entire family of constants after the graph and compact chart
windows are given. Each order retains its full terminal dilation factor. -/
theorem initial_graph_normalized_jet_prices {n₁ N:ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X] [Fintype I]
    (F:X→CriticalEmbedding.E N) (reg:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E N) ∞ F)
    (e:I→OpenPartialHomeomorph X (CriticalEmbedding.E n₁))
    (he:∀ i,e i∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X)
    (K:I→Set (CriticalEmbedding.E n₁)) (compact:∀ i,IsCompact (K i)) (inside:∀ i,K i⊆(e i).target)
    : ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      ∀ (A μ : ℝ) (base s : {u : ℝ // 0 < u}), 0 < A → 0 < μ →
      (s:ℝ)*A=(base:ℝ)*μ → ∀ i k c y, c+(s:ℝ) • y∈K i →
      ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition (F ∘ ((e i).symm : CriticalEmbedding.E n₁→X)) c s) y‖ ≤
        ((base:ℝ)/A)*((s:ℝ)^k*C k) := by
  classical
  choose cost nn bound using fun i =>
    exists_native_chart_jet_bounds F reg (e i) (he i) (K i) (compact i) (inside i)
  let C (k : ℕ) := 1 + ∑ i : I, cost i (k+2)
  have above (i : I) (k : ℕ) : cost i (k+2) ≤ C k :=
    (Finset.single_le_sum (f:=fun l => cost l (k+2)) (fun l _ => nn l _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨C,fun k => add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i _ => nn i _)),?_⟩
  intro A μ base s amp pos balance i k c y seen
  have ratio : μ⁻¹*(s:ℝ) = (base:ℝ)/A := by
    apply (eq_div_iff amp.ne').mpr
    rw [mul_assoc,balance,mul_comm (base:ℝ),←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le)]
  calc
    _ ≤ μ⁻¹*((s:ℝ)^(k+1)*cost i (k+2)) :=
      mul_le_mul_of_nonneg_left (bound i c s (k+1) y seen) (inv_nonneg.mpr pos.le)
    _ = (μ⁻¹*(s:ℝ))*((s:ℝ)^k*cost i (k+2)) := by rw [pow_succ]; ring
    _ ≤ ((base:ℝ)/A)*((s:ℝ)^k*C k) := by
      rw [ratio]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (above i k) (pow_nonneg s.property.le _))
        (div_nonneg base.property.le amp.le)

/-- A smooth initial graph, after it has been chosen, imposes one upper
bound on the base width for all its charts and all orders through the
specified grade. It can be intersected with the bounds for the same
purchase. The normalized Hessian and all these derivatives cost one. -/
theorem initial_graph_normalized_jets {n₁ N:ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X] [Fintype I]
    (F:X→CriticalEmbedding.E N) (reg:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E N) ∞ F)
    (e:I→OpenPartialHomeomorph X (CriticalEmbedding.E n₁))
    (he:∀ i,e i∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X)
    (K:I→Set (CriticalEmbedding.E n₁)) (compact:∀ i,IsCompact (K i)) (inside:∀ i,K i⊆(e i).target)
    (A:ℝ) (amp:0<A) (J:ℕ) :
    ∃ baseCap>0,∀ (base s:{u:ℝ // 0<u}) (μ:ℝ), (base:ℝ)≤baseCap → (s:ℝ)≤1 →
      0<μ → (s:ℝ)*A=(base:ℝ)*μ → ∀ i k,k≤J → ∀ c y,c+(s:ℝ) • y∈K i →
      ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition (F ∘ ((e i).symm : CriticalEmbedding.E n₁→X)) c s) y‖≤1 := by
  obtain ⟨C,hC,cost⟩ := initial_graph_normalized_jet_prices F reg e he K compact inside
  let H := ∑ k ∈ Finset.range (J+1), C k
  have hH : 0 ≤ H := Finset.sum_nonneg (fun k _ => (hC k).le)
  have positive : 0 < 1+H := add_pos_of_pos_of_nonneg zero_lt_one hH
  refine ⟨A/(1+H),div_pos amp positive,?_⟩
  intro base s μ limited small pos balance i k hk c y seen
  have one : C k ≤ H := Finset.single_le_sum (f := C) (fun j _ => (hC j).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have cap : (base:ℝ)*(1+H) ≤ A := (le_div_iff₀ positive).mp limited
  apply (cost A μ base s amp pos balance i k c y seen).trans
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ amp).mpr
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (hC k).le (pow_le_one₀ s.property.le small)).trans
      (one.trans (le_add_of_nonneg_left zero_le_one))) base.property.le).trans cap

#print axioms contDiffAt_nativePosition_iff
#print axioms normalized_native_increment_at_terminal
#print axioms initial_graph_normalized_jet_prices
#print axioms initial_graph_normalized_jets

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
