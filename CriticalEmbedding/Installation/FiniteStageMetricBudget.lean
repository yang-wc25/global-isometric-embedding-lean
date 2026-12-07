import CriticalEmbedding.Installation.ActualMetricHistory
import CriticalEmbedding.Installation.NativeJets
import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates

/-! # Backward scales and the actual finite metric history

The small preterminal ratios are chosen from the terminal end. Their
remaining products pay the actual right hand sides of the H6 recursion,
including every old metric increment at its own slope. Re-centering and
re-scaling preserve the complete coordinate tensor, with both inverse-chart
slots differentiated. The weighted finite sum is paid before its actual
maps, debits, physical initial width and observation windows are supplied.

Geometric construction of those maps and their H6 source tables remains
separate. No terminal residual bound is supplied to these theorems.
-/

noncomputable section
open Filter Set Manifold Bundle
open scoped BigOperators ContDiff Topology

namespace CriticalEmbedding.Installation.FiniteStageMetricBudget
open Convergence.Smoothing NativeAccelerationJets DonorGramJets

/-- The product from the first preterminal ratio through stage `i`. -/
def prefixRatio {m : ℕ} (t : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j => j ≤ i), t j

/-- The remaining ratio includes the separately chosen terminal step. -/
def tailRatio {m : ℕ} (τ : ℝ) (t : Fin m → ℝ) (i : Fin m) : ℝ :=
  τ * ∏ j ∈ Finset.univ.filter (fun j => i < j), t j

def totalRatio {m : ℕ} (τ : ℝ) (t : Fin m → ℝ) : ℝ := τ * ∏ j, t j

private theorem choose_ratios (m : ℕ) (δ τ : ℝ) (hd : 0 < δ)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    ∃ t : Fin m → ℝ, ∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ δ*(tailRatio τ t i)^2 := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    let z := totalRatio τ t
    have hz : 0 < z := mul_pos hτ (Finset.prod_pos fun j _ => (ht j).1)
    have hz₁ : z ≤ 1 :=
      (mul_le_of_le_one_right hτ.le
        (Finset.prod_le_one₀ (fun j _ => (ht j).1.le) (fun j _ => (ht j).2.1))).trans hτ₁
    let t₀ := min 1 δ * z^2
    have hd₀ : 0 < min 1 δ := lt_min zero_lt_one hd
    have ht₀ : 0 < t₀ := mul_pos hd₀ (pow_pos hz _)
    have ht₁ : t₀ ≤ 1 :=
      (mul_le_of_le_one_right hd₀.le (pow_le_one₀ hz.le hz₁)).trans (min_le_left _ _)
    let t' : Fin (m+1) → ℝ := Fin.cons t₀ t
    have start : tailRatio τ t' 0 = z := by
      simp [tailRatio, z, totalRatio, Finset.prod_filter, Fin.prod_univ_succ, t']
    have next (j : Fin m) : tailRatio τ t' j.succ = tailRatio τ t j := by
      simp [tailRatio, Finset.prod_filter, Fin.prod_univ_succ, t']
    refine ⟨t', ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [start]
      simp only [t', Fin.cons_zero]
      exact ⟨ht₀, ht₁, mul_le_mul_of_nonneg_right (min_le_right 1 δ) (sq_nonneg z)⟩
    · rw [next]
      simpa only [t', Fin.cons_succ] using ht j

/-- Choose the preterminal scales before the amplitude and the initial chart
error. The fourth estimate prices the actual right hand side of the H6
recursion, multiplied by the square of that stage's slope. -/
theorem exists_backward_installation_ratios (m : ℕ) (K δ τ : ℝ)
    (hK : 0 ≤ K) (hd : 0 < δ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    ∃ t : Fin m → ℝ,
      (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ δ*(tailRatio τ t i)^2) ∧
      0 < totalRatio τ t ∧
      ∀ (A : ℝ), 0 < A → A ≤ 1 →
      let μ := A * totalRatio τ t
      let slope := fun i => A * prefixRatio t i
      (∀ i, 0 < slope i ∧ μ = slope i * tailRatio τ t i ∧ μ/slope i = tailRatio τ t i) ∧
      ∀ (e : ℕ → ℝ), 0 ≤ e 0 → e 0 ≤ δ*(totalRatio τ t)^2 →
      (∀ i : Fin m, e (i.val+1) ≤ K*(e i.val+t i+slope i)) →
      ∀ i : Fin m,
        e 0 + (∑ j ∈ Finset.univ.filter (fun j => j ≤ i), (t j + slope j)) ≤
          (1+2*(m:ℝ))*δ*(tailRatio τ t i)^2 ∧
        K*(e i.val+t i+slope i) ≤ (max 1 K)^m*(1+2*(m:ℝ))*δ*(tailRatio τ t i)^2 ∧
        e (i.val+1) ≤ (max 1 K)^m*(1+2*(m:ℝ))*δ*(tailRatio τ t i)^2 ∧
        K*(e i.val+t i+slope i)*(slope i)^2 ≤ (max 1 K)^m*(1+2*(m:ℝ))*δ*μ^2 := by
  classical
  obtain ⟨t, ht⟩ := choose_ratios m δ τ hd hτ hτ₁
  have hpos (i : Fin m) : 0 < t i := (ht i).1
  have hunit (i : Fin m) : t i ≤ 1 := (ht i).2.1
  have tot : 0 < totalRatio τ t := mul_pos hτ (Finset.prod_pos fun j _ => hpos j)
  refine ⟨t, ht, tot, ?_⟩
  intro A hA hA₁ μ slope
  let G : ℝ := max 1 K
  have hG : 1 ≤ G := le_max_left _ _
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hKG : K ≤ G := le_max_right _ _
  have positive (i : Fin m) : 0 < slope i :=
    mul_pos hA (Finset.prod_pos fun j _ => hpos j)
  have tail_pos (i : Fin m) : 0 < tailRatio τ t i :=
    mul_pos hτ (Finset.prod_pos fun j _ => hpos j)
  have factor (i : Fin m) : μ = slope i * tailRatio τ t i := by
    have split := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => j ≤ i) t
    simp only [not_le] at split
    change A * (τ * ∏ j, t j) = (A * prefixRatio t i) * tailRatio τ t i
    rw [← split]
    unfold prefixRatio tailRatio
    ring
  refine ⟨fun i => ⟨positive i, factor i,
    (div_eq_iff (positive i).ne').mpr ((factor i).trans (mul_comm _ _))⟩, ?_⟩
  intro e he₀ hstart hrec i
  let c := δ * (tailRatio τ t i)^2
  have hc : 0 ≤ c := mul_nonneg hd.le (sq_nonneg _)
  have ant : Antitone (fun s : Finset (Fin m) => ∏ j ∈ s, t j) :=
    Finset.prod_anti_set_of_le_one₀ (fun j => (hpos j).le) hunit
  have initial : e 0 ≤ c := by
    have sub := ant (Finset.filter_subset (fun j : Fin m => i < j) Finset.univ)
    have le_tail : totalRatio τ t ≤ tailRatio τ t i := mul_le_mul_of_nonneg_left sub hτ.le
    exact hstart.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tot.le le_tail 2) hd.le)
  have small (j : Fin m) (hj : j ≤ i) : t j ≤ c := by
    have sub : Finset.univ.filter (fun k => i < k) ⊆ Finset.univ.filter (fun k => j < k) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans_lt (Finset.mem_filter.mp hk).2⟩
    have le_tail : tailRatio τ t j ≤ tailRatio τ t i := mul_le_mul_of_nonneg_left (ant sub) hτ.le
    exact (ht j).2.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tail_pos j).le le_tail 2) hd.le)
  have le_ratio (j : Fin m) : slope j ≤ t j := by
    have sub : {j} ⊆ Finset.univ.filter (fun k => k ≤ j) := by simp
    have le_one : prefixRatio t j ≤ t j := by
      change (∏ k ∈ Finset.univ.filter (fun k : Fin m => k ≤ j), t k) ≤ t j
      have hp : (∏ k ∈ Finset.univ.filter (fun k : Fin m => k ≤ j), t k) ≤
          ∏ k ∈ ({j} : Finset (Fin m)), t k := ant sub
      simpa only [Finset.prod_singleton] using hp
    have pos : 0 ≤ prefixRatio t j := Finset.prod_nonneg fun k _ => (hpos k).le
    exact (mul_le_of_le_one_left pos hA₁).trans le_one
  have forcing (j : Fin m) (hj : j ≤ i) : t j + slope j ≤ 2*c := by
    linarith only [le_ratio j, small j hj]
  have raw_sum : e 0 + (∑ j ∈ Finset.univ.filter (fun j => j ≤ i), (t j+slope j)) ≤
      (1+2*(m:ℝ))*c := by
    let s := Finset.univ.filter (fun j => j ≤ i)
    have part : ∑ j ∈ s, (t j+slope j) ≤ ∑ _j ∈ s, 2*c :=
      Finset.sum_le_sum (fun j hj => forcing j (Finset.mem_filter.mp hj).2)
    have counted : (s.card:ℝ) ≤ (m:ℝ) := by
      exact_mod_cast (show s.card ≤ m by simpa using Finset.card_le_univ s)
    have recounted : ∑ _j ∈ s, 2*c ≤ (m:ℝ)*(2*c) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (mul_le_mul_of_nonneg_right counted (by positivity : 0 ≤ 2*c))
    calc
      _ ≤ c + (m:ℝ)*(2*c) := add_le_add initial (part.trans recounted)
      _ = _ := by ring
  have next (j : Fin m) (hj : j ≤ i)
      (prev : e j.val ≤ G^j.val*(e 0+(j.val:ℝ)*(2*c))) :
      K*(e j.val+t j+slope j) ≤ G^(j.val+1)*(e 0+((j.val+1:ℕ):ℝ)*(2*c)) := by
    let b := G^j.val*(e 0+(j.val:ℝ)*(2*c))
    have b₀ : 0 ≤ b := by dsimp only [b]; positivity
    have r : 2*c ≤ G^j.val*(2*c) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hG)
    calc
      _ ≤ K*(b+2*c) := mul_le_mul_of_nonneg_left (by
        change e j.val+t j+slope j ≤ G^j.val*(e 0+(j.val:ℝ)*(2*c))+2*c
        linarith only [prev, forcing j hj]) hK
      _ ≤ G*(b+2*c) := mul_le_mul_of_nonneg_right hKG (by positivity)
      _ ≤ G*(b+G^j.val*(2*c)) := mul_le_mul_of_nonneg_left (add_le_add le_rfl r) hG₀
      _ = _ := by dsimp only [b]; push_cast; rw [pow_succ]; ring
  have propagated (k : ℕ) : k ≤ i.val+1 → e k ≤ G^k*(e 0+(k:ℝ)*(2*c)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have ki : k ≤ i.val := by omega
      let j : Fin m := ⟨k, ki.trans_lt i.isLt⟩
      exact (hrec j).trans (next j (show j ≤ i from ki) (ih (by omega)))
  have bound : K*(e i.val+t i+slope i) ≤ G^m*(1+2*(m:ℝ))*c := by
    have hm : i.val+1 ≤ m := i.isLt
    have cast_m : ((i.val+1:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have amp : e 0+((i.val+1:ℕ):ℝ)*(2*c) ≤ (1+2*(m:ℝ))*c := by
      calc
        _ ≤ c+(m:ℝ)*(2*c) := add_le_add initial (mul_le_mul_of_nonneg_right cast_m (by positivity))
        _ = _ := by ring
    calc
      _ ≤ G^(i.val+1)*(e 0+((i.val+1:ℕ):ℝ)*(2*c)) :=
        next i le_rfl (propagated i.val (by omega))
      _ ≤ G^m*((1+2*(m:ℝ))*c) :=
        mul_le_mul (pow_le_pow_right₀ hG hm) amp (by positivity) (pow_nonneg hG₀ _)
      _ = _ := by ring
  have scaled : K*(e i.val+t i+slope i)*(slope i)^2 ≤ G^m*(1+2*(m:ℝ))*δ*μ^2 := by
    calc
      _ ≤ (G^m*(1+2*(m:ℝ))*c)*(slope i)^2 :=
        mul_le_mul_of_nonneg_right bound (sq_nonneg _)
      _ = _ := by rw [factor i]; dsimp only [c]; ring
  refine ⟨?_, ?_, ?_, scaled⟩
  · simpa only [c, mul_assoc] using raw_sum
  · simpa only [c, mul_assoc] using bound
  · simpa only [c, mul_assoc] using (hrec i).trans bound

/-- Prepay the terminal allowance before the backward choice of all ratios.
The estimates apply to the actual H6 payer and include the empty history. -/
theorem exists_prepaid_backward_installation_ratios (m : ℕ) (K η τ : ℝ)
    (hK : 0 ≤ K) (hη : 0 < η) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    let δ := η/(((m:ℝ)+1)*(max 1 K)^m*(1+2*(m:ℝ)))
    ∃ t : Fin m → ℝ,
      (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ δ*(tailRatio τ t i)^2) ∧
      0 < totalRatio τ t ∧
      ∀ A : ℝ, 0 < A → A ≤ 1 →
      let μ := A*totalRatio τ t
      let slope := fun i => A*prefixRatio t i
      (∀ i, 0 < slope i ∧ μ = slope i * tailRatio τ t i ∧ μ/slope i = tailRatio τ t i) ∧
      ∀ e : ℕ → ℝ, 0 ≤ e 0 → e 0 ≤ δ*(totalRatio τ t)^2 →
      (∀ i : Fin m, e (i.val+1) ≤ K*(e i.val+t i+slope i)) →
      let payer := fun i : Fin m => K*(e i.val+t i+slope i)
      (∀ i, payer i ≤ (tailRatio τ t i)^2*η/((m:ℝ)+1) ∧
        payer i*(slope i)^2 ≤ μ^2*η/((m:ℝ)+1)) ∧
      (∑ i, payer i*(slope i)^2) ≤ η*μ^2 := by
  classical
  intro δ
  have hm : 0 < (m:ℝ)+1 := by positivity
  have hG : 0 < max 1 K := zero_lt_one.trans_le (le_max_left _ _)
  have den : 0 < ((m:ℝ)+1)*(max 1 K)^m*(1+2*(m:ℝ)) := by positivity
  have hd : 0 < δ := div_pos hη den
  have cost : (max 1 K)^m*(1+2*(m:ℝ))*δ = η/((m:ℝ)+1) := by
    apply (eq_div_iff hm.ne').mpr
    calc
      _ = δ*(((m:ℝ)+1)*(max 1 K)^m*(1+2*(m:ℝ))) := by ring
      _ = η := div_mul_cancel₀ η den.ne'
  obtain ⟨t, ht, total_pos, use⟩ := exists_backward_installation_ratios m K δ τ hK hd hτ hτ₁
  refine ⟨t, ht, total_pos, ?_⟩
  intro A hA hA₁ μ slope
  obtain ⟨factor, carry⟩ := use A hA hA₁
  refine ⟨factor, ?_⟩
  intro e he₀ hstart hrec payer
  have per (i : Fin m) :
      payer i ≤ (tailRatio τ t i)^2*η/((m:ℝ)+1) ∧
      payer i*(slope i)^2 ≤ μ^2*η/((m:ℝ)+1) := by
    obtain ⟨_, rel, _, abs_pay⟩ := carry e he₀ hstart hrec i
    refine ⟨rel.trans_eq ?_, abs_pay.trans_eq ?_⟩
    · rw [cost]
      ring
    · rw [cost]
      ring
  refine ⟨per, ?_⟩
  let T := μ^2*η/((m:ℝ)+1)
  have hT : 0 ≤ T := div_nonneg (mul_nonneg (sq_nonneg μ) hη.le) hm.le
  calc
    (∑ i, payer i*(slope i)^2) ≤ ∑ _i : Fin m, T :=
      Finset.sum_le_sum (fun i _ => (per i).2)
    _ = (m:ℝ)*T := by simp [nsmul_eq_mul]
    _ ≤ ((m:ℝ)+1)*T := mul_le_mul_of_nonneg_right (by linarith) hT
    _ = η*μ^2 := by dsimp only [T]; field_simp [hm.ne'] <;> ring


section RecenterActualStages

open Set NativeAccelerationJets DonorGramJets

variable {Xₛ Wₛ : Type*} [NormedAddCommGroup Xₛ] [NormedSpace ℝ Xₛ]
  [NormedAddCommGroup Wₛ] [NormedSpace ℝ Wₛ]

/-- Change only the sampling coordinates in one physical chart.
The tensor is still evaluated in the same two physical slots. -/
private theorem recenter_stage_budget {J : ℕ} {O₀ S₀ O S : Set Xₛ}
    (f : Xₛ → Wₛ) (c₀ c : Xₛ) (r s : {t : ℝ // 0<t}) (hs : (s:ℝ) ≤ r) (B : ℝ)
    (hO : MapsTo (fun y : Xₛ => (r:ℝ)⁻¹ • (c-c₀) + ((s:ℝ)/r) • y) O O₀)
    (hS : MapsTo (fun y : Xₛ => (r:ℝ)⁻¹ • (c-c₀) + ((s:ℝ)/r) • y) S S₀)
    (h : JetBudget J nativeScale O₀ S₀ (fun z => f (c₀+(r:ℝ) • z)) B) :
    JetBudget J nativeScale O S (fun y => f (c+(s:ℝ) • y)) B := by
  let δ := (s:ℝ)/(r:ℝ)
  let q := (r:ℝ)⁻¹ • (c-c₀)
  let τ := fun y : Xₛ => q+δ • y
  let g := fun z : Xₛ => f (c₀+(r:ℝ) • z)
  have hδ : 0 < δ := div_pos s.property r.property
  have hδ₁ : δ ≤ 1 := (div_le_one r.property).2 hs
  have cancel : (r:ℝ)*δ = s := by dsimp only [δ]; field_simp [r.property.ne']
  have same : (fun y : Xₛ => f (c+(s:ℝ) • y)) = fun y => g (q+δ • y) := by
    funext y
    apply congrArg f
    dsimp only [q]
    rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ r.property.ne',one_smul,cancel]
    abel
  rw [same]
  have aff : ContDiff ℝ J τ := contDiff_const.add (contDiff_id.const_smul δ)
  refine ⟨h.1.comp aff.contDiffOn hO,h.2.1,?_⟩
  intro j hj y hy
  have ex := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    g q (inv_ne_zero hδ.ne') j y
  simp only [inv_inv] at ex
  have old := h.2.2 j hj (q+δ • y) (hS hy)
  simp only [nativeScale,one_pow,one_mul] at old ⊢
  rw [ex,norm_smul,Real.norm_of_nonneg (pow_nonneg hδ.le _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hδ.le hδ₁)).trans old

/-- A literal finite sum of already re-centered stage tensors, including
their true constant slope weights. -/
private theorem sum_stage_budget {ιₛ : Type*} {J : ℕ} {O S : Set Xₛ}
    (hO : IsOpen O) (hS : S ⊆ O) (I : Finset ιₛ) (a : ιₛ → ℝ)
    (u : ιₛ → Xₛ → Wₛ) (B : ιₛ → ℝ)
    (h : ∀ i ∈ I, JetBudget J nativeScale O S (u i) (B i)) :
    JetBudget J nativeScale O S (fun y => ∑ i ∈ I, a i • u i y) (∑ i ∈ I, |a i| * B i) := by
  classical
  have row (i : ιₛ) (hi : i ∈ I) : JetBudget J nativeScale O S (a i • u i) (|a i| * B i) :=
    JetBudget.const_smul hO hS (a i) (h i hi)
  refine ⟨ContDiffOn.sum (fun i hi => (row i hi).1),
    Finset.sum_nonneg (fun i hi => (row i hi).2.1),?_⟩
  intro j hj y hy
  have hj' : (j:ℕ∞ω) ≤ J := by exact_mod_cast hj
  change (nativeScale : ℝ)^j * ‖iteratedFDeriv ℝ j
    (fun z : Xₛ => ∑ i ∈ I, (a i • u i) z) y‖ ≤ ∑ i ∈ I, |a i| * B i
  rw [iteratedFDeriv_fun_sum_apply (u := I) (f := fun i => a i • u i)
    (fun i hi => ((row i hi).1.contDiffAt (hO.mem_nhds (hS hy))).of_le hj')]
  simp only [nativeScale,one_pow,one_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by
    simpa only [nativeScale,one_pow,one_mul] using (row i hi).2.2 j hj y hy)

end RecenterActualStages


section ActualHistory

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) historyFormSeminorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Debit" => Phase1.CovariantTwoTensorField n M

/-- Reobserve the same actual Gram increment at a later width. The field
already includes both varying inverse-chart tangent arguments, so every
derivative of either argument is retained. Only the sampling coordinates
change; there is no extra covariant-slot scale in this identity. -/
theorem actual_stage_metric_jets_at_terminal_width
    (J : ℕ) (F : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ)
    (i : ℕ) (eChart : OpenPartialHomeomorph M X) (c₀ c : X)
    (r s : {t : ℝ // 0 < t}) (hsr : (s : ℝ) ≤ r)
    (O₀ S₀ O S : Set X) (B : ℝ)
    (mapsOpen : MapsTo (fun y : X => (r : ℝ)⁻¹ • (c-c₀) + ((s : ℝ)/r) • y) O O₀)
    (mapsObserved : MapsTo (fun y : X => (r : ℝ)⁻¹ • (c-c₀) + ((s : ℝ)/r) • y) S S₀)
    (paid : JetBudget J nativeScale O₀ S₀
      (fun z => chartTensorField eChart (ActualMetricHistory.stageError F H slope i)
        (c₀ + (r : ℝ) • z)) B) :
    JetBudget J nativeScale O S
      (fun y => chartTensorField eChart (ActualMetricHistory.stageError F H slope i)
        (c + (s : ℝ) • y)) B :=
  recenter_stage_budget _ c₀ c r s hsr B mapsOpen mapsObserved paid

/-- Fix the physical scales once for the H6 stages and the terminal H7 window.
The last old shape error follows from the same recurrence and ratios as the
metric prices; it is available before any chart or metric source is chosen. -/
theorem exists_finite_stage_metric_budget_with_terminal_error (J m : ℕ) (K η τ : ℝ)
    (hK : 0 ≤ K) (hη : 0 < η) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    let δ := η / (((m : ℝ)+1)*(max 1 K)^m*(1+2*(m : ℝ)))
    ∃ t : Fin m → ℝ,
      (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ δ*(tailRatio τ t i)^2) ∧
      0 < totalRatio τ t ∧
      ∀ A : ℝ, 0 < A → A ≤ 1 → ∀ r₀ : {r : ℝ // 0 < r},
      ∃ (width : Fin m → {r : ℝ // 0 < r}) (s : {r : ℝ // 0 < r}),
        (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧
        (s : ℝ) = (r₀ : ℝ)*totalRatio τ t ∧
        let μ := A*totalRatio τ t
        0 < μ ∧ μ = (A/(r₀ : ℝ))*(s : ℝ) ∧
        (∀ i, (s : ℝ)/(width i : ℝ) = tailRatio τ t i ∧ (s : ℝ) ≤ width i) ∧
        ∀ (F : ℕ → M → Y) (H : ℕ → Debit) (slope e : ℕ → ℝ),
          (∀ i : Fin m, slope i.val = A*prefixRatio t i) →
          0 ≤ e 0 → e 0 ≤ δ*(totalRatio τ t)^2 →
          (∀ i : Fin m, e (i.val+1) ≤ K*(e i.val+t i+slope i.val)) →
          e m ≤ τ^2*η/((m : ℝ)+1) ∧
          ∀ (eChart : OpenPartialHomeomorph M X) (oldCenter : Fin m → X) (c : X)
            (oldOpen oldObserved : Fin m → Set X) (O S : Set X),
          IsOpen O → S ⊆ O →
          (∀ i, MapsTo (fun y : X => (width i : ℝ)⁻¹ • (c-oldCenter i) +
            ((s : ℝ)/(width i : ℝ)) • y) O (oldOpen i)) →
          (∀ i, MapsTo (fun y : X => (width i : ℝ)⁻¹ • (c-oldCenter i) +
            ((s : ℝ)/(width i : ℝ)) • y) S (oldObserved i)) →
          (∀ i : Fin m, JetBudget J nativeScale (oldOpen i) (oldObserved i)
            (fun z => chartTensorField eChart (ActualMetricHistory.stageError F H slope i.val)
              (oldCenter i + (width i : ℝ) • z)) (K*(e i.val+t i+slope i.val))) →
          (∀ i : Fin m, JetBudget J nativeScale O S
            (fun y => chartTensorField eChart (ActualMetricHistory.stageError F H slope i.val)
              (c + (s : ℝ) • y)) ((μ/slope i.val)^2*(η/((m : ℝ)+1)))) ∧
          JetBudget J nativeScale O S
            (fun y => ∑ i : Fin m, (slope i.val/μ)^2 •
              chartTensorField eChart (ActualMetricHistory.stageError F H slope i.val)
                (c + (s : ℝ) • y)) η := by
  classical
  intro δ
  obtain ⟨t, ht, htot, use⟩ := exists_prepaid_backward_installation_ratios m K η τ hK hη hτ hτ₁
  refine ⟨t, ht, htot, ?_⟩
  intro A hA hA₁ r₀
  obtain ⟨factor, stages⟩ := use A hA hA₁
  have hpref (i : Fin m) : 0 < prefixRatio t i :=
    Finset.prod_pos (fun j _ => (ht j).1)
  let width : Fin m → {r : ℝ // 0 < r} :=
    fun i => ⟨(r₀ : ℝ)*prefixRatio t i, mul_pos r₀.property (hpref i)⟩
  let s : {r : ℝ // 0 < r} := ⟨(r₀ : ℝ)*totalRatio τ t, mul_pos r₀.property htot⟩
  let μ : ℝ := A*totalRatio τ t
  have hμ : 0 < μ := mul_pos hA htot
  have ratio (i : Fin m) : (s : ℝ)/(width i : ℝ) = tailRatio τ t i := by
    have split : totalRatio τ t = prefixRatio t i * tailRatio τ t i := by
      apply (mul_left_cancel₀ hA.ne')
      simpa only [mul_assoc] using (factor i).2.1
    change ((r₀ : ℝ)*totalRatio τ t)/((r₀ : ℝ)*prefixRatio t i) = _
    rw [split]
    field_simp [r₀.property.ne', (hpref i).ne'] <;> ring
  have smaller (i : Fin m) : (s : ℝ) ≤ width i := by
    have tailUnit : tailRatio τ t i ≤ 1 :=
      (mul_le_of_le_one_right hτ.le
        (Finset.prod_le_one₀ (fun j _ => (ht j).1.le) (fun j _ => (ht j).2.1))).trans hτ₁
    exact (div_le_one (width i).property).mp ((ratio i).trans_le tailUnit)
  refine ⟨width, s, (fun _ => rfl), rfl, hμ, ?_,
    (fun i => ⟨ratio i, smaller i⟩), ?_⟩
  · change A*totalRatio τ t = (A/(r₀ : ℝ))*((r₀ : ℝ)*totalRatio τ t)
    field_simp [r₀.property.ne'] <;> ring
  intro F H slope e sameSlope he₀ initial recursion
  have recur : ∀ i : Fin m,
      e (i.val+1) ≤ K*(e i.val+t i+A*prefixRatio t i) := by
    intro i
    simpa only [sameSlope i] using recursion i
  obtain ⟨perStage, allStages⟩ := stages e he₀ initial recur
  constructor
  · by_cases hm : m = 0
    · subst m
      simpa [δ, totalRatio, mul_comm] using initial
    · let j : Fin m := ⟨m-1,by omega⟩
      have last : j.val+1 = m := by dsimp [j]; omega
      have emptyTail : Finset.univ.filter (fun k : Fin m => j < k) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro k _ hk
        have upper := k.isLt
        change m-1 < k.val at hk
        omega
      have tail : tailRatio τ t j = τ := by simp [tailRatio,emptyTail]
      simpa only [last,tail] using (recur j).trans (perStage j).1
  intro eChart oldCenter c oldOpen oldObserved O S openO inside mapsOpen mapsObserved source
  let payer : Fin m → ℝ := fun i => K*(e i.val+t i+slope i.val)
  let field : Fin m → X → ChartForm X := fun i y =>
    chartTensorField eChart (ActualMetricHistory.stageError F H slope i.val) (c+(s : ℝ) • y)
  have observed (i : Fin m) : JetBudget J nativeScale O S (field i) (payer i) :=
    actual_stage_metric_jets_at_terminal_width J F H slope i.val eChart (oldCenter i) c
      (width i) s (smaller i) (oldOpen i) (oldObserved i) O S (payer i)
      (mapsOpen i) (mapsObserved i) (source i)
  refine ⟨?_, ?_⟩
  · intro i
    apply (observed i).le
    have bound : payer i ≤ (tailRatio τ t i)^2*η/((m : ℝ)+1) := by
      simpa only [payer, sameSlope i] using (perStage i).1
    have scale : μ/slope i.val = tailRatio τ t i := by
      simpa only [μ, sameSlope i] using (factor i).2.2
    exact bound.trans_eq (by rw [scale]; ring)
  · have combined := sum_stage_budget openO inside Finset.univ
      (fun i : Fin m => (slope i.val/μ)^2) field payer (fun i _ => observed i)
    apply combined.le
    have rawPaid : (∑ i : Fin m, payer i*(slope i.val)^2) ≤ η*μ^2 := by
      simpa only [payer, sameSlope] using allStages
    have exactCost : (∑ i : Fin m, |(slope i.val/μ)^2| * payer i) =
        (∑ i : Fin m, payer i*(slope i.val)^2)/(μ^2) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_of_nonneg (sq_nonneg _), div_pow]
      ring
    rw [exactCost]
    exact (div_le_iff₀ (sq_pos_of_pos hμ)).mpr rawPaid

/-- Choose every preterminal ratio before the amplitude, the physical
initial width, and the actual finite installation. The H6 recursion pays
each old stage at the terminal tolerance and pays their complete weighted
tensor sum at the prescribed allowance. The source tables concern the
actual consecutive maps at their own widths, never the terminal result.

The returned radius and slope are coupled by `μ = (A/r₀)*s`. A later
installation may vary with `r₀`; no frozen-history shrinking is used. -/
theorem exists_finite_stage_metric_budget (J m : ℕ) (K η τ : ℝ)
    (hK : 0 ≤ K) (hη : 0 < η) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    let δ := η / (((m : ℝ)+1)*(max 1 K)^m*(1+2*(m : ℝ)))
    ∃ t : Fin m → ℝ,
      (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ δ*(tailRatio τ t i)^2) ∧
      0 < totalRatio τ t ∧
      ∀ A : ℝ, 0 < A → A ≤ 1 → ∀ r₀ : {r : ℝ // 0 < r},
      ∃ (width : Fin m → {r : ℝ // 0 < r}) (s : {r : ℝ // 0 < r}),
        (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧
        (s : ℝ) = (r₀ : ℝ)*totalRatio τ t ∧
        let μ := A*totalRatio τ t
        0 < μ ∧ μ = (A/(r₀ : ℝ))*(s : ℝ) ∧
        (∀ i, (s : ℝ)/(width i : ℝ) = tailRatio τ t i ∧ (s : ℝ) ≤ width i) ∧
        ∀ (F : ℕ → M → Y) (H : ℕ → Debit) (slope e : ℕ → ℝ),
          (∀ i : Fin m, slope i.val = A*prefixRatio t i) →
          0 ≤ e 0 → e 0 ≤ δ*(totalRatio τ t)^2 →
          (∀ i : Fin m, e (i.val+1) ≤ K*(e i.val+t i+slope i.val)) →
          ∀ (eChart : OpenPartialHomeomorph M X) (oldCenter : Fin m → X) (c : X)
            (oldOpen oldObserved : Fin m → Set X) (O S : Set X),
          IsOpen O → S ⊆ O →
          (∀ i, MapsTo (fun y : X => (width i : ℝ)⁻¹ • (c-oldCenter i) +
            ((s : ℝ)/(width i : ℝ)) • y) O (oldOpen i)) →
          (∀ i, MapsTo (fun y : X => (width i : ℝ)⁻¹ • (c-oldCenter i) +
            ((s : ℝ)/(width i : ℝ)) • y) S (oldObserved i)) →
          (∀ i : Fin m, JetBudget J nativeScale (oldOpen i) (oldObserved i)
            (fun z => chartTensorField eChart (ActualMetricHistory.stageError F H slope i.val)
              (oldCenter i + (width i : ℝ) • z)) (K*(e i.val+t i+slope i.val))) →
          (∀ i : Fin m, JetBudget J nativeScale O S
            (fun y => chartTensorField eChart (ActualMetricHistory.stageError F H slope i.val)
              (c + (s : ℝ) • y)) ((μ/slope i.val)^2*(η/((m : ℝ)+1)))) ∧
          JetBudget J nativeScale O S
            (fun y => ∑ i : Fin m, (slope i.val/μ)^2 •
              chartTensorField eChart (ActualMetricHistory.stageError F H slope i.val)
                (c + (s : ℝ) • y)) η := by
  intro δ
  obtain ⟨t,ht,htot,chooseWidths⟩ :=
    exists_finite_stage_metric_budget_with_terminal_error (M:=M) (n:=n) J m K η τ hK hη hτ hτ₁
  refine ⟨t,ht,htot,?_⟩
  intro A hA hA₁ r₀
  obtain ⟨width,s,hw,hs,hμ,hL,hr,applyHistory⟩ := chooseWidths A hA hA₁ r₀
  refine ⟨width,s,hw,hs,hμ,hL,hr,?_⟩
  intro F H slope e same he₀ initial recur
  exact (applyHistory F H slope e same he₀ initial recur).2

end ActualHistory

#print axioms exists_backward_installation_ratios
#print axioms exists_prepaid_backward_installation_ratios
#print axioms actual_stage_metric_jets_at_terminal_width
#print axioms exists_finite_stage_metric_budget


end CriticalEmbedding.Installation.FiniteStageMetricBudget
