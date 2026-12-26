import CriticalEmbedding.Feedback.Neon2MainTransportMarkBox

/-!
# Zero-`Coefficients/` Multi-Chart Manifold Guarded Neumann Refinement (`Neon2MainManifoldNeumann`)

Upgrades `subBall_neumann_positive_solve` / `guarded_room_neumann_positive_sqrt_solve` from a single
chart open set `O ⊆ E n` to an **arbitrary multi-chart compact manifold room cover**
`(R_idx, O_i, guard_i, count_i)` with zero single-chart assumption:

1. **`manifold_guarded_neumann_solve`**:
   Works over ANY real vector space `B_glob` of global manifold tensor sections equipped with a
   subadditive/monotone order-indexed bound predicate `Bound : ℕ → ℝ → B_glob → Prop`, and ANY
   finite room cover `R_idx` (e.g. `↥E₀.labels` or `↥E₀c.labels`) with per-room open domains
   `O_i ⊆ E n` and `guard_i : E n → ℝ`.
   Delivers:
   - Smooth per-room positive densities `σ_tot : ∀ i, Fin (count i) → E n → ℝ` with
     `1 / 2 ≤ σ_tot i a x` **EVERYWHERE on `O_i`**,
   - Smooth square-root amplitudes `amp i a x := guard i x * Real.sqrt (σ_tot i a x)` satisfying
     `amp i a x ^ 2 = guard i x ^ 2 * σ_tot i a x`, vanishing wherever `guard i x = 0`, with
     uniform `(J_out + 1)` weighted jet bounds on every `O_i`,
   - An explicit finite `(K + 1)`-step family `M_steps : Fin (K + 1) → M_sp` (keeping each room's
     normal mean summands separate so active overlap stays `(K + 1) * physicalMaterialOverlap` and
     every summand carries individual `WeightedJetBound (N_Y + 1)` for `hMean0_hi`!), AND
   - Exact `K`-step global continuum residual `Bound J_out ((C_R * C_S * θ)^K * B₀) (...)`!
2. **`twoBand_transport_contraction_ratio`**:
   Pure Stage-A algebraic wrapper combining `transport_gap_absorption_cap` with Band-0
   (`θ_exp = 3 * e / 5120`) and Band-1 (`θ_exp = par.β`) to bound BOTH `d / w` and
   `(d / b) * (1 + gap⁻¹)` simultaneously by `h ^ θ_exp`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainManifoldNeumann

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2TransportRoomSolver

local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: Multi-Chart Manifold Guarded Neumann Refinement -/

section ManifoldNeumann

variable {n : ℕ} {R_idx : Type*} {count : R_idx → ℕ}
  {B_glob M_sp : Type*}
  [AddCommGroup B_glob] [Module ℝ B_glob]
  [AddCommGroup M_sp] [Module ℝ M_sp]

local notation "X" => E n

/-- **Multi-Chart Manifold Guarded `K`-Step Continuum Neumann Refinement**:
Runs `K` steps of Neumann refinement over an arbitrary global manifold tensor space `B_glob`
(no single-chart assumption!) and a room cover indexed by `R_idx`, keeping every room's density
`σ_tot i a x ≥ 1 / 2` on `O i` and factoring the smooth square-root amplitude as
`amp i a x = guard i x * √(σ_tot i a x)` while keeping the `K + 1` normal-mean steps separate! -/
theorem manifold_guarded_neumann_solve
    (O : R_idx → Set X) (opO : ∀ i, IsOpen (O i)) (w : Pos)
    (K J_out : ℕ) (hK : 1 ≤ K)
    (Bound : ℕ → ℝ → B_glob → Prop)
    (hBound_mono_j : ∀ {j₁ j₂ : ℕ} {B : ℝ} {T : B_glob}, j₁ ≤ j₂ → Bound j₂ B T → Bound j₁ B T)
    (hBound_mono_B : ∀ {j : ℕ} {B₁ B₂ : ℝ} {T : B_glob}, B₁ ≤ B₂ → Bound j B₁ T → Bound j B₂ T)
    (hBound_neg : ∀ {j : ℕ} {B : ℝ} {T : B_glob}, Bound j B T → Bound j B (-T))
    (hBound_add : ∀ {j : ℕ} {B₁ B₂ : ℝ} {T₁ T₂ : B_glob},
      Bound j B₁ T₁ → Bound j B₂ T₂ → Bound j (B₁ + B₂) (T₁ + T₂))
    (SmoothT : B_glob → Prop)
    (hSmT_neg : ∀ {T}, SmoothT T → SmoothT (-T))
    (hSmT_add : ∀ {T₁ T₂}, SmoothT T₁ → SmoothT T₂ → SmoothT (T₁ + T₂))
    (guard : R_idx → X → ℝ) (B_g : ℝ)
    (hgSm : ∀ i, ContDiffOn ℝ ∞ (guard i) (O i))
    (hgJet : ∀ i, WeightedJetBound (J_out + 1) w (O i) (guard i) B_g)
    (Solve_lin : B_glob → (∀ i : R_idx, Fin (count i) → X → ℝ) × M_sp)
    (L_mean : M_sp → B_glob)
    (Φ₀ R_cont : (∀ i : R_idx, Fin (count i) → X → ℝ) → B_glob)
    (hSolve_sub : ∀ T₁ T₂ i a x,
      (Solve_lin (T₁ - T₂)).1 i a x = (Solve_lin T₁).1 i a x - (Solve_lin T₂).1 i a x)
    (hL_add : ∀ M₁ M₂, L_mean (M₁ + M₂) = L_mean M₁ + L_mean M₂)
    (hL_zero : L_mean 0 = 0)
    (hΦ_add : ∀ s₁ s₂, Φ₀ (fun i a x => s₁ i a x + s₂ i a x) = Φ₀ s₁ + Φ₀ s₂)
    (hΦ_zero : Φ₀ (fun _ _ _ => 0) = 0)
    (hR_add : ∀ s₁ s₂,
      (∀ i a, ContDiffOn ℝ ∞ (s₁ i a) (O i)) → (∀ i a, ContDiffOn ℝ ∞ (s₂ i a) (O i)) →
      R_cont (fun i a x => s₁ i a x + s₂ i a x) = R_cont s₁ + R_cont s₂)
    (hR_zero : R_cont (fun _ _ _ => 0) = 0)
    (C_S C_R θ : ℝ) (hCS : 0 ≤ C_S) (hCR : 0 ≤ C_R) (hθ : 0 ≤ θ)
    (hExact : ∀ T, SmoothT T → T = L_mean (Solve_lin T).2 + Φ₀ (Solve_lin T).1)
    (hSolveSmooth : ∀ T, SmoothT T → ∀ i a, ContDiffOn ℝ ∞ ((Solve_lin T).1 i a) (O i))
    (hSolveJet : ∀ j ≤ J_out + K, ∀ T (B_T : ℝ), 0 ≤ B_T → SmoothT T → Bound j B_T T →
      ∀ i a, WeightedJetBound j w (O i) ((Solve_lin T).1 i a) (C_S * B_T))
    (hRSmooth : ∀ s, (∀ i a, ContDiffOn ℝ ∞ (s i a) (O i)) → SmoothT (R_cont s))
    (hRJet : ∀ j ≤ J_out + K, ∀ s (B_s : ℝ), 0 ≤ B_s →
      (∀ i a, ContDiffOn ℝ ∞ (s i a) (O i)) →
      (∀ i a, WeightedJetBound (j + 1) w (O i) (s i a) B_s) →
      Bound j (C_R * θ * B_s) (R_cont s))
    (s_base : ∀ i : R_idx, Fin (count i) → X → ℝ) (M_base : M_sp) (B_base : ℝ)
    (hBbase : 0 ≤ B_base)
    (hsBaseSm : ∀ i a, ContDiffOn ℝ ∞ (s_base i a) (O i))
    (hsBaseJet : ∀ i a, WeightedJetBound (J_out + K + 1) w (O i) (s_base i a) B_base)
    (hBaseCancel : L_mean M_base + Φ₀ s_base = 0)
    (T_demand : B_glob) (B_demand : ℝ) (hBdem : 0 ≤ B_demand)
    (hTdSm : SmoothT T_demand) (hTdJet : Bound (J_out + K) B_demand T_demand)
    (hFloor : ∀ i a, ∀ x ∈ O i, 1 ≤ s_base i a x + (Solve_lin T_demand).1 i a x)
    (hContr : C_R * C_S * θ ≤ 1 / 2)
    (hPosCap : C_R * C_S * θ * (B_base + 2 * C_S * (B_demand + C_R * θ * B_base)) ≤ 1 / 2)
    {C_sqrt : ℝ}
    (hSqrtPrice : ∀ i (σ : X → ℝ), ContDiffOn ℝ ∞ σ (O i) →
      WeightedJetBound (J_out + 1) w (O i) σ (B_base + 2 * C_S * (B_demand + C_R * θ * B_base)) →
      (∀ x ∈ O i, (1 / 2 : ℝ) ≤ σ x) →
      ContDiffOn ℝ ∞ (fun x => Real.sqrt (σ x)) (O i) ∧
      WeightedJetBound (J_out + 1) w (O i) (fun x => Real.sqrt (σ x)) C_sqrt) :
    let B₀ : ℝ := B_demand + C_R * θ * B_base
    let q : ℝ := C_R * C_S * θ
    ∃ (T_step : Fin K → B_glob)
      (σ_tot amp : ∀ i : R_idx, Fin (count i) → X → ℝ)
      (M_steps : Fin (K + 1) → M_sp),
      M_steps 0 = M_base ∧
      (∀ k : Fin K, M_steps k.succ = (Solve_lin (T_step k)).2) ∧
      (∀ k : Fin K, SmoothT (T_step k) ∧ Bound (J_out + K - k.val) (q ^ k.val * B₀) (T_step k)) ∧
      (∀ i a, ContDiffOn ℝ ∞ (σ_tot i a) (O i)) ∧
      (∀ i a, WeightedJetBound (J_out + 1) w (O i) (σ_tot i a) (B_base + 2 * C_S * B₀)) ∧
      (∀ i a, ContDiffOn ℝ ∞ (amp i a) (O i)) ∧
      (∀ i a, ∀ x ∈ O i, (1 / 2 : ℝ) ≤ σ_tot i a x) ∧
      (∀ i a, ∀ x ∈ O i, amp i a x ^ 2 = guard i x ^ 2 * σ_tot i a x) ∧
      (∀ i a x, guard i x = 0 → amp i a x = 0) ∧
      (∀ i a, WeightedJetBound (J_out + 1) w (O i) (amp i a) ((2 : ℝ) ^ (J_out + 1) * B_g * C_sqrt)) ∧
      Bound J_out (q ^ K * B₀)
        (T_demand - (L_mean (∑ m : Fin (K + 1), M_steps m) + (Φ₀ σ_tot + R_cont σ_tot))) := by
  intro B₀ q
  have hB₀0 : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hRcBaseSm : SmoothT (R_cont s_base) := hRSmooth s_base hsBaseSm
  have hRcBaseBd : Bound (J_out + K) (C_R * θ * B_base) (R_cont s_base) :=
    hRJet (J_out + K) le_rfl s_base B_base hBbase hsBaseSm hsBaseJet
  let T₀ : B_glob := T_demand - R_cont s_base
  have hT₀Sm : SmoothT T₀ := by
    rw [show T₀ = T_demand + -(R_cont s_base) from sub_eq_add_neg _ _]
    exact hSmT_add hTdSm (hSmT_neg hRcBaseSm)
  have hT₀Bd : Bound (J_out + K) B₀ T₀ := by
    rw [show T₀ = T_demand + -(R_cont s_base) from sub_eq_add_neg _ _]
    exact hBound_add hTdJet (hBound_neg hRcBaseBd)
  -- Recursive Neumann sequence `seq : ℕ → B_glob`
  let seq : ℕ → B_glob := Nat.rec T₀ (fun _ prev => -R_cont (Solve_lin prev).1)
  have hSeqZero : seq 0 = T₀ := rfl
  have hSeqSucc (k : ℕ) : seq (k + 1) = -R_cont (Solve_lin (seq k)).1 := rfl
  have hSeqProp : ∀ k ≤ K, SmoothT (seq k) ∧ Bound (J_out + K - k) (q ^ k * B₀) (seq k) := by
    intro k hk
    induction k with
    | zero =>
      simpa only [hSeqZero, Nat.sub_zero, pow_zero, one_mul] using And.intro hT₀Sm hT₀Bd
    | succ k ih =>
      obtain ⟨hSmK, hBdK⟩ := ih (Nat.le_of_succ_le hk)
      have hSlSm := hSolveSmooth (seq k) hSmK
      have hOrd : J_out + K - (k + 1) + 1 = J_out + K - k := by omega
      have hSlJet := hSolveJet (J_out + K - k) (Nat.sub_le _ _) (seq k) (q ^ k * B₀)
        (mul_nonneg (pow_nonneg hq0 k) hB₀0) hSmK hBdK
      have hRS := hRSmooth (Solve_lin (seq k)).1 hSlSm
      have hRBd := hRJet (J_out + K - (k + 1)) (by omega) (Solve_lin (seq k)).1
        (C_S * (q ^ k * B₀)) (by positivity) hSlSm (fun i a => hOrd ▸ hSlJet i a)
      have hEqPow : C_R * θ * (C_S * (q ^ k * B₀)) = q ^ (k + 1) * B₀ := by
        dsimp only [q]; rw [pow_succ]; ring
      rw [hEqPow] at hRBd
      exact ⟨hSmT_neg hRS, hBound_neg hRBd⟩
  -- Finite sums for linear corrections and normal means
  let s_k : Fin K → ∀ i : R_idx, Fin (count i) → X → ℝ := fun k => (Solve_lin (seq k.val)).1
  let s_lin : ∀ i : R_idx, Fin (count i) → X → ℝ := fun i a x => ∑ k : Fin K, s_k k i a x
  let σ_tot : ∀ i : R_idx, Fin (count i) → X → ℝ := fun i a x => s_base i a x + s_lin i a x
  let M_steps : Fin (K + 1) → M_sp := Fin.cases M_base (fun k : Fin K => (Solve_lin (seq k.val)).2)
  -- Helper: additive operators distribute over finite sums
  have hL_sum : ∀ {κ : Type} (S : Finset κ) (f : κ → M_sp), L_mean (∑ m ∈ S, f m) = ∑ m ∈ S, L_mean (f m) := by
    intro κ S f
    induction S using Finset.induction_on with
    | empty => simp [hL_zero]
    | insert m₀ s hm₀ ih => simp [Finset.sum_insert hm₀, hL_add, ih]
  have hΦ_sum : ∀ {κ : Type} (S : Finset κ) (f : κ → ∀ i : R_idx, Fin (count i) → X → ℝ),
      Φ₀ (fun i a x => ∑ m ∈ S, f m i a x) = ∑ m ∈ S, Φ₀ (f m) := by
    intro κ S f
    induction S using Finset.induction_on with
    | empty => simp [hΦ_zero]
    | insert m₀ s hm₀ ih =>
      have hEq : (fun i a x => ∑ m ∈ insert m₀ s, f m i a x) =
          fun i a x => f m₀ i a x + ∑ m ∈ s, f m i a x := by
        funext i a x; exact Finset.sum_insert hm₀
      rw [hEq, hΦ_add, ih, Finset.sum_insert hm₀]
  have hsKSm (k : Fin K) (i : R_idx) (a : Fin (count i)) : ContDiffOn ℝ ∞ (s_k k i a) (O i) :=
    hSolveSmooth (seq k.val) (hSeqProp k.val k.isLt.le).1 i a
  have hsLinSm (i : R_idx) (a : Fin (count i)) : ContDiffOn ℝ ∞ (s_lin i a) (O i) :=
    ContDiffOn.sum fun k _ => hsKSm k i a
  have hR_sum : ∀ {κ : Type} (S : Finset κ) (f : κ → ∀ i : R_idx, Fin (count i) → X → ℝ),
      (∀ m ∈ S, ∀ i a, ContDiffOn ℝ ∞ (f m i a) (O i)) →
      R_cont (fun i a x => ∑ m ∈ S, f m i a x) = ∑ m ∈ S, R_cont (f m) := by
    intro κ S f hf
    induction S using Finset.induction_on with
    | empty => simp [hR_zero]
    | insert m₀ s hm₀ ih =>
      have hEq : (fun i a x => ∑ m ∈ insert m₀ s, f m i a x) =
          fun i a x => f m₀ i a x + ∑ m ∈ s, f m i a x := by
        funext i a x; exact Finset.sum_insert hm₀
      have hSm0 : ∀ i a, ContDiffOn ℝ ∞ (f m₀ i a) (O i) := hf m₀ (Finset.mem_insert_self m₀ s)
      have hSmS : ∀ i a, ContDiffOn ℝ ∞ (fun x => ∑ m ∈ s, f m i a x) (O i) := fun i a =>
        ContDiffOn.sum fun m hm => hf m (Finset.mem_insert_of_mem hm) i a
      rw [hEq, hR_add _ _ hSm0 hSmS, ih (fun m hm => hf m (Finset.mem_insert_of_mem hm)),
        Finset.sum_insert hm₀]
  -- Exact telescoping identity: `T_demand - (L_mean (∑ M_steps) + (Φ₀ σ_tot + R_cont σ_tot)) = -seq K`
  have hTele : T_demand - (L_mean (∑ m : Fin (K + 1), M_steps m) + (Φ₀ σ_tot + R_cont σ_tot)) = seq K := by
    have hMsum : ∑ m : Fin (K + 1), M_steps m = M_base + ∑ k : Fin K, (Solve_lin (seq k.val)).2 := by
      rw [Fin.sum_univ_succ]; rfl
    have hLtot : L_mean (∑ m : Fin (K + 1), M_steps m) =
        L_mean M_base + ∑ k : Fin K, L_mean (Solve_lin (seq k.val)).2 := by
      rw [hMsum, hL_add, hL_sum]
    have hΦtot : Φ₀ σ_tot = Φ₀ s_base + ∑ k : Fin K, Φ₀ (s_k k) := by
      dsimp only [σ_tot, s_lin]; rw [hΦ_add, hΦ_sum]
    have hRtot : R_cont σ_tot = R_cont s_base + ∑ k : Fin K, R_cont (s_k k) := by
      dsimp only [σ_tot, s_lin]
      rw [hR_add s_base s_lin hsBaseSm hsLinSm, hR_sum Finset.univ s_k (fun k _ => hsKSm k)]
    have hStepSum :
        (∑ k : Fin K, L_mean (Solve_lin (seq k.val)).2) + (∑ k : Fin K, Φ₀ (s_k k)) +
          (∑ k : Fin K, R_cont (s_k k)) = T₀ - seq K := by
      have hComb :
          (∑ k : Fin K, L_mean (Solve_lin (seq k.val)).2) + (∑ k : Fin K, Φ₀ (s_k k)) +
            (∑ k : Fin K, R_cont (s_k k)) =
          ∑ k : Fin K, (seq k.val - seq (k.val + 1)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hEx := hExact (seq k.val) (hSeqProp k.val k.isLt.le).1
        rw [← hEx, hSeqSucc k.val, sub_neg_eq_add]
      rw [hComb]
      have hFinRange : ∑ k : Fin K, (seq k.val - seq (k.val + 1)) =
          ∑ j ∈ Finset.range K, (seq j - seq (j + 1)) := Fin.sum_univ_eq_sum_range (fun j => seq j - seq (j + 1)) K
      rw [hFinRange]
      have hTel : ∀ m : ℕ, ∑ j ∈ Finset.range m, (seq j - seq (j + 1)) = seq 0 - seq m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; abel
      exact hTel K
    rw [hLtot, hΦtot, hRtot]
    have hRe : L_mean M_base + (∑ k : Fin K, L_mean (Solve_lin (seq k.val)).2) +
        (Φ₀ s_base + (∑ k : Fin K, Φ₀ (s_k k)) + (R_cont s_base + ∑ k : Fin K, R_cont (s_k k))) =
        (L_mean M_base + Φ₀ s_base) + R_cont s_base +
          ((∑ k : Fin K, L_mean (Solve_lin (seq k.val)).2) + (∑ k : Fin K, Φ₀ (s_k k)) +
            (∑ k : Fin K, R_cont (s_k k))) := by abel
    rw [hRe, hBaseCancel, zero_add, hStepSum]
    dsimp only [T₀]
    abel
  -- Smoothness and geometric-series `(J_out + 1)` jet bound on `s_lin` and `σ_tot`
  have hGeomSum (m : ℕ) : ∑ j ∈ Finset.range m, q ^ j ≤ 2 := by
    have hHalf : (∑ j ∈ Finset.range m, q ^ j) * (1 - q) = 1 - q ^ m := by
      have h1 := geom_sum_mul_neg q m
      linarith only [h1]
    have h1q : 1 / 2 ≤ 1 - q := by linarith only [hContr]
    have hqpow : 0 ≤ q ^ m := pow_nonneg hq0 m
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range m, q ^ j := Finset.sum_nonneg fun j _ => pow_nonneg hq0 j
    nlinarith only [hHalf, h1q, hqpow, hsum0]
  have hσSm (i : R_idx) (a : Fin (count i)) : ContDiffOn ℝ ∞ (σ_tot i a) (O i) :=
    (hsBaseSm i a).add (hsLinSm i a)
  have hsKJet (k : Fin K) (i : R_idx) (a : Fin (count i)) :
      WeightedJetBound (J_out + 1) w (O i) (s_k k i a) (C_S * (q ^ k.val * B₀)) := by
    have hOrd : J_out + 1 ≤ J_out + K - k.val := by have := k.isLt; omega
    have h1 := hSolveJet (J_out + K - k.val) (Nat.sub_le _ _) (seq k.val) (q ^ k.val * B₀)
      (mul_nonneg (pow_nonneg hq0 _) hB₀0) (hSeqProp k.val k.isLt.le).1 (hSeqProp k.val k.isLt.le).2 i a
    exact ⟨h1.1, fun j hj x hx => h1.2 j (hj.trans hOrd) x hx⟩
  have hsLinJet (i : R_idx) (a : Fin (count i)) :
      WeightedJetBound (J_out + 1) w (O i) (s_lin i a) (2 * C_S * B₀) := by
    refine ⟨by positivity, fun j hj x hx => ?_⟩
    have hSumD : iteratedFDeriv ℝ j (s_lin i a) x = ∑ k : Fin K, iteratedFDeriv ℝ j (s_k k i a) x :=
      iteratedFDeriv_fun_sum_apply fun k _ => ((hsKSm k i a).contDiffAt ((opO i).mem_nhds hx)).of_le (by simp)
    rw [hSumD]
    calc
      (w : ℝ) ^ j * ‖∑ k : Fin K, iteratedFDeriv ℝ j (s_k k i a) x‖
          ≤ (w : ℝ) ^ j * ∑ k : Fin K, ‖iteratedFDeriv ℝ j (s_k k i a) x‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le j)
      _ = ∑ k : Fin K, (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (s_k k i a) x‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin K, C_S * (q ^ k.val * B₀) :=
            Finset.sum_le_sum fun k _ => (hsKJet k i a).2 j hj x hx
      _ = (∑ k ∈ Finset.range K, q ^ k) * (C_S * B₀) := by
            rw [← Fin.sum_univ_eq_sum_range (fun j => q ^ j) K, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 2 * (C_S * B₀) := mul_le_mul_of_nonneg_right (hGeomSum K) (mul_nonneg hCS hB₀0)
      _ = 2 * C_S * B₀ := by ring
  have hσJet (i : R_idx) (a : Fin (count i)) :
      WeightedJetBound (J_out + 1) w (O i) (σ_tot i a) (B_base + 2 * C_S * B₀) := by
    refine ⟨by positivity, fun j hj x hx => ?_⟩
    have hAdd : iteratedFDeriv ℝ j (σ_tot i a) x =
        iteratedFDeriv ℝ j (s_base i a) x + iteratedFDeriv ℝ j (s_lin i a) x :=
      iteratedFDeriv_add_apply (((hsBaseSm i a).contDiffAt ((opO i).mem_nhds hx)).of_le (by simp))
        (((hsLinSm i a).contDiffAt ((opO i).mem_nhds hx)).of_le (by simp))
    rw [hAdd]
    calc
      (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (s_base i a) x + iteratedFDeriv ℝ j (s_lin i a) x‖
          ≤ (w : ℝ) ^ j * (‖iteratedFDeriv ℝ j (s_base i a) x‖ + ‖iteratedFDeriv ℝ j (s_lin i a) x‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg w.property.le j)
      _ = (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (s_base i a) x‖ +
            (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (s_lin i a) x‖ := by ring
      _ ≤ B_base + 2 * C_S * B₀ :=
            add_le_add ((hsBaseJet i a).2 j (by omega) x hx) ((hsLinJet i a).2 j hj x hx)
  -- Strict positivity floor `1 / 2 ≤ σ_tot i a x` everywhere on `O i`
  have hσPos (i : R_idx) (a : Fin (count i)) (x : X) (hx : x ∈ O i) : (1 / 2 : ℝ) ≤ σ_tot i a x := by
    have hSolRc : |(Solve_lin (R_cont s_base)).1 i a x| ≤ C_S * (C_R * θ * B_base) := by
      have h0 := (hSolveJet 0 (Nat.zero_le _) (R_cont s_base) (C_R * θ * B_base) (by positivity)
        hRcBaseSm (hBound_mono_j (Nat.zero_le _) hRcBaseBd) i a).2 0 le_rfl x hx
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
    have hDiffTail : |s_lin i a x - (Solve_lin T₀).1 i a x| ≤ 2 * C_S * q * B₀ := by
      have hKPos : 0 < K := hK
      have hSplitSum : s_lin i a x - (Solve_lin T₀).1 i a x =
          ∑ k : Fin (K - 1), s_k ⟨k.val + 1, by omega⟩ i a x := by
        dsimp only [s_lin, s_k]
        have hEqK : K = (K - 1) + 1 := by omega
        have hS := Fin.sum_univ_succ (f := fun k : Fin ((K - 1) + 1) =>
          (Solve_lin (seq k.val)).1 i a x)
        have hCast : ∑ k : Fin K, (Solve_lin (seq k.val)).1 i a x =
            ∑ k : Fin ((K - 1) + 1), (Solve_lin (seq k.val)).1 i a x := by
          rw [Fin.sum_univ_eq_sum_range (fun j => (Solve_lin (seq j)).1 i a x) K,
            Fin.sum_univ_eq_sum_range (fun j => (Solve_lin (seq j)).1 i a x) ((K - 1) + 1)]
          exact congrArg (fun m => ∑ j ∈ Finset.range m, (Solve_lin (seq j)).1 i a x) hEqK
        rw [hCast, hS]
        simp only [Fin.val_zero, hSeqZero, Fin.val_succ, add_sub_cancel_left]
      rw [hSplitSum]
      calc
        |∑ k : Fin (K - 1), s_k ⟨k.val + 1, by omega⟩ i a x|
            ≤ ∑ k : Fin (K - 1), |s_k ⟨k.val + 1, by omega⟩ i a x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (K - 1), C_S * (q ^ (k.val + 1) * B₀) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have h0 := (hsKJet ⟨k.val + 1, by omega⟩ i a).2 0 (Nat.zero_le _) x hx
              simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
        _ = (∑ k ∈ Finset.range (K - 1), q ^ k) * (C_S * q * B₀) := by
              rw [← Fin.sum_univ_eq_sum_range (fun j => q ^ j) (K - 1), Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
        _ ≤ 2 * (C_S * q * B₀) := mul_le_mul_of_nonneg_right (hGeomSum (K - 1)) (by positivity)
        _ = 2 * C_S * q * B₀ := by ring
    have hSplit : σ_tot i a x = (s_base i a x + (Solve_lin T_demand).1 i a x) -
        (Solve_lin (R_cont s_base)).1 i a x + (s_lin i a x - (Solve_lin T₀).1 i a x) := by
      have hSub := hSolve_sub T_demand (R_cont s_base) i a x
      change s_base i a x + s_lin i a x = _
      linarith only [hSub]
    have h1 := hFloor i a x hx
    have h2 : (Solve_lin (R_cont s_base)).1 i a x ≤ C_S * (C_R * θ * B_base) := (abs_le.mp hSolRc).2
    have h3 : -(2 * C_S * q * B₀) ≤ s_lin i a x - (Solve_lin T₀).1 i a x := (abs_le.mp hDiffTail).1
    have hAlg : C_S * (C_R * θ * B_base) + 2 * C_S * q * B₀ =
        C_R * C_S * θ * (B_base + 2 * C_S * (B_demand + C_R * θ * B_base)) := by
      dsimp only [q, B₀]; ring
    linarith only [hSplit, h1, h2, h3, hAlg, hPosCap]
  -- Guard-factored smooth square-root amplitudes `amp`
  let amp : ∀ i : R_idx, Fin (count i) → X → ℝ := fun i a x => guard i x * Real.sqrt (σ_tot i a x)
  have hAmpSpec (i : R_idx) (a : Fin (count i)) :=
    guard_factored_sqrt_amplitude_jets (opO i) (hgSm i) (hσSm i a) (hgJet i)
      (hSqrtPrice i (σ_tot i a) (hσSm i a) (hσJet i a) (hσPos i a)).1
      (hSqrtPrice i (σ_tot i a) (hσSm i a) (hσJet i a) (hσPos i a)).2
      (hσPos i a)
  have hRes : Bound J_out (q ^ K * B₀)
      (T_demand - (L_mean (∑ m : Fin (K + 1), M_steps m) + (Φ₀ σ_tot + R_cont σ_tot))) := by
    rw [hTele]
    have hK0 : J_out + K - K = J_out := by omega
    exact hK0 ▸ (hSeqProp K le_rfl).2
  exact ⟨fun k => seq k.val, σ_tot, amp, M_steps, rfl, fun _ => rfl,
    fun k => hSeqProp k.val k.isLt.le, hσSm, hσJet, fun i a => (hAmpSpec i a).1,
    hσPos, fun i a => (hAmpSpec i a).2.1, fun i a => (hAmpSpec i a).2.2.1,
    fun i a => (hAmpSpec i a).2.2.2, hRes⟩

end ManifoldNeumann

/-! ## Section 2: Unified Band-0 & Band-1 Continuum Shift Contraction Exponent -/

section ContractionExponent

/-- Simultaneous contraction ratio `max (d / w) ((d / b) * (1 + gap⁻¹)) ≤ h ^ θ_exp` for BOTH:
- **Band 0** (`d = √(h^e)`, `w = b`, `θ_exp = 3 * e / 5120`), and
- **Band 1** (`d = √(h^(e + 2*β))`, `w = √(h^e)`, `θ_exp = par.β`)! -/
theorem twoBand_transport_contraction_ratio {n stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    {d b w gap : Pos}
    (hPair : ((d : ℝ) / (b : ℝ)) * (1 + (gap : ℝ)⁻¹) ≤ h ^ (3 * blockExponent stage / 5120))
    (hDW : (d : ℝ) / (w : ℝ) ≤ h ^ par.β ∨ (w : ℝ) = (b : ℝ)) :
    let θ_exp : ℝ := if (w : ℝ) = (b : ℝ) then 3 * blockExponent stage / 5120 else par.β
    0 < θ_exp ∧
    (d : ℝ) / (w : ℝ) ≤ h ^ θ_exp ∧
    ((d : ℝ) / (b : ℝ)) * (1 + (gap : ℝ)⁻¹) ≤ h ^ θ_exp := by
  intro θ_exp
  have hePos : 0 < blockExponent stage := blockExponent_pos stage
  have hβPos : 0 < par.β := par.beta_pos
  have hβLe : par.β ≤ 3 * blockExponent stage / 5120 := by
    have hfw := par.fine_width
    linarith only [hfw, hePos]
  have hdbLePair : (d : ℝ) / (b : ℝ) ≤ ((d : ℝ) / (b : ℝ)) * (1 + (gap : ℝ)⁻¹) := by
    have hge1 : 1 ≤ 1 + (gap : ℝ)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr gap.property.le)
    exact le_mul_of_one_le_right (div_nonneg d.property.le b.property.le) hge1
  by_cases hwb : (w : ℝ) = (b : ℝ)
  · simp only [θ_exp, hwb, ↓reduceIte]
    exact ⟨by positivity, hdbLePair.trans hPair, hPair⟩
  · simp only [θ_exp, hwb, ↓reduceIte]
    have hdw' : (d : ℝ) / (w : ℝ) ≤ h ^ par.β := hDW.resolve_right hwb
    have hPow : h ^ (3 * blockExponent stage / 5120) ≤ h ^ par.β :=
      Real.rpow_le_rpow_of_exponent_ge hh h1 hβLe
    exact ⟨hβPos, hdw', hPair.trans hPow⟩

end ContractionExponent

#print axioms manifold_guarded_neumann_solve
#print axioms twoBand_transport_contraction_ratio

end CriticalEmbedding.Feedback.Neon2MainManifoldNeumann
