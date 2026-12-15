import CriticalEmbedding.Feedback.MeasuredRadialFailure

/-!
# Root target quantifier-order and final assembly spine

This module connects the public universe-polymorphic target
`CriticalEmbedding.PrescribedMetricTarget.{u}` directly to the measured
radial failure engine (`MeasuredRadialExecution`) and the native first-grid
dichotomy (`exists_native_first_grid_run_or_failure`) without weakening any
quantifier, adding any typeclass, or introducing any universe constraint.

Unconditional results proved here:
1. Zero-friction conversion between `ContMDiffRiemannianMetric` and
   `Reference.Draft.Metric` preserving the exact same map `F`, and reduction
   of `PrescribedMetricTarget.{u}` to connected closed smooth manifolds via
   `prescribedMetricTarget_iff_connected_tail`.
2. Pre-block extraction of the uniform `16`-book velocity and comparison bounds
   `4 * 16 ≤ (blocks.block r).velocityPrice` and
   `4 * 16 + 2^(blocks.block (r+1)).grade * (10 * 16^2) ≤ (blocks.block r).comparisonPrice`
   from `QuarticBlockPrices` whenever `K, fee` are pre-chosen with sum `≥ 16`
   before `blocks`.
3. Admissibility of the outgoing polarization exponent `β r = blockExponent r / 8192`
   (`0 ≤ β r` and `2 * β r ≤ blockExponent r / 4096`).
4. Exact three-quadratic polarization of `quarticFourthForcing U V Z` from three
   displaced stage-1 (`i = 1`) `QuarticComponentSolve` witnesses at any scale
   `τ ≥ w ^ (3 / 2 : ℝ)`, yielding `PhysicalQuarticPacketSolve` at
   `blockExponent r / 8192`.
5. Conditional root closure theorems `prescribedMetricTarget_of_failed_packet_solve`,
   `prescribedMetricTarget_of_three_quadratic_closure`, and
   `prescribedMetricTarget_of_native_first_grid_closure` exposing the exact
   remaining atomic analytic obligations transparently.
-/

noncomputable section

open Set Function Filter Manifold IsManifold Bundle Topology
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff NNReal ENNReal RealInnerProductSpace

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance neonRootFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

@[reducible] private local instance neonRootFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

private abbrev neonRootMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonRootMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonRootMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] neonRootMapNorm neonRootMapSeminorm neonRootMapSpace

private abbrev neonRootMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonRootMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := neonRootMapNorm A B
  infer_instance

attribute [local instance 2300] neonRootMapOpNorm neonRootMapTopology

private abbrev neonRootLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E q)

attribute [local instance 2450] neonRootLinearSeminorm

private abbrev neonRootSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] neonRootSecondSeminorm

@[reducible] private local instance (priority := 2500) neonRootRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

section ParameterStrippedCore

/-- Pure arithmetic extraction of the `16`-book velocity and comparison bounds
from `quarticBlockVelocityPrice` and `quarticBlockComparisonPrice`, stripped of
all manifold, atlas, and site parameters. -/
private theorem book_prices_of_uniform_rates
    {m : ℕ} {vel cmp : ℝ≥0} {K fee : Fin 4 → ℝ≥0}
    (hK : (16 : ℝ≥0) ≤ ∑ i, K i) (hL : (16 : ℝ≥0) ≤ ∑ i, fee i)
    (hvel : vel = quarticBlockVelocityPrice K)
    (hcmp : cmp = quarticBlockComparisonPrice m K fee) :
    4 * (16 : ℝ) ≤ (vel : ℝ) ∧
      4 * (16 : ℝ) + (2 : ℝ) ^ m * (10 * (16 : ℝ) ^ 2) ≤ (cmp : ℝ) := by
  have hK' : (16 : ℝ) ≤ ∑ i, (K i : ℝ) := by exact_mod_cast hK
  have hL' : (16 : ℝ) ≤ ∑ i, (fee i : ℝ) := by exact_mod_cast hL
  constructor
  · rw [hvel]
    unfold quarticBlockVelocityPrice
    push_cast
    linarith only [hK']
  · rw [hcmp]
    unfold quarticBlockComparisonPrice
    push_cast
    have hsq : (16 : ℝ) ^ 2 ≤ (∑ i, (K i : ℝ)) ^ 2 := by nlinarith only [hK']
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    nlinarith only [hL', hsq, hpow]

private theorem sum_ge_sixteen_of_slot_ge_four {f : Fin 4 → ℝ≥0}
    (hf : ∀ i, (4 : ℝ≥0) ≤ f i) : (16 : ℝ≥0) ≤ ∑ i, f i := by
  have hsum : (∑ _i : Fin 4, (4 : ℝ≥0)) ≤ ∑ i : Fin 4, f i :=
    Finset.sum_le_sum fun i _ ↦ hf i
  have h16 : (∑ _i : Fin 4, (4 : ℝ≥0)) = 16 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_ofNat, Fin.sum_univ_four]
    norm_num
  exact h16 ▸ hsum

private theorem sum_ge_sixteen_of_slot_ge_sixteen {f : Fin 4 → ℝ≥0}
    (hf : ∀ i, (16 : ℝ≥0) ≤ f i) : (16 : ℝ≥0) ≤ ∑ i, f i :=
  (hf 0).trans (Finset.single_le_sum (fun i _ ↦ (f i).2) (Finset.mem_univ 0))

/-- Pure scalar admissibility check for `β = e / 8192`. -/
private theorem eighth_thousand_exponent_admissible {e : ℝ} (he : 0 < e) :
    0 ≤ e / 8192 ∧ 2 * (e / 8192) ≤ e / 4096 :=
  ⟨div_nonneg he.le (by norm_num), le_of_eq (by ring)⟩

/-- Pure inner-product space three-term polarization identity for the fourth
quartic forcing, stripped of all manifold and differential parameters. -/
private theorem inner_polarization_fourth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (u₁ u₂ b₁ b₂ c₁ c₂ : V) (t τ : ℝ) (hτ : τ ≠ 0) :
    (1 / (2 * τ ^ 2)) *
        (t - inner ℝ (u₁ + τ • b₁ + (τ ^ 2 / 2) • c₁) (u₂ + τ • b₂ + (τ ^ 2 / 2) • c₂)) +
      (1 / (2 * τ ^ 2)) *
        (t - inner ℝ (u₁ - τ • b₁ + (τ ^ 2 / 2) • c₁) (u₂ - τ • b₂ + (τ ^ 2 / 2) • c₂)) +
      (-(1 / τ ^ 2)) *
        (t - inner ℝ (u₁ - (τ ^ 2 / 2) • c₁) (u₂ - (τ ^ 2 / 2) • c₂)) =
      -((inner ℝ u₁ c₂ + inner ℝ c₁ u₂) + inner ℝ b₁ b₂) := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  field_simp [hτ]
  ring

/-- Pure scalar width and polarization-weight bounds at `w = h ^ (e + 2 * (e / 8192))`
for any `0 < h < 1`, `0 < e ≤ 1 / 32768`, and `τ ≥ w ^ (3 / 2 : ℝ)`. -/
private theorem exit_width_polarization_bounds {h e τ Kq Lq : ℝ}
    (hh : 0 < h) (h1 : h < 1) (he : 0 < e) (heLe : e ≤ 1 / 32768)
    (hτ : (h ^ (e + 2 * (e / 8192))) ^ (3 / 2 : ℝ) ≤ τ)
    (hKq : Kq ≤ 8) (hLq : Lq ≤ 8) :
    let w := h ^ (e + 2 * (e / 8192))
    0 < w ∧ w ≤ 1 ∧ 0 < τ ∧
      (|1 / (2 * τ ^ 2)| * Kq + |1 / (2 * τ ^ 2)| * Kq + |-(1 / τ ^ 2)| * Kq) * w ^ (3 : ℕ) ≤ 16 ∧
      (|1 / (2 * τ ^ 2)| * Lq + |1 / (2 * τ ^ 2)| * Lq + |-(1 / τ ^ 2)| * Lq) * h ≤ 16 := by
  intro w
  have hw : 0 < w := Real.rpow_pos_of_pos hh _
  have hw1 : w ≤ 1 := Real.rpow_le_one hh.le h1.le (by linarith only [he])
  have hτpos : 0 < τ := lt_of_lt_of_le (Real.rpow_pos_of_pos hw _) hτ
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτpos
  have hw3_eq : (w ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = w ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (w ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hw.le, ← Real.rpow_natCast w 3]
    congr 1
    norm_num
  have hw3_le : w ^ (3 : ℕ) ≤ τ ^ 2 := by
    rw [← hw3_eq]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hw.le _) hτ 2
  have hh_le_w3 : h ≤ w ^ (3 : ℕ) := by
    have h3 : w ^ (3 : ℕ) = h ^ (3 * (e + 2 * (e / 8192))) := by
      dsimp only [w]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
      congr 1
      push_cast
      ring
    rw [h3]
    have hexp : 3 * (e + 2 * (e / 8192)) ≤ 1 := by linarith only [heLe]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh h1.le hexp
  have hh_le_τ2 : h ≤ τ ^ 2 := hh_le_w3.trans hw3_le
  have habs_sum : |1 / (2 * τ ^ 2)| + |1 / (2 * τ ^ 2)| + |-(1 / τ ^ 2)| = 2 / τ ^ 2 := by
    rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * τ ^ 2)),
      abs_of_pos (by positivity : 0 < 1 / τ ^ 2)]
    ring
  have hfactor (C a : ℝ) (hC : C ≤ 8) (ha0 : 0 ≤ a) (ha : a ≤ τ ^ 2) :
      (|1 / (2 * τ ^ 2)| * C + |1 / (2 * τ ^ 2)| * C + |-(1 / τ ^ 2)| * C) * a ≤ 16 := by
    have hfac :
        (|1 / (2 * τ ^ 2)| * C + |1 / (2 * τ ^ 2)| * C + |-(1 / τ ^ 2)| * C) * a =
          (2 * C) * (a / τ ^ 2) := by
      have h1' :
          |1 / (2 * τ ^ 2)| * C + |1 / (2 * τ ^ 2)| * C + |-(1 / τ ^ 2)| * C =
            (|1 / (2 * τ ^ 2)| + |1 / (2 * τ ^ 2)| + |-(1 / τ ^ 2)|) * C := by ring
      rw [h1', habs_sum]
      ring
    rw [hfac]
    have hratio_nonneg : 0 ≤ a / τ ^ 2 := div_nonneg ha0 hτ2.le
    have hratio_le : a / τ ^ 2 ≤ 1 := (div_le_one hτ2).mpr ha
    have hCmax : 2 * C ≤ 2 * max C 0 := by
      have : C ≤ max C 0 := le_max_left _ _
      linarith only [this]
    have hmax_le : 2 * max C 0 ≤ 16 := by
      have : max C 0 ≤ 8 := max_le hC (by norm_num)
      linarith only [this]
    have hmax_nonneg : 0 ≤ 2 * max C 0 := by
      have : (0 : ℝ) ≤ max C 0 := le_max_right _ _
      linarith only [this]
    calc
      (2 * C) * (a / τ ^ 2) ≤ (2 * max C 0) * (a / τ ^ 2) :=
        mul_le_mul_of_nonneg_right hCmax hratio_nonneg
      _ ≤ (2 * max C 0) * 1 := mul_le_mul_of_nonneg_left hratio_le hmax_nonneg
      _ = 2 * max C 0 := mul_one _
      _ ≤ 16 := hmax_le
  exact ⟨hw, hw1, hτpos,
    hfactor Kq (w ^ (3 : ℕ)) hKq (pow_nonneg hw.le 3) hw3_le,
    hfactor Lq h hLq hh.le hh_le_τ2⟩

/-- Unconditional derivative scaling at `0` for any real function `f : ℝ → ℝ`,
without requiring differentiability of `f` at `0`. -/
private theorem deriv_comp_const_mul_zero (f : ℝ → ℝ) (c : ℝ) :
    deriv (fun t : ℝ ↦ f (c * t)) 0 = c * deriv f 0 := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, deriv_const]
  · by_cases hf : DifferentiableAt ℝ f 0
    · have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      have h2 : HasDerivAt f (deriv f 0) (c * 0) := by
        simpa only [mul_zero] using hf.hasDerivAt
      simpa only [Function.comp_def, mul_comm] using (h2.comp (0 : ℝ) h1).deriv
    · have hnot : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ f (c * t)) 0 := by
        intro hd
        apply hf
        have hinv : DifferentiableAt ℝ (fun t : ℝ ↦ c⁻¹ * t) 0 :=
          (differentiableAt_id).const_mul c⁻¹
        have hd' : DifferentiableAt ℝ (fun t : ℝ ↦ f (c * t)) (c⁻¹ * 0) := by
          simpa only [mul_zero] using hd
        have hcomp := hd'.comp (0 : ℝ) hinv
        have heq : (fun t : ℝ ↦ f (c * (c⁻¹ * t))) = f := by
          funext t
          rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        simpa only [Function.comp_def, mul_zero, heq] using hcomp
      rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot, mul_zero]

/-- Pure propositional contradiction kernel used by the same-installation
closure engines. -/
private theorem connected_witness_of_packet_contradiction {W P : Prop}
    (hfail : ¬ W → P) (hsolve : ¬ P) : W :=
  Classical.byContradiction fun hW ↦ hsolve (hfail hW)

end ParameterStrippedCore

section MetricAndBookGlue

universe u v

/-- Exact zero-friction conversion from `ContMDiffRiemannianMetric` to
`Reference.Draft.Metric` (definitional identity). -/
abbrev draftMetricOfRiemannian {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _)) : Reference.Draft.Metric n M :=
  g

/-- Exact zero-friction conversion from `Reference.Draft.Metric` back to
`ContMDiffRiemannianMetric` (definitional identity). -/
abbrev riemannianMetricOfDraft {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : Reference.Draft.Metric n M) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
  g

/-- `PrescribedMetricWitness` on the draft metric is definitionally identical to
the exact witness clause of `PrescribedMetricAt` for the same map `F`. -/
theorem prescribedMetricWitness_iff_target_clause {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _))
    (F : M → E (criticalDim n)) :
    PrescribedMetricWitness (draftMetricOfRiemannian g) F ↔
      (ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧
        IsEmbedding F ∧
        (∀ x : M, Function.Injective
          (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
        GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F =
          (fun x ↦ (g.inner x).toLinearMap₁₂)) :=
  Iff.rfl

/-- Exact universe-polymorphic reduction of `PrescribedMetricTarget.{u}` to
connected closed smooth manifolds equipped with `Reference.Draft.Metric`. -/
theorem prescribedMetricTarget_of_connected_draft_witnesses (n₀ : ℕ)
    (hconn : ∀ n : ℕ, n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M),
        ∃ F : M → E (criticalDim n), PrescribedMetricWitness g F) :
    PrescribedMetricTarget.{u} :=
  (prescribedMetricTarget_iff_connected_tail.{u}).mpr
    ⟨n₀, fun n hn M _ _ _ _ _ _ _ g ↦ hconn n hn M (draftMetricOfRiemannian g)⟩

/-- Outgoing polarization sampling exponent `β r = blockExponent r / 8192`. -/
def exitPolarizationExponent (r : ℕ) : ℝ := blockExponent r / 8192

theorem exitPolarizationExponent_nonneg (r : ℕ) : 0 ≤ exitPolarizationExponent r :=
  (eighth_thousand_exponent_admissible (blockExponent_pos r)).1

theorem exitPolarizationExponent_fine (r : ℕ) :
    2 * exitPolarizationExponent r ≤ blockExponent r / 4096 :=
  (eighth_thousand_exponent_admissible (blockExponent_pos r)).2

/-- Extract the uniform `16`-book velocity and comparison bounds on
`blocks.block r` directly from `QuarticBlockPrices` when the four-slot rates
`K r, fee r` were chosen before `blocks` with sum at least `16`. -/
theorem quarticBlockPrices_book_bounds_of_sum
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx]
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {K fee : ℕ → Fin 4 → ℝ≥0}
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
        (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)))
    (r : ℕ) (hK : (16 : ℝ≥0) ≤ ∑ i, K r i) (hL : (16 : ℝ≥0) ≤ ∑ i, fee r i) :
    4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * (16 : ℝ) + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * (16 : ℝ) ^ 2) ≤
        (blocks.block r).comparisonPrice := by
  rw [(prices (r + 1)).1]
  exact book_prices_of_uniform_rates hK hL (prices r).2.2.2 (prices r).2.2.1

/-- Extract the uniform `16`-book bounds when every slot satisfies `K r i ≥ 16`
and `fee r i ≥ 16`. -/
theorem quarticBlockPrices_book_bounds_of_uniform
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx]
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {K fee : ℕ → Fin 4 → ℝ≥0}
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
        (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)))
    (r : ℕ) (hK : ∀ i, (16 : ℝ≥0) ≤ K r i) (hL : ∀ i, (16 : ℝ≥0) ≤ fee r i) :
    4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * (16 : ℝ) + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * (16 : ℝ) ^ 2) ≤
        (blocks.block r).comparisonPrice :=
  quarticBlockPrices_book_bounds_of_sum prices r
    (sum_ge_sixteen_of_slot_ge_sixteen hK) (sum_ge_sixteen_of_slot_ge_sixteen hL)

/-- Extract the uniform `16`-book bounds when every slot satisfies `K r i ≥ 4`
and `fee r i ≥ 4`. -/
theorem quarticBlockPrices_book_bounds_of_four
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx]
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {K fee : ℕ → Fin 4 → ℝ≥0}
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
        (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)))
    (r : ℕ) (hK : ∀ i, (4 : ℝ≥0) ≤ K r i) (hL : ∀ i, (4 : ℝ≥0) ≤ fee r i) :
    4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * (16 : ℝ) + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * (16 : ℝ) ^ 2) ≤
        (blocks.block r).comparisonPrice :=
  quarticBlockPrices_book_bounds_of_sum prices r
    (sum_ge_sixteen_of_slot_ge_four hK) (sum_ge_sixteen_of_slot_ge_four hL)

/-- Canonical material windows constructed directly from any buffered scalar
atlas without importing any election module. -/
def observationBodyFeedbackMaterialWindows
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx]
    (ag : BufferedScalarAtlas idx n M) (κ : Type*) :
    FeedbackMaterialWindows ag κ where
  geometry := ⟨ag.observationBody, fun i ↦ (ag.compact_observationBody i).isClosed,
    ag.observationBody_subset_source⟩
  phase := fun _ _ _ ↦ 0
  wavelength := fun _ _ ↦ 0

/-- The unclipped paid budget `nativeFirstGridBudget` always satisfies the
admissible tail bounds required by `MeasuredRadialExecution`. -/
theorem nativeFirstGridBudget_self_tail
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx]
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (guard : ℝ) (hg : 0 < guard) :
    let paid := nativeFirstGridBudget ag blocks request common guard hg
    let h := installedQuarticAmplitude ag blocks paid guard hg
    (∀ r, 0 < paid r ∧ paid r ≤ paid r) ∧ h ≤ paid 0 ∧ h ≤ paid 1 := by
  intro paid h
  have hbounds := nativeFirstGridBudget_bounds ag blocks request common req pos guard hg
  have hentry := nativeFirstGridBudget_entrance ag blocks request common req pos guard hg
  have h0 : h ≤ paid 0 :=
    hentry.2.2.1.trans ((finiteExitCap_le_uniform ag blocks paid guard hg 0).trans (min_le_left _ _))
  have h1 : h ≤ paid 1 :=
    hentry.2.2.2.1.trans ((finiteExitCap_le_uniform ag blocks paid guard hg 1).trans (min_le_left _ _))
  exact ⟨fun r ↦ ⟨(hbounds r).1, le_rfl⟩, h0, h1⟩

end MetricAndBookGlue

section ThreeQuadraticPolarization

universe u v

variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "SymTensor" => SymmetricTensorSection (I := IM) (M := M)

private theorem quarticWeight_field_smooth (W : QuarticWeight n M) :
    ContMDiff IM IY ∞ W.field :=
  (QuarticPacketFamily.ofWeights (fun _ ↦ W)).field_smooth 0

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem linearStrain_const_smul (σ : ℝ) (F P : M → Y)
    (hP : ContMDiff IM IY ∞ P) (c : ℝ) :
    linearStrain (I := IM) σ F (c • P) = c • linearStrain (I := IM) σ F P := by
  funext x
  ext v w
  change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x v) (actualVelocity (I := IM) (c • P) x w) +
      inner ℝ (actualVelocity (I := IM) (c • P) x v) (actualVelocity (I := IM) F x w)) =
    c * (σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x v) (actualVelocity (I := IM) P x w) +
      inner ℝ (actualVelocity (I := IM) P x v) (actualVelocity (I := IM) F x w)))
  unfold actualVelocity
  rw [ambientDerivative_const_rescale P hP]
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem linearStrain_add (σ : ℝ) (F P Q : M → Y)
    (hP : ContMDiff IM IY ∞ P) (hQ : ContMDiff IM IY ∞ Q) :
    linearStrain (I := IM) σ F (P + Q) =
      linearStrain (I := IM) σ F P + linearStrain (I := IM) σ F Q := by
  funext x
  ext v w
  change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x v) (actualVelocity (I := IM) (P + Q) x w) +
      inner ℝ (actualVelocity (I := IM) (P + Q) x v) (actualVelocity (I := IM) F x w)) =
    σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x v) (actualVelocity (I := IM) P x w) +
      inner ℝ (actualVelocity (I := IM) P x v) (actualVelocity (I := IM) F x w)) +
    σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x v) (actualVelocity (I := IM) Q x w) +
      inner ℝ (actualVelocity (I := IM) Q x v) (actualVelocity (I := IM) F x w))
  unfold actualVelocity
  rw [ambientDerivative_add P Q hP hQ]
  simp only [add_apply, inner_add_left, inner_add_right]
  ring

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem actualVelocity_displaced_plus {u b c : M → Y}
    (hu : ContMDiff IM IY ∞ u) (hb : ContMDiff IM IY ∞ b) (hc : ContMDiff IM IY ∞ c)
    (α β : ℝ) (x : M) :
    actualVelocity (I := IM) (u + α • b + β • c) x =
      actualVelocity (I := IM) u x + α • actualVelocity (I := IM) b x +
        β • actualVelocity (I := IM) c x := by
  have h1 := contMDiff_const_rescale b hb α
  have h2 := contMDiff_const_rescale c hc β
  unfold actualVelocity
  rw [ambientDerivative_add (u + α • b) (β • c) (hu.add h1) h2,
    ambientDerivative_add u (α • b) hu h1,
    ambientDerivative_const_rescale b hb,
    ambientDerivative_const_rescale c hc]

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem actualVelocity_displaced_sub_add {u b c : M → Y}
    (hu : ContMDiff IM IY ∞ u) (hb : ContMDiff IM IY ∞ b) (hc : ContMDiff IM IY ∞ c)
    (α β : ℝ) (x : M) :
    actualVelocity (I := IM) (u - α • b + β • c) x =
      actualVelocity (I := IM) u x - α • actualVelocity (I := IM) b x +
        β • actualVelocity (I := IM) c x := by
  have heq : u - α • b + β • c = u + (-α) • b + β • c := by
    funext y
    show u y - α • b y + β • c y = u y + (-α) • b y + β • c y
    rw [neg_smul, sub_eq_add_neg]
  rw [heq, actualVelocity_displaced_plus hu hb hc (-α) β x]
  ext v
  simp only [add_apply, neg_apply, smul_apply, neg_smul, sub_eq_add_neg]

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem actualVelocity_displaced_sub {u c : M → Y}
    (hu : ContMDiff IM IY ∞ u) (hc : ContMDiff IM IY ∞ c) (β : ℝ) (x : M) :
    actualVelocity (I := IM) (u - β • c) x =
      actualVelocity (I := IM) u x - β • actualVelocity (I := IM) c x := by
  have heq : u - β • c = u + (-β) • c := by
    funext y
    show u y - β • c y = u y + (-β) • c y
    rw [neg_smul, sub_eq_add_neg]
  have h2 := contMDiff_const_rescale c hc (-β)
  rw [heq]
  unfold actualVelocity
  rw [ambientDerivative_add u ((-β) • c) hu h2, ambientDerivative_const_rescale c hc]
  ext v
  simp only [add_apply, neg_smul, sub_eq_add_neg]

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
/-- Exact three-term polarization identity realizing the fourth-stage forcing
`-(metricCrossTerm u c + inducedMetric b)` as a linear combination of three
displaced quadratic forcings sharing the same demand tensor `T`. -/
private theorem inducedMetric_polarization_fourth {u b c : M → Y}
    (hu : ContMDiff IM IY ∞ u) (hb : ContMDiff IM IY ∞ b) (hc : ContMDiff IM IY ∞ c)
    (T : Tensor) {τ : ℝ} (hτ : τ ≠ 0) :
    (1 / (2 * τ ^ 2)) • (T - inducedMetric (I := IM) (u + τ • b + (τ ^ 2 / 2) • c)) +
    (1 / (2 * τ ^ 2)) • (T - inducedMetric (I := IM) (u - τ • b + (τ ^ 2 / 2) • c)) +
    (-(1 / τ ^ 2)) • (T - inducedMetric (I := IM) (u - (τ ^ 2 / 2) • c)) =
    -(metricCrossTerm (I := IM) u c + inducedMetric (I := IM) b) := by
  funext x
  ext v w
  have h1 := actualVelocity_displaced_plus hu hb hc τ (τ ^ 2 / 2) x
  have h2 := actualVelocity_displaced_sub_add hu hb hc τ (τ ^ 2 / 2) x
  have h3 := actualVelocity_displaced_sub hu hc (τ ^ 2 / 2) x
  change (1 / (2 * τ ^ 2)) * (T x v w -
      inner ℝ (actualVelocity (I := IM) (u + τ • b + (τ ^ 2 / 2) • c) x v)
        (actualVelocity (I := IM) (u + τ • b + (τ ^ 2 / 2) • c) x w)) +
    (1 / (2 * τ ^ 2)) * (T x v w -
      inner ℝ (actualVelocity (I := IM) (u - τ • b + (τ ^ 2 / 2) • c) x v)
        (actualVelocity (I := IM) (u - τ • b + (τ ^ 2 / 2) • c) x w)) +
    (-(1 / τ ^ 2)) * (T x v w -
      inner ℝ (actualVelocity (I := IM) (u - (τ ^ 2 / 2) • c) x v)
        (actualVelocity (I := IM) (u - (τ ^ 2 / 2) • c) x w)) =
    -((inner ℝ (actualVelocity (I := IM) u x v) (actualVelocity (I := IM) c x w) +
        inner ℝ (actualVelocity (I := IM) c x v) (actualVelocity (I := IM) u x w)) +
      inner ℝ (actualVelocity (I := IM) b x v) (actualVelocity (I := IM) b x w))
  rw [h1, h2, h3]
  simp only [add_apply, sub_apply, smul_apply]
  exact inner_polarization_fourth
    (actualVelocity (I := IM) u x v) (actualVelocity (I := IM) u x w)
    (actualVelocity (I := IM) b x v) (actualVelocity (I := IM) b x w)
    (actualVelocity (I := IM) c x v) (actualVelocity (I := IM) c x w)
    (T x v w) τ hτ

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem nativePacketBound_const_smul
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (m : ℕ) (δ : ℝ) (_hδ : 0 ≤ δ)
    (f : M → Y) (hf : ContMDiff IM IY ∞ f) (c P : ℝ)
    (hfP : NativePacketBound e z m δ f P) :
    NativePacketBound e z m δ (c • f) (|c| * P) := by
  refine ⟨?_, ?_⟩
  · simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left hfP.1 (abs_nonneg c)
  · intro j hj
    have hreg : ContDiffWithinAt ℝ (j + 1 : ℕ) (f ∘ (e.symm : X → M)) e.target z :=
      ((hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le
        (by simp)
    have hcomp : (c • f) ∘ (e.symm : X → M) = c • (f ∘ (e.symm : X → M)) := rfl
    rw [hcomp, iteratedFDerivWithin_const_smul_apply hreg e.open_target.uniqueDiffOn hz,
      norm_smul, Real.norm_eq_abs]
    calc
      δ ^ j * (|c| * ‖iteratedFDerivWithin ℝ (j + 1) (f ∘ (e.symm : X → M)) e.target z‖) =
          |c| * (δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) (f ∘ (e.symm : X → M)) e.target z‖) := by
        ring
      _ ≤ |c| * P := mul_le_mul_of_nonneg_left (hfP.2 j hj) (abs_nonneg c)

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem nativePacketBound_add_fields
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (m : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (f g : M → Y) (hf : ContMDiff IM IY ∞ f) (hg : ContMDiff IM IY ∞ g) (P R : ℝ)
    (hfP : NativePacketBound e z m δ f P) (hgR : NativePacketBound e z m δ g R) :
    NativePacketBound e z m δ (f + g) (P + R) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hfP.1 hgR.1), ?_⟩
  intro j hj
  have regular (u : M → Y) (hu : ContMDiff IM IY ∞ u) :
      ContDiffWithinAt ℝ (j + 1 : ℕ) (u ∘ (e.symm : X → M)) e.target z :=
    ((hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le
      (by simp)
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1)
    ((f ∘ (e.symm : X → M)) + (g ∘ (e.symm : X → M))) e.target z‖ ≤ P + R
  rw [iteratedFDerivWithin_add_apply (regular f hf) (regular g hg) e.open_target.uniqueDiffOn hz]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ _)).trans
    (by rw [mul_add]; exact add_le_add (hfP.2 j hj) (hgR.2 j hj))

private theorem complex_re_mul_ofReal (z w : ℂ) (c : ℝ) :
    (z * ((c : ℂ) * w)).re = c * (z * w).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private def finAppend {α : Type*} {m₁ m₂ : ℕ} (f : Fin m₁ → α) (g : Fin m₂ → α) :
    Fin (m₁ + m₂) → α :=
  Fin.addCases f g

private theorem finAppend_castAdd {α : Type*} {m₁ m₂ : ℕ} (f : Fin m₁ → α) (g : Fin m₂ → α)
    (i : Fin m₁) : finAppend f g (Fin.castAdd m₂ i) = f i :=
  Fin.addCases_left i

private theorem finAppend_natAdd {α : Type*} {m₁ m₂ : ℕ} (f : Fin m₁ → α) (g : Fin m₂ → α)
    (j : Fin m₂) : finAppend f g (Fin.natAdd m₁ j) = g j :=
  Fin.addCases_right j

private def quarticComponentJet_congr {f g : X → ℝ} {z : X} {k : ℕ} {δ fee₁ fee₂ : ℝ}
    (jet : QuarticComponentJet f z k δ fee₁) (hfg : f = g) (hfee : fee₁ = fee₂) :
    QuarticComponentJet g z k δ fee₂ where
  window := jet.window
  isOpen := jet.isOpen
  mem := jet.mem
  reg := hfg ▸ jet.reg
  bound := hfg ▸ hfee ▸ jet.bound

private def quarticComponentJet_const_smul {f : X → ℝ} {z : X} {k : ℕ} {δ fee : ℝ}
    (jet : QuarticComponentJet f z k δ fee) (c : ℝ) :
    QuarticComponentJet (fun y ↦ c * f y) z k δ (|c| * fee) where
  window := jet.window
  isOpen := jet.isOpen
  mem := jet.mem
  reg := jet.reg.const_smul c
  bound := by
    have hsmul : (fun y ↦ c * f y) = c • f := rfl
    rw [hsmul, iteratedFDerivWithin_const_smul_apply jet.reg jet.isOpen.uniqueDiffOn jet.mem,
      norm_smul, Real.norm_eq_abs]
    calc
      δ ^ k * (|c| * ‖iteratedFDerivWithin ℝ k f jet.window z‖) =
          |c| * (δ ^ k * ‖iteratedFDerivWithin ℝ k f jet.window z‖) := by ring
      _ ≤ |c| * fee := mul_le_mul_of_nonneg_left jet.bound (abs_nonneg c)

private def quarticComponentJet_add {f₁ f₂ : X → ℝ} {z : X} {k : ℕ} {δ fee₁ fee₂ : ℝ}
    (hδ : 0 ≤ δ) (j₁ : QuarticComponentJet f₁ z k δ fee₁)
    (j₂ : QuarticComponentJet f₂ z k δ fee₂) :
    QuarticComponentJet (fun y ↦ f₁ y + f₂ y) z k δ (fee₁ + fee₂) where
  window := j₁.window ∩ j₂.window
  isOpen := j₁.isOpen.inter j₂.isOpen
  mem := ⟨j₁.mem, j₂.mem⟩
  reg := (j₁.reg.mono inter_subset_left).add (j₂.reg.mono inter_subset_right)
  bound := by
    let O := j₁.window ∩ j₂.window
    have hO : IsOpen O := j₁.isOpen.inter j₂.isOpen
    have hz : z ∈ O := ⟨j₁.mem, j₂.mem⟩
    have h1 : ContDiffWithinAt ℝ k f₁ O z := j₁.reg.mono inter_subset_left
    have h2 : ContDiffWithinAt ℝ k f₂ O z := j₂.reg.mono inter_subset_right
    change δ ^ k * ‖iteratedFDerivWithin ℝ k (f₁ + f₂) O z‖ ≤ fee₁ + fee₂
    rw [iteratedFDerivWithin_add_apply h1 h2 hO.uniqueDiffOn hz]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ _)).trans
      (by rw [mul_add]; exact add_le_add (j₁.restrict_bound hO hz) (j₂.restrict_bound hO hz))

private structure ComponentWitness
    (chart : idx → OpenPartialHomeomorph M X) (obs : idx → Set X)
    (H : Tensor) (F : M → Y) (σ δ : ℝ) (m : ℕ) where
  count : ℕ
  data : QuarticComponentData n idx count
  mean : QuarticMeanField n M
  modes : Fin count → QuarticModeField n M
  meanReady : data.MeanReady chart obs H F σ δ m mean
  modeReady : ∀ j, data.ModeReady chart obs F σ δ m j (modes j)

private def ComponentWitness.scale
    {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {H : Tensor} {F : M → Y} {σ δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ}
    (W : ComponentWitness chart obs H F σ δ m) (c : ℝ) :
    ComponentWitness chart obs (c • H) F σ δ m where
  count := W.count
  data :=
    { wavelength := W.data.wavelength
      carrier := W.data.carrier
      principal := fun b j a d y ↦ (c : ℂ) * W.data.principal b j a d y
      meanValue := fun b z ↦ |c| * W.data.meanValue b z
      packetValue := fun b z j ↦ |c| * W.data.packetValue b z j
      meanError := fun b z k ↦ |c| * W.data.meanError b z k
      packetError := fun b z k j ↦ |c| * W.data.packetError b z k j }
  mean := ⟨c • W.mean.field, contMDiff_const_rescale W.mean.field W.mean.smooth c⟩
  modes := fun j ↦
    ⟨c • (W.modes j).realField, c • (W.modes j).imagField,
      contMDiff_const_rescale (W.modes j).realField (W.modes j).realSmooth c⟩
  meanReady := by
    intro b z hz
    refine ⟨nativePacketBound_const_smul (chart b) (hchart b) z (hobs b hz) (m + 2) δ hδ
      W.mean.field W.mean.smooth c _ (W.meanReady b z hz).1, ?_⟩
    intro k hk a d
    obtain ⟨jet⟩ := (W.meanReady b z hz).2 k hk a d
    have hscaled := quarticComponentJet_const_smul jet c
    have hfun : (fun y ↦ c * (quarticPacketComponent (chart b) a d H y -
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F W.mean.field) y -
          ∑ j, (W.data.carrier b j y * W.data.principal b j a d y).re)) =
        (fun y ↦ quarticPacketComponent (chart b) a d (c • H) y -
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F (c • W.mean.field)) y -
          ∑ j, (W.data.carrier b j y * ((c : ℂ) * W.data.principal b j a d y)).re) := by
      funext y
      rw [linearStrain_const_smul σ F W.mean.field W.mean.smooth c]
      have hH : quarticPacketComponent (chart b) a d (c • H) y =
          c * quarticPacketComponent (chart b) a d H y := by
        simp only [quarticPacketComponent, materialTensorComponent, Pi.smul_apply,
          LinearMap.smul_apply, smul_eq_mul]
      have hS : quarticPacketComponent (chart b) a d (c • linearStrain (I := IM) σ F W.mean.field) y =
          c * quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F W.mean.field) y := by
        simp only [quarticPacketComponent, materialTensorComponent, Pi.smul_apply,
          LinearMap.smul_apply, smul_eq_mul]
      have hsum : (∑ j, (W.data.carrier b j y * ((c : ℂ) * W.data.principal b j a d y)).re) =
          c * ∑ j, (W.data.carrier b j y * W.data.principal b j a d y).re := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ complex_re_mul_ofReal _ _ c
      rw [hH, hS, hsum]
      ring
    have hfee : |c| * (W.data.meanError b z k * (‖a‖ * ‖d‖)) =
        (|c| * W.data.meanError b z k) * (‖a‖ * ‖d‖) := by ring
    exact ⟨quarticComponentJet_congr hscaled hfun hfee⟩
  modeReady := by
    intro j b z hz
    refine ⟨nativePacketBound_const_smul (chart b) (hchart b) z (hobs b hz) (m + 2) δ hδ
      (W.modes j).realField (W.modes j).realSmooth c _ (W.modeReady j b z hz).1, ?_⟩
    intro k hk a d
    obtain ⟨germ⟩ := (W.modeReady j b z hz).2 k hk a d
    let hjet0 := quarticComponentJet_const_smul germ.jet c
    have hjetFun : (fun y ↦ c * (W.data.wavelength j * (W.data.carrier b j y * germ.transport y).re)) =
        (fun y ↦ W.data.wavelength j * (W.data.carrier b j y * ((c : ℂ) * germ.transport y)).re) := by
      funext y
      rw [complex_re_mul_ofReal]
      ring
    have hfee : |c| * (W.data.packetError b z k j * (‖a‖ * ‖d‖)) =
        (|c| * W.data.packetError b z k j) * (‖a‖ * ‖d‖) := by ring
    refine ⟨⟨fun y ↦ (c : ℂ) * germ.transport y,
      quarticComponentJet_congr hjet0 hjetFun hfee, germ.nonzero, ?_⟩⟩
    intro y hy
    let γ := fun (P : M → Y) (t : ℝ) ↦ quarticPacketComponent (chart b) a d
      (inducedMetric (I := IM) (fun x ↦ F x + t • P x)) y
    have hγ (P : M → Y) : deriv (γ (c • P) : ℝ → ℝ) 0 = c * deriv (γ P : ℝ → ℝ) 0 := by
      have heq : (γ (c • P) : ℝ → ℝ) = fun t ↦ γ P (c * t) := by
        funext t
        dsimp only [γ]
        congr 2
        funext x
        simp only [Pi.smul_apply, smul_smul, mul_comm t c]
      rw [heq]
      exact deriv_comp_const_mul_zero (γ P) c
    change (W.data.carrier b j y)⁻¹ *
      (Complex.ofReal (deriv (γ (c • (W.modes j).realField) : ℝ → ℝ) 0) +
        Complex.I * Complex.ofReal (deriv (γ (c • (W.modes j).imagField) : ℝ → ℝ) 0)) =
      (σ : ℂ) * ((c : ℂ) * W.data.principal b j a d y +
        (W.data.wavelength j : ℂ) * ((c : ℂ) * germ.transport y))
    rw [hγ (W.modes j).realField, hγ (W.modes j).imagField]
    have hdem := germ.demodulated y hy
    change (W.data.carrier b j y)⁻¹ *
      (Complex.ofReal (deriv (γ (W.modes j).realField : ℝ → ℝ) 0) +
        Complex.I * Complex.ofReal (deriv (γ (W.modes j).imagField : ℝ → ℝ) 0)) =
      (σ : ℂ) * (W.data.principal b j a d y + (W.data.wavelength j : ℂ) * germ.transport y) at hdem
    calc
      (W.data.carrier b j y)⁻¹ *
          (Complex.ofReal (c * deriv (γ (W.modes j).realField : ℝ → ℝ) 0) +
            Complex.I * Complex.ofReal (c * deriv (γ (W.modes j).imagField : ℝ → ℝ) 0)) =
          (c : ℂ) * ((W.data.carrier b j y)⁻¹ *
            (Complex.ofReal (deriv (γ (W.modes j).realField : ℝ → ℝ) 0) +
              Complex.I * Complex.ofReal (deriv (γ (W.modes j).imagField : ℝ → ℝ) 0))) := by
        simp only [Complex.ofReal_mul]
        ring
      _ = (c : ℂ) * ((σ : ℂ) * (W.data.principal b j a d y +
            (W.data.wavelength j : ℂ) * germ.transport y)) := by rw [hdem]
      _ = (σ : ℂ) * ((c : ℂ) * W.data.principal b j a d y +
            (W.data.wavelength j : ℂ) * ((c : ℂ) * germ.transport y)) := by ring

private def ComponentWitness.add
    {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {H₁ H₂ : Tensor} {F : M → Y} {σ δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ}
    (W₁ : ComponentWitness chart obs H₁ F σ δ m)
    (W₂ : ComponentWitness chart obs H₂ F σ δ m) :
    ComponentWitness chart obs (H₁ + H₂) F σ δ m where
  count := W₁.count + W₂.count
  data :=
    { wavelength := finAppend W₁.data.wavelength W₂.data.wavelength
      carrier := fun b ↦ finAppend (W₁.data.carrier b) (W₂.data.carrier b)
      principal := fun b ↦ finAppend (W₁.data.principal b) (W₂.data.principal b)
      meanValue := fun b z ↦ W₁.data.meanValue b z + W₂.data.meanValue b z
      packetValue := fun b z ↦ finAppend (W₁.data.packetValue b z) (W₂.data.packetValue b z)
      meanError := fun b z k ↦ W₁.data.meanError b z k + W₂.data.meanError b z k
      packetError := fun b z k ↦
        finAppend (W₁.data.packetError b z k) (W₂.data.packetError b z k) }
  mean := ⟨W₁.mean.field + W₂.mean.field, W₁.mean.smooth.add W₂.mean.smooth⟩
  modes := finAppend W₁.modes W₂.modes
  meanReady := by
    intro b z hz
    refine ⟨nativePacketBound_add_fields (chart b) (hchart b) z (hobs b hz) (m + 2) δ hδ
      W₁.mean.field W₂.mean.field W₁.mean.smooth W₂.mean.smooth _ _
      (W₁.meanReady b z hz).1 (W₂.meanReady b z hz).1, ?_⟩
    intro k hk a d
    obtain ⟨j₁⟩ := (W₁.meanReady b z hz).2 k hk a d
    obtain ⟨j₂⟩ := (W₂.meanReady b z hz).2 k hk a d
    have hsumJet := quarticComponentJet_add hδ j₁ j₂
    have hfun :
        (fun y ↦
          (quarticPacketComponent (chart b) a d H₁ y -
            quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F W₁.mean.field) y -
            ∑ j, (W₁.data.carrier b j y * W₁.data.principal b j a d y).re) +
          (quarticPacketComponent (chart b) a d H₂ y -
            quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F W₂.mean.field) y -
            ∑ j, (W₂.data.carrier b j y * W₂.data.principal b j a d y).re)) =
        (fun y ↦
          quarticPacketComponent (chart b) a d (H₁ + H₂) y -
            quarticPacketComponent (chart b) a d
              (linearStrain (I := IM) σ F (W₁.mean.field + W₂.mean.field)) y -
            ∑ j : Fin (W₁.count + W₂.count),
              (finAppend (W₁.data.carrier b) (W₂.data.carrier b) j y *
                finAppend (W₁.data.principal b) (W₂.data.principal b) j a d y).re) := by
      funext y
      rw [linearStrain_add σ F W₁.mean.field W₂.mean.field W₁.mean.smooth W₂.mean.smooth]
      have hH : quarticPacketComponent (chart b) a d (H₁ + H₂) y =
          quarticPacketComponent (chart b) a d H₁ y +
            quarticPacketComponent (chart b) a d H₂ y := by
        simp only [quarticPacketComponent, materialTensorComponent, Pi.add_apply,
          LinearMap.add_apply]
      have hS : quarticPacketComponent (chart b) a d
            (linearStrain (I := IM) σ F W₁.mean.field + linearStrain (I := IM) σ F W₂.mean.field) y =
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F W₁.mean.field) y +
            quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F W₂.mean.field) y := by
        simp only [quarticPacketComponent, materialTensorComponent, Pi.add_apply,
          LinearMap.add_apply]
      have hP : (∑ j : Fin (W₁.count + W₂.count),
            (finAppend (W₁.data.carrier b) (W₂.data.carrier b) j y *
              finAppend (W₁.data.principal b) (W₂.data.principal b) j a d y).re) =
          (∑ j, (W₁.data.carrier b j y * W₁.data.principal b j a d y).re) +
            (∑ j, (W₂.data.carrier b j y * W₂.data.principal b j a d y).re) := by
        rw [Fin.sum_univ_add]
        simp only [finAppend_castAdd, finAppend_natAdd]
      rw [hH, hS, hP]
      ring
    have hfee : W₁.data.meanError b z k * (‖a‖ * ‖d‖) + W₂.data.meanError b z k * (‖a‖ * ‖d‖) =
        (W₁.data.meanError b z k + W₂.data.meanError b z k) * (‖a‖ * ‖d‖) := by ring
    exact ⟨quarticComponentJet_congr hsumJet hfun hfee⟩
  modeReady := by
    intro j
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · intro b z hz
      simpa only [QuarticComponentData.ModeReady, finAppend_castAdd] using W₁.modeReady j₁ b z hz
    · intro b z hz
      simpa only [QuarticComponentData.ModeReady, finAppend_natAdd] using W₂.modeReady j₂ b z hz

private theorem ComponentWitness.scale_value_sum
    {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {H : Tensor} {F : M → Y} {σ δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ}
    (W : ComponentWitness chart obs H F σ δ m) (c : ℝ) (b : idx) (z : X) :
    (W.scale hchart hobs hδ c).data.meanValue b z +
        ∑ j, (W.scale hchart hobs hδ c).data.packetValue b z j =
      |c| * (W.data.meanValue b z + ∑ j, W.data.packetValue b z j) := by
  change |c| * W.data.meanValue b z +
      ∑ j : Fin W.count, |c| * W.data.packetValue b z j =
    |c| * (W.data.meanValue b z + ∑ j : Fin W.count, W.data.packetValue b z j)
  rw [← Finset.mul_sum, ← mul_add]

private theorem ComponentWitness.scale_error_sum
    {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {H : Tensor} {F : M → Y} {σ δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ}
    (W : ComponentWitness chart obs H F σ δ m) (c : ℝ) (b : idx) (z : X) (k : ℕ) :
    (W.scale hchart hobs hδ c).data.meanError b z k +
        ∑ j, (W.scale hchart hobs hδ c).data.packetError b z k j =
      |c| * (W.data.meanError b z k + ∑ j, W.data.packetError b z k j) := by
  change |c| * W.data.meanError b z k +
      ∑ j : Fin W.count, |c| * W.data.packetError b z k j =
    |c| * (W.data.meanError b z k + ∑ j : Fin W.count, W.data.packetError b z k j)
  rw [← Finset.mul_sum, ← mul_add]

private theorem ComponentWitness.add_value_sum
    {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {H₁ H₂ : Tensor} {F : M → Y} {σ δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ}
    (W₁ : ComponentWitness chart obs H₁ F σ δ m)
    (W₂ : ComponentWitness chart obs H₂ F σ δ m) (b : idx) (z : X) :
    (W₁.add hchart hobs hδ W₂).data.meanValue b z +
        ∑ j, (W₁.add hchart hobs hδ W₂).data.packetValue b z j =
      (W₁.data.meanValue b z + ∑ j, W₁.data.packetValue b z j) +
        (W₂.data.meanValue b z + ∑ j, W₂.data.packetValue b z j) := by
  change W₁.data.meanValue b z + W₂.data.meanValue b z +
      ∑ j : Fin (W₁.count + W₂.count),
        finAppend (W₁.data.packetValue b z) (W₂.data.packetValue b z) j =
    (W₁.data.meanValue b z + ∑ j : Fin W₁.count, W₁.data.packetValue b z j) +
      (W₂.data.meanValue b z + ∑ j : Fin W₂.count, W₂.data.packetValue b z j)
  rw [Fin.sum_univ_add]
  simp only [finAppend_castAdd, finAppend_natAdd]
  ring

private theorem ComponentWitness.add_error_sum
    {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {H₁ H₂ : Tensor} {F : M → Y} {σ δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ}
    (W₁ : ComponentWitness chart obs H₁ F σ δ m)
    (W₂ : ComponentWitness chart obs H₂ F σ δ m) (b : idx) (z : X) (k : ℕ) :
    (W₁.add hchart hobs hδ W₂).data.meanError b z k +
        ∑ j, (W₁.add hchart hobs hδ W₂).data.packetError b z k j =
      (W₁.data.meanError b z k + ∑ j, W₁.data.packetError b z k j) +
        (W₂.data.meanError b z k + ∑ j, W₂.data.packetError b z k j) := by
  change W₁.data.meanError b z k + W₂.data.meanError b z k +
      ∑ j : Fin (W₁.count + W₂.count),
        finAppend (W₁.data.packetError b z k) (W₂.data.packetError b z k) j =
    (W₁.data.meanError b z k + ∑ j : Fin W₁.count, W₁.data.packetError b z k j) +
      (W₂.data.meanError b z k + ∑ j : Fin W₂.count, W₂.data.packetError b z k j)
  rw [Fin.sum_univ_add]
  simp only [finAppend_castAdd, finAppend_natAdd]
  ring

/-- Combine any three stage-1 (`i = 1`) component solves whose weighted forcing
combination equals `H` into a single stage-3 (`i = 3`) component solve. -/
theorem quarticComponentSolve_stage3_of_three_stage1
    {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {F : M → Y} {m : ℕ} {σ h w : ℝ} (hh : 0 < h) (hw : 0 < w)
    {H₁ H₂ H₃ H : Tensor} {c₁ c₂ c₃ : ℝ} (hcomb : c₁ • H₁ + c₂ • H₂ + c₃ • H₃ = H)
    {K₁ L₁ K₂ L₂ K₃ L₃ Kout Lout : ℝ}
    (hK : (|c₁| * K₁ + |c₂| * K₂ + |c₃| * K₃) * w ^ (3 : ℕ) ≤ Kout)
    (hL : (|c₁| * L₁ + |c₂| * L₂ + |c₃| * L₃) * h ≤ Lout)
    {out₁ out₂ out₃ : Set (QuarticWeight n M)}
    (s₁ : QuarticComponentSolve chart obs 1 H₁ F m (Real.sqrt h) σ h w K₁ L₁ out₁)
    (s₂ : QuarticComponentSolve chart obs 1 H₂ F m (Real.sqrt h) σ h w K₂ L₂ out₂)
    (s₃ : QuarticComponentSolve chart obs 1 H₃ F m (Real.sqrt h) σ h w K₃ L₃ out₃) :
    ∃ W : QuarticWeight n M,
      QuarticComponentSolve chart obs 3 H F m (Real.sqrt h) σ h w Kout Lout {W} := by
  classical
  obtain ⟨N₁, D₁, m₁, v₁, _, move₁, err₁, ⟨P₁, hP₁, hmean₁⟩, hmode₁⟩ := s₁
  choose V₁ _ hV₁ using hmode₁ P₁ hP₁ hmean₁
  obtain ⟨N₂, D₂, m₂, v₂, _, move₂, err₂, ⟨P₂, hP₂, hmean₂⟩, hmode₂⟩ := s₂
  choose V₂ _ hV₂ using hmode₂ P₂ hP₂ hmean₂
  obtain ⟨N₃, D₃, m₃, v₃, _, move₃, err₃, ⟨P₃, hP₃, hmean₃⟩, hmode₃⟩ := s₃
  choose V₃ _ hV₃ using hmode₃ P₃ hP₃ hmean₃
  let W₁ : ComponentWitness chart obs H₁ F σ w m := ⟨N₁, D₁, P₁, V₁, hmean₁, hV₁⟩
  let W₂ : ComponentWitness chart obs H₂ F σ w m := ⟨N₂, D₂, P₂, V₂, hmean₂, hV₂⟩
  let W₃ : ComponentWitness chart obs H₃ F σ w m := ⟨N₃, D₃, P₃, V₃, hmean₃, hV₃⟩
  let B₁ := W₁.scale hchart hobs hw.le c₁
  let B₂ := W₂.scale hchart hobs hw.le c₂
  let B₃ := W₃.scale hchart hobs hw.le c₃
  let B₁₂ := B₁.add hchart hobs hw.le B₂
  let B := B₁₂.add hchart hobs hw.le B₃
  let outW := QuarticWeight.fromComponents B.data.wavelength B.mean B.modes
  have hsq : |Real.sqrt h| ^ 2 = h := by rw [sq_abs, Real.sq_sqrt hh.le]
  have h4 : |Real.sqrt h| ^ 4 = h * |Real.sqrt h| ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hsq]
  refine ⟨outW, B.count, B.data, {B.mean}, fun _ j ↦ {B.modes j}, ?_, ?_, ?_,
    ⟨B.mean, rfl, hcomb ▸ B.meanReady⟩, fun _ _ _ j ↦ ⟨B.modes j, rfl, B.modeReady j⟩⟩
  · rintro Z ⟨P', hP', V', hV', rfl⟩
    have eP : P' = B.mean := hP'
    have eV : V' = B.modes := funext fun j ↦ hV' j
    subst P' V'
    rfl
  · intro b z hz
    have hval : B.data.meanValue b z + ∑ j, B.data.packetValue b z j =
        |c₁| * (D₁.meanValue b z + ∑ j, D₁.packetValue b z j) +
        |c₂| * (D₂.meanValue b z + ∑ j, D₂.packetValue b z j) +
        |c₃| * (D₃.meanValue b z + ∑ j, D₃.packetValue b z j) := by
      rw [ComponentWitness.add_value_sum, ComponentWitness.add_value_sum,
        ComponentWitness.scale_value_sum, ComponentWitness.scale_value_sum,
        ComponentWitness.scale_value_sum]
    have hm1 := move₁ b z hz
    have hm2 := move₂ b z hz
    have hm3 := move₃ b z hz
    have h1exp : (((1 : Fin 4).val : ℝ) + 1) / 2 - 1 / 40 = 1 - 1 / 40 := by norm_num
    have h1w : -3 * ((1 : Fin 4).val : ℝ) / 2 = -3 / 2 := by norm_num
    have h3exp : (((3 : Fin 4).val : ℝ) + 1) / 2 - 1 / 40 = 2 - 1 / 40 := by norm_num
    have h3w : -3 * ((3 : Fin 4).val : ℝ) / 2 = -9 / 2 := by norm_num
    rw [h1exp, h1w] at hm1 hm2 hm3
    rw [h3exp, h3w]
    have hbase : h * (h ^ (1 - 1 / 40 : ℝ) * w ^ (-3 / 2 : ℝ)) =
        w ^ (3 : ℕ) * (h ^ (2 - 1 / 40 : ℝ) * w ^ (-9 / 2 : ℝ)) := by
      have hh_add : h * h ^ (1 - 1 / 40 : ℝ) = h ^ (2 - 1 / 40 : ℝ) := by
        calc
          h * h ^ (1 - 1 / 40 : ℝ) = h ^ (1 : ℝ) * h ^ (1 - 1 / 40 : ℝ) := by rw [Real.rpow_one]
          _ = h ^ ((1 : ℝ) + (1 - 1 / 40 : ℝ)) := (Real.rpow_add hh _ _).symm
          _ = h ^ (2 - 1 / 40 : ℝ) := by congr 1; norm_num
      have hw_add : w ^ (-3 / 2 : ℝ) = w ^ (3 : ℕ) * w ^ (-9 / 2 : ℝ) := by
        rw [← Real.rpow_natCast w 3, ← Real.rpow_add hw]
        congr 1
        norm_num
      calc
        h * (h ^ (1 - 1 / 40 : ℝ) * w ^ (-3 / 2 : ℝ)) =
            (h * h ^ (1 - 1 / 40 : ℝ)) * w ^ (-3 / 2 : ℝ) := by ring
        _ = h ^ (2 - 1 / 40 : ℝ) * (w ^ (3 : ℕ) * w ^ (-9 / 2 : ℝ)) := by rw [hh_add, hw_add]
        _ = w ^ (3 : ℕ) * (h ^ (2 - 1 / 40 : ℝ) * w ^ (-9 / 2 : ℝ)) := by ring
    change |Real.sqrt h| ^ 4 * (B.data.meanValue b z + ∑ j, B.data.packetValue b z j) ≤ _
    rw [h4, hval]
    calc
      h * |Real.sqrt h| ^ 2 *
          (|c₁| * (D₁.meanValue b z + ∑ j, D₁.packetValue b z j) +
           |c₂| * (D₂.meanValue b z + ∑ j, D₂.packetValue b z j) +
           |c₃| * (D₃.meanValue b z + ∑ j, D₃.packetValue b z j)) =
          h * (|c₁| * (|Real.sqrt h| ^ 2 * (D₁.meanValue b z + ∑ j, D₁.packetValue b z j)) +
               |c₂| * (|Real.sqrt h| ^ 2 * (D₂.meanValue b z + ∑ j, D₂.packetValue b z j)) +
               |c₃| * (|Real.sqrt h| ^ 2 * (D₃.meanValue b z + ∑ j, D₃.packetValue b z j))) := by
        ring
      _ ≤ h * (|c₁| * (K₁ * (h ^ (1 - 1 / 40 : ℝ) * w ^ (-3 / 2 : ℝ))) +
               |c₂| * (K₂ * (h ^ (1 - 1 / 40 : ℝ) * w ^ (-3 / 2 : ℝ))) +
               |c₃| * (K₃ * (h ^ (1 - 1 / 40 : ℝ) * w ^ (-3 / 2 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hh.le
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hm1 (abs_nonneg c₁))
          (mul_le_mul_of_nonneg_left hm2 (abs_nonneg c₂)))
          (mul_le_mul_of_nonneg_left hm3 (abs_nonneg c₃))
      _ = (|c₁| * K₁ + |c₂| * K₂ + |c₃| * K₃) * (h * (h ^ (1 - 1 / 40 : ℝ) * w ^ (-3 / 2 : ℝ))) := by
        ring
      _ = ((|c₁| * K₁ + |c₂| * K₂ + |c₃| * K₃) * w ^ (3 : ℕ)) *
            (h ^ (2 - 1 / 40 : ℝ) * w ^ (-9 / 2 : ℝ)) := by
        rw [hbase]
        ring
      _ ≤ Kout * (h ^ (2 - 1 / 40 : ℝ) * w ^ (-9 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hK (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg hw.le _))
  · intro b z hz k hk
    have herr : B.data.meanError b z k + ∑ j, B.data.packetError b z k j =
        |c₁| * (D₁.meanError b z k + ∑ j, D₁.packetError b z k j) +
        |c₂| * (D₂.meanError b z k + ∑ j, D₂.packetError b z k j) +
        |c₃| * (D₃.meanError b z k + ∑ j, D₃.packetError b z k j) := by
      rw [ComponentWitness.add_error_sum, ComponentWitness.add_error_sum,
        ComponentWitness.scale_error_sum, ComponentWitness.scale_error_sum,
        ComponentWitness.scale_error_sum]
    have he1 := err₁ b z hz k hk
    have he2 := err₂ b z hz k hk
    have he3 := err₃ b z hz k hk
    change |Real.sqrt h| ^ 4 * (B.data.meanError b z k + ∑ j, B.data.packetError b z k j) ≤ _
    rw [h4, herr]
    calc
      h * |Real.sqrt h| ^ 2 *
          (|c₁| * (D₁.meanError b z k + ∑ j, D₁.packetError b z k j) +
           |c₂| * (D₂.meanError b z k + ∑ j, D₂.packetError b z k j) +
           |c₃| * (D₃.meanError b z k + ∑ j, D₃.packetError b z k j)) =
          h * (|c₁| * (|Real.sqrt h| ^ 2 * (D₁.meanError b z k + ∑ j, D₁.packetError b z k j)) +
               |c₂| * (|Real.sqrt h| ^ 2 * (D₂.meanError b z k + ∑ j, D₂.packetError b z k j)) +
               |c₃| * (|Real.sqrt h| ^ 2 * (D₃.meanError b z k + ∑ j, D₃.packetError b z k j))) := by
        ring
      _ ≤ h * (|c₁| * (L₁ * h ^ (2 + 1 / 8 : ℝ)) +
               |c₂| * (L₂ * h ^ (2 + 1 / 8 : ℝ)) +
               |c₃| * (L₃ * h ^ (2 + 1 / 8 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hh.le
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left he1 (abs_nonneg c₁))
          (mul_le_mul_of_nonneg_left he2 (abs_nonneg c₂)))
          (mul_le_mul_of_nonneg_left he3 (abs_nonneg c₃))
      _ = ((|c₁| * L₁ + |c₂| * L₂ + |c₃| * L₃) * h) * h ^ (2 + 1 / 8 : ℝ) := by ring
      _ ≤ Lout * h ^ (2 + 1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hh.le _)

/-- Polarize `quarticFourthForcing U V Z` directly from three displaced
quadratic (`i = 1`) solves at any displacement scale `τ ≥ w ^ (3 / 2 : ℝ)`. -/
theorem quarticFourthForcing_componentSolve_of_three_displaced
    {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {F : M → Y} {m r : ℕ} {σ h τ Kq Lq : ℝ}
    (hh : 0 < h) (h1 : h < 1)
    (T : SymTensor) (U V Z : QuarticWeight n M)
    (hτ : (h ^ (blockExponent r + 2 * (blockExponent r / 8192))) ^ (3 / 2 : ℝ) ≤ τ)
    (hKq : Kq ≤ 8) (hLq : Lq ≤ 8)
    {out₁ out₂ out₃ : Set (QuarticWeight n M)} :
    let w := h ^ (blockExponent r + 2 * (blockExponent r / 8192))
    QuarticComponentSolve chart obs 1
      (T.val - inducedMetric (I := IM) (U.field + τ • V.field + (τ ^ 2 / 2) • Z.field))
      F m (Real.sqrt h) σ h w Kq Lq out₁ →
    QuarticComponentSolve chart obs 1
      (T.val - inducedMetric (I := IM) (U.field - τ • V.field + (τ ^ 2 / 2) • Z.field))
      F m (Real.sqrt h) σ h w Kq Lq out₂ →
    QuarticComponentSolve chart obs 1
      (T.val - inducedMetric (I := IM) (U.field - (τ ^ 2 / 2) • Z.field))
      F m (Real.sqrt h) σ h w Kq Lq out₃ →
    ∃ W : QuarticWeight n M,
      QuarticComponentSolve chart obs 3 (quarticFourthForcing U V Z) F m (Real.sqrt h) σ h w 16 16 {W} := by
  intro w s₁ s₂ s₃
  obtain ⟨hw, _, hτpos, hK, hL⟩ := exit_width_polarization_bounds hh h1
    (blockExponent_pos r) (blockExponent_le r) hτ hKq hLq
  have hcomb :
      (1 / (2 * τ ^ 2)) •
        (T.val - inducedMetric (I := IM) (U.field + τ • V.field + (τ ^ 2 / 2) • Z.field)) +
      (1 / (2 * τ ^ 2)) •
        (T.val - inducedMetric (I := IM) (U.field - τ • V.field + (τ ^ 2 / 2) • Z.field)) +
      (-(1 / τ ^ 2)) •
        (T.val - inducedMetric (I := IM) (U.field - (τ ^ 2 / 2) • Z.field)) =
      quarticFourthForcing U V Z :=
    inducedMetric_polarization_fourth (quarticWeight_field_smooth U)
      (quarticWeight_field_smooth V) (quarticWeight_field_smooth Z) T.val hτpos.ne'
  exact quarticComponentSolve_stage3_of_three_stage1 hchart hobs hh hw hcomb hK hL s₁ s₂ s₃

private def narrow_weight_prices
    {i : Fin 4} {H : Tensor} {W : QuarticWeight n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ} {t σ h v w K L : ℝ}
    (cost : QuarticWeightPrices i H W F e z m t σ h v K L)
    (hh : 0 ≤ h) (hw : 0 < w) (fit : w ≤ v) (positive : 0 ≤ K) :
    QuarticWeightPrices i H W F e z m t σ h w K L := by
  have jet {j : ℕ} {a b : ℝ} (ha : 0 ≤ a) (paid : v ^ j * a ≤ b) : w ^ j * a ≤ b :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le fit j) ha).trans paid
  have native {f : M → Y} {b : ℝ} (paid : NativePacketBound e z (m + 2) v f b) :
      NativePacketBound e z (m + 2) w f b :=
    ⟨paid.1, fun j hj ↦ jet (norm_nonneg _) (paid.2 j hj)⟩
  have fee : v ^ (-3 * (i.val : ℝ) / 2) ≤ w ^ (-3 * (i.val : ℝ) / 2) := by
    rw [neg_mul, neg_div, Real.rpow_neg hw.le, Real.rpow_neg (hw.le.trans fit)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hw _) (Real.rpow_le_rpow hw.le fit (by positivity))
  refine ⟨cost.meanPrice, cost.packetPrice, cost.errorPrice, native cost.mean,
    fun j ↦ native (cost.packet j), ?_, cost.error, ?_⟩
  · exact cost.degree.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left fee (Real.rpow_nonneg hh _)) positive)
  · intro k hk a d
    obtain ⟨slot⟩ := cost.slot k hk a d
    exact ⟨⟨slot.window, slot.isOpen, slot.mem, slot.carrier, slot.principal, slot.transport,
      slot.nonzero, slot.demodulated, slot.meanFee, slot.transportFee, slot.meanRegular,
      slot.transportRegular, jet (norm_nonneg _) slot.meanBound,
      fun j ↦ jet (norm_nonneg _) (slot.transportBound j), slot.total⟩⟩

/-- Generalized two-width assembly: upgrades any four component solves with
prices `≤ 16` at sampling width `δ` (stages `0, 1, 2`) and exit width `w`
(stage `3`) to `PhysicalQuarticPacketSolve` at `blockExponent r / 8192`. -/
theorem physicalQuarticPacketSolve_of_two_widths_le_sixteen
    {κ : Type*} [Fintype idx] [T2Space M]
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A) (c : idx → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (g : Reference.Draft.Metric n M)
    (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (β_in : ℝ) (hβ₀ : 0 ≤ β_in) (hβ : 2 * β_in ≤ blockExponent r / 4096)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A κ)
    (U V Z T : QuarticWeight n M)
    {K₀ L₀ K₁ L₁ K₂ L₂ K₃ L₃ : ℝ}
    (hK₀ : K₀ ≤ 16) (hL₀ : L₀ ≤ 16) (hK₁ : K₁ ≤ 16) (hL₁ : L₁ ≤ 16)
    (hK₂ : K₂ ≤ 16) (hL₂ : L₂ ≤ 16) (hK₃ : K₃ ≤ 16) (hL₃ : L₃ ≤ 16)
    (budget : 4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice) :
    let site := physicalMixedSite A windows.geometry c s hs (B.block r) g Fstar smooth
      μ hμ hμ₁ r β_in hβ₀ hβ p windows.phase windows.wavelength
    let w := p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192))
    QuarticComponentSolve site.chart site.obs 0 0 site.reference (B.block (r + 1)).grade
      (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K₀ L₀ {U} →
    QuarticComponentSolve site.chart site.obs 1 (quarticSecondForcing site.demand U) site.reference
      (B.block (r + 1)).grade (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K₁ L₁ {V} →
    QuarticComponentSolve site.chart site.obs 2 (quarticThirdForcing U V) site.reference
      (B.block (r + 1)).grade (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K₂ L₂ {Z} →
    QuarticComponentSolve site.chart site.obs 3 (quarticFourthForcing U V Z) site.reference
      (B.block (r + 1)).grade (Real.sqrt site.amplitude) site.σ site.amplitude w K₃ L₃ {T} →
    PhysicalQuarticPacketSolve A c s hs B.block g Fstar ((s : ℝ) * μ) r (blockExponent r / 8192) p := by
  intro site w first second third fourth
  have hw : 0 < w := Real.rpow_pos_of_pos p.positive _
  have fit : w ≤ site.δ := by
    change p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192)) ≤
      p.amplitude ^ (blockExponent r + 2 * β_in)
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by linarith only [hβ])
  let W : Fin 4 → QuarticWeight n M := ![U, V, Z, T]
  refine ⟨QuarticPacketFamily.ofWeights W, ?_⟩
  intro a z hz
  change z ∈ site.obs a at hz
  have read {i : Fin 4} {H : Tensor} {v K L : ℝ} {R : QuarticWeight n M}
      (raw : QuarticComponentSolve site.chart site.obs i H site.reference (B.block (r + 1)).grade
        (Real.sqrt site.amplitude) site.σ site.amplitude v K L {R})
      (narrow : w ≤ v) (limK : K ≤ 16) (limL : L ≤ 16) :
      Nonempty (QuarticWeightPrices i H R site.reference (site.chart a) z (B.block (r + 1)).grade
        (Real.sqrt site.amplitude) site.σ site.amplitude w 16 16) := by
    obtain ⟨R', member, paid⟩ := QuarticComponentSolve.exists_weight raw
    have eq : R' = R := member
    subst R'
    obtain ⟨bill⟩ := paid a z hz
    exact ⟨narrow_weight_prices (bill.enlarge site.positive.le (hw.le.trans narrow) limK limL)
      site.positive.le hw narrow (by norm_num)⟩
  refine ⟨quarticPacketPrices_of_weightPrices W site.demand site.reference (site.chart a) z
    (B.block r) (B.block (r + 1)).grade (Real.sqrt site.amplitude) site.σ site.amplitude w
    16 16 (by norm_num) budget.1 budget.2 ?_⟩
  intro i
  suffices h : Nonempty (QuarticWeightPrices i ((QuarticPacketFamily.ofWeights W).forcing site.demand i)
      (W i) site.reference (site.chart a) z (B.block (r + 1)).grade
      (Real.sqrt site.amplitude) site.σ site.amplitude w 16 16) from h.some
  fin_cases i
  · exact read first fit hK₀ hL₀
  · exact read second fit hK₁ hL₁
  · exact read third fit hK₂ hL₂
  · exact read fourth le_rfl hK₃ hL₃

/-- Full physical packet solve at `blockExponent r / 8192` from Primary `U`,
Quadratic `V`, Cubic `Z`, and Three Displaced Quadratic Solves at exit width `w`. -/
theorem physicalQuarticPacketSolve_of_three_displaced_quadratics
    {κ : Type*} [Fintype idx] [T2Space M]
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A) (c : idx → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (g : Reference.Draft.Metric n M)
    (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (β_in : ℝ) (hβ₀ : 0 ≤ β_in) (hβ : 2 * β_in ≤ blockExponent r / 4096)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A κ)
    (U V Z : QuarticWeight n M)
    {K₀ L₀ K₁ L₁ K₂ L₂ Kq Lq : ℝ}
    (hK₀ : K₀ ≤ 16) (hL₀ : L₀ ≤ 16) (hK₁ : K₁ ≤ 16) (hL₁ : L₁ ≤ 16)
    (hK₂ : K₂ ≤ 16) (hL₂ : L₂ ≤ 16) (hKq : Kq ≤ 8) (hLq : Lq ≤ 8)
    (budget : 4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice)
    {τ : ℝ}
    (hτ : (p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192))) ^ (3 / 2 : ℝ) ≤ τ)
    {out₁ out₂ out₃ : Set (QuarticWeight n M)} :
    let site := physicalMixedSite A windows.geometry c s hs (B.block r) g Fstar smooth
      μ hμ hμ₁ r β_in hβ₀ hβ p windows.phase windows.wavelength
    let w := p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192))
    QuarticComponentSolve site.chart site.obs 0 0 site.reference (B.block (r + 1)).grade
      (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K₀ L₀ {U} →
    QuarticComponentSolve site.chart site.obs 1 (quarticSecondForcing site.demand U) site.reference
      (B.block (r + 1)).grade (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K₁ L₁ {V} →
    QuarticComponentSolve site.chart site.obs 2 (quarticThirdForcing U V) site.reference
      (B.block (r + 1)).grade (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K₂ L₂ {Z} →
    QuarticComponentSolve site.chart site.obs 1
      (site.demand.val - inducedMetric (I := IM) (U.field + τ • V.field + (τ ^ 2 / 2) • Z.field))
      site.reference (B.block (r + 1)).grade (Real.sqrt site.amplitude) site.σ site.amplitude w Kq Lq out₁ →
    QuarticComponentSolve site.chart site.obs 1
      (site.demand.val - inducedMetric (I := IM) (U.field - τ • V.field + (τ ^ 2 / 2) • Z.field))
      site.reference (B.block (r + 1)).grade (Real.sqrt site.amplitude) site.σ site.amplitude w Kq Lq out₂ →
    QuarticComponentSolve site.chart site.obs 1
      (site.demand.val - inducedMetric (I := IM) (U.field - (τ ^ 2 / 2) • Z.field))
      site.reference (B.block (r + 1)).grade (Real.sqrt site.amplitude) site.σ site.amplitude w Kq Lq out₃ →
    PhysicalQuarticPacketSolve A c s hs B.block g Fstar ((s : ℝ) * μ) r (blockExponent r / 8192) p := by
  intro site w first second third q₁ q₂ q₃
  have hchart (b : idx) : site.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (A.smoothChart b) (c b) s
  have hobs (b : idx) : site.obs b ⊆ (site.chart b).target :=
    nativeOuterCutoff_support_in_chart (A.supportCutoff b) (c b) s
  obtain ⟨T, fourth⟩ :=
    quarticFourthForcing_componentSolve_of_three_displaced hchart hobs p.positive p.small
      site.demand U V Z hτ hKq hLq q₁ q₂ q₃
  exact physicalQuarticPacketSolve_of_two_widths_le_sixteen A B c s hs g Fstar smooth
    μ hμ hμ₁ r β_in hβ₀ hβ p windows U V Z T hK₀ hL₀ hK₁ hL₁ hK₂ hL₂ le_rfl le_rfl budget
    first second third fourth

end ThreeQuadraticPolarization

section RootTargetClosure

universe u v

/-- Exact radial curvature jet offer recorded by `MeasuredRadialExecution`. -/
def RadialCurvatureOffer
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx] [T2Space M]
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (order : ℕ → ℕ) (c : idx → E n) (s : {x : ℝ // 0 < x}) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (r : ℕ) (β : ℝ) (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ)) (early late : ℝ) : Prop :=
  let d := 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
  let b := p.width * p.amplitude ^ (blocks.block r).ε
  Real.sqrt (p.amplitude ^ (blockExponent r)) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
  let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth
    μ hμ hμ₁ r β hβ₀ hβ p windows.phase windows.wavelength
  ∀ i : idx, ∀ ell : {x : ℝ // 0 < x}, (ell : ℝ) ≤ b →
    let current := (site.scale : ℝ)⁻¹ •
      (site.reference ∘ ((site.chart i).symm : E n → M))
    let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
    ForcingJet (order r) ell (site.chart i).target (site.obs i) Hessian
      (early + 2 + 1 + max 0 late) ∧
    ∀ j, j + 1 ≤ order r →
      ForcingJet j ell (site.chart i).target (site.obs i)
        (fderiv ℝ Hessian) (early + 2 + 1) ∧
      ∀ (center : E n) (body : Set (E n)) (radius : ℝ), (ell : ℝ) ≤ radius →
        (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
        (∀ y ∈ body, ‖y - center‖ ≤ radius) →
        ForcingJet (j + 1) ell (site.chart i).target body
          (Hessian - fun _ ↦ Hessian center) ((early + 2 + 1) * radius)

/-- Exact state-level invariants of the least failed positive state `(r, p)`
produced by `MeasuredRadialExecution`, packaged transparently as a predicate so
every downstream closure theorem shares the exact same hypothesis without
repeated elaboration. -/
def LeastFailedRadialState
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx] [T2Space M]
    (ag : BufferedScalarAtlas idx n M) (guard : ℝ) (hg : 0 < guard) (order : ℕ → ℕ)
    (blocks : PhysicalTransferBlocks ag)
    (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (c : idx → E n) (s : {x : ℝ // 0 < x}) (hs : (s : ℝ) ≤ 1)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (tail adjusted : ℕ → ℝ) (first : PhysicalIterationState (n := n) (M := M))
    (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)) : Prop :=
  let paid := nativeFirstGridBudget ag blocks request common guard hg
  let h := installedQuarticAmplitude ag blocks paid guard hg
  let spec := nativeFirstGridBudget_entrance ag blocks request common req pos guard hg
  let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
  let σ := (s : ℝ) * μ
  let clipped := fun k ↦ min (min (adjusted k) (common k)) h
  let cap := finiteExitCap ag blocks clipped guard hg
  let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β cap guard
  let packet := ExecutedPacketFamily ag c s hs blocks.block g Fstar σ β
  let trace := prescribedFirstEdge packet start first
  let eligible := fun j (q : PhysicalIterationState (n := n) (M := M)) ↦
    sys.Reached trace start j q ∧ sys.standard j q ∧
    q.amplitude ≤ h ^ (65 / 32 : ℝ) ∧ q.amplitude ≤ cap j ∧ ‖q.low ag c s‖ < guard
  (∀ k, 0 < adjusted k ∧ adjusted k ≤ tail k) ∧
  (∀ k, k ≤ 1 → adjusted k = tail k) ∧
  0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
  (finiteExitSystem ag c s hs blocks.block g Fstar σ β
    (finiteExitCap ag blocks adjusted guard hg) guard).Reached packet start r p ∧
  p.amplitude ≤ request r ∧ p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
  (∀ i, 0 < i → i < r → ∀ x, eligible i x →
    PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ i (β i) x) ∧
  RadialCurvatureOffer ag blocks order c s hs g Fstar smooth μ hμ hμ₁
    r (β r) (nonneg r) (fine r) p windows (μ⁻¹ / 2) 1 ∧
  (∀ early late : ℝ, 0 ≤ early →
    (∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ max 1 (order 1),
      ‖μ⁻¹ • iteratedFDeriv ℝ (k + 2) (nativePosition
        (Fstar ∘ ((ag.chart i).symm : E n → M)) (c i) s) z‖ ≤
          early + 1 + (if k = 0 then late else 1)) →
    RadialCurvatureOffer ag blocks order c s hs g Fstar smooth μ hμ hμ₁
      r (β r) (nonneg r) (fine r) p windows early late)

/-- Explicit four-stage polarization input at a state `(r, p)`: Primary `U`,
Quadratic `V`, Cubic `Z` at sampling width `site.δ`, plus Three Displaced
Quadratic Solves at outgoing exit width `w = p.amplitude^(blockExponent r + 2*(blockExponent r/8192))`. -/
def ThreeDisplacedQuadraticSolvesAt
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx] [T2Space M]
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (c : idx → E n) (s : {x : ℝ // 0 < x}) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (p : PhysicalIterationState (n := n) (M := M)) : Prop :=
  ∃ (windows' : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (β_in : ℝ) (hβ₀ : 0 ≤ β_in) (hβ : 2 * β_in ≤ blockExponent r / 4096)
    (U V Z : QuarticWeight n M)
    (K₀ L₀ K₁ L₁ K₂ L₂ Kq Lq : ℝ),
    K₀ ≤ 16 ∧ L₀ ≤ 16 ∧ K₁ ≤ 16 ∧ L₁ ≤ 16 ∧ K₂ ≤ 16 ∧ L₂ ≤ 16 ∧ Kq ≤ 8 ∧ Lq ≤ 8 ∧
    let site := physicalMixedSite ag windows'.geometry c s hs (blocks.block r) g Fstar smooth
      μ hμ hμ₁ r β_in hβ₀ hβ p windows'.phase windows'.wavelength
    let w := p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192))
    ∃ (τ : ℝ), w ^ (3 / 2 : ℝ) ≤ τ ∧
    ∃ (out₁ out₂ out₃ : Set (QuarticWeight n M)),
      QuarticComponentSolve site.chart site.obs 0 0 site.reference (blocks.block (r + 1)).grade
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K₀ L₀ {U} ∧
      QuarticComponentSolve site.chart site.obs 1 (quarticSecondForcing site.demand U)
        site.reference (blocks.block (r + 1)).grade
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K₁ L₁ {V} ∧
      QuarticComponentSolve site.chart site.obs 2 (quarticThirdForcing U V)
        site.reference (blocks.block (r + 1)).grade
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K₂ L₂ {Z} ∧
      QuarticComponentSolve site.chart site.obs 1
        (site.demand.val - inducedMetric (I := 𝓘(ℝ, E n))
          (U.field + τ • V.field + (τ ^ 2 / 2) • Z.field))
        site.reference (blocks.block (r + 1)).grade
        (Real.sqrt site.amplitude) site.σ site.amplitude w Kq Lq out₁ ∧
      QuarticComponentSolve site.chart site.obs 1
        (site.demand.val - inducedMetric (I := 𝓘(ℝ, E n))
          (U.field - τ • V.field + (τ ^ 2 / 2) • Z.field))
        site.reference (blocks.block (r + 1)).grade
        (Real.sqrt site.amplitude) site.σ site.amplitude w Kq Lq out₂ ∧
      QuarticComponentSolve site.chart site.obs 1
        (site.demand.val - inducedMetric (I := 𝓘(ℝ, E n))
          (U.field - (τ ^ 2 / 2) • Z.field))
        site.reference (blocks.block (r + 1)).grade
        (Real.sqrt site.amplitude) site.σ site.amplitude w Kq Lq out₃

/-- Legal quantifier-order bridge assembling `exists_measured_grid_execution`,
`measured_radial_packet_failure`, `exitPolarizationExponent`, and the uniform
`16`-book price bounds: `K, fee ≥ 16` are chosen strictly before `blocks`,
`blocks` strictly before `request, common, Fstar`, and the resulting
`MeasuredRadialExecution` uses `β r = blockExponent r / 8192`. -/
theorem exists_uniform_book_measured_radial_execution
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx]
    [T2Space M] [CompactSpace M]
    (g : Reference.Draft.Metric n M)
    (ag : BufferedScalarAtlas idx n M) (cut : ∀ i z, |ag.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧
    ∀ {a : ℕ} (project : E (criticalDim n) →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖project‖ * price) * reserve < cb ∧
      2 * ((‖project‖ * price) * reserve) < db ∧
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∃ initial : ℝ, 0 < initial ∧
    ∀ order : ℕ → ℕ, ∃ firstCap : ℝ, 0 < firstCap ∧
    ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (orders : ℕ → ℕ),
      (∀ r i, (16 : ℝ≥0) ≤ K r i) → (∀ r i, (16 : ℝ≥0) ≤ fee r i) →
    ∃ blocks : PhysicalTransferBlocks ag,
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
          (K r) (fee r))
        (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
        4 * (16 : ℝ) + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * (16 : ℝ) ^ 2) ≤
          (blocks.block r).comparisonPrice) ∧
      (∀ r, CorrectionSourceObservation ag (blocks.block r)
        (max (orders r) (blocks.block (r + 1)).grade)) ∧
    ∀ (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
      request 0 ≤ measuredExitCap ag blocks 0 →
      common 0 ≤ initial → common 1 ≤ firstCap →
    ∀ (G : ℕ), (blocks.block 1).grade ≤ G → max 1 (order 1) + 1 ≤ G →
    let paid := nativeFirstGridBudget ag blocks request common guard hg
    let h := installedQuarticAmplitude ag blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance ag blocks request common req pos guard hg
    ∀ (Fstar : M → E (criticalDim n)) (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar),
    ∀ (s : {x : ℝ // 0 < x}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1),
    let σ := (s : ℝ) * μ
    (∀ c : idx → E n, ∃ _hs : (s : ℝ) ≤ 1,
      ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
        ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (ag.nativeCharts c s i)) z‖ ≤ h) →
    (∀ (c : idx → E n) i, ∀ z ∈ ag.observationSet c s i,
      ‖chartHistoryTensor g σ Fstar (ag.nativeCharts c s i) z‖ ≤
        (firstDemandPrice ag (blocks.block 1).grade ⟨1, zero_lt_one⟩ ⟨h, spec.1⟩ : ℝ) * h) →
    (∀ (c : idx → E n) i, ∀ z ∈ ag.observationSet c s i, ∀ j, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j + 1) (nativePosition
        (Fstar ∘ ((ag.chart i).symm : E n → M)) (c i) s) z‖ ≤ 1 / 2) →
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    Reference.Draft.heightMargins (project ∘ Fstar)
      (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db →
    MeasuredRadialExecution ag guard hg order K fee blocks request common
      exitPolarizationExponent req pos
      exitPolarizationExponent_nonneg exitPolarizationExponent_fine
      g Fstar smooth s μ hμ hμ₁ := by
  obtain ⟨price, hprice, hgrid⟩ := exists_measured_grid_execution g ag cut
  refine ⟨price, hprice, ?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve, hres, hchord, hgap, huse⟩ := hgrid project hcb hdb
  refine ⟨reserve, hres, hchord, hgap, ?_⟩
  intro guard hg inside
  obtain ⟨initial, hinit, hrad⟩ := measured_radial_packet_failure ag guard hg
  refine ⟨initial, hinit, ?_⟩
  intro order
  obtain ⟨firstCap, hfirst, hradUse⟩ := hrad order
  refine ⟨firstCap, hfirst, ?_⟩
  intro K fee orders hK hL
  obtain ⟨blocks, prices, source, hrun⟩ := huse guard hg inside K fee orders
  refine ⟨blocks, prices,
    fun r ↦ quarticBlockPrices_book_bounds_of_uniform prices r (hK r) (hL r),
    source, ?_⟩
  intro request common req pos hreq0 hcom0 hcom1 G hG1 hG2 paid h spec
    Fstar smooth s μ hμ hμ₁ σ hrows hzero hposRows
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hmargins
  have hslot : ((⟨1, zero_lt_one⟩ : {x : ℝ // 0 < x}) : ℝ) ≤ (fee 0 1 : ℝ) := by
    have h16 : (16 : ℝ) ≤ (fee 0 1 : ℝ) := by exact_mod_cast hL 0 1
    linarith only [h16]
  have hexec := hrun request common exitPolarizationExponent req pos hreq0
    exitPolarizationExponent_nonneg exitPolarizationExponent_fine G hG1
    ⟨1, zero_lt_one⟩ hslot Fstar smooth s μ hμ hμ₁ hrows hzero hmargins
  exact hradUse K fee blocks prices request common exitPolarizationExponent req pos
    hcom0 hcom1 exitPolarizationExponent_nonneg exitPolarizationExponent_fine
    g Fstar smooth s μ hμ hμ₁ hexec G hG2 hposRows

/-- Same-installation contradiction engine for one manifold `(M, g)`: if at the
least failed positive state `(r, p)` of `MeasuredRadialExecution` the packet
solve holds, then `PrescribedMetricWitness g F` holds on the same manifold. -/
theorem connected_witness_of_radial_packet_solve
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx]
    [T2Space M] [CompactSpace M]
    {ag : BufferedScalarAtlas idx n M} {guard : ℝ} {hg : 0 < guard} {order : ℕ → ℕ}
    {K fee : ℕ → Fin 4 → ℝ≥0} {blocks : PhysicalTransferBlocks ag}
    {request common β : ℕ → ℝ} {req : ∀ r, 0 < request r} {pos : ∀ r, 0 < common r}
    {nonneg : ∀ r, 0 ≤ β r} {fine : ∀ r, 2 * β r ≤ blockExponent r / 4096}
    {g : Reference.Draft.Metric n M}
    {Fstar : M → E (criticalDim n)}
    {smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar}
    {s : {x : ℝ // 0 < x}} {μ : ℝ} {hμ : 0 < μ} {hμ₁ : μ ≤ 1}
    (exec : MeasuredRadialExecution ag guard hg order K fee blocks request common β
      req pos nonneg fine g Fstar smooth s μ hμ hμ₁)
    (c : idx → E n) (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (tail : ℕ → ℝ)
    (htail :
      let paid := nativeFirstGridBudget ag blocks request common guard hg
      let h := installedQuarticAmplitude ag blocks paid guard hg
      (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧ h ≤ tail 0 ∧ h ≤ tail 1)
    (hsolve :
      ∀ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ) (first : PhysicalIterationState (n := n) (M := M))
        (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
        LeastFailedRadialState ag guard hg order blocks request common β req pos nonneg fine
          g Fstar smooth c s hs μ hμ hμ₁ windows tail adjusted first r p →
        PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r (β r) p) :
    ∃ F : M → E (criticalDim n), PrescribedMetricWitness g F := by
  obtain ⟨hs, hwin⟩ := exec c
  obtain ⟨first, _, _, _, _, _, hradTail⟩ := hwin windows
  obtain ⟨adjusted, hadjBounds, hadjKeep, _, _, _, hfail⟩ :=
    hradTail tail htail.1 htail.2.1 htail.2.2
  refine connected_witness_of_packet_contradiction hfail ?_
  rintro ⟨r, p, hrpos, helig, hpack, hadjPack, hreq, hcom, hamp, hnoSolve, hearlier, hoffer, hsharper⟩
  exact hnoSolve (hsolve hs adjusted first r p
    ⟨hadjBounds, hadjKeep, hrpos, helig, hpack, hadjPack, hreq, hcom, hamp, hearlier, hoffer, hsharper⟩)

/-- Same-installation contradiction engine for one manifold `(M, g)` wired
directly to Primary `U`, Quadratic `V`, Cubic `Z`, and Three Displaced
Quadratic Solves at the least failed positive state of `MeasuredRadialExecution`
at `β r = blockExponent r / 8192`. The `16`-book price bounds are automatically
discharged from `QuarticBlockPrices` and `hK, hL`. -/
theorem connected_witness_of_radial_three_quadratic_closure
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx]
    [T2Space M] [CompactSpace M]
    {ag : BufferedScalarAtlas idx n M} {guard : ℝ} {hg : 0 < guard} {order : ℕ → ℕ}
    {K fee : ℕ → Fin 4 → ℝ≥0} {blocks : PhysicalTransferBlocks ag}
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
        (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)))
    (hK : ∀ r, (16 : ℝ≥0) ≤ ∑ i, K r i) (hL : ∀ r, (16 : ℝ≥0) ≤ ∑ i, fee r i)
    {request common : ℕ → ℝ} {req : ∀ r, 0 < request r} {pos : ∀ r, 0 < common r}
    {g : Reference.Draft.Metric n M}
    {Fstar : M → E (criticalDim n)}
    {smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar}
    {s : {x : ℝ // 0 < x}} {μ : ℝ} {hμ : 0 < μ} {hμ₁ : μ ≤ 1}
    (exec : MeasuredRadialExecution ag guard hg order K fee blocks request common
      exitPolarizationExponent req pos
      exitPolarizationExponent_nonneg exitPolarizationExponent_fine
      g Fstar smooth s μ hμ hμ₁)
    (c : idx → E n) (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (tail : ℕ → ℝ)
    (htail :
      let paid := nativeFirstGridBudget ag blocks request common guard hg
      let h := installedQuarticAmplitude ag blocks paid guard hg
      (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧ h ≤ tail 0 ∧ h ≤ tail 1)
    (hsolve :
      ∀ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ) (first : PhysicalIterationState (n := n) (M := M))
        (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
        LeastFailedRadialState ag guard hg order blocks request common
          exitPolarizationExponent req pos
          exitPolarizationExponent_nonneg exitPolarizationExponent_fine
          g Fstar smooth c s hs μ hμ hμ₁ windows tail adjusted first r p →
        ThreeDisplacedQuadraticSolvesAt ag blocks c s hs g Fstar smooth μ hμ hμ₁ r p) :
    ∃ F : M → E (criticalDim n), PrescribedMetricWitness g F := by
  refine connected_witness_of_radial_packet_solve exec c windows tail htail ?_
  intro hs adjusted first r p hstate
  obtain ⟨windows', β_in, hβ₀, hβ, U, V, Z, K₀, L₀, K₁, L₁, K₂, L₂, Kq, Lq,
    hK₀, hL₀, hK₁, hL₁, hK₂, hL₂, hKq, hLq, τ, hτ, out₁, out₂, out₃,
    sU, sV, sZ, q₁, q₂, q₃⟩ := hsolve hs adjusted first r p hstate
  have hbook := quarticBlockPrices_book_bounds_of_sum prices r (hK r) (hL r)
  exact physicalQuarticPacketSolve_of_three_displaced_quadratics ag blocks c s hs g Fstar smooth
    μ hμ hμ₁ r β_in hβ₀ hβ p windows' U V Z hK₀ hL₀ hK₁ hL₁ hK₂ hL₂ hKq hLq hbook hτ
    sU sV sZ q₁ q₂ q₃

/-- Root conditional closure theorem 1 directly proving
`CriticalEmbedding.PrescribedMetricTarget.{u}` from a dimension threshold `n₀`
(independent of `u, M, g`) and the atomic obligation that every connected closed
smooth `(M, g)` at dimension `n ≥ n₀` admits a `MeasuredRadialExecution` whose
least failed positive state `(r, p)` satisfies `PhysicalQuarticPacketSolve`. -/
theorem prescribedMetricTarget_of_failed_packet_solve (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M),
      ∃ (idx : Type u) (hfin : Fintype idx),
        letI := hfin
        ∃ (ag : BufferedScalarAtlas idx n M)
          (guard : ℝ) (hg : 0 < guard) (order : ℕ → ℕ)
          (K fee : ℕ → Fin 4 → ℝ≥0) (blocks : PhysicalTransferBlocks ag)
          (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
          (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2 * β r ≤ blockExponent r / 4096)
          (Fstar : M → E (criticalDim n))
          (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
          (s : {x : ℝ // 0 < x}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1),
          MeasuredRadialExecution ag guard hg order K fee blocks request common β
            req pos nonneg fine g Fstar smooth s μ hμ hμ₁ ∧
          let paid := nativeFirstGridBudget ag blocks request common guard hg
          let h := installedQuarticAmplitude ag blocks paid guard hg
          ∃ (c : idx → E n) (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ)) (tail : ℕ → ℝ),
            (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧ h ≤ tail 0 ∧ h ≤ tail 1 ∧
            ∀ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ) (first : PhysicalIterationState (n := n) (M := M))
              (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
              LeastFailedRadialState ag guard hg order blocks request common β req pos nonneg fine
                g Fstar smooth c s hs μ hμ hμ₁ windows tail adjusted first r p →
              PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r (β r) p) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_connected_draft_witnesses.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g
  obtain ⟨idx, hfin, hrest⟩ := hclosed n hn M g
  let _ := hfin
  obtain ⟨ag, guard, hg, order, K, fee, blocks, request, common, β, req, pos,
    nonneg, fine, Fstar, smooth, s, μ, hμ, hμ₁, exec, c, windows, tail, htail1, htail2, htail3,
    hsolve⟩ := hrest
  exact connected_witness_of_radial_packet_solve exec c windows tail ⟨htail1, htail2, htail3⟩ hsolve

/-- Root conditional closure theorem 2 directly proving
`CriticalEmbedding.PrescribedMetricTarget.{u}` from Primary `U`, Quadratic `V`,
Cubic `Z`, and Three Displaced Quadratic Solves at the least failed positive
state of `MeasuredRadialExecution` at `β r = blockExponent r / 8192` with
pre-chosen `16`-book rates. -/
theorem prescribedMetricTarget_of_three_quadratic_closure (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M),
      ∃ (idx : Type u) (hfin : Fintype idx),
        letI := hfin
        ∃ (ag : BufferedScalarAtlas idx n M)
          (guard : ℝ) (hg : 0 < guard) (order : ℕ → ℕ)
          (K fee : ℕ → Fin 4 → ℝ≥0) (blocks : PhysicalTransferBlocks ag),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (K r) (fee r))
            (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
          (∀ r, (16 : ℝ≥0) ≤ ∑ i, K r i) ∧ (∀ r, (16 : ℝ≥0) ≤ ∑ i, fee r i) ∧
          ∃ (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
            (Fstar : M → E (criticalDim n))
            (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
            (s : {x : ℝ // 0 < x}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1),
            MeasuredRadialExecution ag guard hg order K fee blocks request common
              exitPolarizationExponent req pos
              exitPolarizationExponent_nonneg exitPolarizationExponent_fine
              g Fstar smooth s μ hμ hμ₁ ∧
            let paid := nativeFirstGridBudget ag blocks request common guard hg
            let h := installedQuarticAmplitude ag blocks paid guard hg
            ∃ (c : idx → E n) (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ)) (tail : ℕ → ℝ),
              (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧ h ≤ tail 0 ∧ h ≤ tail 1 ∧
              ∀ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ)
                (first : PhysicalIterationState (n := n) (M := M))
                (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
                LeastFailedRadialState ag guard hg order blocks request common
                  exitPolarizationExponent req pos
                  exitPolarizationExponent_nonneg exitPolarizationExponent_fine
                  g Fstar smooth c s hs μ hμ hμ₁ windows tail adjusted first r p →
                ThreeDisplacedQuadraticSolvesAt ag blocks c s hs g Fstar smooth μ hμ hμ₁ r p) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_connected_draft_witnesses.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g
  obtain ⟨idx, hfin, hrest⟩ := hclosed n hn M g
  let _ := hfin
  obtain ⟨ag, guard, hg, order, K, fee, blocks, prices, hK, hL,
    request, common, req, pos, Fstar, smooth, s, μ, hμ, hμ₁, exec, c, windows, tail,
    htail1, htail2, htail3, hsolve⟩ := hrest
  exact connected_witness_of_radial_three_quadratic_closure prices hK hL exec c windows tail
    ⟨htail1, htail2, htail3⟩ hsolve

/-- Root conditional closure theorem 3 wiring `PrescribedMetricTarget.{u}`
directly to `exists_native_first_grid_run_or_failure` and
`reached_component_weights_of_adaptive_solves`: if at the failed positive
state `(r, p)` of `exists_native_first_grid_run_or_failure` adaptive component
solves exist, then `PrescribedMetricTarget.{u}` holds. -/
theorem prescribedMetricTarget_of_native_first_grid_closure (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M),
      ∃ (idx : Type u) (hfin : Fintype idx),
        letI := hfin
        ∃ (ag : BufferedScalarAtlas idx n M),
          (∀ i z, |ag.cutoff i z| ≤ 1) ∧
          ∃ (a : ℕ) (project : E (criticalDim n) →L[ℝ] E a)
            (cb db : ℝ), 0 < cb ∧ 0 < db ∧
            ∀ (price : ℝ), 0 < price →
            ∀ (reserve : ℝ), 0 < reserve →
              (‖project‖ * price) * reserve < cb →
              2 * ((‖project‖ * price) * reserve) < db →
            ∃ (K fee : ℕ → Fin 4 → ℝ≥0)
              (sampling : (r : ℕ) → PhysicalFeedbackParameters n r) (depth : ℕ → ℕ)
              (blocks : PhysicalTransferBlocks ag),
              QuarticBlockPrices blocks
                (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
                  (K r) (fee r))
                (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
              ∃ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve ∧
              ∃ (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
              let paid := nativeFirstGridBudget ag blocks request common ρ hρ
              let h := installedQuarticAmplitude ag blocks paid ρ hρ
              let spec := nativeFirstGridBudget_entrance ag blocks request common req pos ρ hρ
              let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
              ∃ (Fstar : M → E (criticalDim n)),
                ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar ∧
                ∃ (c : idx → E n) (s : {x : ℝ // 0 < x}) (hs : (s : ℝ) ≤ 1),
                  (∀ r i z, z ∈ ag.observationSet c s i → ExitObservation
                    (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block r)
                    (blocks.block (r + 1)).grade (ag.nativeCharts c s i) z) ∧
                  ∃ (μ : ℝ), 0 < μ ∧ μ ≤ 1 ∧
                    ∃ (L α rowPrice : ℝ) (tail : ℕ → ℝ),
                      (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧ h ≤ tail 0 ∧ h ≤ tail 1 ∧
                      EndpointReferenceTable ag blocks c s Fstar tail ρ hρ ∧
                      InstalledReferenceRows ag blocks.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
                      EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c s hs
                        g Fstar μ L α h tail ρ hρ ∧
                      let clipped := fun r ↦ min (min (tail r) (common r)) h
                      let cap := finiteExitCap ag blocks clipped ρ hρ
                      let σ := (s : ℝ) * μ
                      let β := fun r ↦ (sampling r).β
                      let «D» := finiteExitSystem ag c s hs blocks.block g Fstar σ β cap ρ
                      let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
                      ∃ (previous : ℕ → ℝ) (first : PhysicalIterationState (n := n) (M := M)),
                        PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β previous ρ 0 start first ∧
                        record 0 start first ∧ «D».residual 0 first ≤ 1 ∧ «D».placement 0 first ≤ 1 ∧
                        (letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
                         Reference.Draft.heightMargins (project ∘ Fstar)
                           (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db) ∧
                        ∀ (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
                          0 < r → «D».Reached (prescribedFirstEdge record start first) start r p →
                          «D».Reached record start r p →
                          (finiteExitSystem ag c s hs blocks.block g Fstar σ β
                            (finiteExitCap ag blocks tail ρ hρ) ρ).Reached record start r p →
                          «D».standard r p →
                          p.amplitude ≤ finiteExitCap ag blocks tail ρ hρ r →
                          p.amplitude ≤ h ^ (65 / 32 : ℝ) → p.amplitude ≤ h → p.amplitude ≤ cap r →
                          p.amplitude ≤ request r → p.amplitude ≤ common r → ‖p.low ag c s‖ < ρ →
                          PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α ρ r
                            (allQuarticOrders blocks depth r) p →
                          QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ ρ r p →
                          IncomingReferenceRows ag blocks.block c s Fstar
                            (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
                          FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p →
                          ∃ selected : QuarticWeightSelections (QuarticWeight n M),
                            PhysicalQuarticComponentSolves ag c s hs blocks.block g Fstar σ r (β r) p
                              (K r) (fee r) selected) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_connected_draft_witnesses.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g
  obtain ⟨idx, hfin, hrest₁⟩ := hclosed n hn M g
  let _ := hfin
  obtain ⟨ag, cut, a, project, cb, db, hcb, hdb, hfor⟩ := hrest₁
  obtain ⟨price, hprice, huniform⟩ := exists_native_first_grid_run_or_failure g g ag cut
  obtain ⟨reserve, hreserve, hrcb, hrdb, hdichAll⟩ := huniform project hcb hdb
  obtain ⟨K, fee, sampling, depth, blocks, shape, ρ, hρ, hwithin,
    request, common, req, pos, Fstar, smooth, c, s, hs, observe,
    μ, hμ, unit, L, α, rowPrice, tail, htailBounds, htail0, htail1,
    href, hrows, hreader, previous, first, hstep, hrec0, hres0, hpl0, hmargins, hsolve⟩ :=
    hfor price hprice reserve hreserve hrcb hrdb
  have hdich := hdichAll (ℕ ⊕ ℕ) K fee sampling depth blocks shape ρ hρ hwithin
    request common req pos Fstar smooth c s hs observe μ hμ unit L α rowPrice tail
    htailBounds htail0 htail1 href hrows hreader previous first hstep hrec0 hres0 hpl0 hmargins
  rcases hdich with ⟨H, _, _, _, hwitness⟩ |
    ⟨r, p, hrpos, hpath, hseen, horig, hstd, hold, hadv, hinit, hsmall, hreq, hcom, hlow,
      hcorr, hpass, hinc, hhess, _, hnoComp⟩
  · exact ⟨_, hwitness⟩
  · exfalso
    obtain ⟨selected, hraw⟩ :=
      hsolve r p hrpos hpath hseen horig hstd hold hadv hinit hsmall hreq hcom hlow
        hcorr hpass hinc hhess
    let actual := observationBodyFeedbackMaterialWindows ag (ℕ ⊕ ℕ)
    obtain ⟨parts, _⟩ :=
      reached_component_weights_of_adaptive_solves (B := blocks) (μ := μ)
        smooth hμ unit (sampling r) actual hraw
    exact hnoComp ⟨actual, ⟨parts⟩⟩

end RootTargetClosure

end CriticalEmbedding.Endpoint
