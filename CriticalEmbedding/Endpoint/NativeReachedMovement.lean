import CriticalEmbedding.Endpoint.QuarticWeightEndpoint

/-!
# The movement of every recorded physical prefix

The remaining geometric cost is kept with the current block.  A raw exit
does not certify the next amplitude cap.  Accordingly the induction keeps
an unconditional bound for the movement already made, and adds the next
block's remaining cost only when that block's own cap is available.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff BigOperators NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

/-- The same geometric remainder used to purchase the block entrance. -/
def nativeMovementRemainder (C x : ℝ) : ℝ :=
  C * x ^ (1/3 : ℝ) / (1-x ^ ((1/3 : ℝ)*(65/32-1)))

theorem native_movement_remainder_nonneg {C x : ℝ}
    (hC : 0 ≤ C) (hx : 0 < x) (small : x < 1) :
    0 ≤ nativeMovementRemainder C x := by
  have denominator : 0 < 1-x ^ ((1/3 : ℝ)*(65/32-1)) :=
    sub_pos.mpr (Real.rpow_lt_one hx.le small (by norm_num))
  exact div_nonneg (mul_nonneg hC (Real.rpow_nonneg hx.le _)) denominator.le

private theorem geometric_tail_identity (A b d : ℝ) (ne : 1-d ≠ 0) :
    A*b + A*(b*d)/(1-d) = A*b/(1-d) := by
  calc
    _ = (A*b*(1-d)+A*(b*d))/(1-d) := by
      rw [add_div, mul_div_cancel_right₀ _ ne]
    _ = _ := by congr 1 <;> ring

/-- Paying one actual operation leaves enough for every further operation
in this same block.  Its next amplitude is the original power `65/32`. -/
theorem native_movement_remainder_step {C x : ℝ}
    (hC : 0 ≤ C) (hx : 0 < x) (small : x < 1) :
    C*x^(1/3 : ℝ) + nativeMovementRemainder C (x^(65/32 : ℝ)) ≤
      nativeMovementRemainder C x := by
  have next : x^(65/32 : ℝ) ≤ x := by
    calc
      _ ≤ x^(1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx small.le (by norm_num)
      _ = x := Real.rpow_one _
  have denominator : 0 < 1-x ^ ((1/3 : ℝ)*(65/32-1)) :=
    sub_pos.mpr (Real.rpow_lt_one hx.le small (by norm_num))
  have larger : 1-x ^ ((1/3 : ℝ)*(65/32-1)) ≤
      1-(x^(65/32 : ℝ)) ^ ((1/3 : ℝ)*(65/32-1)) :=
    sub_le_sub_left (Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) next (by norm_num)) 1
  have tail : nativeMovementRemainder C (x^(65/32 : ℝ)) ≤
      C*(x^(65/32 : ℝ))^(1/3 : ℝ) / (1-x ^ ((1/3 : ℝ)*(65/32-1))) :=
    div_le_div_of_nonneg_left
      (mul_nonneg hC (Real.rpow_nonneg (Real.rpow_nonneg hx.le _) _)) denominator larger
  have power : (x^(65/32 : ℝ))^(1/3 : ℝ) =
      x^(1/3 : ℝ)*x^((1/3 : ℝ)*(65/32-1)) := by
    rw [←Real.rpow_mul hx.le, ←Real.rpow_add hx]
    congr 1 <;> norm_num
  calc
    _ ≤ C*x^(1/3 : ℝ) +
        C*(x^(65/32 : ℝ))^(1/3 : ℝ) / (1-x ^ ((1/3 : ℝ)*(65/32-1))) :=
      add_le_add le_rfl tail
    _ = nativeMovementRemainder C x := by
      rw [power]
      exact geometric_tail_identity C (x^(1/3 : ℝ))
        (x^((1/3 : ℝ)*(65/32-1))) denominator.ne'

/-- Prove the norm inequality once in a general space, before specializing
to the physical jet space and its dependent installation parameters. -/
private theorem movement_norm_step {V₀ : Type*} [SeminormedAddCommGroup V₀]
    {p q : V₀} {C x y : ℝ} (nonnegative : 0 ≤ C) (positive : 0 < x) (small : x < 1)
    (amplitude : y = x^(65/32 : ℝ))
    (cost : dist p q ≤ C*x^(1/3 : ℝ)) :
    ‖q‖ + nativeMovementRemainder C y ≤ ‖p‖ + nativeMovementRemainder C x := by
  have traveled : ‖q‖ ≤ ‖p‖ + C*x^(1/3 : ℝ) := by
    calc
      _ = dist (0 : V₀) q := (dist_zero_left q).symm
      _ ≤ dist 0 p + dist p q := dist_triangle _ _ _
      _ = ‖p‖ + dist p q := by rw [dist_zero_left]
      _ ≤ ‖p‖ + C*x^(1/3 : ℝ) := add_le_add le_rfl cost
  have remaining : C*x^(1/3 : ℝ) + nativeMovementRemainder C y ≤
      nativeMovementRemainder C x := by
    rw [amplitude]
    exact native_movement_remainder_step nonnegative positive small
  calc
    _ ≤ (‖p‖ + C*x^(1/3 : ℝ)) + nativeMovementRemainder C y :=
      add_le_add traveled le_rfl
    _ = ‖p‖ + (C*x^(1/3 : ℝ) + nativeMovementRemainder C y) := add_assoc _ _ _
    _ ≤ _ := add_le_add le_rfl remaining

private theorem movement_initial_norm {V₀ : Type*} [SeminormedAddCommGroup V₀]
    {x : V₀} (zero : x = 0) : ‖x‖ = 0 := by
  rw [zero,norm_zero]

/-- The exit induction only needs the paid scalar estimates.  In
particular an exit never asserts the next block's entrance predicate. -/
private theorem recorded_movement_reserve {S : Type*} {L : Type*} [PseudoMetricSpace L]
    (D : LocalCorrectionSystem S L) (record : ℕ → S → S → Prop) (start : S)
    (used : S → ℝ) (remaining : ℕ → S → ℝ) (enters : ℕ → S → Prop) (quota : ℕ → ℝ)
    (quota_nonneg : ∀ r, 0 ≤ quota r) (remaining_nonneg : ∀ r p, 0 ≤ remaining r p)
    (start_zero : used start = 0) (start_cap : enters 0 start)
    (fee : ∀ r p, enters r p → remaining r p ≤ quota r)
    (travel : ∀ r p q, D.raw r p q → used q + remaining r q ≤ used p + remaining r p)
    (entry : ∀ r p q, D.raw r p q → enters r p) :
    ∀ r p, D.Reached record start r p →
      used p ≤ ∑ k ∈ Finset.range (r+1), quota k ∧
      (enters r p → used p + remaining r p ≤ ∑ k ∈ Finset.range (r+1), quota k) := by
  intro r p reached
  induction reached with
  | initial =>
    have paid := fee 0 start start_cap
    constructor
    · simpa only [start_zero,Finset.sum_range_succ,Finset.range_zero,
        Finset.sum_empty,zero_add] using quota_nonneg 0
    · intro _
      simpa only [start_zero,Finset.sum_range_succ,Finset.range_zero,
        Finset.sum_empty,zero_add] using paid
  | @step r p q reached raw saved ih =>
    have full := (travel r p q raw).trans (ih.2 (entry r p q raw))
    exact ⟨(le_add_of_nonneg_right (remaining_nonneg r q)).trans full,fun _ ↦ full⟩
  | @exit r p q reached raw saved residual placement ih =>
    have full := (travel r p q raw).trans (ih.2 (entry r p q raw))
    have used_at : used q ≤ ∑ k ∈ Finset.range (r+1), quota k :=
      (le_add_of_nonneg_right (remaining_nonneg r q)).trans full
    constructor
    · rw [Finset.sum_range_succ]
      exact used_at.trans (le_add_of_nonneg_right (quota_nonneg (r+1)))
    · intro nextCap
      rw [Finset.sum_range_succ]
      exact add_le_add used_at (fee (r+1) q nextCap)

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {ι : Type v} [Fintype ι]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- Every finite recorded path uses the originally purchased velocity and
movement quotas.  The second clause intentionally retains the current cap:
the two scalar exit tests alone do not purchase a new block. -/
theorem native_reached_movement_reserve
    (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (grades : ∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r))
    (exponents : ∀ r, (B.block r).ε = blockExponent r/2048)
    (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s:ℝ) ≤ 1)
    (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation
      (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B.block r) (B.block (r+1)).grade
      (A.nativeCharts c s i) z)
    (g : Reference.Draft.Metric n M) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (σ : ℝ) (nonzero : σ ≠ 0)
    (analytic β : ℕ → ℝ) (positive : ∀ r, 0 < analytic r)
    (betaNonneg : ∀ r, 0 ≤ β r) (betaSmall : ∀ r, 2*β r ≤ blockExponent r/4096)
    (ρ : ℝ) (hρ : 0 < ρ) (start : State) (record : ℕ → State → State → Prop)
    (zero : start.low A c s = 0)
    (entrance : start.amplitude ≤ finiteExitCap A B analytic ρ hρ 0) :
    let cap := finiteExitCap A B analytic ρ hρ
    let D := finiteExitSystem A c s hs B.block g F σ β cap ρ
    ∀ r p, D.Reached record start r p →
      ‖p.low A c s‖ ≤ ∑ k ∈ Finset.range (r+1), movementQuota ρ k ∧
      (p.amplitude ≤ cap r →
        ‖p.low A c s‖ + nativeMovementRemainder (B.block r).velocityPrice p.amplitude ≤
          ∑ k ∈ Finset.range (r+1), movementQuota ρ k) := by
  intro cap D
  have allowance (r : ℕ) : cap r ≤ movementThreshold (B.block r).velocityPrice ρ hρ r := by
    change min _ (min (movementThreshold (B.block r).velocityPrice ρ hρ r) _) ≤ _
    exact (min_le_right _ _).trans (min_le_left _ _)
  have reserve (r : ℕ) (p : State) (fits : p.amplitude ≤ cap r) :
      nativeMovementRemainder (B.block r).velocityPrice p.amplitude ≤ movementQuota ρ r :=
    (movementThreshold_spec (B.block r).velocityPrice ρ hρ r).2.2
      p.amplitude p.positive (fits.trans (allowance r))
  have quota (r : ℕ) : 0 ≤ movementQuota ρ r := by
    unfold movementQuota
    positivity
  have move (r : ℕ) (p q : State) (raw : D.raw r p q) :
      ‖q.low A c s‖ + nativeMovementRemainder (B.block r).velocityPrice q.amplitude ≤
        ‖p.low A c s‖ + nativeMovementRemainder (B.block r).velocityPrice p.amplitude := by
    have edge : PhysicalFiniteStep A c s hs B.block g F σ β cap ρ r p q := raw
    have cost : dist (p.low A c s) (q.low A c s) ≤
        (B.block r).velocityPrice*p.amplitude^(1/3 : ℝ) :=
      (edge.priced smooth nonzero grades (exponents r) (betaNonneg r)
      (betaSmall r) (finiteExitCap_spec A B c s hs analytic positive ρ hρ r).2.2.1
      (observe r)).2.2.2.2
    exact movement_norm_step (V₀:=A.JetSpace c s 0 3 Y)
      (B.block r).velocityPrice.property p.positive p.small edge.amplitude cost
  exact recorded_movement_reserve D record start (fun p ↦ ‖p.low A c s‖)
    (fun r p ↦ nativeMovementRemainder (B.block r).velocityPrice p.amplitude)
    (fun r p ↦ p.amplitude ≤ cap r) (movementQuota ρ) quota
    (fun r p ↦ native_movement_remainder_nonneg (B.block r).velocityPrice.property p.positive p.small)
    (movement_initial_norm (V₀:=A.JetSpace c s 0 3 Y) zero) entrance reserve move
    (fun r p q raw ↦ (show PhysicalFiniteStep A c s hs B.block g F σ β cap ρ r p q from raw).entry)

/-- The displacement guard holds for every recorded reachable state,
including a state at an exit before the next amplitude cap has been tested. -/
theorem native_reached_low
    (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (grades : ∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r))
    (exponents : ∀ r, (B.block r).ε = blockExponent r/2048)
    (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s:ℝ) ≤ 1)
    (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation
      (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B.block r) (B.block (r+1)).grade
      (A.nativeCharts c s i) z)
    (g : Reference.Draft.Metric n M) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (σ : ℝ) (nonzero : σ ≠ 0)
    (analytic β : ℕ → ℝ) (positive : ∀ r, 0 < analytic r)
    (betaNonneg : ∀ r, 0 ≤ β r) (betaSmall : ∀ r, 2*β r ≤ blockExponent r/4096)
    (ρ : ℝ) (hρ : 0 < ρ) (start : State) (record : ℕ → State → State → Prop)
    (zero : start.low A c s = 0)
    (entrance : start.amplitude ≤ finiteExitCap A B analytic ρ hρ 0) :
    let cap := finiteExitCap A B analytic ρ hρ
    let D := finiteExitSystem A c s hs B.block g F σ β cap ρ
    ∀ r p, D.Reached record start r p → ‖p.low A c s‖ < ρ/4 := by
  intro cap D r p reached
  exact ((native_reached_movement_reserve A B grades exponents c s hs observe g F smooth
    σ nonzero analytic β positive betaNonneg betaSmall ρ hρ start record zero entrance
    r p reached).1).trans_lt (movementQuota_prefix_lt hρ (r+1))

#print axioms native_movement_remainder_nonneg
#print axioms native_movement_remainder_step
#print axioms native_reached_movement_reserve
#print axioms native_reached_low

end CriticalEmbedding.Endpoint
end
