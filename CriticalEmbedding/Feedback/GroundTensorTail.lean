import CriticalEmbedding.Feedback.GroundPacketEnvelope

/-! Uniform cutoff error for the stress tensor integrated against the
physical angular law. The reader, damping and coefficient bound are fixed
before the choice of angle set, angle measure and width. The power of the
previous band width is retained in every derivative of the error. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

namespace SpatialGaussianFamily
variable {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

section Read
variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

/-- Read the full Gram matrix at inverse radius ρ. At zero inverse
radius this is definitionally the uncut Gaussian tensor. -/
def growingTensorRead (T : (Fin n × Fin n → ℝ) →L[ℝ] B) (A : GrowingPrimaryMenu J P n)
    (ρ : ℝ) (p : P × X) : B :=
  T (fun i : Fin n × Fin n => expandingSlot A (nativeSlotBasis n i.1) (nativeSlotBasis n i.2) ρ p)

theorem growing_tensor_smooth (T : (Fin n × Fin n → ℝ) →L[ℝ] B) (A : GrowingPrimaryMenu J P n)
    (ρ : ℝ) :
    ContDiff ℝ ∞ (growingTensorRead T A ρ) :=
  T.contDiff.comp (contDiff_pi.mpr
    (fun i : Fin n × Fin n => expanding_slot_smooth A (nativeSlotBasis n i.1) (nativeSlotBasis n i.2) ρ))

theorem growing_tensor_tail (T : (Fin n × Fin n → ℝ) →L[ℝ] B) (A : GrowingPrimaryMenu J P n)
    (flat : ∀ y : X, ‖y‖ < 1 → A.cutoff y = 1) (m N : ℕ) :
    ∃ Q ≥ (0:ℝ), ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ p ∈ A.parameters, ∀ y : X, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (growingTensorRead T A ρ - gaussianTensorRead T A) (p,y)‖ ≤
        Q * (ρ^N * Real.exp (-(A.dampingFloor/2)*‖y‖^2)) := by
  let b := nativeSlotBasis n
  let col := fun i : Fin n × Fin n => (ContinuousLinearMap.id ℝ ℝ).smulRight (T (Pi.single i 1))
  choose C pos pay using fun i : Fin n × Fin n => expanding_slot_tail A flat (b i.1) (b i.2) m N
  refine ⟨∑ i, ‖col i‖*C i,Finset.sum_nonneg (fun i _ =>
    mul_nonneg (norm_nonneg (col i)) (pos i).le),?_⟩
  intro ρ hr p hp y k hk
  let F := fun i : Fin n × Fin n =>
    expandingSlot A (b i.1) (b i.2) ρ - A.fullSlot (b i.1) (b i.2)
  have smooth (i) : ContDiff ℝ ∞ (F i) :=
    (expanding_slot_smooth A _ _ ρ).sub (A.fullSlot_smooth _ _)
  have expand : growingTensorRead T A ρ - gaussianTensorRead T A =
      fun x => ∑ i, ((col i) ∘ F i) x := by
    funext x
    change T (fun i => expandingSlot A (b i.1) (b i.2) ρ x) -
      T (fun i => A.fullSlot (b i.1) (b i.2) x) = _
    rw [← map_sub]
    have eq := congrArg T (pi_eq_sum_univ' (fun i => F i x))
    simp only [map_sum,map_smul] at eq
    exact eq
  rw [expand,iteratedFDeriv_fun_sum_apply (fun i _ =>
    ((col i).contDiff.comp (smooth i)).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [(col i).iteratedFDeriv_comp_left (smooth i).contDiffAt (by simp)]
  have charged := mul_le_mul_of_nonneg_left (pay i ρ hr p hp y k hk) (norm_nonneg (col i))
  apply ((col i).norm_compContinuousMultilinearMap_le _).trans
  exact charged.trans_eq (by ring)

#print axioms growing_tensor_smooth
#print axioms growing_tensor_tail
end Read

/- Match the concrete norm and distance used in groundParameterMenu. -/
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev tailMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev tailMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev tailMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] tailMapNorm tailMapSeminorm tailMapSpace

private abbrev tailMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev tailMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := tailMapNorm A B
  infer_instance

attribute [local instance 2300] tailMapOpNorm tailMapTopology

private abbrev tailDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] tailDualSeminorm

private abbrev tailFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev tailFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] tailFormNorm tailFormSeminorm

private abbrev tailFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] tailFormSpace

/-- Price on the fixed parameter menu. No realized width, coefficient
map, degree of a signed history, or angular law occurs in this number. -/
def groundTailFee (T : (Fin n × Fin n → ℝ) →L[ℝ] B) (rate L : ℝ) (hc : 0 < rate) (m N : ℕ) : ℝ :=
  let A := groundParameterMenu n rate L hc
  (m.factorial:ℝ) * (growing_tensor_tail T A (groundParameterMenu_plateau rate L hc) m N).choose * L^m

theorem ground_tail_fee_nonneg (T : (Fin n × Fin n → ℝ) →L[ℝ] B) (rate L : ℝ) (hc : 0 < rate)
    (m N : ℕ) (nn : 0 ≤ L) : 0 ≤ groundTailFee T rate L hc m N :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (growing_tensor_tail T (groundParameterMenu n rate L hc)
    (groundParameterMenu_plateau rate L hc) m N).choose_spec.1) (pow_nonneg nn _)

theorem ground_tensor_tail {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : (Fin n × Fin n → ℝ) →L[ℝ] B) (rate L : ℝ) (hc : 0 < rate) (one : 1 ≤ L)
    (m N : ℕ) (v : Pos) (small : (v:ℝ) ≤ 1)
    (g : Z → GroundParameterSpace n) (sg : ContDiff ℝ ∞ g) (x : Z)
    (paid : ∀ j ≤ m, (v:ℝ)^j*‖iteratedFDeriv ℝ j g x‖ ≤ L)
    (floor : ∀ y : X, rate*‖y‖^2 ≤ (parameterMark (g x)).damping y y)
    (ρ : ℝ) (hr : ρ ∈ Ioc (0:ℝ) 1) (y : X) (k : ℕ) (hk : k ≤ m) :
    let A := groundParameterMenu n rate L hc
    (v:ℝ)^k * ‖iteratedFDeriv ℝ k (fun p : Z × X =>
      growingTensorRead T A ρ (g p.1,p.2) - gaussianTensorRead T A (g p.1,p.2)) (x,y)‖ ≤
        groundTailFee T rate L hc m N * (ρ^N * Real.exp (-(rate/2)*‖y‖^2)) := by
  intro A
  let purchase := growing_tensor_tail T A (groundParameterMenu_plateau rate L hc) m N
  have hit : g x ∈ A.parameters := by
    refine ⟨?_,Set.mem_iInter.mpr floor⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_trans _ (le_max_right 1 L)
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using paid 0 (Nat.zero_le _)
  let pull := fun p : Z × X => (g p.1,p.2)
  have sp : ContDiff ℝ ∞ pull := (sg.comp contDiff_fst).prodMk contDiff_snd
  have bound (j : ℕ) (hj : 1 ≤ j) (le : j ≤ k) :
      (v:ℝ)^j * ‖iteratedFDeriv ℝ j pull (x,y)‖ ≤ L := by
    have pos := pow_pos v.property j
    have unit : 1 ≤ L/(v:ℝ)^j := (one_le_div pos).mpr
      ((pow_le_one₀ v.property.le small).trans one)
    apply (le_div_iff₀' pos).mp
    exact append_offset_price g sg x y unit j hj ((le_div_iff₀' pos).mpr (paid j (le.trans hk)))
  have cost := ground_composite_jet (growingTensorRead T A ρ - gaussianTensorRead T A)
    pull (x,y) m k hk ((growing_tensor_smooth T A ρ).sub (gaussianTensorRead_smooth T A))
    sp v.property one (fun j hj => purchase.choose_spec.2 ρ hr (g x) hit y j (hj.trans hk)) bound
  apply cost.trans_eq
  change (m.factorial:ℝ)*(purchase.choose*(ρ^N*Real.exp (-(rate/2)*‖y‖^2)))*L^m =
    ((m.factorial:ℝ)*purchase.choose*L^m)*(ρ^N*Real.exp (-(rate/2)*‖y‖^2))
  ring

#print axioms ground_tail_fee_nonneg
#print axioms ground_tensor_tail

section Angular
variable {Θ P Z : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [CompleteSpace B]
local notation "Wide" => (P × Z) × X

/-- Commute the subtraction with the original angular integral before
pricing the jet. Estimating the two terms separately would lose ρ^N. -/
theorem weighted_angular_difference (μ : Measure Θ) [IsFiniteMeasure μ]
    (key : Θ → P) (ck : Continuous key) (f g : Wide → B)
    (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (z : Z) (y : X) (k : ℕ) {s C L : ℝ} (pos : 0 < s) (nn : 0 ≤ C)
    (mass : μ.real univ ≤ L)
    (paid : ∀ θ, s * ‖iteratedFDeriv ℝ k (f-g) ((key θ,z),y)‖ ≤ C) :
    s * ‖iteratedFDeriv ℝ k (angularIntegral μ key f - angularIntegral μ key g) (z,y)‖ ≤ C*L := by
  have sub : angularIntegral μ key f - angularIntegral μ key g = angularIntegral μ key (f-g) := by
    funext w
    have int (h : Wide → B) (sh : ContDiff ℝ ∞ h) :
        Integrable (fun θ => h ((key θ,w.1),w.2)) μ :=
      (sh.continuous.comp ((ck.prodMk continuous_const).prodMk continuous_const)).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
    exact (integral_sub (int f sf) (int g sg)).symm
  rw [sub]
  have bound := angularIntegral_jet_price μ key ck (f-g) (sf.sub sg) (z,y) k
    (ae_of_all _ fun θ => (le_inv_mul_iff₀ pos).mpr (paid θ))
  apply (mul_le_mul_of_nonneg_left bound pos.le).trans
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
  exact mul_le_mul_of_nonneg_left mass nn

/-- Joint spatial and width derivatives of the actual angular averages.
Only the upper bound on the mass enters the coefficient. In particular
the exponent N does not charge any extra angular derivatives. -/
theorem ground_angular_tail (T : (Fin n × Fin n → ℝ) →L[ℝ] B) (rate L : ℝ) (hc : 0 < rate) (one : 1 ≤ L)
    (m N : ℕ) (v : Pos) (small : (v:ℝ) ≤ 1)
    (μ : Measure Θ) [IsFiniteMeasure μ] (key : Θ → P) (ck : Continuous key)
    {mass : ℝ} (budget : μ.real univ ≤ mass)
    (g : P × Z → GroundParameterSpace n) (sg : ContDiff ℝ ∞ g) (z : Z)
    (paid : ∀ θ, ∀ j ≤ m, (v:ℝ)^j*‖iteratedFDeriv ℝ j g (key θ,z)‖ ≤ L)
    (floor : ∀ θ, ∀ y : X, rate*‖y‖^2 ≤ (parameterMark (g (key θ,z))).damping y y)
    (ρ : ℝ) (hr : ρ ∈ Ioc (0:ℝ) 1) (y : X) (k : ℕ) (hk : k ≤ m) :
    let A := groundParameterMenu n rate L hc
    let F : ℝ → Z × X → B := fun r => angularIntegral μ key
      (fun p : Wide => growingTensorRead T A r (g p.1,p.2))
    (v:ℝ)^k * ‖iteratedFDeriv ℝ k (F ρ - F 0) (z,y)‖ ≤
      (groundTailFee T rate L hc m N*mass) * (ρ^N * Real.exp (-(rate/2)*‖y‖^2)) := by
  intro A F
  have smooth (r : ℝ) : ContDiff ℝ ∞ (fun p : Wide => growingTensorRead T A r (g p.1,p.2)) :=
    (growing_tensor_smooth T A r).comp ((sg.comp contDiff_fst).prodMk contDiff_snd)
  have nn := ground_tail_fee_nonneg T rate L hc m N (zero_le_one.trans one)
  have charge : 0 ≤ groundTailFee T rate L hc m N * (ρ^N * Real.exp (-(rate/2)*‖y‖^2)) :=
    mul_nonneg nn (mul_nonneg (pow_nonneg hr.1.le _) (Real.exp_pos _).le)
  rw [mul_right_comm (groundTailFee T rate L hc m N) mass]
  exact weighted_angular_difference μ key ck _ _ (smooth ρ) (smooth 0) z y k
    (pow_pos v.property k) charge budget (fun θ =>
      ground_tensor_tail T rate L hc one m N v small g sg (key θ,z) (paid θ) (floor θ) ρ hr y k hk)

#print axioms weighted_angular_difference
#print axioms ground_angular_tail

end Angular
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
