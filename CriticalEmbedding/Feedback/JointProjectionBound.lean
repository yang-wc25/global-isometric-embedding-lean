import CriticalEmbedding.Feedback.JointHessian
import CriticalEmbedding.Feedback.RollProfiles

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore
section QuarterGauge
section SupportPrice

/-- A strict failure is witnessed by an actual differentiated scalar
projection in the interior of the chosen body. Neither direction can be
zero, and an observation at the center must be of order at least two. -/
def RegisteredJointExcess {site : Site} (A : FixedGaussianMaterial site)
    (m : ℕ) (δ : Pos) (C ε : ℝ) : Prop :=
  ∃ x ∈ interior A.body,
    ε < min C ((max (dist x A.center) (δ:ℝ))^2 * registeredJointCurvature A m δ) ∧
    ∃ u v : X, u ≠ 0 ∧ v ≠ 0 ∧ ∃ k ≤ m, (x = A.center → 2 ≤ k) ∧
      ε*(‖u‖*‖v‖) < (δ:ℝ)^k * ‖iteratedFDeriv ℝ k
        (A.spatialSite.sourceProjection site.reference site.σ u v) x‖

theorem registered_joint_test {site : Site} (A : FixedGaussianMaterial site)
    (m : ℕ) (δ : Pos) (C ε : ℝ) (nn : 0 ≤ ε)
    (core : ∀ u v : X, ForcingJet 1 δ A.chart.target {A.center}
      (A.spatialSite.sourceProjection site.reference site.σ u v) 0)
    (paid : ∀ x ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {x}
      (A.spatialSite.sourceProjection site.reference site.σ u v)
      (min C ((max (dist x A.center) (δ:ℝ))^2 * registeredJointCurvature A m δ) * (‖u‖*‖v‖)))
    (no : ¬ RegisteredJointExcess A m δ C ε) :
    ∀ x ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {x}
      (A.spatialSite.sourceProjection site.reference site.σ u v) (ε*(‖u‖*‖v‖)) := by
  intro x hx u v
  have slot := paid x hx u v
  have ok := mul_nonneg nn (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  by_cases hi : x ∈ interior A.body
  · refine ⟨slot.smooth,slot.budget.1,ok,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    by_contra! bad
    have strict := bad.trans_le (slot.budget.2.2 k hk x (mem_singleton x))
    have nu : u ≠ 0 := by
      intro h
      simp [h] at strict
    have nv : v ≠ 0 := by
      intro h
      simp [h] at strict
    have costly : ε < min C ((max (dist x A.center) (δ:ℝ))^2 * registeredJointCurvature A m δ) :=
      lt_of_not_ge fun h => strict.not_ge
        (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg u) (norm_nonneg v)))
    refine no ⟨x,hi,costly,u,v,nu,nv,k,hk,?_,bad⟩
    intro atCenter
    by_contra! low
    rw [atCenter] at bad
    exact bad.not_ge (((core u v).budget.2.2 k (by omega) A.center (mem_singleton _)).trans ok)
  exact (registered_joint_boundary A x (A.target hx) hi m δ u v).increase ok

#print axioms registered_joint_test

/-- A finite difference in one direction. The radius is measured in
units of the oscillation length. This estimate is global so a segment
may cross the boundary of the support. -/
private theorem registered_projection_first {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (sm : ContDiff ℝ ∞ f) (δ : Pos) {t : ℝ} (tp : 0 < t)
    {L U : ℝ} (low : ∀ x, ‖f x‖ ≤ L)
    (high : ∀ x, (δ:ℝ)^2 * ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ U) (x : X) :
    (δ:ℝ) * ‖fderiv ℝ f x‖ ≤ 2*L/t + t*U := by
  have dp := δ.property
  have ln := (norm_nonneg _).trans (low x)
  have un := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (high x)
  let r := (δ:ℝ)*t
  let K := U/(δ:ℝ)^2
  have rp : 0 < r := mul_pos dp tp
  have kp : 0 ≤ K := div_nonneg un (sq_nonneg _)
  let A := fderiv ℝ f x
  let g := fun y => f y - A (y-x)
  have gd (y : X) : HasFDerivAt g (fderiv ℝ f y - A) y := by
    have linear : HasFDerivAt (fun z => A (z-x)) A y := by
      simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using
        A.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
    exact ((sm.differentiable (by simp) y).hasFDerivAt).sub linear
  have one (y : X) (_ : y ∈ Metric.closedBall x r) :
      ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K :=
    (le_div_iff₀ (sq_pos_of_pos dp)).mpr ((mul_comm _ _).trans_le (high y))
  have center : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self rp.le
  have two (y : X) (hy : y ∈ Metric.closedBall x r) : ‖fderiv ℝ g y‖ ≤ K*r := by
    rw [(gd y).fderiv]
    have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (sm.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z) one center hy
    have len := Metric.mem_closedBall.mp hy
    rw [dist_eq_norm] at len
    exact h.trans (mul_le_mul_of_nonneg_left len kp)
  have val (y : X) (hy : y ∈ Metric.closedBall x r) : ‖A (y-x)‖ ≤ 2*L+K*r*r := by
    have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (gd z).differentiableAt) two center hy
    have len := Metric.mem_closedBall.mp hy
    rw [dist_eq_norm] at len
    have b := h.trans (mul_le_mul_of_nonneg_left len (mul_nonneg kp rp.le))
    have eq : A (y-x) = (f y-f x) - (g y-g x) := by
      simp only [g,sub_self,map_zero,sub_zero]
      abel
    rw [eq,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (low y) (low x))) b)
  have bound : ‖A‖ ≤ (2*L+K*r*r)/r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    by_cases hu : u = 0
    · simp [hu]
    have up := norm_pos_iff.mpr hu
    let a := r/‖u‖
    have ap : 0 < a := div_pos rp up
    have hit : x + a • u ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ap.le]
      exact (div_mul_cancel₀ _ up.ne').le
    have h := val _ hit
    rw [add_sub_cancel_left,map_smul,norm_smul,Real.norm_of_nonneg ap.le] at h
    apply le_of_mul_le_mul_left _ ap
    exact h.trans_eq (by dsimp only [a]; field_simp [up.ne',rp.ne'] <;> ring)
  refine (mul_le_mul_of_nonneg_left bound dp.le).trans_eq ?_
  dsimp only [K,r]
  field_simp [dp.ne',tp.ne'] <;> ring

private theorem registered_projection_middle {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (sm : ContDiff ℝ ∞ f) (δ : Pos) {t : ℝ} (tp : 0 < t)
    (k : ℕ) {L U : ℝ}
    (low : ∀ x, (δ:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ ≤ L)
    (high : ∀ x, (δ:ℝ)^(k+2) * ‖iteratedFDeriv ℝ (k+2) f x‖ ≤ U)
    (x : X) :
    (δ:ℝ)^(k+1) * ‖iteratedFDeriv ℝ (k+1) f x‖ ≤ 2*L/t+t*U := by
  have dp := δ.property
  induction k generalizing V L U with
  | zero =>
    rw [zero_add,pow_one,norm_iteratedFDeriv_one]
    refine registered_projection_first f sm δ tp ?_ ?_ x
    · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using low
    intro y
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact high y
  | succ k ih =>
    have lo (y : X) : (δ:ℝ)^k * ‖iteratedFDeriv ℝ k (fderiv ℝ f) y‖ ≤ L/(δ:ℝ) := by
      rw [norm_iteratedFDeriv_fderiv,le_div_iff₀ dp,mul_right_comm,← pow_succ]
      exact low y
    have hi (y : X) : (δ:ℝ)^(k+2) * ‖iteratedFDeriv ℝ (k+2) (fderiv ℝ f) y‖ ≤ U/(δ:ℝ) := by
      rw [norm_iteratedFDeriv_fderiv,le_div_iff₀ dp,mul_right_comm,← pow_succ]
      exact high y
    have h := ih (fderiv ℝ f) (sm.fderiv_right (m:=∞) (by simp)) lo hi
    rw [norm_iteratedFDeriv_fderiv] at h
    rw [pow_succ,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h dp.le).trans_eq
      (by field_simp [dp.ne',tp.ne'] <;> ring)

/-- Separate thresholds for the actual derivative orders. A bound at
orders zero and J suffices, with only finiteness of the intermediate
width-weighted derivatives used in the iteration. -/
theorem registered_projection_interpolation {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (sm : ContDiff ℝ ∞ f) (δ : Pos) (J : ℕ)
    (b : ℕ → ℝ) (positive : 0 < b 0) (mono : Monotone b)
    (ratio : ∀ k, k+2 ≤ J → ∃ t > (0:ℝ), 2*b k/t + t*b (k+2) ≤ b (k+1)/2)
    (low : ∀ x, ‖f x‖ ≤ b 0)
    (high : ∀ j ≤ J, ∀ x, (δ:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖ ≤ b J) :
    ∀ j ≤ J, ∀ x, (δ:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖ ≤ b j := by
  let P := b J/b 0
  have bp (k : ℕ) : 0 < b k := positive.trans_le (mono (Nat.zero_le _))
  have pn : 0 ≤ P := (div_pos (bp _) positive).le
  have iter (l : ℕ) : ∀ j ≤ J, ∀ x,
      (δ:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖ ≤ (1+(1/2:ℝ)^l*P)*b j := by
    induction l with
    | zero =>
      intro j hj x
      refine (high j hj x).trans ?_
      rw [pow_zero,one_mul]
      exact (show b J = P*b 0 from (div_mul_cancel₀ _ positive.ne').symm).trans_le
        (mul_le_mul (le_add_of_nonneg_left zero_le_one) (mono (Nat.zero_le j))
          positive.le (add_nonneg zero_le_one pn))
    | succ l ih =>
      intro j hj x
      have keep : 1 ≤ 1+(1/2:ℝ)^(l+1)*P := le_add_of_nonneg_right (by positivity)
      by_cases last : j = J
      · subst j
        exact (high J le_rfl x).trans (le_mul_of_one_le_left (bp J).le keep)
      cases j with
      | zero =>
        rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
        exact (low x).trans (le_mul_of_one_le_left positive.le keep)
      | succ k =>
        have fit : k+2 ≤ J := by omega
        obtain ⟨t,tp,cut⟩ := ratio k fit
        have step := registered_projection_middle f sm δ tp k (ih k (by omega)) (ih (k+2) fit) x
        let Q := 1+(1/2:ℝ)^l*P
        have qp : 0 ≤ Q := by unfold Q; positivity
        refine step.trans ?_
        calc
          _ = Q*(2*b k/t + t*b (k+2)) := by dsimp only [Q]; ring
          _ ≤ Q*(b (k+1)/2) := mul_le_mul_of_nonneg_left cut qp
          _ ≤ _ := by
            have h := bp (k+1)
            dsimp only [Q]
            rw [pow_succ]
            linarith only [h]
  intro j hj x
  have tends : Tendsto (fun l : ℕ => (1+(1/2:ℝ)^l*P)*b j) atTop (𝓝 (b j)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)
    have c : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [zero_mul,add_zero,one_mul] using (c.add (h.mul_const P)).mul_const (b j)
  exact ge_of_tendsto tends (.of_forall (fun l => iter l j hj x))

#print axioms registered_projection_interpolation

/-- Increase every order by a factor at least λ. Adjacent factors
differ by 32, independently of the physical width. -/
def registeredProjectionBudget (J : ℕ) (λ₀ b₀ : ℝ) : ℕ → ℝ
  | 0 => b₀
  | k+1 => registeredProjectionBudget J λ₀ b₀ k * (λ₀*32^(J-(k+1)))

theorem registered_projection_budget (J : ℕ) {λ₀ b₀ : ℝ} (large : 1 ≤ λ₀) (pos : 0 < b₀) :
    let b := registeredProjectionBudget J λ₀ b₀
    Monotone b ∧
    ∀ k, k+2 ≤ J → ∃ t > (0:ℝ), 2*b k/t + t*b (k+2) ≤ b (k+1)/2 := by
  intro b
  have lp := zero_lt_one.trans_le large
  have step (k : ℕ) : b (k+1) = b k * (λ₀*32^(J-(k+1))) := rfl
  have bp (k : ℕ) : 0 < b k := by
    induction k with
    | zero => exact pos
    | succ k ih => rw [step]; positivity
  constructor
  · apply monotone_nat_of_le_succ
    intro k
    rw [step]
    exact le_mul_of_one_le_right (bp k).le
      (large.trans (le_mul_of_one_le_right lp.le (one_le_pow₀ (by norm_num))))
  intro k hk
  let r := λ₀*32^(J-(k+2))
  have rp : 0 < r := by unfold r; positivity
  have scale : b (k+1) = b k * (r*32) := by
    rw [step,show J-(k+1) = J-(k+2)+1 by omega,pow_succ]
    dsimp only [r]
    ring
  refine ⟨1/(4*r),by positivity,?_⟩
  rw [step (k+1),scale]
  change 2*b k/(1/(4*r)) + 1/(4*r)*(b k*(r*32)*r) ≤ b k*(r*32)/2
  exact le_of_eq (by field_simp [rp.ne'] <;> ring)

set_option maxHeartbeats 10000000 in
/-- A higher-order excess forces an actual value excess somewhere on the
same body, in the same two directions. No extension of the comparison
map beyond the chart is used. -/
theorem registered_joint_excess_value {site : Site} (T : FixedGaussianMaterial site)
    {m J : ℕ} (grade : m ≤ J) (δ : Pos) {C ε P λ₀ b₀ : ℝ}
    (large : 1 ≤ λ₀) (pos : 0 < b₀)
    (direct : ForcingJet J δ T.chart.target T.body (registeredJointForm T) P)
    (top : P ≤ registeredProjectionBudget J λ₀ b₀ J)
    (cost : registeredProjectionBudget J λ₀ b₀ m ≤ ε)
    (bad : RegisteredJointExcess T m δ C ε) :
    ∃ x ∈ interior T.body, ∃ u v : X, u ≠ 0 ∧ v ≠ 0 ∧
      b₀ * (‖u‖*‖v‖) < |registeredJointForm T x u v| := by
  obtain ⟨y,hy,_,u,v,hu,hv,k,hk,_,excess⟩ := bad
  let W := ‖u‖*‖v‖
  let b := registeredProjectionBudget J λ₀ b₀
  let f := fun x => registeredJointForm T x u v
  have wp : 0 < W := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  obtain ⟨mono,cut⟩ := registered_projection_budget J large pos
  obtain ⟨sm,off,read⟩ := registered_joint_form_data T
  have smooth : ContDiff ℝ ∞ f := (sm.clm_apply contDiff_const).clm_apply contDiff_const
  have coeff := ForcingJet.bilinear_component T.chart.open_target T.target direct u v
  have high (j : ℕ) (hj : j ≤ J) (x : X) :
      (δ:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖ ≤ b J * W := by
    by_cases hx : x ∈ T.body
    · exact (coeff.budget.2.2 j hj x hx).trans (mul_le_mul_of_nonneg_right top wp.le)
    have dead : f =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [off x hx] with z hz
      simp [f,hz]
    rw [(dead.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact mul_nonneg (direct.budget.2.1.trans top) wp.le
  have find : ∃ x, b₀ * W < ‖f x‖ := by
    by_contra! tiny
    have rule (i : ℕ) (hi : i+2 ≤ J) :
        ∃ t > (0:ℝ), 2*(b i*W)/t + t*(b (i+2)*W) ≤ b (i+1)*W/2 := by
      obtain ⟨t,tp,h⟩ := cut i hi
      refine ⟨t,tp,?_⟩
      calc
        _ = (2*b i/t + t*b (i+2))*W := by ring
        _ ≤ b (i+1)/2*W := mul_le_mul_of_nonneg_right h wp.le
        _ = _ := by ring
    have jet := registered_projection_interpolation f smooth δ J (fun j => b j*W)
      (mul_pos pos wp) (fun _ _ h => mul_le_mul_of_nonneg_right (mono h) wp.le) rule tiny high
    have germ : T.spatialSite.sourceProjection site.reference site.σ u v =ᶠ[𝓝 y] f :=
      (read u v).eventuallyEq_of_mem (T.chart.open_target.mem_nhds (T.target (interior_subset hy)))
    rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds] at excess
    exact excess.not_ge ((jet k (hk.trans grade) y).trans
      (mul_le_mul_of_nonneg_right ((mono hk).trans cost) wp.le))
  obtain ⟨x,strict⟩ := find
  have nz : f x ≠ 0 := norm_pos_iff.mp ((mul_pos pos wp).trans strict)
  have live : x ∈ T.body := by
    by_contra dead
    exact nz (by simp [f,(off x dead).eq_of_nhds])
  have inside : x ∈ interior T.body := by
    by_contra edge
    have null := (registered_joint_boundary T x (T.target live) edge 0 δ u v).budget.2.2
      0 le_rfl x (mem_singleton x)
    have zero : T.spatialSite.sourceProjection site.reference site.σ u v x = 0 := by
      simpa [norm_iteratedFDeriv_zero] using null
    exact nz (((read u v) (T.target live)).symm.trans zero)
  exact ⟨x,inside,u,v,hu,hv,by simpa only [Real.norm_eq_abs] using strict⟩

#print axioms registered_projection_budget
#print axioms registered_joint_excess_value

theorem registered_projection_budget_bounds (J : ℕ) {λ₀ b₀ : ℝ}
    (lp : 0 < λ₀) (bp : 0 < b₀) (j : ℕ) :
    let b := registeredProjectionBudget J λ₀ b₀
    b₀*λ₀^j ≤ b j ∧ b j ≤ b₀*(λ₀*32^J)^j := by
  intro b
  induction j with
  | zero => simp [b,registeredProjectionBudget]
  | succ k ih =>
    have step : b (k+1) = b k * (λ₀*32^(J-(k+1))) := rfl
    have nonneg : 0 ≤ b k := (mul_nonneg bp.le (pow_nonneg lp.le _)).trans ih.1
    rw [step,pow_succ,pow_succ,← mul_assoc,← mul_assoc b₀]
    exact ⟨mul_le_mul ih.1 (le_mul_of_one_le_right lp.le (one_le_pow₀ (by norm_num))) lp.le nonneg,
      mul_le_mul ih.2 (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) (Nat.sub_le _ _)) lp.le)
        (by positivity) (by positivity)⟩

/-- Fourteen powers of s/w per derivative suffice for the retained
fourth depth. The high-order receipt is on the original projection at
δ, with no change to the frequency or the spatial grid. -/
theorem registered_projection_fourth_scale (n stage m : ℕ)
    {a s w P err : ℝ} (ha : 0 < a) (small : a ≤ 1)
    (scale : s/w = a^fourthExitSlope stage) (pn : 0 ≤ P) (ep : 0 < err) :
    let q := nativeGridFeedbackDepth n stage - 520 + 1
    let J := m+q
    let d := (s/w)^14
    let λ₀ := d⁻¹
    let b₀ := (a^(2:ℝ)*err)/(λ₀*32^J)^m
    P*(32^J)^m*a^(1/10:ℝ) ≤ err →
    1 ≤ λ₀ ∧ 0 < b₀ ∧ P ≤ registeredProjectionBudget J λ₀ b₀ J ∧
      registeredProjectionBudget J λ₀ b₀ m ≤ a^(2:ℝ)*err := by
  intro q J d λ₀ b₀ cheap
  have dp : 0 < d := by dsimp only [d]; rw [scale]; exact pow_pos (Real.rpow_pos_of_pos ha _) _
  have short : d ≤ 1 := by
    dsimp only [d]
    rw [scale]
    exact pow_le_one₀ (Real.rpow_nonneg ha.le _)
      (Real.rpow_le_one ha.le small (fourthExitSlope_spec stage).1.le)
  have lp : 0 < λ₀ := inv_pos.mpr dp
  have bp : 0 < b₀ := div_pos (mul_pos (Real.rpow_pos_of_pos ha _) ep)
    (pow_pos (mul_pos lp (by positivity)) _)
  have depth : (2:ℝ)+1/10 ≤ fourthExitSlope stage*14*(q:ℝ) := by
    have count : (1/8:ℝ) + 3*blockExponent stage + blockExponent stage/32 + 1/40 <
        (q:ℝ)*fourthExitSlope stage := (fourthExitSlope_order n stage m).2
    linarith only [count,blockExponent_pos stage]
  have decay : d^q ≤ a^(2:ℝ)*a^(1/10:ℝ) := by
    dsimp only [d]
    rw [scale,← Real.rpow_natCast (a^fourthExitSlope stage) 14,← Real.rpow_mul ha.le,
      ← Real.rpow_natCast,← Real.rpow_mul ha.le,← Real.rpow_add ha]
    apply Real.rpow_le_rpow_of_exponent_ge ha small
    simpa only [Nat.cast_ofNat] using depth
  have main : P*(32^J)^m*d^q ≤ a^(2:ℝ)*err := by
    refine (mul_le_mul_of_nonneg_left decay (by positivity : 0 ≤ P*(32^J)^m)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left cheap (Real.rpow_nonneg ha.le _)
  refine ⟨(one_le_inv₀ dp).mpr short,bp,?_,?_⟩
  · refine le_trans ?_ (registered_projection_budget_bounds J lp bp J).1
    have cap : P*(32^J)^m ≤ (a^(2:ℝ)*err)*λ₀^q := by
      rw [show λ₀ = d⁻¹ from rfl,inv_pow,← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos dp q)).mpr main
    dsimp only [b₀]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (λ₀*32^J)^m),mul_pow,
      show λ₀^J = λ₀^m*λ₀^q from pow_add _ _ _]
    calc
      _ = P*(32^J)^m*λ₀^m := by ring
      _ ≤ (a^(2:ℝ)*err)*λ₀^q*λ₀^m := mul_le_mul_of_nonneg_right cap (pow_nonneg lp.le _)
      _ = _ := by ring
  · exact (registered_projection_budget_bounds J lp bp m).2.trans_eq
      (div_mul_cancel₀ _ (by positivity : (λ₀*32^J)^m ≠ 0))

#print axioms registered_projection_budget_bounds
#print axioms registered_projection_fourth_scale

/-- The numerical entry bound is chosen independently of the actual
material and amplitude. -/
theorem exists_registered_projection_fourth_scale (n stage m : ℕ)
    (P err : ℝ) (pn : 0 ≤ P) (ep : 0 < err) :
    let J := m+(nativeGridFeedbackDepth n stage-520+1)
    ∃ threshold > (0:ℝ), ∀ a > (0:ℝ), a ≤ threshold → a ≤ 1 →
    ∀ s w : ℝ, s/w = a^fourthExitSlope stage →
    let λ₀ := ((s/w)^14)⁻¹
    let b₀ := (a^(2:ℝ)*err)/(λ₀*32^J)^m
    1 ≤ λ₀ ∧ 0 < b₀ ∧ P ≤ registeredProjectionBudget J λ₀ b₀ J ∧
      registeredProjectionBudget J λ₀ b₀ m ≤ a^(2:ℝ)*err := by
  intro J
  let C := P*(32^J)^m
  have cn : 0 ≤ C := by unfold C; positivity
  have cut := fixedSourceThreshold_spec cn (by norm_num : (0:ℝ)<1/10) ep
  refine ⟨fixedSourceThreshold C (1/10) err,cut.1,?_⟩
  intro a ha entry small s w ratio
  apply registered_projection_fourth_scale n stage m ha small ratio pn ep
  have paid := cut.2.2 a 1 ha entry one_pos le_rfl 1 le_rfl C cn le_rfl
  simpa only [C,one_mul,mul_one,pow_one,mul_comm] using paid

#print axioms exists_registered_projection_fourth_scale

/-- A fallback for any positive quote, even outside the uniform
small-amplitude interval. It uses the original high-order price once. -/
theorem registered_projection_any_scale {m J : ℕ} (higher : m < J)
    {P ε : ℝ} (ep : 0 < ε) :
    let λ₀ := (max 1 (P*(32^J)^m/ε))^(((J-m:ℕ):ℝ)⁻¹)
    let b₀ := ε/(λ₀*32^J)^m
    1 ≤ λ₀ ∧ 0 < b₀ ∧ P ≤ registeredProjectionBudget J λ₀ b₀ J ∧
      registeredProjectionBudget J λ₀ b₀ m ≤ ε := by
  intro λ₀ b₀
  let cap := max 1 (P*(32^J)^m/ε)
  have large : 1 ≤ cap := le_max_left _ _
  have one : 1 ≤ λ₀ := Real.one_le_rpow large (by positivity)
  have lp := zero_lt_one.trans_le one
  have bp : 0 < b₀ := div_pos ep (pow_pos (mul_pos lp (by positivity)) _)
  refine ⟨one,bp,?_,?_⟩
  · have power : λ₀^(J-m) = cap := Real.rpow_inv_natCast_pow
      (zero_le_one.trans large) (by omega)
    have paid : P*(32^J)^m ≤ ε*λ₀^(J-m) := by
      rw [power,mul_comm ε]
      exact (div_le_iff₀ ep).mp (le_max_right _ _)
    refine le_trans ?_ (registered_projection_budget_bounds J lp bp J).1
    have split : λ₀^J = λ₀^m*λ₀^(J-m) := by rw [← pow_add,Nat.add_sub_of_le higher.le]
    dsimp only [b₀]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (λ₀*32^J)^m),mul_pow,split]
    calc
      _ = P*(32^J)^m*λ₀^m := by ring
      _ ≤ ε*λ₀^(J-m)*λ₀^m := mul_le_mul_of_nonneg_right paid (pow_nonneg lp.le _)
      _ = _ := by ring
  · exact (registered_projection_budget_bounds J lp bp m).2.trans_eq
      (div_mul_cancel₀ _ (by positivity : (λ₀*32^J)^m ≠ 0))

#print axioms registered_projection_any_scale

/-- The zero quote is included. The required strict excess is at order
zero and on the actual interior, with no extra smallness condition. -/
theorem registered_joint_excess_order_zero {site : Site} (T : FixedGaussianMaterial site)
    {m J : ℕ} (higher : m < J) (δ : Pos) {C ε P : ℝ} (nn : 0 ≤ ε)
    (direct : ForcingJet J δ T.chart.target T.body (registeredJointForm T) P)
    (bad : RegisteredJointExcess T m δ C ε) :
    let λ₀ := (max 1 (P*(32^J)^m/ε))^(((J-m:ℕ):ℝ)⁻¹)
    let b₀ := ε/(λ₀*32^J)^m
    ∃ x ∈ interior T.body, ∃ u v : X, u ≠ 0 ∧ v ≠ 0 ∧
      b₀ * (‖u‖*‖v‖) < |registeredJointForm T x u v| := by
  rcases nn.eq_or_lt with eq|pos
  · subst ε
    intro λ₀ b₀
    obtain ⟨x,hx,_,u,v,hu,hv,k,hk,_,bad⟩ := bad
    by_contra no
    have null : T.spatialSite.sourceProjection site.reference site.σ u v =ᶠ[𝓝 x]
        (fun _ => (0:ℝ)) := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      rw [(registered_joint_form_data T).2.2 u v (T.target (interior_subset hy))]
      have low : |registeredJointForm T y u v| ≤ b₀ * (‖u‖*‖v‖) :=
        le_of_not_gt (fun h => no ⟨y,hy,u,v,hu,hv,h⟩)
      simpa [b₀] using low
    rw [(null.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,
      norm_zero,mul_zero,zero_mul] at bad
    exact lt_irrefl _ bad
  obtain ⟨one,bp,top,cost⟩ := registered_projection_any_scale (P:=P) higher pos
  exact registered_joint_excess_value T higher.le δ one bp direct top cost bad

#print axioms registered_joint_excess_order_zero

/-- A symmetric bilinear excess has a single unit direction at the
same point and the same threshold. Polarize after rescaling the two
directions to equal norms. -/
theorem registered_projection_diagonal (A : ChartForm X)
    (symm : ∀ u v : X, A u v = A v u) {b : ℝ} (u v : X)
    (hu : u ≠ 0) (hv : v ≠ 0) (bad : b * (‖u‖*‖v‖) < |A u v|) :
    ∃ w : X, ‖w‖ = 1 ∧ b < |A w w| := by
  by_contra! bound
  have diagonal (x : X) : |A x x| ≤ b*‖x‖^2 := by
    by_cases h : x = 0
    · simp [h]
    have hp := norm_pos_iff.mpr h
    let y := ‖x‖⁻¹ • x
    have unit : ‖y‖ = 1 := by
      dsimp only [y]
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
        inv_mul_cancel₀ hp.ne']
    have scale : ‖x‖ • y = x := by simp only [y,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
    calc
      _ = |A (‖x‖ • y) (‖x‖ • y)| := by rw [scale]
      _ = |A y y| * ‖x‖^2 := by
        simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hp]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (bound y unit) (sq_nonneg _)
  let t := ‖u‖/‖v‖
  have up := norm_pos_iff.mpr hu
  have vp := norm_pos_iff.mpr hv
  have tp := div_pos up vp
  let y := t • v
  have length : ‖y‖ = ‖u‖ := by
    dsimp only [y]
    rw [norm_smul,Real.norm_of_nonneg tp.le]
    exact div_mul_cancel₀ _ vp.ne'
  have strict : b * ‖u‖^2 < |A u y| := by
    dsimp only [y]
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos tp]
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left bad tp)
    dsimp only [t]
    field_simp [vp.ne'] <;> ring
  have pol : 4*A u y = A (u+y) (u+y) - A (u-y) (u-y) := by
    simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,symm y u]
    ring
  have total : 4*|A u y| ≤ 4*(b*‖u‖^2) := by
    calc
      _ = |4*A u y| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      _ ≤ |A (u+y) (u+y)| + |A (u-y) (u-y)| := by
        rw [pol]
        simpa only [Real.norm_eq_abs] using norm_sub_le (A (u+y) (u+y)) (A (u-y) (u-y))
      _ ≤ b * ‖u+y‖^2 + b * ‖u-y‖^2 := add_le_add (diagonal _) (diagonal _)
      _ = _ := by rw [norm_add_sq_real,norm_sub_sq_real,length]; ring
  linarith only [strict,total]

/-- The effective finite-difference threshold for the original J-jet.
The root is taken only over the surplus orders. -/
def registeredProjectionLevel (m J : ℕ) (P ε : ℝ) : ℝ :=
  let λ₀ := (max 1 (P*(32^J)^m/ε))^(((J-m:ℕ):ℝ)⁻¹)
  ε/(λ₀*32^J)^m

def RegisteredProjectionWitness {site : Site} (A : FixedGaussianMaterial site)
    (b : ℝ) : Prop :=
  let F := site.reference ∘ (A.chart.symm : X → M)
  ∃ x ∈ interior A.body, x ≠ A.center ∧ ∃ w : X, ‖w‖ = 1 ∧
    b < |2 * site.σ⁻¹ * inner ℝ (fderiv ℝ F x w) (fderiv ℝ A.nativeReal x w)|

theorem registered_projection_witness {site : Site} (A : FixedGaussianMaterial site)
    {m J : ℕ} (higher : m < J) (δ : Pos) {C ε P : ℝ} (nn : 0 ≤ ε)
    (direct : ForcingJet J δ A.chart.target A.body (registeredJointForm A) P)
    (central : ∀ u v : X, ForcingJet 1 δ A.chart.target {A.center}
      (A.spatialSite.sourceProjection site.reference site.σ u v) 0)
    (bad : RegisteredJointExcess A m δ C ε) :
    RegisteredProjectionWitness A (registeredProjectionLevel m J P ε) := by
  let b := registeredProjectionLevel m J P ε
  have bp : 0 ≤ b := by
    have lp := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left (1:ℝ)
      (P*(32^J)^m/ε))) (((J-m:ℕ):ℝ)⁻¹)
    exact div_nonneg nn (pow_nonneg (mul_nonneg lp.le (by positivity)) _)
  obtain ⟨x,hx,u,v,hu,hv,strict⟩ := registered_joint_excess_order_zero A higher δ nn direct bad
  have symm (p q : X) : registeredJointForm A x p q = registeredJointForm A x q p := by
    let F := site.reference ∘ (A.chart.symm : X → M)
    change site.σ⁻¹ * (inner ℝ (fderiv ℝ F x p) (fderiv ℝ A.nativeReal x q) +
      inner ℝ (fderiv ℝ F x q) (fderiv ℝ A.nativeReal x p)) =
      site.σ⁻¹ * (inner ℝ (fderiv ℝ F x q) (fderiv ℝ A.nativeReal x p) +
      inner ℝ (fderiv ℝ F x p) (fderiv ℝ A.nativeReal x q))
    rw [add_comm]
  obtain ⟨w,unit,big⟩ := registered_projection_diagonal (registeredJointForm A x) symm
    (b:=b) u v hu hv strict
  refine ⟨x,hx,?_,w,unit,?_⟩
  · intro eq
    have cv := (central w w).budget.2.2 0 (Nat.zero_le _) x (mem_singleton_iff.mpr eq)
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero] at cv
    rw [(registered_joint_form_data A).2.2 w w (A.target (interior_subset hx))] at cv
    exact (bp.trans_lt big).not_ge (by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,
      Real.norm_eq_abs] using cv)
  let F := site.reference ∘ (A.chart.symm : X → M)
  let z := inner ℝ (fderiv ℝ F x w) (fderiv ℝ A.nativeReal x w)
  change b < |site.σ⁻¹ * (z+z)| at big
  exact big.trans_eq (congrArg abs (show site.σ⁻¹*(z+z) = 2*site.σ⁻¹*z by ring))

#print axioms registered_projection_diagonal
#print axioms registered_projection_witness

set_option maxHeartbeats 9000000 in
/-- Reuse the actual failed-state comparison through the full paid grade.
Only the order of the velocity estimate is raised, at the same δ. -/
theorem RegisteredFailedStage.radial_projection_full
    {weightL α : ℝ}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (T₀ : SymmetricTensorSection (I:=IM) (M:=M)) :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let N := quarticFeedbackOrder m (nativeGridFeedbackDepth n stage)
    let J := m + (nativeGridFeedbackDepth n stage-520+1)
    let site := roomSite
    let exit : Site := {(site.fourthExit stage) with demand := T₀}
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    ∀ (T : FixedGaussianMaterial exit),
    (T.width:ℝ) = Real.sqrt exit.δ → T.body ⊆ site.obs T.source →
    ∀ (raw : SampledGaussianMaterial T.chart T.body (T.onManifold T.nativeReal)
        (T.onManifold T.nativeImag) (T.extension.phase ∘ (T.chart.symm : X → M))
        ((T.width:ℝ)^2) N) (shape value : ℝ),
    (raw.profile:ℝ) ≤ shape → ‖raw.frequency‖ ≤ value →
    ForcingJet J δ T.chart.target T.body (registeredJointForm T)
      (registeredKPrice J shape value (max 1 weightL) μ) := by
  intro stage m N J site exit δ T width seen raw shape value sh fr
  have grade : J ≤ N := by
    obtain ⟨lo,hi⟩ := registered_radial_order_bounds n stage m
    let depth := nativeGridFeedbackDepth n stage
    change m+2*(depth+1)+(depth-520)+5 ≤ _ at lo
    dsimp only [N,J]
    dsimp only [depth] at lo
    omega
  have fit : (T.width:ℝ)^2 = (δ:ℝ) := by
    rw [width]
    exact Real.sq_sqrt δ.property.le
  have unit : (δ:ℝ) ≤ 1 := Real.rpow_le_one exit.positive.le exit.small exit.exponent_nonneg
  refine registered_K_direct T J δ e (max 1 weightL) μ grade raw shape value sh fr fit unit rfl ?_
  let G := (e:ℝ)⁻¹ • (site.reference ∘ (T.chart.symm : X → M))
  have reg : ContDiffOn ℝ ∞ G T.chart.target :=
    ((site.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas T.spatialSite.maximal)).contDiffOn).const_smul _
  have sd := reg.fderiv_of_isOpen T.chart.open_target (m:=∞) (by simp)
  let b := failed.state.width*failed.state.amplitude^(chosen.block stage).ε
  have within : (δ:ℝ) ≤ b := by
    have band : blockExponent stage+2*P.β = blockExponent stage ∨
        blockExponent stage+2*P.β = blockExponent stage+2*P.β := Or.inr rfl
    have windows := failed.standard.feedback_windows exp P (C:=1)
      (Δ:=failed.state.amplitude^P.detLoss) one_pos (by rw [one_mul]) band
    have tiny : site.δ ≤ 1 := windows.2.2.2.2.2.1
    have le : (δ:ℝ) ≤ site.δ := (site.fourthExit_width P rfl).2
    have root : site.δ ≤ Real.sqrt site.δ := by
      have hp : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
      have h := (Real.sqrt_le_sqrt tiny).trans_eq Real.sqrt_one
      exact (Real.sq_sqrt hp).symm.le.trans (by
        rw [pow_two]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h)
    exact le.trans (root.trans windows.2.2.1)
  refine ⟨sd,sd.of_le (by simp),zero_le_one.trans (le_max_left _ _),?_⟩
  intro k hk x hx
  have ref := source.global_comparison_jets small T.source x (seen hx)
  change (δ:ℝ)^k * ‖iteratedFDeriv ℝ k (fderiv ℝ G) x‖ ≤ _
  rw [norm_iteratedFDeriv_fderiv]
  by_cases low : k+1 ≤ 3
  · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ δ.property.le unit)).trans
      ((ref.2.1 (k+1) (by omega) low).trans (le_max_right _ _))
  have enough : k+1 ≤ N+1 := Nat.succ_le_succ (hk.trans grade)
  have upper : (δ:ℝ)^k ≤ b^(k+1-2) :=
    (pow_le_pow_of_le_one δ.property.le unit (by omega : k+1-2 ≤ k)).trans
      (pow_le_pow_left₀ δ.property.le within _)
  exact (mul_le_mul_of_nonneg_right upper (norm_nonneg _)).trans
    ((ref.2.2 (k+1) (by omega) enough).trans (le_max_left _ _))

#print axioms RegisteredFailedStage.radial_projection_full

/-- The real increment is bounded by the exact two-component slow
Gram. The angular weight is not divided out. -/
theorem registered_projection_increment {site : Site} (B T : FixedGaussianMaterial site)
    (center : T.center = B.center) (width : T.width = B.width) (freq : T.frequency = B.frequency)
    (im : registeredCoreProfile T true = registeredCoreProfile B true) (x : X) :
    let A := registeredCoreProfile T false - registeredCoreProfile B false
    let D₀ := registeredJointSlowForm A B.frequency B.center B.width x
    ‖fderiv ℝ (T.nativeReal-B.nativeReal) x‖ ≤ Real.sqrt (2*‖D₀‖) := by
  intro A D₀
  let f := fderiv ℝ (T.nativeReal-B.nativeReal) x
  let g := fderiv ℝ (T.nativeImag-B.nativeImag) x
  have re : registeredCoreProfile T false = registeredCoreProfile B false + A := by
    dsimp only [A]
    abel
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  have exactGram : (1/2:ℝ)*(‖f u‖^2+‖g u‖^2) = D₀ u u := by
    have h := registered_joint_profile_gram B T center width freq A re im x u u
    unfold D₀
    rw [registered_joint_slow_apply]
    simpa only [registeredJointPairGram,real_inner_self_eq_norm_sq] using h
  have cap : D₀ u u ≤ ‖D₀‖*‖u‖^2 := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,pow_two,← mul_assoc]
    exact ((D₀ u).le_opNorm _).trans (mul_le_mul_of_nonneg_right (D₀.le_opNorm _) (norm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  change ‖f u‖^2 ≤ _
  linarith only [exactGram,cap,sq_nonneg (‖g u‖)]

/-- Split the projection into the drift of the comparison tangent and
the correction in the old tangent plane. The old velocity is exactly
normal at the frozen center. -/
theorem registered_projection_drift {site : Site} (B T : FixedGaussianMaterial site)
    (center : T.center = B.center) (width : T.width = B.width) (freq : T.frequency = B.frequency)
    (im : registeredCoreProfile T true = registeredCoreProfile B true) (x u v : X) :
    let F := site.reference ∘ (T.chart.symm : X → M)
    let J := fderiv ℝ F B.center
    let A := registeredCoreProfile T false - registeredCoreProfile B false
    let D₀ := registeredJointSlowForm A B.frequency B.center B.width x
    let P := ‖fderiv ℝ F x-J‖*‖fderiv ℝ T.nativeReal x‖ + ‖J‖*Real.sqrt (2*‖D₀‖)
    (∀ y l, inner ℝ (J l) (B.nativeReal y) = 0) →
      |registeredJointForm T x u v| ≤ |site.σ⁻¹|*(2*P)*(‖u‖*‖v‖) := by
  intro F J A D₀ P normal
  let V := fderiv ℝ T.nativeReal x
  let W := fderiv ℝ (T.nativeReal-B.nativeReal) x
  let L₀ := fderiv ℝ F x-J
  have sb : DifferentiableAt ℝ B.nativeReal x := B.spatialSite.local_smooth.1.differentiable (by simp) x
  have st : DifferentiableAt ℝ T.nativeReal x := T.spatialSite.local_smooth.1.differentiable (by simp) x
  have vanish (p q : X) : inner ℝ (J p) (fderiv ℝ B.nativeReal x q) = 0 := by
    have eq : (fun y => inner ℝ (J p) (B.nativeReal y)) = (fun _ => (0:ℝ)) :=
      funext (fun y => normal y p)
    have h : fderiv ℝ (fun y => inner ℝ (J p) (B.nativeReal y)) x q = 0 := by rw [eq]; simp
    rw [fderiv_inner_apply ℝ (differentiableAt_const (J p)) sb] at h
    simpa using h
  have estimate (L M₀ : X →L[ℝ] Y) (p q : X) :
      |inner ℝ (L p) (M₀ q)| ≤ ‖L‖*‖M₀‖*(‖p‖*‖q‖) :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul (L.le_opNorm _) (M₀.le_opNorm _)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring))
  have inc : ‖W‖ ≤ Real.sqrt (2*‖D₀‖) := registered_projection_increment B T center width freq im x
  have term (p q : X) : |inner ℝ (fderiv ℝ F x p) (V q)| ≤ P*(‖p‖*‖q‖) := by
    have split : inner ℝ (fderiv ℝ F x p) (V q) =
        inner ℝ (L₀ p) (V q) + inner ℝ (J p) (W q) := by
      simp only [L₀,V,W,fderiv_sub st sb,ContinuousLinearMap.sub_apply,inner_sub_left,
        inner_sub_right,vanish,sub_zero,sub_add_cancel]
    rw [split]
    unfold P
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (estimate L₀ V p q)
      ((estimate J W p q).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left inc (norm_nonneg _)) (by positivity))))
  change |site.σ⁻¹ * (inner ℝ (fderiv ℝ F x u) (V v) + inner ℝ (fderiv ℝ F x v) (V u))| ≤ _
  rw [abs_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (abs_add_le _ _).trans ((add_le_add (term u v) (term v u)).trans_eq (by ring))

#print axioms registered_projection_increment
#print axioms registered_projection_drift

/-- A single scalar test for all differentiated directions. The
correction term uses the unweighted slow Gram of the same two packets. -/
theorem registered_joint_excess_gain {site : Site} (B T : FixedGaussianMaterial site)
    (center : T.center = B.center) (width : T.width = B.width) (freq : T.frequency = B.frequency)
    (im : registeredCoreProfile T true = registeredCoreProfile B true)
    {m J : ℕ} (grade : m ≤ J) (δ : Pos) {C ε P λ₀ b₀ : ℝ}
    (large : 1 ≤ λ₀) (pos : 0 < b₀)
    (direct : ForcingJet J δ T.chart.target T.body (registeredJointForm T) P)
    (top : P ≤ registeredProjectionBudget J λ₀ b₀ J)
    (cost : registeredProjectionBudget J λ₀ b₀ m ≤ ε)
    (bad : RegisteredJointExcess T m δ C ε) :
    let F := site.reference ∘ (T.chart.symm : X → M)
    let L₀ := fderiv ℝ F B.center
    let A := registeredCoreProfile T false - registeredCoreProfile B false
    let D₀ := registeredJointSlowForm A B.frequency B.center B.width
    (∀ y l, inner ℝ (L₀ l) (B.nativeReal y) = 0) →
      ∃ x ∈ interior T.body, b₀ < |site.σ⁻¹| * (2*
        (‖fderiv ℝ F x-L₀‖*‖fderiv ℝ T.nativeReal x‖ + ‖L₀‖*Real.sqrt (2*‖D₀ x‖))) := by
  intro F L₀ A D₀ normal
  obtain ⟨x,hx,u,v,hu,hv,h⟩ := registered_joint_excess_value T grade δ large pos direct top cost bad
  refine ⟨x,hx,?_⟩
  apply lt_of_mul_lt_mul_right _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  exact h.trans_le (registered_projection_drift B T center width freq im x u v normal)

#print axioms registered_joint_excess_gain

end SupportPrice
end QuarterGauge
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
