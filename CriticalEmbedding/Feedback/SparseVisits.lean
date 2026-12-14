import CriticalEmbedding.Feedback.JetInterpolation
import CriticalEmbedding.Feedback.BandSchedule

/-! Loss on the true set of active primary sites. First use cancellation
of the two quadratures at each individual slot, then sum the entire
active family with its own masses. -/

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

theorem sparse_signal_jet {J : ℕ} (d : Pos)
    (signal : I → X → V) (mass : I → ℝ) (live : I → Set X)
    (off : ∀ i, tsupport (signal i) ⊆ live i)
    {P K : ℝ} (np : 0 ≤ P) (nk : 0 ≤ K)
    (bound : ∀ i, ForcingJet J d univ univ (signal i) P)
    (count : ∀ x, (∑ i : I with x ∈ live i, |mass i|) ≤ K) :
    ForcingJet J d univ univ (fun y => ∑ i, mass i • signal i y) (K * P) := by
  have smooth (i : I) : ContDiff ℝ ∞ (fun y => mass i • signal i y) :=
    (contDiffOn_univ.mp (bound i).smooth).const_smul _
  have sum : ContDiff ℝ ∞ (fun y => ∑ i, mass i • signal i y) :=
    ContDiff.sum (fun i _ => smooth i)
  refine ⟨sum.contDiffOn, sum.contDiffOn.of_le (by simp),mul_nonneg nk np,?_⟩
  intro j hj x _
  have regular (i : I) (_ : i ∈ (Finset.univ : Finset I)) :
      ContDiffAt ℝ j (fun y => mass i • signal i y) x :=
    (smooth i).contDiffAt.of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply regular]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg d.property.le _)).trans
  rw [Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (count x) np)
  rw [Finset.sum_mul,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  split
  · have charged := ForcingJet.scale isOpen_univ (subset_univ _) (mass i) (bound i)
    exact charged.budget.2.2 j hj x (mem_univ _)
  · rename_i absent
    have near := notMem_tsupport_iff_eventuallyEq.mp (fun hx => absent (off i hx))
    have zero : (fun y => mass i • signal i y) =ᶠ[𝓝 x] fun _ => (0:V) := by
      filter_upwards [near] with y hy
      exact (congrArg (fun w => mass i • w) hy).trans (smul_zero _)
    rw [(zero.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds,
      iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]

#print axioms sparse_signal_jet

def primaryVisitExponent (par : PhysicalFeedbackParameters n stage) : ℝ :=
  blockExponent stage/1024 - 2*par.η

theorem visit_sum_margin (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000) :
    3*blockExponent stage/8192 ≤ primaryVisitExponent par -
      (primaryVisitExponent par + 2*par.η)/8 + (-(n:ℝ)*par.β) := by
  have det := par.determinant_loss
  unfold physicalFeedbackMargin at det
  unfold primaryVisitExponent
  linarith only [det,smallAngle,blockExponent_pos stage]

#print axioms visit_sum_margin

/-- Derivative control from the actual value discrepancy, with the
selected amplitude exponent and without centre regularity of the visits. -/
theorem visit_signal_jet (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000) (J : ℕ)
    {C B h : ℝ} (cp : 0 < C) (bn : 0 ≤ B) (hp : 0 < h) (unit : h ≤ 1)
    (d : Pos) (signal : I → X → V) (mass : I → ℝ) (live : I → Set X)
    (off : ∀ i, tsupport (signal i) ⊆ live i)
    (charge : ∀ x, (∑ i : I with x ∈ live i, |mass i|) ≤ B*h^(-(n:ℝ)*par.β))
    (low : ∀ i x, ‖signal i x‖ ≤ C * h^primaryVisitExponent par)
    (high : ∀ i, ForcingJet (8*(J+1)) d univ univ (signal i) (C*h^(-(2*par.η)))) :
    ForcingJet J d univ univ (fun y => ∑ i, mass i • signal i y)
      (B*(C*(32^(8*(J+1)))^J)*h^(3*blockExponent stage/8192)) := by
  let a := primaryVisitExponent par
  let b := 2*par.η
  let t := a-(a+b)/8
  have gap : 0 ≤ a+b := by
    unfold a b primaryVisitExponent
    linarith only [blockExponent_pos stage]
  let M := C*(32^(8*(J+1)))^J
  have mp : 0 < M := by unfold M; positivity
  have paid (i : I) : ForcingJet J d univ univ (signal i) (M * h^t) :=
    sampled_jet_interpolation J gap cp hp unit d (signal i) (contDiffOn_univ.mp (high i).smooth)
      (low i) (high i).budget.2
  have all := sparse_signal_jet d signal mass live off (by positivity : 0 ≤ M*h^t)
    (by positivity : 0 ≤ B*h^(-(n:ℝ)*par.β)) paid charge
  apply all.increase
  calc
    _ = B*M*(h^t*h^(-(n:ℝ)*par.β)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hp]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg bn mp.le)
      apply Real.rpow_le_rpow_of_exponent_ge hp unit
      exact visit_sum_margin par smallAngle

#print axioms visit_signal_jet

end CriticalEmbedding.Feedback
