import CriticalEmbedding.Coefficients.Continuation.FiniteJetStability
import CriticalEmbedding.Coefficients.Continuation.SmallCouplingInverse

/-! Finite-order convergence of the actual measuring inverse and actual measured
fields at the zero-coupling election, manuscript lines 783–798 and 1465–1476. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Metric
open scoped ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The same inverse family tends to the identity in every previously fixed finite
spatial jet grade, uniformly on the compact buffer. The radius also ensures invertibility. -/
theorem smallCouplingInverseJetLimit (r : ℕ) (L : X → E →L[ℝ] E) (U K : Set X)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hL : ContDiffOn ℝ r L U)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ ε ∈ Icc (-δ) δ, ∀ x ∈ K, IsUnit (couplingOperator L (ε, x))) ∧
      ∀ j ≤ r, ∀ ε ∈ Icc (-δ) δ, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y => couplingInverse L (ε, y)) x -
          iteratedFDeriv ℝ j (fun _ : X => (1 : E →L[ℝ] E)) x‖ < η := by
  obtain ⟨a, ha, Ω, hΩ, hsub, _, hu, hinv⟩ := smallCouplingInverseOn L U K hU hK hKU hL
  have hzero : ∀ _i : Unit, ∀ x ∈ K, (0, x) ∈ Ω := by
    intro _ x hx
    exact hsub ⟨⟨by linarith, ha.le⟩, hx⟩
  obtain ⟨b, hb, hjet⟩ := compactSmoothParameterJetsStable (I := Unit) r
    (fun _ => couplingInverse L) (fun _ => Ω) (fun _ => hΩ) (fun _ => hinv) K hK 0 hzero η hη
  have hid : (fun y => couplingInverse L (0, y)) = (fun _ : X => (1 : E →L[ℝ] E)) := by
    funext y
    simp [couplingInverse, couplingOperator]
  refine ⟨min a b, lt_min ha hb, ?_, ?_⟩
  · intro ε hε x hx
    exact (hu (ε, x) (hsub ⟨⟨(neg_le_neg (min_le_left a b)).trans hε.1,
      hε.2.trans (min_le_left a b)⟩, hx⟩)).1
  · intro j hj ε hε x hx
    have hεb : ε ∈ closedBall (0 : ℝ) b := by
      rw [Real.closedBall_zero_eq_Icc]
      exact ⟨(neg_le_neg (min_le_right a b)).trans hε.1, hε.2.trans (min_le_right a b)⟩
    simpa only [hid] using hjet ε hεb () j hj x hx

/-- Solving the actual linear measuring system preserves the prescribed zero-coupling
field in all finite derivative grades, with uniform error on the material buffer. -/
theorem smallCouplingMeasuredJetLimit (r : ℕ) (L : X → E →L[ℝ] E) (b : X → E)
    (U K : Set X) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hL : ContDiffOn ℝ r L U) (hb : ContDiffOn ℝ r b U) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ ε ∈ Icc (-δ) δ, ∀ x ∈ K,
        couplingOperator L (ε, x) (couplingInverse L (ε, x) (b x)) = b x) ∧
      ∀ j ≤ r, ∀ ε ∈ Icc (-δ) δ, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y => couplingInverse L (ε, y) (b y)) x -
          iteratedFDeriv ℝ j b x‖ < η := by
  obtain ⟨a, ha, Ω, hΩ, hsub, hsol, hsolve⟩ := smallCouplingMeasuredSolution L b U K hU hK hKU hL hb
  have hzero : ∀ _i : Unit, ∀ x ∈ K, (0, x) ∈ Ω := by
    intro _ x hx
    exact hsub ⟨⟨by linarith, ha.le⟩, hx⟩
  obtain ⟨c, hc, hjet⟩ := compactSmoothParameterJetsStable (I := Unit) r
    (fun _ z => couplingInverse L z (b z.2)) (fun _ => Ω) (fun _ => hΩ) (fun _ => hsol)
    K hK 0 hzero η hη
  have hid : (fun y => couplingInverse L (0, y) (b y)) = b := by
    funext y
    simp [couplingInverse, couplingOperator]
  refine ⟨min a c, lt_min ha hc, ?_, ?_⟩
  · intro ε hε x hx
    exact hsolve (ε, x) (hsub ⟨⟨(neg_le_neg (min_le_left a c)).trans hε.1,
      hε.2.trans (min_le_left a c)⟩, hx⟩)
  · intro j hj ε hε x hx
    have hεc : ε ∈ closedBall (0 : ℝ) c := by
      rw [Real.closedBall_zero_eq_Icc]
      exact ⟨(neg_le_neg (min_le_right a c)).trans hε.1, hε.2.trans (min_le_right a c)⟩
    simpa only [hid] using hjet ε hεc () j hj x hx

/-- After the finite grades and compact strict tests have been fixed, one strictly
positive coupling satisfies all of them and the exact measuring equation. -/
theorem existsPositiveCouplingWithFiniteJets {J W T : Type*} [Finite J]
    [TopologicalSpace W] [CompactSpace W] [TopologicalSpace T]
    (r : ℕ) (L : X → E →L[ℝ] E) (b : X → E) (U K : Set X)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hL : ContDiffOn ℝ r L U) (hb : ContDiffOn ℝ r b U)
    (evaluation : J → ℝ × W → T) (window : J → Set T)
    (heval : ∀ j, Continuous (evaluation j)) (hwindow : ∀ j, IsOpen (window j))
    (hstrict : ∀ j w, evaluation j (0, w) ∈ window j) (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ j w, evaluation j (ε, w) ∈ window j) ∧
      (∀ x ∈ K, couplingOperator L (ε, x) (couplingInverse L (ε, x) (b x)) = b x) ∧
      ∀ j ≤ r, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y => couplingInverse L (ε, y) (b y)) x -
          iteratedFDeriv ℝ j b x‖ < η := by
  obtain ⟨a, ha, hsolve, hjet⟩ := smallCouplingMeasuredJetLimit r L b U K hU hK hKU hL hb η hη
  obtain ⟨c, hc, hwin⟩ := finiteWindowNeighborhood evaluation window heval hwindow 0 hstrict
  let ε := min a c / 2
  have hε : 0 < ε := half_pos (lt_min ha hc)
  have hεle : ε ≤ min a c := half_le_self (lt_min ha hc).le
  have hεa : ε ∈ Icc (-a) a := by
    exact ⟨(neg_nonpos.mpr ha.le).trans hε.le, hεle.trans (min_le_left a c)⟩
  have hεc : ε ∈ closedBall (0 : ℝ) c := by
    rw [Real.closedBall_zero_eq_Icc]
    exact ⟨(neg_nonpos.mpr hc.le).trans hε.le, hεle.trans (min_le_right a c)⟩
  exact ⟨ε, hε, hwin ε hεc, hsolve ε hεa, fun j hj => hjet j hj ε hεa⟩

/-- The strict evaluations may live only on their actual open domains. One positive
coupling remains in every such domain while satisfying every prescribed finite grade. -/
theorem existsPositiveCouplingWithFiniteJetsOn {J W T : Type*} [Finite J]
    [TopologicalSpace W] [CompactSpace W] [TopologicalSpace T]
    (r : ℕ) (L : X → E →L[ℝ] E) (b : X → E) (U K : Set X)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hL : ContDiffOn ℝ r L U) (hb : ContDiffOn ℝ r b U)
    (evaluation : J → ℝ × W → T) (domain : J → Set (ℝ × W)) (window : J → Set T)
    (hdomain : ∀ j, IsOpen (domain j)) (heval : ∀ j, ContinuousOn (evaluation j) (domain j))
    (hwindow : ∀ j, IsOpen (window j))
    (hstrict : ∀ j w, (0, w) ∈ domain j ∧ evaluation j (0, w) ∈ window j)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ j w, (ε, w) ∈ domain j ∧ evaluation j (ε, w) ∈ window j) ∧
      (∀ x ∈ K, couplingOperator L (ε, x) (couplingInverse L (ε, x) (b x)) = b x) ∧
      ∀ j ≤ r, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y => couplingInverse L (ε, y) (b y)) x -
          iteratedFDeriv ℝ j b x‖ < η :=
  existsPositiveCouplingWithFiniteJets r L b U K hU hK hKU hL hb
    (fun _ : J => id) (fun j => domain j ∩ evaluation j ⁻¹' window j) (fun _ => continuous_id)
    (fun j => (heval j).isOpen_inter_preimage (hdomain j) (hwindow j)) hstrict η hη

#print axioms smallCouplingInverseJetLimit
#print axioms smallCouplingMeasuredJetLimit
#print axioms existsPositiveCouplingWithFiniteJets
#print axioms existsPositiveCouplingWithFiniteJetsOn

end CriticalEmbedding.Coefficients.Continuation
