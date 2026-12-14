import CriticalEmbedding.Feedback.BandClock
import CriticalEmbedding.Feedback.OccupiedVisits

/-! Gram contribution of primary revisits. The value estimate uses
the difference of the *unrotated* velocities. Higher derivatives use
the actual rotated fields in each of the two registers. -/

noncomputable section
open Set Function Metric Filter MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096


open CriticalEmbedding.Feedback
variable {stage : ℕ}
local notation "IM" => 𝓘(ℝ,X)
local notation "Pair" => RegisteredClockPair n

def bandVelocity (W : QuarticWeight n M) (l : Fin W.count)
    (e : OpenPartialHomeomorph M X) (x : X) : Pair :=
  ((actualVelocity (I:=IM) (W.realField l) (e.symm x)).comp (inverseChartTangent e x),
   (actualVelocity (I:=IM) (W.imagField l) (e.symm x)).comp (inverseChartTangent e x))

def bandGram (W : QuarticWeight n M) (l : Fin W.count) (e : OpenPartialHomeomorph M X) :
    X → ChartForm X :=
  chartTensorField e (physicalHermitianMeanTensor (W.realField l) (W.imagField l)).val

theorem bandGram_read (W : QuarticWeight n M) (l : Fin W.count)
    (e : OpenPartialHomeomorph M X) (x : X) :
    bandGram W l e x = registeredClockForm (bandVelocity W l e x) (bandVelocity W l e x) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem bandGram_price {W : QuarticWeight n M} (T : WeightCarrierTable W) (l : Fin W.count)
    (e : OpenPartialHomeomorph M X) (O : Set X) (op : IsOpen O)
    {J : ℕ} {d : Pos} {P : ℝ}
    (cost : RegisteredClockJet J d O (fun x => fullIntegerVelocityOperators T e x (some l)) P) :
    ForcingJet J d O O (bandGram W l e) (2^J*P*P) :=
  ForcingJet.congr op Subset.rfl (registered_clock_form_jet _ _ _ op _ _ _ _ cost cost)
    (fun x _ => registered_clock_real_gram T e x l)

theorem band_drift_bound (P R : Pair) :
    ‖registeredPackDrift P R‖ ≤ (2*registeredPackSize P+registeredPackSize R)*registeredPackSize R := by
  unfold registeredPackDrift
  exact ((norm_add_le (registeredClockForm P R+registeredClockForm R P) (registeredClockForm R R)).trans (add_le_add ((norm_add_le (registeredClockForm P R) (registeredClockForm R P)).trans
    (add_le_add (registered_pack_clock P R) (registered_pack_clock R P)))
    (registered_pack_clock R R))).trans_eq (by ring)

theorem bandGram_value {W U : QuarticWeight n M} (l : Fin W.count) (j : Fin U.count)
    (e : OpenPartialHomeomorph M X) (x : X)
    (par : PhysicalFeedbackParameters n stage) {h P : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    (cp : 0 < P)
    (first : registeredPackSize (bandVelocity W l e x) ≤ P*h^(-par.η))
    (again : registeredPackSize (bandVelocity U j e x - bandVelocity W l e x) ≤
      P*h^(blockExponent stage/1024)) :
    ‖(bandGram U j e - bandGram W l e) x‖ ≤ 3*P^2*h^primaryVisitExponent par := by
  let A := bandVelocity W l e x
  let R := bandVelocity U j e x - A
  have changeGram : (bandGram U j e - bandGram W l e) x = registeredPackDrift A R := by
    have add : A+R = bandVelocity U j e x := add_sub_cancel _ _
    rw [Pi.sub_apply,bandGram_read,bandGram_read,← add,registered_pack_square]
    exact add_sub_cancel_left (registeredClockForm A A) (registeredPackDrift A R)
  have tail : 0 ≤ registeredPackSize R := (norm_nonneg _).trans (le_max_left ..)
  have exp : 0 < blockExponent stage/1024 := div_pos (blockExponent_pos _) (by norm_num)
  have shrink : registeredPackSize R ≤ P*h^(-par.η) := again.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp unit
      (by linarith only [exp,par.eta_pos])) cp.le)
  rw [changeGram]
  calc
    _ ≤ _ := band_drift_bound A R
    _ ≤ (2*(P*h^(-par.η)) + P*h^(-par.η)) * (P*h^(blockExponent stage/1024)) :=
      mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left first (by norm_num)) shrink) again tail
        (by positivity)
    _ = 3*P^2*h^(-par.η+blockExponent stage/1024) := by rw [Real.rpow_add hp];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp unit
      (by unfold primaryVisitExponent;linarith only [par.eta_pos])) (by positivity)

#print axioms bandGram_read
#print axioms bandGram_price
#print axioms band_drift_bound
#print axioms bandGram_value

variable {I : Type*} [Fintype I]

def visitGramPrice (J : ℕ) (P : ℝ) : ℝ :=
  (3 + 2*2^(8*(J+1))) * P^2

/-- The two carrier tables need not coincide. Only the value estimate
refers to the unrotated velocity difference, so no differentiation of
a relative phase is involved. -/
theorem paid_gram_revisits (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000) (J : ℕ)
    {P B h : ℝ} (cp : 0 < P) (bn : 0 ≤ B) (hp : 0 < h) (unit : h ≤ 1)
    (d : Pos) (e : OpenPartialHomeomorph M X)
    {W U : QuarticWeight n M} (early : WeightCarrierTable W) (late : WeightCarrierTable U)
    (j : I → Fin W.count) (l : I → Fin U.count)
    (mass : I → ℝ) (O K : I → Set X)
    (op : ∀ i, IsOpen (O i)) (closed : ∀ i, IsClosed (K i)) (inside : ∀ i, K i ⊆ O i)
    (guard : ∀ i, O i ⊆ e.target)
    (off : ∀ i, ∀ x ∈ e.target, x ∉ K i → bandGram U (l i) e x = bandGram W (j i) e x)
    (charge : ∀ x, (∑ i : I with x ∈ K i, |mass i|) ≤ B*h^(-(n:ℝ)*par.β))
    (first : ∀ i, ∀ x ∈ K i, registeredPackSize (bandVelocity W (j i) e x) ≤ P*h^(-par.η))
    (again : ∀ i, ∀ x ∈ K i, registeredPackSize
        (bandVelocity U (l i) e x - bandVelocity W (j i) e x) ≤ P*h^(blockExponent stage/1024))
    (base : ∀ i, RegisteredClockJet (8*(J+1)) d (O i)
      (fun x => fullIntegerVelocityOperators early e x (some (j i))) (P*h^(-par.η)))
    (last : ∀ i, RegisteredClockJet (8*(J+1)) d (O i)
      (fun x => fullIntegerVelocityOperators late e x (some (l i))) (P*h^(-par.η))) :
    ForcingJet J d e.target e.target
      (fun x => ∑ i, mass i • (bandGram U (l i) e x - bandGram W (j i) e x))
      (B*(visitGramPrice J P*(32^(8*(J+1)))^J)*h^(3*blockExponent stage/8192)) := by
  let f := fun i => bandGram U (l i) e - bandGram W (j i) e
  have dead (i : I) (x : X) (hx : x ∈ e.target) (miss : x ∉ K i) : f i x = 0 :=
    sub_eq_zero.mpr (off i x hx miss)
  have nn : 0 < visitGramPrice J P := by unfold visitGramPrice;positivity
  apply occupied_visit_comparison par smallAngle J nn bn hp unit d f mass O K op closed inside
    (fun i x hx => dead i x (guard i hx)) charge _ _ e.open_target Subset.rfl dead
  · intro i x hx
    exact (bandGram_value (j i) (l i) e x par hp unit cp (first i x hx) (again i x hx)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)) (Real.rpow_nonneg hp.le _))
  intro i
  let S := P*h^(-par.η)
  let N := 8*(J+1)
  have compare : 2^N*S*S + 2^N*S*S ≤ visitGramPrice J P*h^(-(2*par.η)) := by
    have ident : h^(-(2*par.η)) = h^(-par.η)*h^(-par.η) := by
      rw [two_mul,neg_add_rev,Real.rpow_add hp]
    rw [ident]
    unfold visitGramPrice
    change _ ≤ (3+2*(2:ℝ)^N)*P^2*_
    unfold S
    have n0 : 0 ≤ (3:ℝ)*P^2*(h^(-par.η)*h^(-par.η)) := by positivity
    linarith only [n0]
  have jet := (ForcingJet.sub (op i) Subset.rfl
    (bandGram_price late (l i) e (O i) (op i) (last i))
    (bandGram_price early (j i) e (O i) (op i) (base i))).increase compare
  exact ⟨jet.smooth,jet.budget.1,jet.budget.2.1,
    fun k hk x hx => jet.budget.2.2 k hk x (inside i hx)⟩

#print axioms paid_gram_revisits

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
