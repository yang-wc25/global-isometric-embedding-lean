import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.NewBatch09.GramOperators

/-! The occupied real and imaginary velocities. The phase used to
estimate each Gram may differ, but neither of the two cross terms
may be removed from the Gram of their sum. -/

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

private abbrev clockMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev clockMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev clockMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] clockMapNorm clockMapSeminorm clockMapSpace

private abbrev clockMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev clockMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := clockMapNorm A B
  infer_instance

attribute [local instance 2300] clockMapOpNorm clockMapTopology

private abbrev clockDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] clockDualSeminorm

private abbrev clockFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev clockFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] clockFormNorm clockFormSeminorm

private abbrev clockFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] clockFormSpace

abbrev RegisteredClockPair (r : ℕ) :=
  (CriticalEmbedding.E r →L[ℝ] CriticalEmbedding.E (criticalDim r)) ×
  (CriticalEmbedding.E r →L[ℝ] CriticalEmbedding.E (criticalDim r))

/-- Ordered, before the symmetric stress read. -/
def registeredClockForm (a b : RegisteredClockPair n) : ChartForm X :=
  (1/2 : ℝ) • (CriticalEmbedding.NewBatch09.orderedGram a.1 b.1 +
    CriticalEmbedding.NewBatch09.orderedGram a.2 b.2)

/-- Demodulation acts on the full velocity. This identity does not
differentiate a clock, even if the chosen clock depends on position. -/
theorem registered_clock_real_gram {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (ob : OpenPartialHomeomorph M X) (z : X) (l : Fin W.count) :
    let a := fullIntegerVelocityOperators T ob z (some l)
    chartTensorField ob (physicalHermitianMeanTensor (W.realField l) (W.imagField l)).val z =
      registeredClockForm a a := by
  intro a
  let c := (T.phase l z)⁻¹
  have unit : c.re*c.re + c.im*c.im = 1 := by
    have norm : ‖c‖ = 1 := by
      dsimp only [c]
      rw [norm_inv,T.unit,inv_one]
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,norm,one_pow]
  have rotate (x y s t : Y) :
      (1/2 : ℝ)*(inner ℝ x s + inner ℝ y t) =
        (1/2 : ℝ)*(inner ℝ (c.re • x - c.im • y) (c.re • s - c.im • t) +
          inner ℝ ((-c.im) • x - c.re • y) ((-c.im) • s - c.re • t)) := by
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    linear_combination -((inner ℝ x s + inner ℝ y t)/2) * unit
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact rotate (weightChartVelocity ob (W.realField l) z u)
    (weightChartVelocity ob (W.imagField l) z u)
    (weightChartVelocity ob (W.realField l) z v)
    (weightChartVelocity ob (W.imagField l) z v)

#print axioms registered_clock_real_gram

/-- Both real operators are measured on the receiving window. -/
abbrev RegisteredClockJet (m : ℕ) (δ : Pos) (O : Set X) (A : X → RegisteredClockPair n)
    (K : ℝ) : Prop :=
  ForcingJet m δ O O (fun y => (A y).1) K ∧ ForcingJet m δ O O (fun y => (A y).2) K

theorem registered_clock_form_jet (m : ℕ) (δ : Pos) (O : Set X) (op : IsOpen O)
    (A B : X → RegisteredClockPair n) (K J : ℝ)
    (a : RegisteredClockJet m δ O A K) (b : RegisteredClockJet m δ O B J) :
    ForcingJet m δ O O (fun y => registeredClockForm (A y) (B y)) (2^m*K*J) := by
  let gram := CriticalEmbedding.NewBatch09.orderedGram («X»:=X) («H»:=Y)
  have one := CriticalEmbedding.NewBatch09.norm_orderedGram_le_one («X»:=X) («H»:=Y)
  have h := ForcingJet.scale op Subset.rfl (1/2 : ℝ) (ForcingJet.add op Subset.rfl
    (ForcingJet.bilinear op Subset.rfl gram one a.1 b.1)
    (ForcingJet.bilinear op Subset.rfl gram one a.2 b.2))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    show (1/2:ℝ)*(2^m*K*J+2^m*K*J) = 2^m*K*J by ring] at h
  exact h

#print axioms registered_clock_form_jet

def registeredPackSize (P : RegisteredClockPair n) : ℝ := max ‖P.1‖ ‖P.2‖

theorem registered_pack_product {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : X →L[ℝ] V) :
    ‖CriticalEmbedding.NewBatch09.orderedGram a b‖ ≤ ‖a‖*‖b‖ :=
  ((CriticalEmbedding.NewBatch09.orderedGram («X»:=X) («H»:=V)).le_opNorm₂ a b).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg a)
      CriticalEmbedding.NewBatch09.norm_orderedGram_le_one) (norm_nonneg b))

#print axioms registered_pack_product

theorem registered_pack_clock (P Q : RegisteredClockPair n) :
    ‖registeredClockForm P Q‖ ≤ registeredPackSize P * registeredPackSize Q := by
  have pp := mul_le_mul (le_max_left ‖P.1‖ ‖P.2‖) (le_max_left ‖Q.1‖ ‖Q.2‖)
    (norm_nonneg Q.1) ((norm_nonneg P.1).trans (le_max_left _ _))
  have qq := mul_le_mul (le_max_right ‖P.1‖ ‖P.2‖) (le_max_right ‖Q.1‖ ‖Q.2‖)
    (norm_nonneg Q.2) ((norm_nonneg P.2).trans (le_max_right _ _))
  unfold registeredClockForm registeredPackSize
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((registered_pack_product P.1 Q.1).trans pp) ((registered_pack_product P.2 Q.2).trans qq)))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

#print axioms registered_pack_clock

/-- Both mixed products and the quadratic remainder of one actual field. -/
def registeredPackDrift (P T : RegisteredClockPair n) : ChartForm X :=
  registeredClockForm P T + registeredClockForm T P + registeredClockForm T T

theorem registered_pack_square (P T : RegisteredClockPair n) :
    registeredClockForm (P+T) (P+T) = registeredClockForm P P + registeredPackDrift P T := by
  simp only [registeredPackDrift,registeredClockForm,show (P+T).1 = P.1 + T.1 by rfl,
    show (P+T).2 = P.2 + T.2 by rfl,map_add,ContinuousLinearMap.add_apply]
  module

#print axioms registered_pack_square

/-- A common tail is charged against the difference of the principal
velocities. A common principal pair is charged against the tail difference. -/
def registeredPackDriftPrice (P Q T S : RegisteredClockPair n) : ℝ :=
  2*registeredPackSize (P-Q)*registeredPackSize T +
    (2*registeredPackSize Q + registeredPackSize T + registeredPackSize S)*registeredPackSize (T-S)

theorem registered_pack_drift_price (P Q T S : RegisteredClockPair n) :
    ‖registeredPackDrift P T - registeredPackDrift Q S‖ ≤ registeredPackDriftPrice P Q T S := by
  have split : registeredPackDrift P T - registeredPackDrift Q S =
      (registeredClockForm (P-Q) T + registeredClockForm Q (T-S)) +
      (registeredClockForm T (P-Q) + registeredClockForm (T-S) Q) +
      (registeredClockForm (T-S) T + registeredClockForm S (T-S)) := by
    simp only [registeredPackDrift,registeredClockForm,
      show (P-Q).1 = P.1 - Q.1 by rfl,show (P-Q).2 = P.2 - Q.2 by rfl,
      show (T-S).1 = T.1 - S.1 by rfl,show (T-S).2 = T.2 - S.2 by rfl,
      map_sub,ContinuousLinearMap.sub_apply]
    module
  rw [split]
  have pair (a b c d : RegisteredClockPair n) :=
    (norm_add_le (registeredClockForm a b) (registeredClockForm c d)).trans
      (add_le_add (registered_pack_clock a b) (registered_pack_clock c d))
  refine ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (pair (P-Q) T Q (T-S)) (pair T (P-Q) (T-S) Q)))
    (pair (T-S) T S (T-S)))).trans_eq ?_
  unfold registeredPackDriftPrice
  ring

#print axioms registered_pack_drift_price


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
