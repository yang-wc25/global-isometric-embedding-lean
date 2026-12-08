import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Installation.FourierMeanDebit
import GlobalEmbedding.Paper.IncrementsMeanQuadraticCoefficients

/-!
# Fourier components of the three forcing tensors

A stripped velocity is obtained by demodulating the full derivatives of the
selected global real and imaginary positions in the observed tangent slot.
The Hermitian self contribution, the doubled carrier, and the signed
interactions of different slots retain these very derivatives. A mean is a
separate real position and appears with its own derivative at zero phase.
-/

noncomputable section

open Set Filter Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff BigOperators NNReal ComplexConjugate

namespace CriticalEmbedding.Endpoint

open Correction.Phase1 Convergence Convergence.Smoothing

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "SymTensor" => SymmetricTensorSection (I := IM) (M := M)

/-- The real form of the four ordered complex terms. The surviving
difference product conjugates its first input. -/
theorem fourier_real_product (z w : ℂ) :
    z.re*w.re = (z*w).re/2 + (conj z*w).re/2 := by
  calc
    _ = (((z.re : ℂ) * (w.re : ℂ))).re := by simp
    _ = ((1/4 : ℂ) * (z*w + z*conj w + conj z*w + conj z*conj w)).re :=
      congrArg Complex.re (increments_mean_scalar_real_product z w)
    _ = _ := by norm_num [Complex.mul_re, Complex.mul_im] <;> ring

section RealPackets

variable {d : ℕ}
local notation "CVec" => Fin d → ℂ

/-- The full complex velocity, with exactly its physical phase stripped. -/
def demodulatedVelocity (a : ℂ) (r i : E d) : CVec :=
  fun c ↦ a⁻¹ * ((r c : ℂ) + Complex.I * (i c : ℂ))

theorem demodulatedVelocity_recovers {a : ℂ} (ha : a ≠ 0) (r i : E d) (c : Fin d) :
    a * demodulatedVelocity a r i c = (r c : ℂ) + Complex.I * (i c : ℂ) := by
  rw [demodulatedVelocity, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

/-- A half product in the literal sum phase. Dot products here are
complex bilinear, with conjugation appearing only in the other channel. -/
def fourierSumPair (a b : ℂ) (L R : CVec) : ℝ :=
  ∑ c, ((a*b) * (L c * R c)).re / 2

/-- The `b-a` phase, written without a local logarithm of the carrier. -/
def fourierDifferencePair (a b : ℂ) (L R : CVec) : ℝ :=
  ∑ c, ((conj a*b) * (conj (L c) * R c)).re / 2

def fourierHermitianPair (L R : CVec) : ℝ :=
  ∑ c, (conj (L c) * R c).re / 2

def fourierDoublePair (a : ℂ) (L R : CVec) : ℝ :=
  ∑ c, (a^2 * (L c * R c)).re / 2

/-- The zero carrier on matching labels is an actual unit cancellation.
No condition on the velocities' imaginary parts is used. -/
theorem fourier_pair_same (a : ℂ) (ha : ‖a‖ = 1) (L R : CVec) :
    fourierSumPair a a L R + fourierDifferencePair a a L R =
      fourierHermitianPair L R + fourierDoublePair a L R := by
  have unit : conj a * a = 1 := by simp [Complex.conj_mul', ha]
  simp only [fourierSumPair, fourierDifferencePair, fourierHermitianPair, fourierDoublePair,
    unit, one_mul, pow_two, add_comm]

/-- The Gram pairing of the true real velocities of two selected packets.
The same identity also applies to differently labelled modes with equal
phase germs; their difference factor then records the collision. -/
theorem velocity_pair_fourier {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (r i s j : E d) :
    inner ℝ r s =
      fourierSumPair a b (demodulatedVelocity a r i) (demodulatedVelocity b s j) +
      fourierDifferencePair a b (demodulatedVelocity a r i) (demodulatedVelocity b s j) := by
  simp only [PiLp.inner_apply, Real.inner_apply, fourierSumPair, fourierDifferencePair, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  let L := demodulatedVelocity a r i c
  let R := demodulatedVelocity b s j c
  have realL : (a*L).re = r c := by rw [show a*L = _ from demodulatedVelocity_recovers ha r i c] <;> simp
  have realR : (b*R).re = s c := by rw [show b*R = _ from demodulatedVelocity_recovers hb s j c] <;> simp
  calc
    r c*s c = (a*L).re*(b*R).re := by rw [realL, realR]
    _ = ((a*L)*(b*R)).re/2 + (conj (a*L)*(b*R)).re/2 := fourier_real_product _ _
    _ = _ := by
      rw [map_mul, show (a*L)*(b*R) = (a*b)*(L*R) by ring,
        show (conj a*conj L)*(b*R) = (conj a*b)*(conj L*R) by ring]

end RealPackets

/-- The phase of the selected product of spatial carrier functions. Integer
powers encode both signs, including net cancellations across sources. -/
def materialIntegerPhase {ι : Type*} (m : ι →₀ ℤ) (φ : ι → X → ℝ) («λ₀» : ι → ℝ) (z : X) : ℂ :=
  m.prod fun l q ↦ Complex.exp (Complex.I * ((φ l z / «λ₀» l : ℝ) : ℂ)) ^ q

theorem materialIntegerPhase_unit {ι : Type*} (m : ι →₀ ℤ) (φ : ι → X → ℝ) («λ₀» : ι → ℝ) (z : X) :
    ‖materialIntegerPhase m φ «λ₀» z‖ = 1 := by
  change ‖∏ l ∈ m.support, Complex.exp (Complex.I * ((φ l z / «λ₀» l : ℝ) : ℂ)) ^ (m l)‖ = 1
  rw [congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp m φ «λ₀») z]
  simp [Complex.norm_exp, Complex.mul_re]

theorem materialIntegerPhase_add {ι : Type*} (m k : ι →₀ ℤ) (φ : ι → X → ℝ) («λ₀» : ι → ℝ) (z : X) :
    materialIntegerPhase (m+k) φ «λ₀» z = materialIntegerPhase m φ «λ₀» z * materialIntegerPhase k φ «λ₀» z := by
  exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ i j ↦ zpow_add₀ (Complex.exp_ne_zero _) i j)

theorem materialIntegerPhase_zero {ι : Type*} (φ : ι → X → ℝ) («λ₀» : ι → ℝ) (z : X) :
    materialIntegerPhase 0 φ «λ₀» z = 1 := by simp [materialIntegerPhase]

theorem materialIntegerPhase_sub {ι : Type*} (m k : ι →₀ ℤ) (φ : ι → X → ℝ) («λ₀» : ι → ℝ) (z : X) :
    materialIntegerPhase (k-m) φ «λ₀» z = conj (materialIntegerPhase m φ «λ₀» z) * materialIntegerPhase k φ «λ₀» z := by
  let a := materialIntegerPhase m φ «λ₀» z
  have unit : conj a * a = 1 := by simp [a, Complex.conj_mul', materialIntegerPhase_unit]
  have same := materialIntegerPhase_add (k-m) m φ «λ₀» z
  rw [sub_add_cancel] at same
  calc
    _ = 1 * materialIntegerPhase (k-m) φ «λ₀» z := (one_mul _).symm
    _ = (conj a*a) * materialIntegerPhase (k-m) φ «λ₀» z := by rw [unit]
    _ = conj a * materialIntegerPhase k φ «λ₀» z := by rw [same]; ring

/-- A genuine sum and difference of two integer carriers. In particular
the two self-pair labels are `m+m` and the zero element of the net
integer-label group. -/
theorem materialIntegerPhase_pair_labels {ι : Type*} (m k : ι →₀ ℤ) (φ : ι → X → ℝ) («λ₀» : ι → ℝ)
    (z : X) (L R : Fin (criticalDim n) → ℂ) :
    fourierSumPair (materialIntegerPhase m φ «λ₀» z) (materialIntegerPhase k φ «λ₀» z) L R =
      ∑ c, (materialIntegerPhase (m+k) φ «λ₀» z * (L c * R c)).re/2 ∧
    fourierDifferencePair (materialIntegerPhase m φ «λ₀» z) (materialIntegerPhase k φ «λ₀» z) L R =
      ∑ c, (materialIntegerPhase (k-m) φ «λ₀» z * (conj (L c) * R c)).re/2 := by
  rw [materialIntegerPhase_add, materialIntegerPhase_sub]
  exact ⟨rfl, rfl⟩

/-- The ordinary real mean is present even in weights with no oscillatory
modes. Its phase and its imaginary velocity are fixed by definition. -/
def weightPhaseSlot {N : ℕ} (phase : Fin N → X → ℂ) : Option (Fin N) → X → ℂ
  | none => fun _ ↦ 1
  | some j => phase j

def weightRealSlot (W : QuarticWeight n M) : Option (Fin W.count) → M → Y
  | none => W.mean
  | some j => W.realField j

def weightImagSlot (W : QuarticWeight n M) : Option (Fin W.count) → M → Y
  | none => 0
  | some j => W.imagField j

def weightChartVelocity (e : OpenPartialHomeomorph M X) (P : M → Y) (z u : X) : Y :=
  actualVelocity (I := IM) P (e.symm z) (inverseChartTangent e z u)

def weightFourierVelocity (W : QuarticWeight n M) (phase : Fin W.count → X → ℂ)
    (e : OpenPartialHomeomorph M X) (j : Option (Fin W.count)) (z u : X) : Fin (criticalDim n) → ℂ :=
  demodulatedVelocity (weightPhaseSlot phase j z) (weightChartVelocity e (weightRealSlot W j) z u)
    (weightChartVelocity e (weightImagSlot W j) z u)

/-- The demodulation uses both derivatives of the actual positions. In a
native chart these are the ordinary derivatives of the entire chart
representatives, at the same point and with the same direction. -/
theorem weightFourierVelocity_native (W : QuarticWeight n M) (phase : Fin W.count → X → ℂ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (j : Fin W.count) (z u : X) (hz : z ∈ e.target) (hi : ContMDiff IM IY ∞ (W.imagField j)) :
    weightFourierVelocity W phase e (some j) z u =
      demodulatedVelocity (phase j z) (fderiv ℝ (W.realField j ∘ (e.symm : X → M)) z u)
        (fderiv ℝ (W.imagField j ∘ (e.symm : X → M)) z u) := by
  rw [fderiv_chart_repr_apply (W.realField j) e he hz ((W.realSmooth j).contMDiffAt.mdifferentiableAt (by simp)),
    fderiv_chart_repr_apply (W.imagField j) e he hz (hi.contMDiffAt.mdifferentiableAt (by simp))] <;> rfl

/-- Differentiating the full placed envelope retains both the derivative
of its coefficient and the logarithmic derivative of its actual carrier.
The placement equality is only required as a germ. -/
theorem full_carrier_velocity_of_placement {a C : X → ℂ} {p q : X → ℝ} {z : X}
    (u : X) (ha : DifferentiableAt ℝ a z) (hc : DifferentiableAt ℝ C z)
    (hp : DifferentiableAt ℝ p z) (hq : DifferentiableAt ℝ q z) (hn : a z ≠ 0)
    (placed : (fun y ↦ (p y : ℂ) + Complex.I * (q y : ℂ)) =ᶠ[𝓝 z] (fun y ↦ a y * C y)) :
    (a z)⁻¹ * ((fderiv ℝ p z u : ℂ) + Complex.I * (fderiv ℝ q z u : ℂ)) =
      fderiv ℝ C z u + ((a z)⁻¹ * fderiv ℝ a z u) * C z := by
  let re : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  let im : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hpos : HasFDerivAt (fun y ↦ (p y : ℂ) + Complex.I * (q y : ℂ))
      (re.comp (fderiv ℝ p z) + im.comp (fderiv ℝ q z)) z :=
    (re.hasFDerivAt.comp z hp.hasFDerivAt).add (im.hasFDerivAt.comp z hq.hasFDerivAt)
  have eq : fderiv ℝ (fun y ↦ (p y : ℂ) + Complex.I * (q y : ℂ)) z =
      fderiv ℝ (fun y ↦ a y * C y) z := placed.fderiv_eq
  rw [hpos.fderiv, fderiv_fun_mul ha hc] at eq
  have slot := DFunLike.congr_fun eq u
  change (fderiv ℝ p z u : ℂ) + Complex.I * (fderiv ℝ q z u : ℂ) =
    a z * fderiv ℝ C z u + C z * fderiv ℝ a z u at slot
  rw [slot, mul_add, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  ring

/-- In a native chart the coefficient in the Gram expansion really is
the derivative of the entire physical envelope with its phase correction.
Any cutoff, amplitude and moving frame inside the envelope remain under
the spatial derivative. -/
theorem weightFourierVelocity_of_placed_envelope (W : QuarticWeight n M) (phase : Fin W.count → X → ℂ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (j : Fin W.count) (z u : X) (hz : z ∈ e.target) (hi : ContMDiff IM IY ∞ (W.imagField j))
    (c : Fin (criticalDim n)) (C : X → ℂ) (hc : DifferentiableAt ℝ C z)
    (ha : DifferentiableAt ℝ (phase j) z) (hn : phase j z ≠ 0)
    (placed : (fun y ↦ (W.realField j (e.symm y) c : ℂ) + Complex.I * (W.imagField j (e.symm y) c : ℂ))
      =ᶠ[𝓝 z] (fun y ↦ phase j y * C y)) :
    weightFourierVelocity W phase e (some j) z u c =
      fderiv ℝ C z u + ((phase j z)⁻¹ * fderiv ℝ (phase j) z u) * C z := by
  let eval : Y →L[ℝ] ℝ := EuclideanSpace.proj c
  have reg {P : M → Y} (hp : ContMDiff IM IY ∞ P) : DifferentiableAt ℝ (P ∘ (e.symm : X → M)) z :=
    ((hp.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.contDiffAt
      (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hr := eval.hasFDerivAt.comp z (reg (W.realSmooth j)).hasFDerivAt
  have him := eval.hasFDerivAt.comp z (reg hi).hasFDerivAt
  have h := full_carrier_velocity_of_placement u ha hc hr.differentiableAt him.differentiableAt hn placed
  rw [hr.fderiv, him.fderiv] at h
  rw [weightFourierVelocity_native W phase e he j z u hz hi]
  exact h

private theorem physical_velocity_sum {α : Type*} (s : Finset α) (P : α → M → Y)
    (smooth : ∀ j, ContMDiff IM IY ∞ (P j)) (x : M) :
    ContMDiff IM IY ∞ (∑ j ∈ s, P j) ∧
      actualVelocity (I := IM) (∑ j ∈ s, P j) x = ∑ j ∈ s, actualVelocity (I := IM) (P j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨contMDiff_const, ?_⟩
    unfold actualVelocity
    simp [Pi.zero_def, mfderiv_const]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    refine ⟨(smooth j).add ih.1, ?_⟩
    have added : actualVelocity (I := IM) (P j + ∑ l ∈ s, P l) x =
        actualVelocity (I := IM) (P j) x + actualVelocity (I := IM) (∑ l ∈ s, P l) x :=
      ambientDerivative_add _ _ (smooth j) ih.1 x
    exact added.trans (congrArg (actualVelocity (I := IM) (P j) x + ·) ih.2)

theorem weightChartVelocity_slot_sum (W : QuarticWeight n M) (e : OpenPartialHomeomorph M X) (z u : X) :
    weightChartVelocity e W.field z u =
      ∑ j : Option (Fin W.count), weightChartVelocity e (weightRealSlot W j) z u := by
  have regs : ∀ j, ContMDiff IM IY ∞ (weightRealSlot W j) := by
    intro j
    cases j with
    | none => exact W.meanSmooth
    | some i => exact W.realSmooth i
  have sum := (physical_velocity_sum Finset.univ (weightRealSlot W) regs (e.symm z)).2
  have first : (∑ j : Option (Fin W.count), weightRealSlot W j) = W.field := by
    simp [Fintype.sum_option, weightRealSlot, QuarticWeight.field, add_comm]
  rw [first] at sum
  simpa only [weightChartVelocity, ContinuousLinearMap.sum_apply] using
    congrArg (fun L : TangentSpace IM (e.symm z) →L[ℝ] Y ↦ L (inverseChartTangent e z u)) sum

/-- The source takes the phases from the selected fields' original carrier
construction. A single chart table suffices for every pair of tangent slots. -/
structure WeightCarrierTable (W : QuarticWeight n M) where
  phase : Fin W.count → X → ℂ
  unit : ∀ j z, ‖phase j z‖ = 1

def WeightCarrierTable.integer {ι : Type*} (W : QuarticWeight n M) (label : Fin W.count → ι →₀ ℤ)
    (φ : ι → X → ℝ) («λ₀» : ι → ℝ) : WeightCarrierTable W :=
  ⟨fun j ↦ materialIntegerPhase (label j) φ «λ₀», fun j ↦ materialIntegerPhase_unit (label j) φ «λ₀»⟩

theorem WeightCarrierTable.slot_unit {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (j : Option (Fin W.count)) (z : X) : ‖weightPhaseSlot T.phase j z‖ = 1 := by
  cases j with
  | none => exact norm_one
  | some j => exact T.unit j z

theorem WeightCarrierTable.slot_ne_zero {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (j : Option (Fin W.count)) (z : X) : weightPhaseSlot T.phase j z ≠ 0 := by
  intro h
  have ht := T.slot_unit j z
  rw [h, norm_zero] at ht
  exact zero_ne_one ht

/-- The literal sum and difference contribution from two chosen velocity
slots. A mean-to-mode interaction is evaluated at its true single phase. -/
def orderedFourierPair {A B : QuarticWeight n M} (pa : WeightCarrierTable A) (pb : WeightCarrierTable B)
    (e : OpenPartialHomeomorph M X) (i : Option (Fin A.count)) (j : Option (Fin B.count))
    (z u v : X) : ℝ :=
  let a := weightPhaseSlot pa.phase i z
  let b := weightPhaseSlot pb.phase j z
  let L := weightFourierVelocity A pa.phase e i z u
  let R := weightFourierVelocity B pb.phase e j z v
  fourierSumPair a b L R + fourierDifferencePair a b L R

theorem orderedFourierPair_eq_inner {A B : QuarticWeight n M} (pa : WeightCarrierTable A)
    (pb : WeightCarrierTable B) (e : OpenPartialHomeomorph M X)
    (i : Option (Fin A.count)) (j : Option (Fin B.count)) (z u v : X) :
    orderedFourierPair pa pb e i j z u v =
      inner ℝ (weightChartVelocity e (weightRealSlot A i) z u) (weightChartVelocity e (weightRealSlot B j) z v) :=
  (velocity_pair_fourier (pa.slot_ne_zero i z) (pb.slot_ne_zero j z)
    (weightChartVelocity e (weightRealSlot A i) z u) (weightChartVelocity e (weightImagSlot A i) z u)
    (weightChartVelocity e (weightRealSlot B j) z v) (weightChartVelocity e (weightImagSlot B j) z v)).symm

/-- The actual Hermitian term and true doubled term, evaluated in the two
possibly different directions. -/
theorem orderedFourierPair_self {A : QuarticWeight n M} (pa : WeightCarrierTable A)
    (e : OpenPartialHomeomorph M X) (j : Fin A.count) (z u v : X) :
    let L := weightFourierVelocity A pa.phase e (some j) z u
    let R := weightFourierVelocity A pa.phase e (some j) z v
    orderedFourierPair pa pa e (some j) (some j) z u v =
      fourierHermitianPair L R + fourierDoublePair (pa.phase j z) L R := by
  intro L R
  exact fourier_pair_same (pa.phase j z) (pa.unit j z) L R

def weightFourierPairing {A B : QuarticWeight n M} (pa : WeightCarrierTable A) (pb : WeightCarrierTable B)
    (e : OpenPartialHomeomorph M X) (z u v : X) : ℝ :=
  ∑ i : Option (Fin A.count), ∑ j : Option (Fin B.count), orderedFourierPair pa pb e i j z u v

theorem weightFourierPairing_eq {A B : QuarticWeight n M} (pa : WeightCarrierTable A) (pb : WeightCarrierTable B)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    weightFourierPairing pa pb e z u v =
      inner ℝ (weightChartVelocity e A.field z u) (weightChartVelocity e B.field z v) := by
  rw [weightChartVelocity_slot_sum A, weightChartVelocity_slot_sum B]
  simp only [weightFourierPairing, orderedFourierPair_eq_inner, sum_inner, inner_sum]
  exact Finset.sum_comm

section LiftedAngles

open Installation

variable {G : Type*} [AddCommGroup G]

/-- A real lifted material reading of each phase on this chart.
The same labels and additive reading are used in both tangent slots.
The nonoscillatory mean receives the zero label. -/
structure LiftedWeightCarriers {W : QuarticWeight n M} (T : WeightCarrierTable W) (G : Type*) [AddCommGroup G] where
  label : Fin W.count → G
  angle : X → G →+ ℝ
  reads : ∀ j z, T.phase j z = Complex.exp ((angle z (label j) : ℂ) * Complex.I)

/-- The lifted angle of an actual TB10 material product. Zero wavelengths
use the same real division as the underlying carrier formula. -/
def materialIntegerAngle {κ : Type*} (φ : κ → X → ℝ) («λ₀» : κ → ℝ) (z : X) : (κ →₀ ℤ) →+ ℝ where
  toFun m := m.sum (fun j q ↦ (q : ℝ) * φ j z / «λ₀» j)
  map_zero' := by simp
  map_add' m k := Finsupp.sum_add_index' (fun j ↦ by simp) (fun j q r ↦ by simp [add_mul, add_div])

def LiftedWeightCarriers.integer {κ : Type*} (W : QuarticWeight n M) (label : Fin W.count → κ →₀ ℤ)
    (φ : κ → X → ℝ) («λ₀» : κ → ℝ) : LiftedWeightCarriers (WeightCarrierTable.integer W label φ «λ₀») (κ →₀ ℤ) where
  label := label
  angle := materialIntegerAngle φ «λ₀»
  reads j z := by
    change (∏ l ∈ (label j).support, Complex.exp (Complex.I * ((φ l z / «λ₀» l : ℝ) : ℂ)) ^ (label j l)) =
      Complex.exp (((∑ l ∈ (label j).support, (label j l : ℝ) * φ l z / «λ₀» l : ℝ) : ℂ) * Complex.I)
    rw [congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp (label j) φ «λ₀») z, mul_comm Complex.I]

def LiftedWeightCarriers.slotLabel {W : QuarticWeight n M} {T : WeightCarrierTable W}
    (K : LiftedWeightCarriers T G) : Option (Fin W.count) → G
  | none => 0
  | some j => K.label j

theorem LiftedWeightCarriers.slot_phase {W : QuarticWeight n M} {T : WeightCarrierTable W}
    (K : LiftedWeightCarriers T G) (j : Option (Fin W.count)) (z : X) :
    weightPhaseSlot T.phase j z = Complex.exp ((K.angle z (K.slotLabel j) : ℂ) * Complex.I) := by
  cases j with
  | none => simp [weightPhaseSlot, LiftedWeightCarriers.slotLabel]
  | some j => exact K.reads j z

/-- Cosine and sine coefficients of the full complex velocity in a
particular chart direction. The sine coefficient has the negative sign
coming from taking the real part of a complex product. -/
def realVelocityCoefficients {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (z u : X) (j : Option (Fin W.count)) : Y × Y :=
  let L := weightFourierVelocity W T.phase e j z u
  (WithLp.toLp 2 (fun c ↦ (L c).re), WithLp.toLp 2 (fun c ↦ -(L c).im))

theorem LiftedWeightCarriers.realizes_slot {W : QuarticWeight n M} {T : WeightCarrierTable W}
    (K : LiftedWeightCarriers T G) (e : OpenPartialHomeomorph M X) (z u : X)
    (j : Option (Fin W.count)) :
    Real.cos (K.angle z (K.slotLabel j)) • (realVelocityCoefficients T e z u j).1 +
      Real.sin (K.angle z (K.slotLabel j)) • (realVelocityCoefficients T e z u j).2 =
      weightChartVelocity e (weightRealSlot W j) z u := by
  ext c
  let L := weightFourierVelocity W T.phase e j z u c
  let t := K.angle z (K.slotLabel j)
  have actual := congrArg Complex.re (demodulatedVelocity_recovers (T.slot_ne_zero j z)
    (weightChartVelocity e (weightRealSlot W j) z u) (weightChartVelocity e (weightImagSlot W j) z u) c)
  change (weightPhaseSlot T.phase j z * L).re = _ at actual
  rw [K.slot_phase j z] at actual
  simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
    add_zero] at actual
  change Real.cos t * L.re + Real.sin t * (-L.im) = _
  simpa only [mul_neg, ← sub_eq_add_neg] using actual

/-- Two disjoint copies of the slots let the physical velocity of each
weight use its own modes. The labels still lie in the same group, so
mixed resonances between the two weights remain visible. -/
def jointVelocityLabels {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa G) (kb : LiftedWeightCarriers pb G) :
    Option (Fin A.count) ⊕ Option (Fin B.count) → G := Sum.elim ka.slotLabel kb.slotLabel

def jointLeftVelocity {A B : QuarticWeight n M} (pa : WeightCarrierTable A)
    (e : OpenPartialHomeomorph M X) (z u : X) :
    Option (Fin A.count) ⊕ Option (Fin B.count) → Y × Y :=
  Sum.elim (realVelocityCoefficients pa e z u) (fun _ ↦ 0)

def jointRightVelocity {A B : QuarticWeight n M} (pb : WeightCarrierTable B)
    (e : OpenPartialHomeomorph M X) (z v : X) :
    Option (Fin A.count) ⊕ Option (Fin B.count) → Y × Y :=
  Sum.elim (fun _ ↦ 0) (realVelocityCoefficients pb e z v)

/-- A real Fourier coefficient table of the actual ordered Gram, with a
single integer-label group for the two selected physical weights. -/
def physicalGramCoefficients {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa G) (kb : LiftedWeightCarriers pb G)
    (e : OpenPartialHomeomorph M X) (z u v : X) : (G →₀ ℝ) × (G →₀ ℝ) :=
  let left := jointLeftVelocity (B := B) pa e z u
  let right := jointRightVelocity (A := A) pb e z v
  trigGramCoefficients Finset.univ (jointVelocityLabels ka kb)
    (fun j ↦ (left j).1) (fun j ↦ (left j).2) (fun j ↦ (right j).1) (fun j ↦ (right j).2)

/-- Evaluating the formal coefficient list gives the full physical
ordered pairing. It suffices that the two angle readings coincide at
the point being observed. -/
theorem physicalGramCoefficients_realize {A B : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} (ka : LiftedWeightCarriers pa G) (kb : LiftedWeightCarriers pb G)
    (e : OpenPartialHomeomorph M X) (z u v : X) (same : ka.angle z = kb.angle z) :
    trigRealize (ka.angle z) (physicalGramCoefficients ka kb e z u v) = weightFourierPairing pa pb e z u v := by
  unfold physicalGramCoefficients
  rw [trigRealize_gram, weightFourierPairing_eq, weightChartVelocity_slot_sum A, weightChartVelocity_slot_sum B]
  congr 1
  · simp only [trigWave, Fintype.sum_sum_type, jointVelocityLabels, jointLeftVelocity, Sum.elim_inl,
      Sum.elim_inr, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero, Finset.sum_const_zero, ka.realizes_slot]
  · rw [same]
    simp only [trigWave, Fintype.sum_sum_type, jointVelocityLabels, jointRightVelocity, Sum.elim_inl,
      Sum.elim_inr, Prod.fst_zero, Prod.snd_zero, smul_zero, zero_add, Finset.sum_const_zero, kb.realizes_slot]

/-- Extracting the zero character keeps both equal-label and
opposite-label pairs, including zero labels from smooth means.
The coefficient directions are independent actual physical derivatives. -/
theorem physicalGramCoefficients_mean {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa G) (kb : LiftedWeightCarriers pb G) [DecidableEq G]
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    let label := jointVelocityLabels ka kb
    let left := jointLeftVelocity (B := B) pa e z u
    let right := jointRightVelocity (A := A) pb e z v
    formalTrigMean (physicalGramCoefficients ka kb e z u v) =
      ∑ i, ∑ j,
        ((if label i = label j then
          (inner ℝ (left i).1 (right j).1 + inner ℝ (left i).2 (right j).2)/2 else 0) +
         (if label i + label j = 0 then
          (inner ℝ (left i).1 (right j).1 - inner ℝ (left i).2 (right j).2)/2 else 0)) := by
  intro label left right
  exact formalTrigMean_gram Finset.univ label (fun j ↦ (left j).1) (fun j ↦ (left j).2)
    (fun j ↦ (right j).1) (fun j ↦ (right j).2)

end LiftedAngles

/-- Collect diagonal wave terms without losing the interaction of the
smooth mean with each wave. Off-diagonal pairs are ordered; the expansion
makes no assumption that their difference phases are nonconstant. -/
def selfFourierGram {A : QuarticWeight n M} (pa : WeightCarrierTable A)
    (e : OpenPartialHomeomorph M X) (z u v : X) : ℝ :=
  inner ℝ (weightChartVelocity e A.mean z u) (weightChartVelocity e A.mean z v) +
    (∑ j, orderedFourierPair pa pa e none (some j) z u v) +
    ∑ i, (orderedFourierPair pa pa e (some i) none z u v +
      (fourierHermitianPair (weightFourierVelocity A pa.phase e (some i) z u)
        (weightFourierVelocity A pa.phase e (some i) z v) +
      fourierDoublePair (pa.phase i z) (weightFourierVelocity A pa.phase e (some i) z u)
        (weightFourierVelocity A pa.phase e (some i) z v)) +
      ∑ j ∈ Finset.univ.erase i, orderedFourierPair pa pa e (some i) (some j) z u v)

theorem selfFourierGram_eq {A : QuarticWeight n M} (pa : WeightCarrierTable A)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    selfFourierGram pa e z u v = weightFourierPairing pa pa e z u v := by
  classical
  let row := fun i j ↦ orderedFourierPair pa pa e i j z u v
  have all (i : Fin A.count) :
      (∑ j : Fin A.count, row (some i) (some j)) =
        row (some i) (some i) + ∑ j ∈ Finset.univ.erase i, row (some i) (some j) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ row (some i) (some j)) (Finset.mem_univ i)).symm
  change _ = ∑ i : Option (Fin A.count), ∑ j : Option (Fin A.count), row i j
  simp only [Fintype.sum_option]
  unfold selfFourierGram
  have first : row none none = inner ℝ (weightChartVelocity e A.mean z u) (weightChartVelocity e A.mean z v) :=
    orderedFourierPair_eq_inner pa pa e none none z u v
  rw [first]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [all, show row (some i) (some i) = _ from orderedFourierPair_self pa e i z u v]
  simp only [row, add_assoc]

/-- Evaluate both orders of the quadratic cross term. Each order retains
its own pair of chart directions and its own ordered phase product. -/
def crossFourierGram {A B : QuarticWeight n M} (pa : WeightCarrierTable A) (pb : WeightCarrierTable B)
    (e : OpenPartialHomeomorph M X) (z u v : X) : ℝ :=
  weightFourierPairing pa pb e z u v + weightFourierPairing pb pa e z u v

theorem selfFourierGram_metric {A : QuarticWeight n M} (pa : WeightCarrierTable A)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    quarticPacketComponent e u v (inducedMetric (I := IM) A.field) z = selfFourierGram pa e z u v := by
  rw [selfFourierGram_eq, weightFourierPairing_eq] <;> rfl

theorem crossFourierGram_metric {A B : QuarticWeight n M} (pa : WeightCarrierTable A) (pb : WeightCarrierTable B)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    quarticPacketComponent e u v (metricCrossTerm (I := IM) A.field B.field) z = crossFourierGram pa pb e z u v := by
  rw [crossFourierGram, weightFourierPairing_eq, weightFourierPairing_eq] <;> rfl

/-- All three right-hand sides use precisely the positions of the already
chosen lower weights, including their real means. -/
theorem quartic_forcing_fourier (T : SymTensor) {A B C : QuarticWeight n M}
    (pa : WeightCarrierTable A) (pb : WeightCarrierTable B) (pc : WeightCarrierTable C)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    quarticPacketComponent e u v (quarticSecondForcing T A) z =
        quarticPacketComponent e u v T.val z - selfFourierGram pa e z u v ∧
    quarticPacketComponent e u v (quarticThirdForcing A B) z =
        -crossFourierGram pa pb e z u v ∧
    quarticPacketComponent e u v (quarticFourthForcing A B C) z =
        -(crossFourierGram pa pc e z u v + selfFourierGram pb e z u v) := by
  rw [← selfFourierGram_metric pa, ← crossFourierGram_metric pa pb, ← crossFourierGram_metric pa pc,
    ← selfFourierGram_metric pb]
  exact ⟨rfl, rfl, rfl⟩

/-- A common lifted reading evaluates the exact finite polynomial for
each of the three nonlinear forcing rows. Its constant coefficients can
therefore be read with `physicalGramCoefficients_mean` before the
material phases are substituted. -/
theorem quartic_forcing_realized_coefficients {G : Type*} [AddCommGroup G] (T : SymTensor)
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa G) (kb : LiftedWeightCarriers pb G) (kc : LiftedWeightCarriers pc G)
    (e : OpenPartialHomeomorph M X) (z u v : X) (sab : ka.angle z = kb.angle z) (sac : ka.angle z = kc.angle z) :
    let read := Installation.trigRealize (ka.angle z)
    quarticPacketComponent e u v (quarticSecondForcing T A) z =
        quarticPacketComponent e u v T.val z - read (physicalGramCoefficients ka ka e z u v) ∧
    quarticPacketComponent e u v (quarticThirdForcing A B) z =
        -read (physicalGramCoefficients ka kb e z u v + physicalGramCoefficients kb ka e z u v) ∧
    quarticPacketComponent e u v (quarticFourthForcing A B C) z =
        -read (physicalGramCoefficients ka kc e z u v + physicalGramCoefficients kc ka e z u v +
          physicalGramCoefficients kb kb e z u v) := by
  dsimp only
  have ba := physicalGramCoefficients_realize kb ka e z u v sab.symm
  have ca := physicalGramCoefficients_realize kc ka e z u v sac.symm
  have bb := physicalGramCoefficients_realize kb kb e z u v rfl
  rw [← sab] at ba bb
  rw [← sac] at ca
  simp only [map_add, physicalGramCoefficients_realize ka ka e z u v rfl,
    physicalGramCoefficients_realize ka kb e z u v sab, physicalGramCoefficients_realize ka kc e z u v sac,
    ba, ca, bb]
  simpa only [selfFourierGram_eq, crossFourierGram] using quartic_forcing_fourier T pa pb pc e z u v

/-- Each nonlinear forcing is determined by its actual earlier positions.
The carrier table may depend on which chart is observing them. -/
inductive SelectedMeanForcing (n : ℕ) (M ι : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] where
  | second (T : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
      (A : QuarticWeight n M) (pa : ι → WeightCarrierTable A)
  | third (A B : QuarticWeight n M) (pa : ι → WeightCarrierTable A) (pb : ι → WeightCarrierTable B)
  | fourth (A B C : QuarticWeight n M) (pa : ι → WeightCarrierTable A)
      (pb : ι → WeightCarrierTable B) (pc : ι → WeightCarrierTable C)

variable {ι α : Type*} {N : ℕ}

def SelectedMeanForcing.tensor : SelectedMeanForcing n M ι → Tensor
  | .second T A _ => quarticSecondForcing T A
  | .third A B _ _ => quarticThirdForcing A B
  | .fourth A B C _ _ _ => quarticFourthForcing A B C

def SelectedMeanForcing.observed (Q : SelectedMeanForcing n M ι) (b : ι)
    (e : OpenPartialHomeomorph M X) (z u v : X) : ℝ :=
  match Q with
  | .second T _ pa => quarticPacketComponent e u v T.val z - selfFourierGram (pa b) e z u v
  | .third _ _ pa pb => -crossFourierGram (pa b) (pb b) e z u v
  | .fourth _ _ _ pa pb pc => -(crossFourierGram (pa b) (pc b) e z u v + selfFourierGram (pb b) e z u v)

theorem SelectedMeanForcing.observed_eq (Q : SelectedMeanForcing n M ι) (b : ι)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    quarticPacketComponent e u v Q.tensor z = Q.observed b e z u v := by
  cases Q with
  | second T A pa =>
    change quarticPacketComponent e u v T.val z - quarticPacketComponent e u v (inducedMetric (I := IM) A.field) z = _
    rw [selfFourierGram_metric (pa b)] <;> rfl
  | third A B pa pb =>
    change -quarticPacketComponent e u v (metricCrossTerm (I := IM) A.field B.field) z = _
    rw [crossFourierGram_metric (pa b) (pb b)] <;> rfl
  | fourth A B C pa pb pc =>
    change -(quarticPacketComponent e u v (metricCrossTerm (I := IM) A.field C.field) z +
      quarticPacketComponent e u v (inducedMetric (I := IM) B.field) z) = _
    rw [crossFourierGram_metric (pa b) (pc b), selfFourierGram_metric (pb b)] <;> rfl

/-- Function equality before any spatial derivative. This uses the
recovered normal shape rows and the finite principal terms of this new
weight, while its quadratic forcing uses the actual lower weights. -/
theorem slowMeanDiscrepancy_fourier (Q : SelectedMeanForcing n M ι) (D : QuarticComponentData n ι N)
    (b : ι) (e : OpenPartialHomeomorph M X) (I : Finset α) (read : α → X → X → X → ℝ) (u v : X) :
    slowMeanDiscrepancy D b e Q.tensor I read u v =
      fun z ↦ Q.observed b e z u v - (∑ l ∈ I, read l u v z) - ∑ j, (D.carrier b j z * D.principal b j u v z).re := by
  funext z
  exact congrArg (fun t : ℝ ↦ t - (∑ l ∈ I, read l u v z) - ∑ j, (D.carrier b j z * D.principal b j u v z).re)
    (Q.observed_eq b e z u v)

/-- The local continuum approximation is a scalar in the same two tangent
slots as the physical row test. The difference from the exact Fourier
expression is the sampling mismatch. Subtracting the solved rows from
the continuum approximation is the separate continuum error. This
identity accounts for all doubled, difference and sum phases. -/
theorem SelectedMeanForcing.error_split (Q : SelectedMeanForcing n M ι) (D : QuarticComponentData n ι N)
    (b : ι) (e : OpenPartialHomeomorph M X) (I : Finset α) (read : α → X → X → X → ℝ)
    (u v : X) (mean : X → ℝ) :
    slowMeanDiscrepancy D b e Q.tensor I read u v =
      (fun z ↦ Q.observed b e z u v - (∑ j, (D.carrier b j z * D.principal b j u v z).re) - mean z) +
      (fun z ↦ mean z - ∑ l ∈ I, read l u v z) := by
  rw [slowMeanDiscrepancy_fourier]
  funext y
  simp only [Pi.add_apply]
  ring

/-- Integer-label data of the already selected lower positions. The
pointwise equality of lifts on cross terms allows a single material
evaluation while retaining every resonant pair in the formal mean. -/
inductive SelectedLiftedRows {G : Type*} [AddCommGroup G] :
    SelectedMeanForcing n M ι → Type _ where
  | second (T : SymTensor) (A : QuarticWeight n M) (pa : ι → WeightCarrierTable A)
      (ka : ∀ b, LiftedWeightCarriers (pa b) G) : SelectedLiftedRows (G := G) (.second T A pa)
  | third (A B : QuarticWeight n M) (pa : ι → WeightCarrierTable A) (pb : ι → WeightCarrierTable B)
      (ka : ∀ b, LiftedWeightCarriers (pa b) G) (kb : ∀ b, LiftedWeightCarriers (pb b) G)
      (shared : ∀ b z, (ka b).angle z = (kb b).angle z) : SelectedLiftedRows (G := G) (.third A B pa pb)
  | fourth (A B C : QuarticWeight n M) (pa : ι → WeightCarrierTable A)
      (pb : ι → WeightCarrierTable B) (pc : ι → WeightCarrierTable C)
      (ka : ∀ b, LiftedWeightCarriers (pa b) G) (kb : ∀ b, LiftedWeightCarriers (pb b) G)
      (kc : ∀ b, LiftedWeightCarriers (pc b) G) (shared : ∀ b z, (ka b).angle z = (kc b).angle z) :
      SelectedLiftedRows (G := G) (.fourth A B C pa pb pc)

variable {G : Type*} [AddCommGroup G]

/-- Zero character of the selected real forcing, before subtracting the
principal terms of the next weight. It is computed from actual
velocities of all the selected positions, including the real means. -/
def SelectedLiftedRows.formalMean {Q : SelectedMeanForcing n M ι} (K : SelectedLiftedRows (G := G) Q)
    (b : ι) (e : OpenPartialHomeomorph M X) (u v z : X) : ℝ :=
  match K with
  | .second T _ _ ka => quarticPacketComponent e u v T.val z -
      Installation.formalTrigMean (physicalGramCoefficients (ka b) (ka b) e z u v)
  | .third _ _ _ _ ka kb _ =>
      -(Installation.formalTrigMean (physicalGramCoefficients (ka b) (kb b) e z u v) +
        Installation.formalTrigMean (physicalGramCoefficients (kb b) (ka b) e z u v))
  | .fourth _ _ _ _ _ _ ka kb kc _ =>
      -(Installation.formalTrigMean (physicalGramCoefficients (ka b) (kc b) e z u v) +
        Installation.formalTrigMean (physicalGramCoefficients (kc b) (ka b) e z u v) +
        Installation.formalTrigMean (physicalGramCoefficients (kb b) (kb b) e z u v))

/-- This separates the oscillatory part of the forcing less the
full new finite principal, the discrepancy of the sampled zero coefficient
from the continuum prescription, and the error of the recovered normal
rows against that prescription. The split holds as a function, so it
can be differentiated on any common open observation. -/
theorem SelectedLiftedRows.three_errors {Q : SelectedMeanForcing n M ι} (K : SelectedLiftedRows (G := G) Q)
    (D : QuarticComponentData n ι N) (b : ι) (e : OpenPartialHomeomorph M X)
    (I : Finset α) (read : α → X → X → X → ℝ) (u v : X) (continuum : X → ℝ) :
    slowMeanDiscrepancy D b e Q.tensor I read u v =
      (fun z ↦ Q.observed b e z u v - K.formalMean b e u v z -
        ∑ j, (D.carrier b j z * D.principal b j u v z).re) +
      (fun z ↦ K.formalMean b e u v z - continuum z) +
      (fun z ↦ continuum z - ∑ l ∈ I, read l u v z) := by
  rw [slowMeanDiscrepancy_fourier]
  funext z
  simp only [Pi.add_apply]
  ring

/-- Local estimates for the physical sampling error and the continuum
row error, with both prices in the source tensor's two tested directions. -/
def FourierMeanErrorBounds (Q : SelectedMeanForcing n M ι) (D : QuarticComponentData n ι N)
    (chart : ι → OpenPartialHomeomorph M X) (observe : ι → Set X) (F : M → Y)
    (σ δ : ℝ) (m : ℕ) (I : Finset α) (P : α → QuarticMeanField n M) : Prop :=
  ∀ b, ∀ z ∈ observe b, ∀ k ≤ m, ∀ u v : X,
      ∃ (O : Set X) (read : α → X → X → X → ℝ) (mean : X → ℝ) (sampleFee continuumFee : ℝ),
        IsOpen O ∧ z ∈ O ∧ (∀ l ∈ I, NormalMeanReading F (chart b) σ (P l) O (read l)) ∧
        sampleFee + continuumFee ≤ D.meanError b z k * (‖u‖ * ‖v‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ Q.observed b (chart b) y u v -
          (∑ j, (D.carrier b j y * D.principal b j u v y).re) - mean y) z k δ sampleFee) ∧
        Nonempty (QuarticComponentJet (fun y ↦ mean y - ∑ l ∈ I, read l u v y) z k δ continuumFee)

/-- Separate smooth estimates of the continuum remainder and the sampling
error can be made on distinct open neighbourhoods of the same observation. -/
theorem normalMeanRemainder_of_fourier_sampling (Q : SelectedMeanForcing n M ι)
    (D : QuarticComponentData n ι N) (chart : ι → OpenPartialHomeomorph M X) (observe : ι → Set X)
    (F : M → Y) (σ δ : ℝ) (hδ : 0 ≤ δ) (m : ℕ) (I : Finset α) (P : α → QuarticMeanField n M)
    (book : FourierMeanErrorBounds Q D chart observe F σ δ m I P) :
    NormalMeanRemainder D chart observe Q.tensor F σ δ m I P := by
  intro b z hz k hk u v
  obtain ⟨O, read, mean, sampleFee, continuumFee, ho, mem, rows, total, ⟨sample⟩, ⟨continuum⟩⟩ :=
    book b z hz k hk u v
  let W := O ∩ (sample.window ∩ continuum.window)
  have openW : IsOpen W := ho.inter (sample.isOpen.inter continuum.isOpen)
  have chosen : z ∈ W := ⟨mem, sample.mem, continuum.mem⟩
  have left : W ⊆ sample.window := fun _ hy ↦ hy.2.1
  have right : W ⊆ continuum.window := fun _ hy ↦ hy.2.2
  have smaller : W ⊆ O := fun _ hy ↦ hy.1
  have restrict {V : QuarticMeanField n M} {r : X → X → X → ℝ}
      (paid : NormalMeanReading F (chart b) σ V O r) : NormalMeanReading F (chart b) σ V W r := by
    cases paid with
    | active C sub eq ann =>
      exact NormalMeanReading.active C (smaller.trans sub) (eq.mono smaller) (fun y hy ↦ ann y (smaller hy))
    | inactive off => exact NormalMeanReading.inactive (fun y hy ↦ off y (smaller hy))
  refine ⟨W, read, openW, chosen, fun l hl ↦ restrict (rows l hl), ?_⟩
  rw [Q.error_split D b (chart b) I read u v mean]
  have hs := sample.reg.mono left
  have hc := continuum.reg.mono right
  refine ⟨hs.add hc, ?_⟩
  rw [iteratedFDerivWithin_add_apply hs hc openW.uniqueDiffOn chosen]
  calc
    _ ≤ δ^k * (_ + _) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ _)
    _ ≤ sampleFee + continuumFee := by
      rw [mul_add]
      exact add_le_add (sample.restrict_bound openW chosen) (continuum.restrict_bound openW chosen)
    _ ≤ _ := total

/-- Combine the genuinely constructed physical mean with the finite integer
modes of the same new weight. Only the two remaining scalar estimates for
the continuum construction and the actual sampling enter the mean bill. -/
theorem meanReady_of_actual_fourier_sampling (Q : SelectedMeanForcing n M ι)
    (D : QuarticComponentData n ι N) (chart : ι → OpenPartialHomeomorph M X) (observe : ι → Set X)
    (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (maximal : ∀ b, chart b ∈ IsManifold.maximalAtlas IM ∞ M) (target : ∀ b, observe b ⊆ (chart b).target)
    {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : 0 ≤ δ) (m : ℕ) (I : Finset α) (P : α → QuarticMeanField n M)
    (value : ∀ b, ∀ z ∈ observe b,
      meanObservationPrice ((finiteNormalMean I P).field ∘ ((chart b).symm : X → M)) z m δ ≤ D.meanValue b z)
    (book : FourierMeanErrorBounds Q D chart observe F σ δ m I P) :
    D.MeanReady chart observe Q.tensor F σ δ m (finiteNormalMean I P) :=
  meanReady_of_normal_readings D chart observe Q.tensor F smooth maximal target hσ hδ m I P value
    (normalMeanRemainder_of_fourier_sampling Q D chart observe F σ δ hδ m I P book)

end CriticalEmbedding.Endpoint
end

