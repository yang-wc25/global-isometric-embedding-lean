import CriticalEmbedding.Endpoint.MeanFourierAssembly
import CriticalEmbedding.Convergence.Smoothing.TensorJetEvaluation
import CriticalEmbedding.Convergence.Smoothing.TensorFieldPairings
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Matrix.Mul

/-!
# Finite phase averages of the physical quartic coefficients

A common fifth root for each old primary and a common third root for
each fine primary act on both real components of every descendant.
The root tuple is constant on the manifold. Frequencies are kept in
the integer label group until their actual signed words have been
formed. The zero test on the grid only needs the degree of those words.
-/

noncomputable section

open Set Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ComplexConjugate ContDiff Topology Matrix Classical

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Correction.Phase1 Installation

abbrev PhaseExponent (O J : Type*) := (O → ℤ) × (J → ℤ)
abbrev QuarticPhaseGrid (O J : Type*) := (O → ZMod 5) × (J → ZMod 3)

variable {O J : Type*} [Fintype O] [Fintype J]

/-- Degree controls the old exponents with weight one and the fine
exponents with weight two. This bound remains valid through contractions,
including contractions in which equal ancestors have cancelled. -/
structure PhaseDegree (k : PhaseExponent O J) (a : ℕ) : Prop where
  old : ∀ i, |k.1 i| ≤ (a : ℤ)
  fine : ∀ j, 2 * |k.2 j| ≤ (a : ℤ)

namespace PhaseDegree

theorem zero (a : ℕ) : PhaseDegree (0 : PhaseExponent O J) a := by
  constructor <;> intro i <;> simp

theorem mono {k : PhaseExponent O J} {a b : ℕ} (h : PhaseDegree k a) (hab : a ≤ b) : PhaseDegree k b :=
  ⟨fun i ↦ (h.old i).trans (by exact_mod_cast hab), fun j ↦ (h.fine j).trans (by exact_mod_cast hab)⟩

theorem neg {k : PhaseExponent O J} {a : ℕ} (h : PhaseDegree k a) : PhaseDegree (-k) a := by
  constructor
  · intro i
    change |-(k.1 i)| ≤ _
    rw [abs_neg]
    exact h.old i
  · intro i
    change 2*|-(k.2 i)| ≤ _
    rw [abs_neg]
    exact h.fine i

theorem add {k l : PhaseExponent O J} {a b : ℕ} (hk : PhaseDegree k a) (hl : PhaseDegree l b) :
    PhaseDegree (k+l) (a+b) := by
  constructor
  · intro i
    change |k.1 i+l.1 i| ≤ _
    exact (abs_add_le _ _).trans (by exact_mod_cast add_le_add (hk.old i) (hl.old i))
  · intro j
    change 2*|k.2 j+l.2 j| ≤ _
    have h := abs_add_le (k.2 j) (l.2 j)
    have f := hk.fine j
    have g := hl.fine j
    push_cast
    omega

theorem sub {k l : PhaseExponent O J} {a b : ℕ} (hk : PhaseDegree k a) (hl : PhaseDegree l b) :
    PhaseDegree (k-l) (a+b) := by simpa only [sub_eq_add_neg] using hk.add hl.neg

end PhaseDegree

/-- Slow positions are genuine zero words. Conjugation and multiplication
operate on the ancestral words before their net labels are evaluated. -/
inductive PhysicalPhaseWord (O J : Type*) where
  | slow
  | old (i : O)
  | fine (j : J)
  | conjugate (w : PhysicalPhaseWord O J)
  | product (u v : PhysicalPhaseWord O J)

namespace PhysicalPhaseWord

def degree : PhysicalPhaseWord O J → ℕ
  | .slow => 0
  | .old _ => 1
  | .fine _ => 2
  | .conjugate w => w.degree
  | .product u v => u.degree + v.degree

def exponent [DecidableEq O] [DecidableEq J] : PhysicalPhaseWord O J → PhaseExponent O J
  | .slow => 0
  | .old i => (Pi.single i 1,0)
  | .fine j => (0,Pi.single j 1)
  | .conjugate w => -w.exponent
  | .product u v => u.exponent + v.exponent

theorem bounded [DecidableEq O] [DecidableEq J] (w : PhysicalPhaseWord O J) : PhaseDegree w.exponent w.degree := by
  induction w with
  | slow => exact PhaseDegree.zero 0
  | old i =>
    constructor
    · intro j
      by_cases h : j = i <;> simp [exponent, degree, Pi.single_apply, h, eq_comm]
    · intro j
      simp [exponent,degree]
  | fine i =>
    constructor
    · intro j
      simp [exponent,degree]
    · intro j
      by_cases h : j = i <;> simp [exponent, degree, Pi.single_apply, h, eq_comm]
  | conjugate _ ih => exact ih.neg
  | product _ _ ih jh => exact ih.add jh

end PhysicalPhaseWord

private def phaseResidue {ι : Type*} [Fintype ι] (N : ℕ) (k : ι → ℤ) (d : ι → ZMod N) : ZMod N :=
  dotProduct (fun i ↦ (k i : ZMod N)) d

private theorem phaseResidue_add_left {ι : Type*} [Fintype ι] (N : ℕ)
    (k l : ι → ℤ) (d : ι → ZMod N) : phaseResidue N (k+l) d = phaseResidue N k d + phaseResidue N l d := by
  simp [phaseResidue, dotProduct, add_mul, Finset.sum_add_distrib]

/-- The actual finite character. Each exponent can depend on all
previous old and fine labels of the fixed finite construction. -/
def quarticRootCharacter (k : PhaseExponent O J) : AddChar (QuarticPhaseGrid O J) ℂ where
  toFun d := ZMod.stdAddChar (phaseResidue 5 k.1 d.1) * ZMod.stdAddChar (phaseResidue 3 k.2 d.2)
  map_zero_eq_one' := by simp [phaseResidue]
  map_add_eq_mul' d e := by
    simp only [Prod.fst_add, Prod.snd_add, phaseResidue, dotProduct_add, AddChar.map_add_eq_mul]
    ring

theorem quarticRootCharacter_add (k l : PhaseExponent O J) (d : QuarticPhaseGrid O J) :
    quarticRootCharacter (k+l) d = quarticRootCharacter k d * quarticRootCharacter l d := by
  simp only [quarticRootCharacter, AddChar.coe_mk, Prod.fst_add, Prod.snd_add,
    phaseResidue_add_left, AddChar.map_add_eq_mul]
  ring

@[simp] theorem quarticRootCharacter_zero (d : QuarticPhaseGrid O J) :
    quarticRootCharacter (0 : PhaseExponent O J) d = 1 := by
  simp [quarticRootCharacter,phaseResidue,dotProduct]

theorem quarticRootCharacter_unit (k : PhaseExponent O J) (d : QuarticPhaseGrid O J) :
    ‖quarticRootCharacter k d‖ = 1 := by
  simp [quarticRootCharacter,ZMod.stdAddChar_apply,norm_mul]

theorem quarticRootCharacter_conj (k : PhaseExponent O J) (d : QuarticPhaseGrid O J) :
    conj (quarticRootCharacter k d) = quarticRootCharacter (-k) d := by
  have hz : quarticRootCharacter k d ≠ 0 := fun h ↦ by
    simpa [h] using quarticRootCharacter_unit k d
  apply mul_right_cancel₀ hz
  rw [Complex.conj_mul', quarticRootCharacter_unit, ← quarticRootCharacter_add]
  simp

/-- A single active coordinate separates this character from the
trivial character. There is no claim about distinct elements of the
whole box having distinct residue vectors. -/
theorem quarticRootCharacter_eq_zero_iff {k : PhaseExponent O J} (bound : PhaseDegree k 4) :
    quarticRootCharacter k = 0 ↔ k = 0 := by
  classical
  constructor
  · intro h
    have all := AddChar.eq_zero_iff.mp h
    apply Prod.ext
    · funext i
      have test := all (Pi.single i 1,0)
      have ch : ZMod.stdAddChar (k.1 i : ZMod 5) = ZMod.stdAddChar (0 : ZMod 5) := by
        simpa [quarticRootCharacter,phaseResidue,dotProduct_single_one] using test
      have div := (ZMod.intCast_zmod_eq_zero_iff_dvd (k.1 i) 5).mp (ZMod.injective_stdAddChar ch)
      have lim := abs_le.mp (bound.old i)
      change k.1 i = 0
      omega
    · funext j
      have test := all (0,Pi.single j 1)
      have ch : ZMod.stdAddChar (k.2 j : ZMod 3) = ZMod.stdAddChar (0 : ZMod 3) := by
        simpa [quarticRootCharacter,phaseResidue,dotProduct_single_one] using test
      have div := (ZMod.intCast_zmod_eq_zero_iff_dvd (k.2 j) 3).mp (ZMod.injective_stdAddChar ch)
      have lim := bound.fine j
      have upper := le_abs_self (k.2 j)
      have lower := neg_le_abs (k.2 j)
      change k.2 j = 0
      omega
  · rintro rfl
    exact AddChar.eq_zero_iff.mpr quarticRootCharacter_zero

theorem sum_quarticRootCharacter {k : PhaseExponent O J} (bound : PhaseDegree k 4) :
    (∑ d, quarticRootCharacter k d) = if k = 0 then (Fintype.card (QuarticPhaseGrid O J) : ℂ) else 0 := by
  classical
  rw [AddChar.sum_eq_ite]
  by_cases hz : k = 0
  · simp only [if_pos hz, if_pos ((quarticRootCharacter_eq_zero_iff bound).2 hz)]
  · simp only [if_neg hz, if_neg (fun h ↦ hz ((quarticRootCharacter_eq_zero_iff bound).1 h))]

/-- Finite phase mean as a linear operation on actual measurements. -/
def quarticPhaseAverage (O J : Type*) [Fintype O] [Fintype J] : (QuarticPhaseGrid O J → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ d, f d) / Fintype.card (QuarticPhaseGrid O J)
  map_add' f g := by simp [Finset.sum_add_distrib,add_div]
  map_smul' a f := by simp [← Finset.mul_sum, smul_eq_mul, mul_div_assoc]

theorem quarticPhaseAverage_const (c : ℝ) : quarticPhaseAverage O J (fun _ ↦ c) = c := by
  change (∑ _ : QuarticPhaseGrid O J, c) / _ = _
  simp [nsmul_eq_mul, Fintype.card_ne_zero]

theorem quarticPhaseAverage_character {k : PhaseExponent O J} (bound : PhaseDegree k 4) (c : ℂ) :
    quarticPhaseAverage O J (fun d ↦ (quarticRootCharacter k d * c).re) = if k = 0 then c.re else 0 := by
  classical
  by_cases hz : k = 0
  · subst k
    simpa only [quarticRootCharacter_zero, one_mul, if_pos rfl] using
      (quarticPhaseAverage_const (O := O) (J := J) c.re)
  change (∑ d, (quarticRootCharacter k d * c).re) / _ = _
  have parts := map_sum Complex.reCLM (fun d : QuarticPhaseGrid O J ↦ quarticRootCharacter k d * c) Finset.univ
  change (∑ d, quarticRootCharacter k d * c).re = ∑ d, (quarticRootCharacter k d * c).re at parts
  rw [← parts, ← Finset.sum_mul, sum_quarticRootCharacter bound]
  simp only [if_neg hz, zero_mul, Complex.zero_re, zero_div]

/-- Average the full complex product in two independently tested
tangent slots. Both equal-label and opposite-label terms can survive. -/
theorem quarticPhaseAverage_real_pair {k l : PhaseExponent O J} {p q : ℕ}
    (hk : PhaseDegree k p) (hl : PhaseDegree l q) (size : p+q ≤ 4) (v w : ℂ) :
    quarticPhaseAverage O J (fun d ↦ (quarticRootCharacter k d * v).re * (quarticRootCharacter l d * w).re) =
      (if k = l then (conj v*w).re/2 else 0) + (if k+l = 0 then (v*w).re/2 else 0) := by
  classical
  have split : (fun d ↦ (quarticRootCharacter k d * v).re * (quarticRootCharacter l d * w).re) =
      (1/2 : ℝ) • (fun d ↦ (quarticRootCharacter (k+l) d * (v*w)).re) +
      (1/2 : ℝ) • (fun d ↦ (quarticRootCharacter (l-k) d * (conj v*w)).re) := by
    funext d
    rw [fourier_real_product]
    have sumterm : (quarticRootCharacter k d * v) * (quarticRootCharacter l d * w) =
        quarticRootCharacter (k+l) d * (v*w) := by rw [quarticRootCharacter_add]; ring
    have diffterm : conj (quarticRootCharacter k d * v) * (quarticRootCharacter l d * w) =
        quarticRootCharacter (l-k) d * (conj v*w) := by
      rw [map_mul,sub_eq_add_neg,quarticRootCharacter_add,quarticRootCharacter_conj]
      ring
    rw [sumterm,diffterm]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [split,map_add,map_smul,map_smul,quarticPhaseAverage_character ((hk.add hl).mono size),
    quarticPhaseAverage_character ((hl.sub hk).mono (by omega))]
  by_cases h : k=l
  · subst l
    by_cases hz : k+k=0 <;> simp [hz,smul_eq_mul] <;> ring
  · have rev := Ne.symm h
    by_cases hz : k+l=0 <;> simp [h,rev,hz,sub_eq_zero,smul_eq_mul] <;> ring


/-- The complex amplitudes may already contain their carrier phases.
For a neutral pair those phases cancel exactly whenever they come from
the same additive material reading. -/
private theorem average_native_pair {k l : PhaseExponent O J} {p q : ℕ}
    (hk : PhaseDegree k p) (hl : PhaseDegree l q) (size : p+q ≤ 4)
    (a b L R : ℂ) (ua : ‖a‖ = 1) (equal : k=l → a=b) (opposite : k+l=0 → a*b=1) :
    quarticPhaseAverage O J (fun d ↦ (quarticRootCharacter k d * (a*L)).re *
      (quarticRootCharacter l d * (b*R)).re) =
      (if k=l then (conj L*R).re/2 else 0) + (if k+l=0 then (L*R).re/2 else 0) := by
  classical
  rw [quarticPhaseAverage_real_pair hk hl size]
  congr 1
  · by_cases h : k=l
    · have unit : conj a*b=1 := by rw [← equal h,Complex.conj_mul',ua]; norm_num
      simp only [if_pos h,map_mul,show conj a * conj L * (b*R) = (conj a*b)*(conj L*R) by ring,unit,one_mul]
    · simp [h]
  · by_cases h : k+l=0
    · simp only [if_pos h,show a*L*(b*R) = (a*b)*(L*R) by ring,opposite h,one_mul]
    · simp [h]

section PhysicalFields

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Demand" => SymmetricTensorSection (I := IM) (M := M)

/-- The fixed global label of each selected mode. Rotating a position
uses both of its smooth components. The unrotated quartic weight stores
smoothness of its real component; smoothness of its imaginary component
is taken from the same complex mode. -/
structure PhysicalPhaseLabels (O J : Type*) (W : QuarticWeight n M) (p : ℕ) where
  label : Fin W.count → PhaseExponent O J
  bounded : ∀ i, PhaseDegree (label i) p
  imagSmooth : ∀ i, ContMDiff IM IY ∞ (W.imagField i)

namespace PhysicalPhaseLabels

variable {W : QuarticWeight n M} {p : ℕ}

def ofWords [DecidableEq O] [DecidableEq J] (word : Fin W.count → PhysicalPhaseWord O J)
    (size : ∀ i, (word i).degree ≤ p) (smooth : ∀ i, ContMDiff IM IY ∞ (W.imagField i)) :
    PhysicalPhaseLabels O J W p :=
  ⟨fun i ↦ (word i).exponent, fun i ↦ (word i).bounded.mono (size i),smooth⟩

variable (P : PhysicalPhaseLabels O J W p)

def slot : Option (Fin W.count) → PhaseExponent O J
  | none => 0
  | some j => P.label j

theorem slot_bounded (i : Option (Fin W.count)) : PhaseDegree (P.slot i) p := by
  cases i with
  | none => exact PhaseDegree.zero p
  | some i => exact P.bounded i

/-- Multiply the actual complex position by its constant character,
before taking chart derivatives. The same root tuple is used by every
chart, slot, and ancestor. The smooth mean has the zero label. -/
def rephase (d : QuarticPhaseGrid O J) : QuarticWeight n M where
  count := W.count
  mean := W.mean
  meanSmooth := W.meanSmooth
  wavelength := W.wavelength
  realField i := (quarticRootCharacter (P.label i) d).re • W.realField i +
    (-(quarticRootCharacter (P.label i) d).im) • W.imagField i
  imagField i := (quarticRootCharacter (P.label i) d).im • W.realField i +
    (quarticRootCharacter (P.label i) d).re • W.imagField i
  realSmooth i := (contMDiff_const_rescale _ (W.realSmooth i) _).add
    (contMDiff_const_rescale _ (P.imagSmooth i) _)

theorem rephase_imag_smooth (d : QuarticPhaseGrid O J) (i : Fin W.count) :
    ContMDiff IM IY ∞ ((P.rephase d).imagField i) :=
  (contMDiff_const_rescale _ (W.realSmooth i) _).add (contMDiff_const_rescale _ (P.imagSmooth i) _)

theorem rephase_zero : P.rephase 0 = W := by
  cases W
  simp [rephase, AddChar.map_zero_eq_one]

theorem slot_matches {T : WeightCarrierTable W} (K : LiftedWeightCarriers T (PhaseExponent O J))
    («matches» : K.label = P.label) (i : Option (Fin W.count)) : K.slotLabel i = P.slot i := by
  cases i with
  | none => rfl
  | some i => exact congrFun «matches» i

private theorem velocity_combination (a b : ℝ) (R I : M → Y) (hr : ContMDiff IM IY ∞ R)
    (hi : ContMDiff IM IY ∞ I) (e : OpenPartialHomeomorph M X) (z u : X) :
    weightChartVelocity e (a • R + b • I) z u =
      a • weightChartVelocity e R z u + b • weightChartVelocity e I z u := by
  unfold weightChartVelocity actualVelocity
  rw [ambientDerivative_add _ _ (contMDiff_const_rescale R hr a) (contMDiff_const_rescale I hi b),
    ambientDerivative_const_rescale R hr, ambientDerivative_const_rescale I hi]
  rfl

/-- Coordinate of the actual real rephased velocity. All derivatives
inside its complex envelope are those of the full preselected position. -/
theorem rephase_velocity_coord {T : WeightCarrierTable W} (d : QuarticPhaseGrid O J)
    (e : OpenPartialHomeomorph M X) (i : Option (Fin W.count)) (z u : X) (c : Fin (criticalDim n)) :
    weightChartVelocity e (weightRealSlot (P.rephase d) i) z u c =
      (quarticRootCharacter (P.slot i) d *
        (weightPhaseSlot T.phase i z * weightFourierVelocity W T.phase e i z u c)).re := by
  rw [show weightPhaseSlot T.phase i z * weightFourierVelocity W T.phase e i z u c = _ from
    demodulatedVelocity_recovers (T.slot_ne_zero i z) _ _ c]
  cases i with
  | none => simp [slot,weightRealSlot,rephase]
  | some i =>
    change weightChartVelocity e (_ • W.realField i + _ • W.imagField i) z u c = _
    rw [velocity_combination _ _ _ _ (W.realSmooth i) (P.imagSmooth i)]
    change _ * weightChartVelocity e (W.realField i) z u c +
      (-_) * weightChartVelocity e (W.imagField i) z u c = _
    simp [slot,weightRealSlot,weightImagSlot,Complex.mul_re,Complex.mul_im]
    <;> ring

end PhysicalPhaseLabels

variable {A B C : QuarticWeight n M} {a b c : ℕ}

def neutralPhaseSlot (k l : PhaseExponent O J) (left right : Y × Y) : ℝ :=
  (if k=l then (inner ℝ left.1 right.1 + inner ℝ left.2 right.2)/2 else 0) +
  (if k+l=0 then (inner ℝ left.1 right.1 - inner ℝ left.2 right.2)/2 else 0)

private theorem carrier_pair_compatibility {T : WeightCarrierTable A} {U : WeightCarrierTable B}
    (K : LiftedWeightCarriers T (PhaseExponent O J)) (L : LiftedWeightCarriers U (PhaseExponent O J))
    (i : Option (Fin A.count)) (j : Option (Fin B.count)) (z : X) (same : K.angle z = L.angle z) :
    (K.slotLabel i = L.slotLabel j → weightPhaseSlot T.phase i z = weightPhaseSlot U.phase j z) ∧
    (K.slotLabel i + L.slotLabel j = 0 → weightPhaseSlot T.phase i z * weightPhaseSlot U.phase j z = 1) := by
  rw [K.slot_phase,L.slot_phase,same]
  constructor
  · intro h
    rw [h]
  · intro h
    have hz : L.angle z (K.slotLabel i) + L.angle z (L.slotLabel j) = 0 := by rw [← map_add,h,map_zero]
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,hz]
    simp

/-- One ordered Gram slot, with two independent tangent tests and the
original lifted carriers. Equal, opposite, and zero labels enter by
their own integer equalities. Their full envelopes can still depend
on ancestors which no longer occur in those net labels. -/
theorem rephased_slot_average (P : PhysicalPhaseLabels O J A a) (Q : PhysicalPhaseLabels O J B b)
    {T : WeightCarrierTable A} {U : WeightCarrierTable B}
    (K : LiftedWeightCarriers T (PhaseExponent O J)) (L : LiftedWeightCarriers U (PhaseExponent O J))
    (kp : K.label = P.label) (lq : L.label = Q.label) (size : a+b ≤ 4)
    (e : OpenPartialHomeomorph M X) (i : Option (Fin A.count)) (j : Option (Fin B.count))
    (z u v : X) (same : K.angle z = L.angle z) :
    quarticPhaseAverage O J (fun d ↦ inner ℝ
      (weightChartVelocity e (weightRealSlot (P.rephase d) i) z u)
      (weightChartVelocity e (weightRealSlot (Q.rephase d) j) z v)) =
    neutralPhaseSlot (K.slotLabel i) (L.slotLabel j) (realVelocityCoefficients T e z u i)
      (realVelocityCoefficients U e z v j) := by
  classical
  let V := weightFourierVelocity A T.phase e i z u
  let W := weightFourierVelocity B U.phase e j z v
  let x := weightPhaseSlot T.phase i z
  let y := weightPhaseSlot U.phase j z
  obtain ⟨eq,opp⟩ := carrier_pair_compatibility K L i j z same
  rw [P.slot_matches K kp i,Q.slot_matches L lq j] at eq opp ⊢
  have coord (h : Fin (criticalDim n)) :
      quarticPhaseAverage O J (fun d ↦ (quarticRootCharacter (P.slot i) d * (x * V h)).re *
        (quarticRootCharacter (Q.slot j) d * (y * W h)).re) =
        (if P.slot i=Q.slot j then (conj (V h) * W h).re/2 else 0) +
        (if P.slot i+Q.slot j=0 then (V h * W h).re/2 else 0) :=
    average_native_pair (P.slot_bounded i) (Q.slot_bounded j) size x y (V h) (W h) (T.slot_unit i z) eq opp
  have actual : (fun d ↦ inner ℝ (weightChartVelocity e (weightRealSlot (P.rephase d) i) z u)
        (weightChartVelocity e (weightRealSlot (Q.rephase d) j) z v)) =
      ∑ h : Fin (criticalDim n), fun d ↦ (quarticRootCharacter (P.slot i) d * (x*V h)).re *
          (quarticRootCharacter (Q.slot j) d * (y*W h)).re := by
    funext d
    simp only [PiLp.inner_apply,Real.inner_apply,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro h _
    rw [P.rephase_velocity_coord (T := T),Q.rephase_velocity_coord (T := U)]
    dsimp [x,y,V,W]
    ring
  rw [actual,map_sum]
  simp_rw [coord]
  unfold neutralPhaseSlot
  let r := fun h ↦ (V h).re * (W h).re
  let s := fun h ↦ (V h).im * (W h).im
  have hr : inner ℝ (realVelocityCoefficients T e z u i).1 (realVelocityCoefficients U e z v j).1 = ∑ h, r h := by
    simp only [PiLp.inner_apply,Real.inner_apply]
    apply Finset.sum_congr rfl
    intro h _
    simp [realVelocityCoefficients, r, V, W, mul_comm]
  have hs : inner ℝ (realVelocityCoefficients T e z u i).2 (realVelocityCoefficients U e z v j).2 = ∑ h, s h := by
    simp only [PiLp.inner_apply,Real.inner_apply]
    apply Finset.sum_congr rfl
    intro h _
    simp [realVelocityCoefficients, s, V, W, mul_comm]
  rw [hr,hs]
  have plus h : (conj (V h)*W h).re = r h + s h := by simp [r,s,Complex.mul_re]
  have minus h : (V h*W h).re = r h - s h := by rfl
  simp_rw [plus,minus]
  by_cases he : P.slot i = Q.slot j <;> by_cases ho : P.slot i + Q.slot j = 0 <;>
    simp [he,ho,Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.sum_div]


/-- The two disjoint copies used by the general Gram-polynomial
constructor contain zero entries on the unused side. Removing them leaves
all ordered pairs of genuine left and right slots, including their means. -/
theorem physicalGramCoefficients_mean_slots {T : WeightCarrierTable A} {U : WeightCarrierTable B}
    (K : LiftedWeightCarriers T (PhaseExponent O J)) (L : LiftedWeightCarriers U (PhaseExponent O J))
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    formalTrigMean (physicalGramCoefficients K L e z u v) =
      ∑ i : Option (Fin A.count), ∑ j : Option (Fin B.count), neutralPhaseSlot (K.slotLabel i) (L.slotLabel j)
        (realVelocityCoefficients T e z u i) (realVelocityCoefficients U e z v j) := by
  classical
  let label := jointVelocityLabels K L
  let left := jointLeftVelocity (B := B) T e z u
  let right := jointRightVelocity (A := A) U e z v
  have zeroLeft (k l : PhaseExponent O J) (b : Y × Y) :
      neutralPhaseSlot k l 0 b = 0 := by simp [neutralPhaseSlot]
  have zeroRight (k l : PhaseExponent O J) (a : Y × Y) :
      neutralPhaseSlot k l a 0 = 0 := by simp [neutralPhaseSlot]
  calc
    _ = ∑ i, ∑ j, neutralPhaseSlot (label i) (label j) (left i) (right j) := by
      rw [physicalGramCoefficients_mean]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [label, left, right, neutralPhaseSlot]
      split_ifs <;> rfl
    _ = _ := by
      simp [Fintype.sum_sum_type, label, left, right, jointVelocityLabels, jointLeftVelocity,
        jointRightVelocity, zeroLeft, zeroRight]

/-- The physical ordered pairing averaged on the finite root table is
the old coefficient list's literal cosine coefficient at zero. Only a
true left-right pair has to pay a degree budget. In particular the
third weight is not squared when it is paired with the first. -/
theorem rephased_gram_formalMean (P : PhysicalPhaseLabels O J A a) (Q : PhysicalPhaseLabels O J B b)
    {T : WeightCarrierTable A} {U : WeightCarrierTable B}
    (K : LiftedWeightCarriers T (PhaseExponent O J)) (L : LiftedWeightCarriers U (PhaseExponent O J))
    (kp : K.label = P.label) (lq : L.label = Q.label) (size : a+b ≤ 4)
    (e : OpenPartialHomeomorph M X) (z u v : X) (same : K.angle z = L.angle z) :
    quarticPhaseAverage O J (fun d ↦ inner ℝ (weightChartVelocity e (P.rephase d).field z u)
      (weightChartVelocity e (Q.rephase d).field z v)) =
      formalTrigMean (physicalGramCoefficients K L e z u v) := by
  classical
  have source : (fun d ↦ inner ℝ (weightChartVelocity e (P.rephase d).field z u)
      (weightChartVelocity e (Q.rephase d).field z v)) =
      ∑ i : Option (Fin A.count), ∑ j : Option (Fin B.count), fun d ↦ inner ℝ
        (weightChartVelocity e (weightRealSlot (P.rephase d) i) z u)
        (weightChartVelocity e (weightRealSlot (Q.rephase d) j) z v) := by
    funext d
    rw [weightChartVelocity_slot_sum (P.rephase d),weightChartVelocity_slot_sum (Q.rephase d)]
    simp only [Finset.sum_apply,sum_inner,inner_sum]
    exact Finset.sum_comm
  rw [source,physicalGramCoefficients_mean_slots]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact rephased_slot_average P Q K L kp lq size e i j z u v same

/-- In all three physical rows the same element of the finite phase grid
acts on each occurrence of a weight. In the fourth row the two ordered
first/third pairings and the second self pairing carry a common minus sign. -/
theorem quartic_forcing_finite_phase_means (P : PhysicalPhaseLabels O J A 1)
    (Q : PhysicalPhaseLabels O J B 2) (R : PhysicalPhaseLabels O J C 3) (target : Demand)
    {T : WeightCarrierTable A} {U : WeightCarrierTable B} {V : WeightCarrierTable C}
    (K : LiftedWeightCarriers T (PhaseExponent O J)) (L : LiftedWeightCarriers U (PhaseExponent O J))
    (N : LiftedWeightCarriers V (PhaseExponent O J))
    (kp : K.label = P.label) (lq : L.label = Q.label) (nr : N.label = R.label)
    (e : OpenPartialHomeomorph M X) (z u v : X) (sameB : K.angle z = L.angle z) (sameC : K.angle z = N.angle z) :
    quarticPhaseAverage O J (fun d ↦ quarticPacketComponent e u v (quarticSecondForcing target (P.rephase d)) z) =
        quarticPacketComponent e u v target.val z - formalTrigMean (physicalGramCoefficients K K e z u v) ∧
    quarticPhaseAverage O J (fun d ↦ quarticPacketComponent e u v (quarticThirdForcing (P.rephase d) (Q.rephase d)) z) =
        -(formalTrigMean (physicalGramCoefficients K L e z u v) + formalTrigMean (physicalGramCoefficients L K e z u v)) ∧
    quarticPhaseAverage O J (fun d ↦ quarticPacketComponent e u v
      (quarticFourthForcing (P.rephase d) (Q.rephase d) (R.rephase d)) z) =
        -(formalTrigMean (physicalGramCoefficients K N e z u v) +
          formalTrigMean (physicalGramCoefficients N K e z u v) + formalTrigMean (physicalGramCoefficients L L e z u v)) := by
  let g := fun (S T : QuarticPhaseGrid O J → QuarticWeight n M) d ↦
    inner ℝ (weightChartVelocity e (S d).field z u) (weightChartVelocity e (T d).field z v)
  have aa := rephased_gram_formalMean P P K K kp kp (by decide) e z u v rfl
  have ab := rephased_gram_formalMean P Q K L kp lq (by decide) e z u v sameB
  have ba := rephased_gram_formalMean Q P L K lq kp (by decide) e z u v sameB.symm
  have ac := rephased_gram_formalMean P R K N kp nr (by decide) e z u v sameC
  have ca := rephased_gram_formalMean R P N K nr kp (by decide) e z u v sameC.symm
  have bb := rephased_gram_formalMean Q Q L L lq lq (by decide) e z u v rfl
  change quarticPhaseAverage O J (((fun _ ↦ quarticPacketComponent e u v target.val z)) - g P.rephase P.rephase) = _ ∧
    quarticPhaseAverage O J (-(g P.rephase Q.rephase + g Q.rephase P.rephase)) = _ ∧
    quarticPhaseAverage O J (-(g P.rephase R.rephase + g R.rephase P.rephase + g Q.rephase Q.rephase)) = _
  simp [map_sub,map_neg,map_add,quarticPhaseAverage_const,g,aa,ab,ba,ac,ca,bb]

/-- The old neutral fourth metric coefficient before changing its sign
to form the next forcing. These are the full selected fields Y and Z,
including their slow means and all of their ancestral dependencies. -/
theorem finite_old_neutral_fourth (P : PhysicalPhaseLabels O J A 1)
    (Q : PhysicalPhaseLabels O J B 2) (R : PhysicalPhaseLabels O J C 3)
    {T : WeightCarrierTable A} {U : WeightCarrierTable B} {V : WeightCarrierTable C}
    (K : LiftedWeightCarriers T (PhaseExponent O J)) (L : LiftedWeightCarriers U (PhaseExponent O J))
    (N : LiftedWeightCarriers V (PhaseExponent O J)) (kp : K.label = P.label) (lq : L.label = Q.label) (nr : N.label = R.label)
    (e : OpenPartialHomeomorph M X) (z u v : X) (same : K.angle z = N.angle z) :
    quarticPhaseAverage O J (fun d ↦ quarticPacketComponent e u v
      (inducedMetric (I := IM) (Q.rephase d).field + metricCrossTerm (I := IM) (P.rephase d).field (R.rephase d).field) z) =
      formalTrigMean (physicalGramCoefficients L L e z u v) +
        formalTrigMean (physicalGramCoefficients K N e z u v) + formalTrigMean (physicalGramCoefficients N K e z u v) := by
  let pair := fun (S T : QuarticPhaseGrid O J → QuarticWeight n M) d ↦
    inner ℝ (weightChartVelocity e (S d).field z u) (weightChartVelocity e (T d).field z v)
  change quarticPhaseAverage O J (pair Q.rephase Q.rephase + (pair P.rephase R.rephase + pair R.rephase P.rephase)) = _
  rw [map_add,map_add]
  dsimp only [pair]
  rw [rephased_gram_formalMean Q Q L L lq lq (by decide) e z u v rfl,
    rephased_gram_formalMean P R K N kp nr (by decide) e z u v same,
    rephased_gram_formalMean R P N K nr kp (by decide) e z u v same.symm,add_assoc]


/-- Native differentiation of the same finite mean. The weights and
root multipliers are constant when the observation point changes. -/
theorem quarticPhaseAverage_jet (f : QuarticPhaseGrid O J → X → ℝ) (z : X) (k : ℕ)
    (regular : ∀ d, ContDiffAt ℝ k (f d) z) :
    iteratedFDeriv ℝ k (fun y ↦ quarticPhaseAverage O J (fun d ↦ f d y)) z =
      ((Fintype.card (QuarticPhaseGrid O J) : ℝ)⁻¹) • (∑ d, iteratedFDeriv ℝ k (f d) z) := by
  classical
  let N : ℝ := Fintype.card (QuarticPhaseGrid O J)
  have source : (fun y ↦ quarticPhaseAverage O J (fun d ↦ f d y)) = fun y ↦ N⁻¹ • ∑ d, f d y := by
    funext y
    change (∑ d, f d y)/N = N⁻¹ * _
    ring
  rw [source,iteratedFDeriv_const_smul_apply' (ContDiffAt.sum (fun d _ ↦ regular d)),
    iteratedFDeriv_fun_sum_apply (fun d _ ↦ regular d)]

private theorem smooth_bilinear_slot_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {f g : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (u v : V) :
    ContDiffOn ℝ ∞ (fun y ↦ f y u v + g y u v) s := by
  exact ((hf.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add
    ((hg.clm_apply contDiffOn_const).clm_apply contDiffOn_const)

/-- The actual neutral fourth coefficient is smooth on its native chart,
and every one of its observation derivatives is the finite average of
the derivatives of the physical, rephased metric rows. In particular no
derivative of a phase-grid label, or of a chosen representative, enters. -/
theorem finite_old_neutral_fourth_native_jet (P : PhysicalPhaseLabels O J A 1)
    (Q : PhysicalPhaseLabels O J B 2) (R : PhysicalPhaseLabels O J C 3)
    {T : WeightCarrierTable A} {U : WeightCarrierTable B} {V : WeightCarrierTable C}
    (K : LiftedWeightCarriers T (PhaseExponent O J)) (L : LiftedWeightCarriers U (PhaseExponent O J))
    (N : LiftedWeightCarriers V (PhaseExponent O J)) (kp : K.label = P.label) (lq : L.label = Q.label) (nr : N.label = R.label)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (u v : X) (same : ∀ y, K.angle y = N.angle y) :
    let neutral := fun y ↦ formalTrigMean (physicalGramCoefficients L L e y u v) +
      formalTrigMean (physicalGramCoefficients K N e y u v) + formalTrigMean (physicalGramCoefficients N K e y u v)
    let rows := fun (d : QuarticPhaseGrid O J) ↦ quarticPacketComponent e u v
      (inducedMetric (I := IM) (Q.rephase d).field + metricCrossTerm (I := IM) (P.rephase d).field (R.rephase d).field)
    ContDiffOn ℝ ∞ neutral e.target ∧ ∀ z ∈ e.target, ∀ k : ℕ, iteratedFDeriv ℝ k neutral z =
      ((Fintype.card (QuarticPhaseGrid O J) : ℝ)⁻¹) • ∑ d, iteratedFDeriv ℝ k (rows d) z := by
  intro neutral rows
  have reg (d : QuarticPhaseGrid O J) : ContDiffOn ℝ ∞ (rows d) e.target := by
    have smooth (W : QuarticWeight n M) : ContMDiff IM IY ∞ W.field :=
      (QuarticPacketFamily.ofWeights (fun _ ↦ W)).field_smooth 0
    have g := chartTensorField_inducedMetric_contDiffOn e he _ (smooth (Q.rephase d))
    have cross := chartTensorField_metricCrossTerm_contDiffOn e he _ _ (smooth (P.rephase d)) (smooth (R.rephase d))
    exact smooth_bilinear_slot_sum g cross u v
  have physical : neutral = fun y ↦ quarticPhaseAverage O J (fun d ↦ rows d y) :=
    funext fun y ↦ (finite_old_neutral_fourth P Q R K L N kp lq nr e y u v (same y)).symm
  rw [physical]
  constructor
  · let n0 : ℝ := Fintype.card (QuarticPhaseGrid O J)
    have expr : (fun y ↦ quarticPhaseAverage O J (fun d ↦ rows d y)) = fun y ↦ n0⁻¹ • ∑ d, rows d y := by
      funext y
      change (∑ d, rows d y)/n0 = n0⁻¹ * _
      ring
    rw [expr]
    exact (ContDiffOn.sum (fun d _ ↦ reg d)).const_smul _
  · intro z hz k
    exact quarticPhaseAverage_jet rows z k (fun d ↦ ((reg d).contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp))

/-- Interpret the finite set of actual carrier coordinates as two
families of integer coordinates. The inverse recombines the two
families on precisely the old and fine labels of this construction. -/
def phaseExponentEquiv : ((O ⊕ J) →₀ ℤ) ≃+ PhaseExponent O J where
  toFun k := (fun i ↦ k (.inl i), fun j ↦ k (.inr j))
  invFun k := Finsupp.equivFunOnFinite.symm (Sum.elim k.1 k.2)
  left_inv k := by ext i; cases i <;> rfl
  right_inv k := by cases k; rfl
  map_add' _ _ := rfl

/-- Reuse the lifted-angle table of an actual integer carrier.
In particular, the integer-product phase function and its material
position remain exactly the ones in the original carrier table. -/
def LiftedWeightCarriers.oldFine {W : QuarticWeight n M} {T : WeightCarrierTable W}
    (K : LiftedWeightCarriers T ((O ⊕ J) →₀ ℤ)) : LiftedWeightCarriers T (PhaseExponent O J) where
  label i := phaseExponentEquiv (K.label i)
  angle z := (K.angle z).comp phaseExponentEquiv.symm.toAddMonoidHom
  reads i z := by simpa only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]
      using K.reads i z

/-- A selected material word table supplies the global phase labels
at once when its actual integer carrier has those net exponents.
The bounds follow from the ancestral weights before any observations
or choices of the testing directions. -/
def PhysicalPhaseLabels.ofIntegerWords {W : QuarticWeight n M} {T : WeightCarrierTable W} {m : ℕ}
    [DecidableEq O] [DecidableEq J] (K : LiftedWeightCarriers T ((O ⊕ J) →₀ ℤ))
    (word : Fin W.count → PhysicalPhaseWord O J) (labels : ∀ i, phaseExponentEquiv (K.label i) = (word i).exponent)
    (size : ∀ i, (word i).degree ≤ m) (smooth : ∀ i, ContMDiff IM IY ∞ (W.imagField i)) :
    PhysicalPhaseLabels O J W m where
  label := K.oldFine.label
  bounded i := by change PhaseDegree (phaseExponentEquiv (K.label i)) m; rw [labels i]; exact (word i).bounded.mono (size i)
  imagSmooth := smooth

end PhysicalFields
end CriticalEmbedding.Endpoint
end
