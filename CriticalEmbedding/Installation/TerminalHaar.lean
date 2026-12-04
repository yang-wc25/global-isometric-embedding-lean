import CriticalEmbedding.Installation.FourPartMean
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! # Haar average of the finite terminal Fourier polynomial

The torus has period (2π) in every angular coordinate, and its Haar
measure has total mass one. Translation by a half period of any nonzero
integer character gives its two real orthogonality identities. They
identify the finite formal Gram means in H5 with actual torus integrals.
The angle instances are scoped to this namespace.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped BigOperators
open CriticalEmbedding.Coefficients.Continuation
namespace CriticalEmbedding.Installation.TerminalHaar
variable {P : Type*} [Fintype P]
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
scoped instance measurableAngle : MeasurableSpace Real.Angle := borel _
scoped instance borelAngle : BorelSpace Real.Angle := ⟨rfl⟩
scoped instance compactAngle : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*Real.pi)))

/-- The finite product of period-2π angular coordinates. -/
abbrev AngularTorus (P : Type*) := P → Real.Angle

/-- Haar measure normalized to have mass one. -/
def torusHaar (P : Type*) [Fintype P] : Measure (AngularTorus P) := addHaarMeasure ⊤

instance haarInvariant : IsAddHaarMeasure (torusHaar P) := by unfold torusHaar; infer_instance
instance haarProbability : IsProbabilityMeasure (torusHaar P) := ⟨addHaarMeasure_self⟩

/-- A nonzero integer row can be translated through a physical half turn. -/
theorem exists_half_period_shift {k : P → ℤ} (h : k ≠ 0) :
    ∃ t : AngularTorus P, integerRowCharacter k t = (Real.pi : Real.Angle) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  refine ⟨Pi.single i ((Real.pi/(k i : ℝ) : ℝ) : Real.Angle), ?_⟩
  rw [integerRowCharacter_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, ← Real.Angle.intCast_mul_eq_zsmul]
    congr 1
    have hk : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
    field_simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- Cosine has mean one on the zero row and zero elsewhere. All sine means vanish. -/
theorem row_haar_means (k : P → ℤ) :
    (∫ t : AngularTorus P, (integerRowCharacter k t).cos ∂torusHaar P) = (if k=0 then 1 else 0) ∧
    (∫ t : AngularTorus P, (integerRowCharacter k t).sin ∂torusHaar P) = 0 := by
  classical
  by_cases hk : k = 0
  · subst k
    simp
  · obtain ⟨z,hz⟩ := exists_half_period_shift hk
    simp only [hk, ite_false]
    constructor
    · apply integral_eq_zero_of_add_left_eq_neg (g := z)
      intro t
      change (integerRowCharacter k (z+t)).cos = _
      rw [map_add,hz,add_comm,Real.Angle.cos_add_pi]
    · apply integral_eq_zero_of_add_left_eq_neg (g := z)
      intro t
      change (integerRowCharacter k (z+t)).sin = _
      rw [map_add,hz,add_comm,Real.Angle.sin_add_pi]

/-- Evaluation on quotient angles, including all coefficients of repeated rows. -/
def torusPolynomial (p : ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)) (t : AngularTorus P) : ℝ :=
  (∑ k ∈ p.1.support, p.1 k * (integerRowCharacter k t).cos) +
  (∑ k ∈ p.2.support, p.2 k * (integerRowCharacter k t).sin)

/-- A finite real polynomial integrates to its constant cosine coefficient. -/
theorem torusPolynomial_integral (p : ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)) :
    (∫ t : AngularTorus P, torusPolynomial p t ∂torusHaar P) = formalTrigMean p := by
  classical
  have hcont (k : P → ℤ) : Continuous (integerRowCharacter k : AngularTorus P → Real.Angle) := by
    change Continuous (fun t : P → AddCircle (2*Real.pi) => ∑ i, k i • t i)
    exact continuous_finsetSum _ fun i _ => (continuous_zsmul (k i)).comp (continuous_apply i)
  have hc (k : P → ℤ) : Integrable (fun t : AngularTorus P => p.1 k * (integerRowCharacter k t).cos) (torusHaar P) :=
    (continuous_const.mul (Real.Angle.continuous_cos.comp (hcont k))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs (k : P → ℤ) : Integrable (fun t : AngularTorus P => p.2 k * (integerRowCharacter k t).sin) (torusHaar P) :=
    (continuous_const.mul (Real.Angle.continuous_sin.comp (hcont k))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold torusPolynomial
  rw [integral_add (integrable_finsetSum _ (fun k _ => hc k))
    (integrable_finsetSum _ (fun k _ => hs k)), integral_finsetSum _ (fun k _ => hc k),
    integral_finsetSum _ (fun k _ => hs k)]
  simp only [integral_const_mul, (row_haar_means _).1, (row_haar_means _).2, mul_zero,
    Finset.sum_const_zero, add_zero]
  simp [formalTrigMean, mul_ite]
  exact Eq.symm

/-- Evaluation at the actual angular reading equals the real physical realization. -/
theorem physical_realization {M R L : Type*} {V : M → Type*} (T : TerminalFourierData P R L M V)
    (s : ℝ) (x : M) (p : ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)) :
    torusPolynomial p (physicalTorusPhase T.slow s x) =
      trigRealize (T.physicalReading s x) p := by
  have hc (k : P → ℤ) :
      (integerRowCharacter k (physicalTorusPhase T.slow s x) : Real.Angle) =
       ((T.physicalReading s x k : ℝ) : Real.Angle) :=
    physicalIntegerCharacter k T.slow s x
  simp only [torusPolynomial, hc, Real.Angle.cos_coe, Real.Angle.sin_coe,
    trigRealize, LinearMap.coprod_apply, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

open Manifold SlowDebit TerminalFourierData
variable {M O R I L S : Type*} {V : M → Type*} {n : ℕ}
variable [TopologicalSpace M] [ChartedSpace (E n) M]
variable [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
variable (T : TerminalFourierData P R L M V) (D : FourPartData O R I L S M)

/-- The two terminal contributions of the installed tensor are integrated
on the angular torus at the same fixed material point and two tangent slots. -/
theorem family_eq_terminal_integrals (A : ℝ) (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x)
    (hm : ∀ i ∈ D.axes, Set.InjOn T.masterRow (activeMasterLabels D i))
    (hmopp : ∀ i ∈ D.axes, ∀ l ∈ activeMasterLabels D i,
      ∀ q ∈ activeMasterLabels D i, T.masterRow l + T.masterRow q ≠ 0)
    (hr : Set.InjOn T.harmonicRow (D.residual ×ˢ (Finset.univ : Finset (Fin 2)) : Finset _))
    (hropp : ∀ l ∈ D.residual ×ˢ (Finset.univ : Finset (Fin 2)),
      ∀ q ∈ D.residual ×ˢ (Finset.univ : Finset (Fin 2)), T.harmonicRow l + T.harmonicRow q ≠ 0) :
    (T.install D).family A x v w =
      A^2 * ((∑ i ∈ D.ordinary, (D.ordinaryRatio i)^2 * (D.ordinaryWeight i x)^2 *
        (mvfderiv 𝓘(ℝ,E n) (D.ordinaryPhase i) x v * mvfderiv 𝓘(ℝ,E n) (D.ordinaryPhase i) x w)) +
        D.pulseRatio^2 * (D.pulseAmplitude x)^2 * D.pulseEnergy x *
          (mvfderiv 𝓘(ℝ,E n) D.pulsePhase x v * mvfderiv 𝓘(ℝ,E n) D.pulsePhase x w)) +
      (∫ t : AngularTorus P, torusPolynomial (T.residualGram D A x v w) t ∂torusHaar P) +
      ∑ i ∈ D.axes, (∫ t : AngularTorus P, torusPolynomial (T.masterGram D A i x v w) t ∂torusHaar P) := by
  simp only [torusPolynomial_integral]
  exact T.family_eq_terminal_means D A x v w hm hmopp hr hropp

#print axioms exists_half_period_shift
#print axioms row_haar_means
#print axioms family_eq_terminal_integrals
#print axioms physical_realization

#print axioms torusPolynomial_integral
end CriticalEmbedding.Installation.TerminalHaar
