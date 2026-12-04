import CriticalEmbedding.Installation.NativeNaturality
import CriticalEmbedding.Installation.FourierMeanDebit
import CriticalEmbedding.Installation.FourPartDebit
import CriticalEmbedding.Coefficients.Continuation.PhysicalCharacterReadings
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # The terminal formal means in the actual four-part tensor

One real slow map supplies all master and residual integer readings.
Acceleration coefficients may live in different real inner product spaces
over different material points. The tensor data below are produced from
those coefficients and the same ratios, switches, masks and codes used
in the leading velocities.
-/

noncomputable section
open Manifold Set
open scoped BigOperators InnerProductSpace ContDiff
open CriticalEmbedding.Coefficients.Continuation

namespace CriticalEmbedding.Installation
open SlowDebit

/-- Raw integer rows and vector acceleration coefficients. -/
structure TerminalFourierData (P R L M : Type*) (V : M → Type*) where
  slow : M → P → ℝ
  primaryU : L → P → ℤ
  primaryV : L → P → ℤ
  residualRow : R → P → ℤ
  cosAccel : (j : R) → (x : M) → Fin 2 → V x
  sinAccel : (j : R) → (x : M) → Fin 2 → V x

namespace TerminalFourierData

variable {P R L M : Type*} {V : M → Type*}
variable (T : TerminalFourierData P R L M V)

def masterRow (l : L × Fin 3) : P → ℤ :=
  ![T.primaryU l.1, T.primaryV l.1, T.primaryU l.1 + T.primaryV l.1] l.2

def harmonicOrder (i : Fin 2) : ℤ := (i.val : ℤ) + 1

def harmonicRow (q : R × Fin 2) : P → ℤ := harmonicOrder q.2 • T.residualRow q.1

def read [Fintype P] (row : P → ℤ) (x : M) : ℝ :=
  dotProduct (fun i => (row i : ℝ)) (T.slow x)

/-- The actual material point and radius give an additive real reading
of the integer frequency lattice. Its quotient is the physical torus. -/
def physicalReading [Fintype P] (s : ℝ) (x : M) : (P → ℤ) →+ ℝ where
  toFun row := T.read row x / s
  map_zero' := by simp [read, dotProduct]
  map_add' a b := by simp [read, dotProduct, add_mul, Finset.sum_add_distrib, add_div]

variable {O I S : Type*} [Fintype P]
variable [∀ x, NormedAddCommGroup (V x)]
variable (D : FourPartData O R I L S M)

/-- Populate the terminal fields directly from one physical slow map and
one acceleration profile at each material point. -/
def install : FourPartData O R I L S M :=
  { D with
    primaryU := fun l => T.read (T.primaryU l)
    primaryV := fun l => T.read (T.primaryV l)
    residualPhase := fun j => T.read (T.residualRow j)
    residualEnergy := fun j x => (1/2 : ℝ) * ∑ i : Fin 2,
      (‖T.cosAccel j x i‖^2 + ‖T.sinAccel j x i‖^2)/(harmonicOrder i : ℝ)^2 }

/-- Two choices of residual acceleration at a fixed old pulse parameter
give exactly the same installed data if their weighted energies agree
pointwise. This also applies to every member of a parameter family. -/
theorem install_eq_of_preserved_energy
    (C B : (j : R) → (x : M) → Fin 2 → V x)
    (he : ∀ j x, (∑ i : Fin 2, (‖C j x i‖^2 + ‖B j x i‖^2)/(harmonicOrder i : ℝ)^2) =
      ∑ i : Fin 2, (‖T.cosAccel j x i‖^2 + ‖T.sinAccel j x i‖^2)/(harmonicOrder i : ℝ)^2) :
    ({T with cosAccel := C, sinAccel := B} : TerminalFourierData P R L M V).install D =
      T.install D := by
  have hfun : (fun j x => (1/2 : ℝ) * ∑ i : Fin 2,
      (‖C j x i‖^2 + ‖B j x i‖^2)/(harmonicOrder i : ℝ)^2) =
      (fun j x => (1/2 : ℝ) * ∑ i : Fin 2,
      (‖T.cosAccel j x i‖^2 + ‖T.sinAccel j x i‖^2)/(harmonicOrder i : ℝ)^2) :=
    funext fun j => funext fun x => congrArg ((1/2 : ℝ) * ·) (he j x)
  unfold install
  dsimp only
  rw [hfun]
  rfl

theorem masterPhase_eq_integerRead (l : L) (b : Fin 3) :
    (T.install D).masterPhase l b = T.read (T.masterRow (l,b)) := by
  funext x
  fin_cases b
  · rfl
  · rfl
  · change T.read (T.primaryU l) x + T.read (T.primaryV l) x =
      T.read (T.primaryU l + T.primaryV l) x
    simp [read, dotProduct, add_mul, Finset.sum_add_distrib]

/-- The same integer row is read on the actual period-2π torus, at every
radius including arbitrary positive native radii. -/
theorem physical_master_character (l : L) (b : Fin 3) (s : ℝ) (x : M) :
    integerRowCharacter (T.masterRow (l,b)) (physicalTorusPhase T.slow s x) =
      (((T.install D).masterPhase l b x / s : ℝ) : AddCircle (2 * Real.pi)) := by
  rw [T.masterPhase_eq_integerRead D l b]
  exact physicalIntegerCharacter _ _ _ _

theorem physical_residual_character (j : R) (s : ℝ) (x : M) :
    integerRowCharacter (T.residualRow j) (physicalTorusPhase T.slow s x) =
      (((T.install D).residualPhase j x / s : ℝ) : AddCircle (2 * Real.pi)) :=
  physicalIntegerCharacter _ _ _ _

/-- The raw acceleration energy in the tensor data is the formal mean of
the actual periodic primitive's velocity Gram on its nonzero torus row. -/
theorem installed_residualEnergy [∀ x, InnerProductSpace ℝ (V x)] (j : R) (x : M) (hb : T.residualRow j ≠ 0) :
    let U := fun i => -((harmonicOrder i : ℝ)⁻¹) • T.sinAccel j x i
    let W := fun i => ((harmonicOrder i : ℝ)⁻¹) • T.cosAccel j x i
    formalTrigMean (trigGramCoefficients Finset.univ (fun i => T.harmonicRow (j,i)) U W U W) =
      (T.install D).residualEnergy j x := by
  intro U W
  rw [show (fun i => T.harmonicRow (j,i)) = (fun i => harmonicOrder i • T.residualRow j) from rfl,
    formalTrigMean_gram_integer_row _ hb]
  exact (fourModePrimitive_debit (T.cosAccel j x) (T.sinAccel j x)).2.2.2.2

variable {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- The material master covector is read from the same differential of
the slow map, also for its composite third row. -/
theorem masterPhase_material_covector (l : L) (b : Fin 3) (x : M)
    (h : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, P → ℝ) T.slow x) (w : TangentSpace 𝓘(ℝ,E n) x) :
    mvfderiv 𝓘(ℝ,E n) ((T.install D).masterPhase l b) x w =
      dotProduct (fun i => (T.masterRow (l,b) i : ℝ)) (mvfderiv 𝓘(ℝ,E n) T.slow x w) := by
  rw [T.masterPhase_eq_integerRead]
  exact mfderiv_integerSlowReading _ _ _ h w

theorem residualPhase_material_covector (j : R) (x : M)
    (h : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, P → ℝ) T.slow x) (w : TangentSpace 𝓘(ℝ,E n) x) :
    mvfderiv 𝓘(ℝ,E n) ((T.install D).residualPhase j) x w =
      dotProduct (fun i => (T.residualRow j i : ℝ)) (mvfderiv 𝓘(ℝ,E n) T.slow x w) :=
  mfderiv_integerSlowReading _ _ _ h w

/-- Actual leading sine coefficient of one master velocity, after summing
its sites. The terminal amplitude is A times the fixed terminal ratio. -/
def masterSine (A : ℝ) (i : I) (x : M) (v : TangentSpace 𝓘(ℝ,E n) x)
    (l : L × Fin 3) : ℝ :=
  -((A * D.terminalRatio * D.masterAmplitude) * D.siteSum i x * D.code i l.1 *
    mvfderiv 𝓘(ℝ,E n) ((T.install D).masterPhase l.1 l.2) x v)

def masterGram (A : ℝ) (i : I) (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x) :=
  trigGramCoefficients (D.modes ×ˢ (Finset.univ : Finset (Fin 3))) T.masterRow
    (fun _ => (0:ℝ)) (T.masterSine D A i x v) (fun _ => 0) (T.masterSine D A i x w)

theorem masterVelocity_eq_site_sum (A : ℝ) (i : I) (x : M) (v : TangentSpace 𝓘(ℝ,E n) x)
    (θ : (P → ℤ) → ℝ) :
    (∑ σ ∈ D.sites i, D.cutoff σ x * ∑ l ∈ D.modes ×ˢ (Finset.univ : Finset (Fin 3)),
      -((A*D.terminalRatio*D.masterAmplitude)*D.code i l.1 *
        mvfderiv 𝓘(ℝ,E n) ((T.install D).masterPhase l.1 l.2) x v) * Real.sin (θ (T.masterRow l))) =
    trigWave (D.modes ×ˢ (Finset.univ : Finset (Fin 3))) T.masterRow (fun _ => (0:ℝ))
      (T.masterSine D A i x v) θ :=
  sharedAxis_site_velocity _ _ _ _ _ _ _ _ _

/-- Realization at the one physical phase is the product of the two
actual site-summed master velocities. This identity precedes separation. -/
theorem physical_master_gram (A s : ℝ) (i : I) (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x) :
    let vel := fun (z : TangentSpace 𝓘(ℝ,E n) x) =>
      ∑ σ ∈ D.sites i, D.cutoff σ x * ∑ l ∈ D.modes ×ˢ (Finset.univ : Finset (Fin 3)),
        -((A * D.terminalRatio * D.masterAmplitude) * D.code i l.1 *
          mvfderiv 𝓘(ℝ,E n) ((T.install D).masterPhase l.1 l.2) x z) *
          Real.sin ((T.install D).masterPhase l.1 l.2 x / s)
    trigRealize (T.physicalReading s x) (T.masterGram D A i x v w) = vel v * vel w := by
  intro vel
  rw [masterGram, trigRealize_gram, Real.inner_apply]
  have hvel (z : TangentSpace 𝓘(ℝ,E n) x) :
      vel z = trigWave (D.modes ×ˢ (Finset.univ : Finset (Fin 3))) T.masterRow
        (fun _ => (0:ℝ)) (T.masterSine D A i x z) (T.physicalReading s x) := by
    have hread (l : L × Fin 3) : T.physicalReading s x (T.masterRow l) =
        (T.install D).masterPhase l.1 l.2 x / s := by
      rw [T.masterPhase_eq_integerRead]
      rfl
    dsimp only [vel]
    simpa only [hread] using T.masterVelocity_eq_site_sum D A i x z (T.physicalReading s x)
  rw [hvel v, hvel w]

/-- Coincident and opposite master rows remain visible before separation. -/
theorem masterMean_allPairs [DecidableEq (P → ℤ)] (A : ℝ) (i : I) (x : M)
    (v w : TangentSpace 𝓘(ℝ,E n) x) :
    let Sₘ := D.modes ×ˢ (Finset.univ : Finset (Fin 3))
    let b := T.masterSine D A i x
    formalTrigMean (T.masterGram D A i x v w) =
      ∑ l ∈ Sₘ, ∑ q ∈ Sₘ,
        ((if T.masterRow l = T.masterRow q then b v l*b w q/2 else 0) +
         (if T.masterRow l + T.masterRow q = 0 then -(b v l*b w q)/2 else 0)) := by
  intro Sₘ b
  simp only [Sₘ, b, masterGram, formalTrigMean_gram, Real.inner_apply, mul_zero, zero_add, zero_sub]

theorem masterMean_of_separated (A : ℝ) (i : I) (x : M)
    (v w : TangentSpace 𝓘(ℝ,E n) x)
    (hk : Set.InjOn T.masterRow (D.modes ×ˢ (Finset.univ : Finset (Fin 3)) : Finset _))
    (hopp : ∀ l ∈ D.modes ×ˢ (Finset.univ : Finset (Fin 3)),
      ∀ q ∈ D.modes ×ˢ (Finset.univ : Finset (Fin 3)), T.masterRow l + T.masterRow q ≠ 0) :
    formalTrigMean (T.masterGram D A i x v w) =
      A^2 * ∑ l ∈ D.modes ×ˢ (Finset.univ : Finset (Fin 3)),
        (D.terminalRatio^2 * D.masterAmplitude^2 / 2) * (D.siteSum i x)^2 * (D.code i l.1)^2 *
          (mvfderiv 𝓘(ℝ,E n) ((T.install D).masterPhase l.1 l.2) x v *
           mvfderiv 𝓘(ℝ,E n) ((T.install D).masterPhase l.1 l.2) x w) := by
  rw [masterGram, formalTrigMean_gram_of_separated _ _ _ _ _ _ hk hopp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [masterSine, Real.inner_apply]
  ring

/-- Only labels carrying nonzero code on this axis can produce a collision
in its leading Gram. Different axes may use the same integer character. -/
def activeMasterLabels (i : I) : Finset (L × Fin 3) :=
  (D.modes ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun l => D.code i l.1 ≠ 0)

theorem masterMean_of_axis_separation (A : ℝ) (i : I) (x : M)
    (v w : TangentSpace 𝓘(ℝ,E n) x)
    (hk : Set.InjOn T.masterRow (activeMasterLabels D i))
    (hopp : ∀ l ∈ activeMasterLabels D i, ∀ q ∈ activeMasterLabels D i,
      T.masterRow l + T.masterRow q ≠ 0) :
    formalTrigMean (T.masterGram D A i x v w) =
      A^2 * ∑ l ∈ D.modes ×ˢ (Finset.univ : Finset (Fin 3)),
        (D.terminalRatio^2 * D.masterAmplitude^2 / 2) * (D.siteSum i x)^2 * (D.code i l.1)^2 *
          (mvfderiv 𝓘(ℝ,E n) ((T.install D).masterPhase l.1 l.2) x v *
           mvfderiv 𝓘(ℝ,E n) ((T.install D).masterPhase l.1 l.2) x w) := by
  classical
  rw [T.masterMean_allPairs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases hdl : D.code i l.1 = 0
  · simp [masterSine, hdl]
  have hal : l ∈ activeMasterLabels D i := Finset.mem_filter.mpr ⟨hl, hdl⟩
  rw [Finset.sum_eq_single l]
  · simp [hopp l hal l hal, masterSine]
    ring
  · intro q hq hql
    by_cases hdq : D.code i q.1 = 0
    · simp [masterSine, hdq]
    · have haq : q ∈ activeMasterLabels D i := Finset.mem_filter.mpr ⟨hq, hdq⟩
      have hne : T.masterRow l ≠ T.masterRow q := fun h => hql (hk hal haq h).symm
      simp [hne, hopp l hal q haq]
  · exact fun h => False.elim (h hl)

def residualFactor (A : ℝ) (j : R) (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) : ℝ :=
  A * D.terminalRatio * D.residualMask j x * mvfderiv 𝓘(ℝ,E n) ((T.install D).residualPhase j) x v

variable [∀ x, InnerProductSpace ℝ (V x)]

def residualCos (A : ℝ) (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) (q : R × Fin 2) : V x :=
  T.residualFactor D A q.1 x v • (-((harmonicOrder q.2 : ℝ)⁻¹) • T.sinAccel q.1 x q.2)

def residualSin (A : ℝ) (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) (q : R × Fin 2) : V x :=
  T.residualFactor D A q.1 x v • (((harmonicOrder q.2 : ℝ)⁻¹) • T.cosAccel q.1 x q.2)

def residualGram (A : ℝ) (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x) :=
  trigGramCoefficients (D.residual ×ˢ (Finset.univ : Finset (Fin 2))) T.harmonicRow
    (T.residualCos D A x v) (T.residualSin D A x v) (T.residualCos D A x w) (T.residualSin D A x w)

/-- Sum of the actual differentiated primitives with their material
covectors and masks. No character separation is used here. -/
theorem residualVelocity_eq_primitive_sum (A : ℝ) (x : M) (v : TangentSpace 𝓘(ℝ,E n) x)
    (θ : (P → ℤ) →+ ℝ) :
    trigWave (D.residual ×ˢ (Finset.univ : Finset (Fin 2))) T.harmonicRow
        (T.residualCos D A x v) (T.residualSin D A x v) θ =
      ∑ j ∈ D.residual, T.residualFactor D A j x v •
        deriv (harmonicPrimitive Finset.univ harmonicOrder (T.cosAccel j x) (T.sinAccel j x))
          (θ (T.residualRow j)) := by
  have hn (i : Fin 2) (_ : i ∈ (Finset.univ : Finset (Fin 2))) : harmonicOrder i ≠ 0 := by
    dsimp [harmonicOrder]; omega
  unfold trigWave
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  rw [(harmonicPrimitive_hasDerivAt _ _ _ _ hn _).deriv]
  have hθ (i : Fin 2) : θ (T.harmonicRow (j,i)) = (harmonicOrder i : ℝ) * θ (T.residualRow j) := by
    rw [harmonicRow, map_zsmul, zsmul_eq_mul]
  simp only [harmonicPrimitiveVelocity, trigWave, Finset.smul_sum, hθ, residualCos, residualSin, smul_add]
  apply Finset.sum_congr rfl
  intro i _
  module

/-- The residual Gram at the physical torus phase is the inner product
of two sums of actual primitive derivatives in the fibre at this point. -/
theorem physical_residual_gram (A s : ℝ) (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x) :
    let vel := fun (z : TangentSpace 𝓘(ℝ,E n) x) =>
      ∑ j ∈ D.residual, T.residualFactor D A j x z •
        deriv (harmonicPrimitive Finset.univ harmonicOrder (T.cosAccel j x) (T.sinAccel j x))
          ((T.install D).residualPhase j x / s)
    trigRealize (T.physicalReading s x) (T.residualGram D A x v w) = ⟪vel v,vel w⟫_ℝ := by
  intro vel
  rw [residualGram,trigRealize_gram,T.residualVelocity_eq_primitive_sum,T.residualVelocity_eq_primitive_sum]
  rfl

/-- Full coincident/opposite pair formula for the residual. The full
vector pairings are taken in the one physical fibre at `x`. -/
theorem residualMean_allPairs [DecidableEq (P → ℤ)] (A : ℝ) (x : M)
    (v w : TangentSpace 𝓘(ℝ,E n) x) :
    let pairs := D.residual ×ˢ (Finset.univ : Finset (Fin 2))
    let c := T.residualCos D A x
    let s := T.residualSin D A x
    formalTrigMean (T.residualGram D A x v w) =
      ∑ l ∈ pairs, ∑ q ∈ pairs,
        ((if T.harmonicRow l = T.harmonicRow q then
          (⟪c v l,c w q⟫_ℝ + ⟪s v l,s w q⟫_ℝ)/2 else 0) +
         (if T.harmonicRow l + T.harmonicRow q = 0 then
          (⟪c v l,c w q⟫_ℝ - ⟪s v l,s w q⟫_ℝ)/2 else 0)) :=
  formalTrigMean_gram _ _ _ _ _ _

theorem residualMean_of_separated (A : ℝ) (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x)
    (hk : Set.InjOn T.harmonicRow (D.residual ×ˢ (Finset.univ : Finset (Fin 2)) : Finset _))
    (hopp : ∀ l ∈ D.residual ×ˢ (Finset.univ : Finset (Fin 2)),
      ∀ q ∈ D.residual ×ˢ (Finset.univ : Finset (Fin 2)), T.harmonicRow l + T.harmonicRow q ≠ 0) :
    formalTrigMean (T.residualGram D A x v w) =
      A^2 * ∑ j ∈ D.residual, D.terminalRatio^2 * (D.residualMask j x)^2 *
        (T.install D).residualEnergy j x *
          (mvfderiv 𝓘(ℝ,E n) ((T.install D).residualPhase j) x v *
           mvfderiv 𝓘(ℝ,E n) ((T.install D).residualPhase j) x w) := by
  rw [residualGram,formalTrigMean_gram_of_separated _ _ _ _ _ _ hk hopp, Finset.sum_product,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ = A^2 * ((D.terminalRatio^2 * (D.residualMask j x)^2 *
    ((1/2) * ∑ a : Fin 2, (‖T.cosAccel j x a‖^2 + ‖T.sinAccel j x a‖^2)/(harmonicOrder a : ℝ)^2)) * _)
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [residualCos, residualSin, residualFactor, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- Two terminal summands of the same four-part tensor are now the actual
formal leading Gram means. Ordinary and pulse terms remain explicit. -/
theorem family_eq_terminal_means (A : ℝ) (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x)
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
      formalTrigMean (T.residualGram D A x v w) +
      ∑ i ∈ D.axes, formalTrigMean (T.masterGram D A i x v w) := by
  rw [(T.install D).family_apply, T.residualMean_of_separated D A x v w hr hropp]
  rw [Finset.sum_congr rfl (fun i hi => T.masterMean_of_axis_separation D A i x v w (hm i hi) (hmopp i hi))]
  rw [← Finset.mul_sum]
  simp only [mul_add]
  rfl

/-- A common fibrewise isometric transport preserves the complete formal
polynomial, including every coincident row pair at this material point. -/
theorem residualGram_isometric_transport {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : ℝ) (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x) (Q : V x →ₗᵢ[ℝ] W) :
    trigGramCoefficients (D.residual ×ˢ (Finset.univ : Finset (Fin 2))) T.harmonicRow
      (fun q => Q (T.residualCos D A x v q)) (fun q => Q (T.residualSin D A x v q))
      (fun q => Q (T.residualCos D A x w q)) (fun q => Q (T.residualSin D A x w q)) =
        T.residualGram D A x v w := by
  simp only [residualGram, trigGramCoefficients, Q.inner_map_map]

/-- For two actual maps and a maximal chart, use the native polar on the
old normal fibre. A common inclusion of the physical weak fibre into this
normal fibre suffices; it is only required at the one marked point. -/
theorem residualGram_nativeChartPolar {N : ℕ} (F G : M → E N)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (c : E n) (s : {t : ℝ // 0 < t}) (y : E n) (hy : c + (s : ℝ) • y ∈ e.target)
    (hF : MDifferentiableAt 𝓘(ℝ,E n) 𝓘(ℝ,E N) F (e.symm (c + (s : ℝ) • y)))
    (hG : MDifferentiableAt 𝓘(ℝ,E n) 𝓘(ℝ,E N) G (e.symm (c + (s : ℝ) • y))) :
    let x := e.symm (c + (s : ℝ) • y)
    let K := GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ,E n)) F x
    let L' := GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ,E n)) G x
    ∀ (_ : ‖L'.starProjection - K.starProjection‖ < 1) (j : V x →ₗᵢ[ℝ] K)
      (A : ℝ) (v w : TangentSpace 𝓘(ℝ,E n) x),
      let Q := fun z : V x => nativeChartPolar F G e c s y (j z : E N)
      trigGramCoefficients (D.residual ×ˢ (Finset.univ : Finset (Fin 2))) T.harmonicRow
        (fun q => Q (T.residualCos D A x v q)) (fun q => Q (T.residualSin D A x v q))
        (fun q => Q (T.residualCos D A x w q)) (fun q => Q (T.residualSin D A x w q)) =
        T.residualGram D A x v w := by
  intro x K L' hgap j A v w Q
  let J : V x →ₗᵢ[ℝ] L' :=
    (GlobalEmbedding.NormalPolar.actualNormalPolarEquiv L' K hgap).toLinearIsometry.comp j
  have hj (z : V x) : Q z = (J z : E N) :=
    nativeChartPolar_apply_normalEquiv F G e he c s y hy hF hG hgap (j z)
  simp_rw [hj]
  exact T.residualGram_isometric_transport D A x v w J

#print axioms install_eq_of_preserved_energy
#print axioms masterPhase_eq_integerRead
#print axioms physical_master_character
#print axioms physical_residual_character
#print axioms installed_residualEnergy
#print axioms masterPhase_material_covector
#print axioms residualPhase_material_covector
#print axioms masterVelocity_eq_site_sum
#print axioms physical_master_gram
#print axioms masterMean_allPairs
#print axioms masterMean_of_separated
#print axioms masterMean_of_axis_separation
#print axioms residualVelocity_eq_primitive_sum
#print axioms physical_residual_gram
#print axioms residualMean_allPairs
#print axioms residualMean_of_separated
#print axioms family_eq_terminal_means
#print axioms residualGram_isometric_transport
#print axioms residualGram_nativeChartPolar

end TerminalFourierData
end CriticalEmbedding.Installation
