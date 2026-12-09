import CriticalEmbedding.Convergence.PhysicalIntegerPriceBudget
import CriticalEmbedding.Convergence.Smoothing.TensorJetEvaluation
import GlobalEmbedding.Paper.SymmetricBilinearDescendUnique
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The slow Levi-Civita transports of an actual mixed return give the two
stress-dual inputs of the next inverse. The stress identification is fixed
for the whole word. Its linear operator norm is paid once per application,
at every derivative order and independently of the physical widths. -/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology TensorProduct BigOperators

namespace CriticalEmbedding.Convergence
open Smoothing Installation Correction.Phase1 Endpoint

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev feedbackDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] feedbackDualSeminorm

private abbrev feedbackFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev feedbackFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] feedbackFormNorm feedbackFormSeminorm

private abbrev feedbackFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] feedbackFormSpace

private abbrev feedbackReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2300] feedbackReaderNorm

section Stress
variable {V S : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

private def feedbackSymmetricForm (B : ChartForm V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b ↦ (B a b + B b a)/2)
    (by intro a a' b; simp [add_div] <;> ring)
    (by intro r a b; simp [smul_eq_mul] <;> ring)
    (by intro a b b'; simp [add_div] <;> ring)
    (by intro r a b; simp [smul_eq_mul] <;> ring)

private theorem feedbackSymmetricForm_symm (B : ChartForm V) (a b : V) :
    feedbackSymmetricForm B a b = feedbackSymmetricForm B b a := by
  change (B a b + B b a)/2 = (B b a + B a b)/2
  rw [add_comm]

private def feedbackStressDual (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : ChartForm V) :
    StrongDual ℝ S :=
  ((symmetricBilinearDescend (feedbackSymmetricForm B) (feedbackSymmetricForm_symm B)).comp
    j.toLinearMap).toContinuousLinearMap

private theorem feedbackStressDual_product (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (B : ChartForm V) (a b : V) :
    feedbackStressDual j B (j.symm (symmetricSquareProduct V a b)) = (B a b + B b a)/2 := by
  change symmetricBilinearDescend (feedbackSymmetricForm B) (feedbackSymmetricForm_symm B)
    (j (j.symm (symmetricSquareProduct V a b))) = _
  rw [j.apply_symm_apply, symmetricBilinearDescend_product] <;> rfl

private theorem feedbackDual_ext (j : S ≃ₗ[ℝ] SymmetricSquare V) (P Q : StrongDual ℝ S)
    (read : ∀ a b, P (j.symm (symmetricSquareProduct V a b)) = Q (j.symm (symmetricSquareProduct V a b))) :
    P = Q := by
  let LP := P.toLinearMap.comp j.symm.toLinearMap
  let LQ := Q.toLinearMap.comp j.symm.toLinearMap
  have lifted : LP.comp (symmetricSquareQuotient V) = LQ.comp (symmetricSquareQuotient V) := by
    apply TensorProduct.ext'
    intro a b
    exact read a b
  have same : LP = LQ := by
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ t => exact congrArg (fun L : V ⊗[ℝ] V →ₗ[ℝ] ℝ ↦ L t) lifted
  ext s
  have h := DFunLike.congr_fun same (j s)
  change P (j.symm (j s)) = Q (j.symm (j s)) at h
  simpa only [j.symm_apply_apply] using h

/-- Fixed bounded conversion from the native two-slot norm to the original
stress dual. Only the symmetric part can be evaluated on the binary quotient. -/
def integerFeedbackStressRead (j : S ≃ₗ[ℝ] SymmetricSquare V) : ChartForm V →L[ℝ] StrongDual ℝ S :=
  LinearMap.toContinuousLinearMap
    { toFun := feedbackStressDual j
      map_add' := by
        intro B H
        apply feedbackDual_ext j
        intro a b
        simp only [ContinuousLinearMap.add_apply, feedbackStressDual_product]
        ring
      map_smul' := by
        intro r B
        apply feedbackDual_ext j
        intro a b
        simp only [RingHom.id_apply, ContinuousLinearMap.smul_apply, feedbackStressDual_product, smul_eq_mul]
        ring }

theorem integerFeedbackStressRead_product (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : ChartForm V) (a b : V) :
    integerFeedbackStressRead j B (j.symm (symmetricSquareProduct V a b)) = (B a b + B b a)/2 :=
  feedbackStressDual_product j B a b

end Stress

variable {n : ℕ} {S : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y" => E (criticalDim n)

/-- The unmodulated transport is symmetric for the actual reference map on
the solving chart. This equality uses the ordinary second derivative of G. -/
theorem integerFeedback_lc_symmetric {G : X → Y} {z : X} (smooth : ContDiffAt ℝ ∞ G z)
    (C : X → X) (a b : X) : packetLeviCivitaForm G C z a b = packetLeviCivitaForm G C z b a := by
  let D := fderiv ℝ G z
  let H := fderiv ℝ (fderiv ℝ G) z
  change inner ℝ (fderiv ℝ C z a) b + inner ℝ (fderiv ℝ C z b) a -
      2*inner ℝ ((«D».adjoint.comp «D»).inverse («D».adjoint (H a b))) (C z) =
    inner ℝ (fderiv ℝ C z b) a + inner ℝ (fderiv ℝ C z a) b -
      2*inner ℝ ((«D».adjoint.comp «D»).inverse («D».adjoint (H b a))) (C z)
  have swap : H a b = H b a := (smooth.isSymmSndFDerivAt (by simp)).eq a b
  rw [swap, add_comm]

/-- The actual next real or imaginary input. The same unscaled stress
identification is used by the next call to the integer pencil. -/
def integerFeedbackRow (j : S ≃ₗ[ℝ] SymmetricSquare X) (w : ℝ) (G : X → Y) (C : X → X) :
    X → StrongDual ℝ S :=
  ((-w) • integerFeedbackStressRead j) ∘ packetLeviCivitaForm G C

theorem integerFeedbackRow_product (j : S ≃ₗ[ℝ] SymmetricSquare X) (w : ℝ)
    {G : X → Y} {z : X} (smooth : ContDiffAt ℝ ∞ G z) (C : X → X) (a b : X) :
    integerFeedbackRow j w G C z (j.symm (symmetricSquareProduct X a b)) =
      -w * packetLeviCivitaForm G C z a b := by
  change -w * (integerFeedbackStressRead j (packetLeviCivitaForm G C z)
    (j.symm (symmetricSquareProduct X a b))) = _
  rw [integerFeedbackStressRead_product, ← integerFeedback_lc_symmetric smooth C a b]
  ring

/-- Vanishing of the actual covector on an open exterior forces both its
ordinary derivative and its Levi-Civita transport to vanish there. -/
theorem integerFeedbackRow_support (j : S ≃ₗ[ℝ] SymmetricSquare X) (w : ℝ)
    (G : X → Y) (C : X → X) {Ω K : Set X} (openΩ : IsOpen Ω) (closed : IsClosed K)
    (empty : ∀ y ∈ Ω, y ∉ K → C y = 0) : ∀ y ∈ Ω, y ∉ K → integerFeedbackRow j w G C y = 0 := by
  intro y hy out
  have same : C =ᶠ[𝓝 y] (fun _ ↦ (0 : X)) :=
    Filter.eventuallyEq_of_mem ((openΩ.inter closed.isOpen_compl).mem_nhds ⟨hy,out⟩)
      fun z hz ↦ empty z hz.1 hz.2
  have zeroD : fderiv ℝ C y = 0 := by rw [same.fderiv_eq]; simp
  have zeroL : packetLeviCivitaForm G C y = 0 := by
    ext a b
    change inner ℝ (fderiv ℝ C y a) b + inner ℝ (fderiv ℝ C y b) a - 2 * inner ℝ _ (C y) = 0
    simp only [zeroD, ContinuousLinearMap.zero_apply, empty y hy out, inner_zero_right,
      inner_zero_left, add_zero, mul_zero, sub_zero]
  change ((-w) • integerFeedbackStressRead j) (packetLeviCivitaForm G C y) = 0
  rw [zeroL, map_zero]

/-- The mixed inverse takes zero restricted rows to zero on the same chart.
These are exactly the Riesz representatives used by the placed integer mode. -/
theorem integerFeedback_inverse_support {k : ℕ} (B : X → S →L[ℝ] E k)
    (mixed : (y : X) → StrongDual ℝ X →L[ℝ] StrongDual ℝ (B y).ker)
    (TR TI : X → StrongDual ℝ S) {Ω K : Set X}
    (inj : ∀ y ∈ Ω, Function.Injective (mixed y))
    (support : ∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0) :
    let solve := fun (T : X → StrongDual ℝ S) (y : X) ↦ Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
    let sharp := (InnerProductSpace.toDual ℝ X).symm
    ∀ y ∈ Ω, y ∉ K →
      sharp ((1/2 : ℝ) • solve TI y) = 0 ∧ sharp ((-1/2 : ℝ) • solve TR y) = 0 := by
  intro solve sharp y hy out
  obtain ⟨hr,hi⟩ := support y hy out
  have inverseZero : Function.invFun (mixed y) 0 = 0 := by
    simpa only [map_zero] using Function.leftInverse_invFun (inj y hy) (0 : StrongDual ℝ X)
  have vanish (T : X → StrongDual ℝ S) (hT : T y = 0) : solve T y = 0 := by
    change Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL) = 0
    rw [hT, ContinuousLinearMap.zero_comp]
    exact inverseZero
  simp [vanish TI hi, vanish TR hr]

private theorem feedback_postcompose_jet {A B H : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : B →L[ℝ] H) (f : A → B)
    (p : ℕ) (z : A) (w ell Δ Ct : ℝ) (hw : 0 ≤ w) (hell : 0 ≤ ell)
    (regular : ContDiffAt ℝ p f z) (paid : ell^p*‖iteratedFDeriv ℝ p f z‖ ≤ Ct/(ell*Δ)) :
    ell^p*‖iteratedFDeriv ℝ p (((-w) • L) ∘ f) z‖ ≤ ‖L‖*Ct*(w/(ell*Δ)) := by
  let T := (-w) • L
  change ell^p*‖iteratedFDeriv ℝ p (T ∘ f) z‖ ≤ _
  rw [T.iteratedFDeriv_comp_left regular le_rfl]
  calc
    _ ≤ ell^p*(‖T‖*‖iteratedFDeriv ℝ p f z‖) :=
      mul_le_mul_of_nonneg_left (T.norm_compContinuousMultilinearMap_le _) (pow_nonneg hell p)
    _ = ‖T‖*(ell^p*‖iteratedFDeriv ℝ p f z‖) := by ring
    _ ≤ ‖T‖*(Ct/(ell*Δ)) := mul_le_mul_of_nonneg_left paid (norm_nonneg _)
    _ = _ := by
      dsimp only [T]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hw]
      ring

/-- Convert the slow fixed-slot jets from the physical integer solver into
the full norm paid by its next stress-dual input. The width ratio is w/ell,
and the determinant loss occurs precisely once. -/
theorem integerFeedbackRow_slow_budget (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (C : X → X)
    {Ω Z : Set X} (openΩ : IsOpen Ω) (sample : Z ⊆ Ω) {w ell Δ Ct : ℝ}
    (hw : 0 ≤ w) (hell : 0 < ell) (hΔ : 0 < Δ) (hCt : 0 ≤ Ct) (grade : ℕ)
    (regular : ∀ a b, ContDiffOn ℝ ∞ (fun y ↦ packetLeviCivitaForm G C y a b) Ω)
    (cost : ∀ a b, ∀ p ≤ grade, ∀ z ∈ Z,
      ell^p * ‖iteratedFDeriv ℝ p (fun y ↦ packetLeviCivitaForm G C y a b) z‖ ≤
        Ct/(ell*Δ) * ‖a‖ * ‖b‖) :
    ContDiffOn ℝ ∞ (integerFeedbackRow j w G C) Ω ∧ ∀ p ≤ grade, ∀ z ∈ Z,
      ell^p * ‖iteratedFDeriv ℝ p (integerFeedbackRow j w G C) z‖ ≤
        ‖integerFeedbackStressRead j‖ * Ct * (w/(ell*Δ)) := by
  let B := packetLeviCivitaForm G C
  have smoothB : ContDiffOn ℝ ∞ B Ω := contDiffOn_clm_apply.mpr fun a ↦
    contDiffOn_clm_apply.mpr (regular a)
  refine ⟨((-w) • integerFeedbackStressRead j).contDiff.comp_contDiffOn smoothB,?_⟩
  intro p hp z hz
  have localB : ContDiffAt ℝ p B z := (smoothB.contDiffAt (openΩ.mem_nhds (sample hz))).of_le (by simp)
  apply feedback_postcompose_jet (integerFeedbackStressRead j) B p z w ell Δ Ct hw hell.le localB
  exact weighted_bilinear_jet_norm_le localB hell (div_nonneg hCt (mul_nonneg hell.le hΔ.le))
    (fun a b ↦ cost a b p hp z hz)

section History
variable {k : ℕ}
local notation "Rows" => (E n → StrongDual ℝ S) × (E n → StrongDual ℝ S)

/-- The two real tangent representatives of the same mixed inverse, in the
order prescribed by the complex integer-mode principal. -/
def integerReturnCovectors (B : X → S →L[ℝ] E k)
    (mixed : (y : X) → StrongDual ℝ X →L[ℝ] StrongDual ℝ (B y).ker) (T : Rows) :
    (X → X) × (X → X) :=
  let solve := fun (P : X → StrongDual ℝ S) (y : X) ↦ Function.invFun (mixed y) ((P y).comp (B y).ker.subtypeL)
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  (fun y ↦ sharp ((1/2 : ℝ) • solve T.2 y), fun y ↦ sharp ((-1/2 : ℝ) • solve T.1 y))

/-- Once the handed source is fixed there is no further choice of the
intermediate principal rows on this word. -/
def integerReturnRows (j : S ≃ₗ[ℝ] SymmetricSquare X) (w : ℝ) (G : X → Y) (B : X → S →L[ℝ] E k)
    (mixed : (y : X) → StrongDual ℝ X →L[ℝ] StrongDual ℝ (B y).ker) (T : Rows) : ℕ → Rows
  | 0 => T
  | i+1 =>
    let previous := integerReturnCovectors B mixed (integerReturnRows j w G B mixed T i)
    (integerFeedbackRow j w G previous.1, integerFeedbackRow j w G previous.2)

/-- The principal produced by the actual mixed solver reads its two source
rows on precisely this binary quotient product. -/
def integerReturnPrincipal (j : S ≃ₗ[ℝ] SymmetricSquare X) (T : Rows) (a b z : X) : ℂ :=
  let q := j.symm (symmetricSquareProduct X a b)
  ((T.1 z q : ℝ) : ℂ) + Complex.I * ((T.2 z q : ℝ) : ℂ)

/-- Every later principal cancels the preceding slow transport of this
same carrier. This is the pointwise hypothesis of the finite metric sum. -/
theorem integerReturnRows_cancellation {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (G : M → Y) (e : OpenPartialHomeomorph M X) (j : S ≃ₗ[ℝ] SymmetricSquare X) (w : ℝ)
    (B : X → S →L[ℝ] E k) (mixed : (y : X) → StrongDual ℝ X →L[ℝ] StrongDual ℝ (B y).ker)
    (T : Rows) {z : X} (smooth : ContDiffAt ℝ ∞ (G ∘ (e.symm : X → M)) z) (i : ℕ) (a b : X) :
    let rows := integerReturnRows j w (G ∘ (e.symm : X → M)) B mixed T
    let C := integerReturnCovectors B mixed (rows i)
    integerReturnPrincipal j (rows (i+1)) a b z = -((w : ℂ)*integerPacketLC G e C.1 C.2 a b z) := by
  intro rows C
  change ((integerFeedbackRow j w _ C.1 z (j.symm (symmetricSquareProduct X a b)) : ℝ) : ℂ) +
    Complex.I * ((integerFeedbackRow j w _ C.2 z (j.symm (symmetricSquareProduct X a b)) : ℝ) : ℂ) = _
  rw [integerFeedbackRow_product j w smooth, integerFeedbackRow_product j w smooth]
  unfold integerPacketLC
  push_cast
  ring

/-- Homogeneity of the actual inverse chosen by the integer-pencil producer. -/
theorem integerMixedInverse_smul {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : U →L[ℝ] V) (bij : Function.Bijective A) (r : ℝ) (q : V) :
    Function.invFun A (r • q) = r • Function.invFun A q := by
  apply bij.injective
  rw [Function.rightInverse_invFun bij.surjective,map_smul,Function.rightInverse_invFun bij.surjective]

/-- Restricting a scaled input to the actual kernel and inverting the
same bijective mixed pencil commutes with the scaling. -/
theorem integerReturnCovectors_smul (B : X → S →L[ℝ] E k)
    (mixed : (y : X) → StrongDual ℝ X →L[ℝ] StrongDual ℝ (B y).ker)
    (T : Rows) (r : ℝ) {z : X} (bij : Function.Bijective (mixed z)) :
    (integerReturnCovectors B mixed (r • T)).1 z = r • (integerReturnCovectors B mixed T).1 z ∧
    (integerReturnCovectors B mixed (r • T)).2 z = r • (integerReturnCovectors B mixed T).2 z := by
  let solve (P : X → StrongDual ℝ S) := Function.invFun (mixed z) ((P z).comp (B z).ker.subtypeL)
  have scaled (P : X → StrongDual ℝ S) : solve (r • P) = r • solve P := by
    exact integerMixedInverse_smul (mixed z) bij r ((P z).comp (B z).ker.subtypeL)
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  have comm (d : ℝ) (P : X → StrongDual ℝ S) :
      sharp (d • solve (r • P)) = r • sharp (d • solve P) := by
    rw [scaled,smul_comm d r, map_smul]
  exact ⟨comm _ T.2,comm _ T.1⟩

/-- On the solving domain the Levi-Civita operator is homogeneous in the
actual covector field, including its first derivative. -/
theorem integerFeedbackRow_smul_germ (j : S ≃ₗ[ℝ] SymmetricSquare X) (w r : ℝ)
    (G : X → Y) (C «D» : X → X) {z : X} (germ : «D» =ᶠ[𝓝 z] r • C) :
    integerFeedbackRow j w G «D» z = r • integerFeedbackRow j w G C z := by
  have der : fderiv ℝ «D» z = r • fderiv ℝ C z := by
    rw [germ.fderiv_eq,fderiv_const_smul_field] <;> rfl
  have val : «D» z = r • C z := germ.eq_of_nhds
  have form : packetLeviCivitaForm G «D» z = r • packetLeviCivitaForm G C z := by
    ext a b
    change inner ℝ (fderiv ℝ «D» z a) b + inner ℝ (fderiv ℝ «D» z b) a - 2 * inner ℝ _ («D» z) =
      r * (inner ℝ (fderiv ℝ C z a) b + inner ℝ (fderiv ℝ C z b) a - 2 * inner ℝ _ (C z))
    rw [der,val]
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  change ((-w) • integerFeedbackStressRead j) (packetLeviCivitaForm G «D» z) = _
  rw [form,map_smul] <;> rfl

/-- The incoming data of a single finite inverse, including both full
stress-dual prices through the required order. -/
def IntegerReturnInput (Ω Z K : Set X) (ell : ℝ) (N : ℕ) (u : ℝ) (T : Rows) : Prop :=
  ContDiffOn ℝ ∞ T.1 Ω ∧ ContDiffOn ℝ ∞ T.2 Ω ∧
  (∀ y ∈ Ω, y ∉ K → T.1 y = 0 ∧ T.2 y = 0) ∧
  ∀ p ≤ N, ∀ z ∈ Z, ell^p * ‖iteratedFDeriv ℝ p T.1 z‖ ≤ u ∧ ell^p * ‖iteratedFDeriv ℝ p T.2 z‖ ≤ u

/-- Prepay the mixed solver at unit source price, independently of the
amplitudes selected later. Scaling the original two smooth source fields
by u⁻¹ gives exactly the unit-source data with the same support. -/
theorem IntegerReturnInput.normalize {Ω Z K : Set X} {ell u : ℝ} {N : ℕ} {T : Rows}
    (input : IntegerReturnInput Ω Z K ell N u T) (openΩ : IsOpen Ω) (sample : Z ⊆ Ω) (hu : 0 < u) :
    IntegerReturnInput Ω Z K ell N 1 (u⁻¹ • T) := by
  obtain ⟨sr,si,out,table⟩ := input
  have realSmooth : ContDiffOn ℝ ∞ (u⁻¹ • T).1 Ω := by
    change ContDiffOn ℝ ∞ (fun y : X => (u⁻¹ : ℝ) • T.1 y) Ω
    exact sr.const_smul (u⁻¹ : ℝ)
  have imagSmooth : ContDiffOn ℝ ∞ (u⁻¹ • T).2 Ω := by
    change ContDiffOn ℝ ∞ (fun y : X => (u⁻¹ : ℝ) • T.2 y) Ω
    exact si.const_smul (u⁻¹ : ℝ)
  refine ⟨realSmooth,imagSmooth,?_,?_⟩
  · intro z hz off
    obtain ⟨hr,hi⟩ := out z hz off
    change u⁻¹ • T.1 z = 0 ∧ u⁻¹ • T.2 z = 0
    simp only [hr,hi,smul_zero,and_self]
  · intro p hp z hz
    have pay (P : X → StrongDual ℝ S) (smooth : ContDiffOn ℝ ∞ P Ω)
        (bound : ell^p * ‖iteratedFDeriv ℝ p P z‖ ≤ u) :
        ell^p * ‖iteratedFDeriv ℝ p (u⁻¹ • P) z‖ ≤ 1 := by
      have reg : ContDiffAt ℝ p P z := (smooth.contDiffAt (openΩ.mem_nhds (sample hz))).of_le (by simp)
      rw [iteratedFDeriv_const_smul_apply reg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu)]
      calc
        _ = u⁻¹ * (ell^p * ‖iteratedFDeriv ℝ p P z‖) := by ring
        _ ≤ u⁻¹ * u := mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr hu.le)
        _ = 1 := inv_mul_cancel₀ hu.ne'
    exact ⟨pay _ sr (table p hp z hz).1,pay _ si (table p hp z hz).2⟩

/-- Recover an actual row from a normalized response on the open chart.
Its full jet and compact support scale with the same original amplitude. -/
theorem IntegerReturnInput.rescale {Ω Z K : Set X} {ell t : ℝ} {N : ℕ} {T P : Rows}
    (input : IntegerReturnInput Ω Z K ell N t T) (openΩ : IsOpen Ω) (sample : Z ⊆ Ω)
    {u : ℝ} (hu : 0 ≤ u) (read : ∀ z ∈ Ω, P.1 z = u • T.1 z ∧ P.2 z = u • T.2 z) :
    IntegerReturnInput Ω Z K ell N (t*u) P := by
  obtain ⟨sr,si,off,table⟩ := input
  have sr' := (sr.const_smul u).congr (fun z hz ↦ (read z hz).1)
  have si' := (si.const_smul u).congr (fun z hz ↦ (read z hz).2)
  refine ⟨sr',si',?_,?_⟩
  · intro z hz out
    obtain ⟨hr,hi⟩ := off z hz out
    simp only [(read z hz).1,(read z hz).2,hr,hi,smul_zero,and_self]
  · intro p hp z hz
    have pay (F H : X → StrongDual ℝ S) (smooth : ContDiffOn ℝ ∞ F Ω)
        (eq : EqOn H (u • F) Ω) (bound : ell^p * ‖iteratedFDeriv ℝ p F z‖ ≤ t) :
        ell^p * ‖iteratedFDeriv ℝ p H z‖ ≤ t*u := by
      have reg : ContDiffAt ℝ p F z := (smooth.contDiffAt (openΩ.mem_nhds (sample hz))).of_le (by simp)
      rw [((eq.eventuallyEq_of_mem (openΩ.mem_nhds (sample hz))).iteratedFDeriv ℝ p).eq_of_nhds,
        iteratedFDeriv_const_smul_apply reg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu]
      exact (show ell^p * (u * ‖iteratedFDeriv ℝ p F z‖) = (ell^p * ‖iteratedFDeriv ℝ p F z‖)*u by ring).le.trans
        (mul_le_mul_of_nonneg_right bound hu)
    exact ⟨pay _ _ sr (fun y hy ↦ (read y hy).1) (table p hp z hz).1,
      pay _ _ si (fun y hy ↦ (read y hy).2) (table p hp z hz).2⟩

/-- The fixed-slot slow outputs of one ordinary unit-priced application.
These fields are the explicit covectors of the provided source. -/
def IntegerReturnSlowTransport (Ω Z : Set X) (ell Δ : ℝ) (g : ℕ) (Ct : ℝ) (G : X → Y)
    (C : (X → X) × (X → X)) : Prop :=
  ∀ a b : X,
    ContDiffOn ℝ ∞ (fun y ↦ packetLeviCivitaForm G C.1 y a b) Ω ∧
    ContDiffOn ℝ ∞ (fun y ↦ packetLeviCivitaForm G C.2 y a b) Ω ∧
    ∀ i ≤ g, ∀ z ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i (fun y ↦ packetLeviCivitaForm G C.1 y a b) z‖ ≤ Ct/(ell*Δ)*‖a‖*‖b‖ ∧
      ell^i * ‖iteratedFDeriv ℝ i (fun y ↦ packetLeviCivitaForm G C.2 y a b) z‖ ≤ Ct/(ell*Δ)*‖a‖*‖b‖

/-- The complete finite descending-order source ledger follows from the
unit-source inverse on the original geometry. The small input is normalized
before every invocation, so the prechosen constants never depend on it. -/
theorem integerReturnRows_finite_budget (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) (B : X → S →L[ℝ] E k) (mixed : (y : X) → StrongDual ℝ X →L[ℝ] StrongDual ℝ (B y).ker)
    {Ω Z K : Set X} (openΩ : IsOpen Ω) (closed : IsClosed K) (sample : Z ⊆ Ω)
    (bij : ∀ z ∈ Ω, Function.Bijective (mixed z))
    {ell Δ w u Cslow : ℝ} (hell : 0 < ell) (hΔ : 0 < Δ) (hw : 0 < w) (hu : 0 < u) (hC : 0 ≤ Cslow)
    (m L : ℕ) (T : Rows)
    (initial : IntegerReturnInput Ω Z K ell (m+3+L) u T)
    (unit : ∀ g, m+2 ≤ g → g ≤ m+2+L → ∀ P : Rows, IntegerReturnInput Ω Z K ell (g+1) 1 P →
      IntegerReturnSlowTransport Ω Z ell Δ g Cslow G (integerReturnCovectors B mixed P)) :
    let CtEffective := max 1 (‖integerFeedbackStressRead j‖*Cslow)
    let gain := CtEffective * (w/(ell*Δ))
    let rows := integerReturnRows j w G B mixed T
    ∀ i ≤ L, IntegerReturnInput Ω Z K ell (m+3+(L-i)) (gain^i*u) (rows i) := by
  intro CtEffective gain rows
  have hg : 0 < gain := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (div_pos hw (mul_pos hell hΔ))
  intro i
  induction i with
  | zero => intro _; simpa only [rows,integerReturnRows,Nat.sub_zero,pow_zero,one_mul] using initial
  | succ i ih =>
    intro hi
    let g := m+2+(L-i)
    let v := gain^i*u
    have hv : 0 < v := mul_pos (pow_pos hg _) hu
    have grade : g+1 = m+3+(L-i) := by dsimp [g]; omega
    have next : m+3+(L-(i+1)) = g := by dsimp [g]; omega
    let old := rows i
    let P : Rows := v⁻¹ • old
    have incoming : IntegerReturnInput Ω Z K ell (g+1) v old := by
      rw [grade]; exact ih (by omega)
    have normed : IntegerReturnInput Ω Z K ell (g+1) 1 P := incoming.normalize openΩ sample hv
    let C := integerReturnCovectors B mixed P
    let D := integerReturnCovectors B mixed old
    have raw := unit g (by dsimp [g]; omega) (by dsimp [g]; omega) P normed
    have zeroC := integerFeedback_inverse_support B mixed P.1 P.2 (fun z hz ↦ (bij z hz).injective) normed.2.2.1
    let R : Rows := (integerFeedbackRow j w G C.1,integerFeedbackRow j w G C.2)
    have payR := integerFeedbackRow_slow_budget j G C.1 openΩ sample hw.le hell hΔ hC g
      (fun a b ↦ (raw a b).1) (fun a b q hq z hz ↦ ((raw a b).2.2 q hq z hz).1)
    have payI := integerFeedbackRow_slow_budget j G C.2 openΩ sample hw.le hell hΔ hC g
      (fun a b ↦ (raw a b).2.1) (fun a b q hq z hz ↦ ((raw a b).2.2 q hq z hz).2)
    have normedOut : IntegerReturnInput Ω Z K ell g gain R := by
      refine ⟨payR.1,payI.1,?_,?_⟩
      · intro z hz out
        exact ⟨integerFeedbackRow_support j w G C.1 openΩ closed (fun y hy h ↦ (zeroC y hy h).1) z hz out,
          integerFeedbackRow_support j w G C.2 openΩ closed (fun y hy h ↦ (zeroC y hy h).2) z hz out⟩
      · intro q hq z hz
        have enlarge : ‖integerFeedbackStressRead j‖*Cslow*(w/(ell*Δ)) ≤ gain :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hw.le (mul_nonneg hell.le hΔ.le))
        exact ⟨(payR.2 q hq z hz).trans enlarge,(payI.2 q hq z hz).trans enlarge⟩
    have oldEq : v • P = old := by dsimp [P]; rw [smul_smul,mul_inv_cancel₀ hv.ne',one_smul]
    have scaled (z : X) (hz : z ∈ Ω) : «D».1 z = v • C.1 z ∧ «D».2 z = v • C.2 z := by
      have s := integerReturnCovectors_smul B mixed P v (bij z hz)
      rw [oldEq] at s
      exact s
    have agree (z : X) (hz : z ∈ Ω) :
        (rows (i+1)).1 z = v • R.1 z ∧ (rows (i+1)).2 z = v • R.2 z :=
      ⟨integerFeedbackRow_smul_germ j w v G C.1 «D».1
        (Filter.eventuallyEq_of_mem (openΩ.mem_nhds hz) fun y hy ↦ (scaled y hy).1),
       integerFeedbackRow_smul_germ j w v G C.2 «D».2
        (Filter.eventuallyEq_of_mem (openΩ.mem_nhds hz) fun y hy ↦ (scaled y hy).2)⟩
    have result := normedOut.rescale openΩ sample hv.le agree
    have scale : gain^(i+1)*u = gain*v := by dsimp [v]; rw [pow_succ]; ring
    rw [next,scale]
    exact result

end History
end CriticalEmbedding.Convergence

namespace CriticalEmbedding.Convergence
open Smoothing CriticalEmbedding.Phase1
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance 2300] feedbackDualSeminorm feedbackFormNorm feedbackFormSeminorm
  feedbackFormSpace feedbackReaderNorm
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

/-- Choose the slow coefficient at unit input before any physical width,
determinant, chart, graded forcing or compact support has been supplied.
The canonical mixed-carrier estimate supplies both actual fixed-slot rows. -/
theorem exists_integerFeedback_unit_transport_price
    {«ι» J S F : Type*} {n k : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
    (g : ℕ) (P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ Cslow : ℝ, 0 ≤ Cslow ∧
    let N := g+1
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : «ι» →₀ ℤ) (φ : «ι» → Eu n → ℝ) (wavelength : «ι» → ℝ) (w : ℝ),
    0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (G : Eu n → Eu (criticalDim n)) (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k)
      (frame : Eu n → Eu k →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu k →L[ℝ] Eu k),
    ContDiffOn ℝ ∞ G Ω → (∀ x ∈ Ω, Function.Injective (fderiv ℝ G x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) G x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ G) y v z))) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ G
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ‖metricRowRightInverse (H x) (B x)‖ ≤ R_B) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    ∀ (K : Set (Eu n)) (P : (Eu n → StrongDual ℝ S) × (Eu n → StrongDual ℝ S)),
      IntegerReturnInput Ω Z K ell N 1 P →
      IntegerReturnSlowTransport Ω Z ell Δ g Cslow G (integerReturnCovectors B mixed P) := by
  classical
  obtain ⟨shape,_,choosePrice⟩ := Correction.IntegerCarriers.mixed_integer_carrier_physical_packet_weighted_transport
    («ι» := «ι») (J := J) (F := F) (p := criticalDim n) (k := k) j
  obtain ⟨adj,_,_,book⟩ := choosePrice β u g P₀ P₁ R₀ V R_B 1 F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR
    zero_le_one hF hE hcG hG₀
  let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
  let K₀ := 4 * Kj * P₀
  let M := 4 * Kj * P₁ + shape * R₀
  let W := ∑ l, ‖β l‖
  let L := W * (Fintype.card J : ℝ) * adj * V
  let b := max L (R_B * (K₀ * L + 1))
  let Ctan := (2 : ℝ)^(g+1) * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) (g+1) * b * 1
  let CΓ := GlobalEmbedding.Continuation.actualConnectionSlowConstant g cG G₀ G₀
  let Ct := 2 * (1 + (2:ℝ)^g*CΓ) * Ctan
  refine ⟨max 0 Ct,le_max_left _ _,?_⟩
  intro N ell Δ hell hΔ hΔ₁ Ω Z openΩ sample m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁
    G μ H B frame strength hG himm reserve hGj hH hs hshape row hrow hrowj hframe hstrength
    i₀ c hchart ξ mixed pencil det hframeval hright frameTable K P input a d
  obtain ⟨sr,si,_,table⟩ := input
  have result := book ell Δ hell hΔ hΔ₁ Ω Z openΩ sample m φ wavelength w hw hwℓ hfast hm
    hφ hφ₀ hφ₁ G μ H B P.1 P.2 frame strength hG himm reserve hGj hH hs hshape
    hrow hrowj sr si hframe hstrength i₀ c hchart det hframeval hright
    (fun i hi z hz ↦ ⟨(table i hi z hz).1,(table i hi z hz).2,frameTable i hi z hz⟩) a d
  refine ⟨result.1,result.2.1,?_⟩
  intro i hi z hz
  have bound := result.2.2.2.2.1 i hi z hz
  have enlarge : Ct/(ell*Δ)*‖a‖*‖d‖ ≤ max 0 Ct/(ell*Δ)*‖a‖*‖d‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right 0 Ct) (mul_nonneg hell.le hΔ.le)) (norm_nonneg _)) (norm_nonneg _)
  exact ⟨bound.1.trans enlarge,bound.2.trans enlarge⟩

/-- Nonzero determinant of the prescribed two full bases implies bijectivity
of the original dual-kernel pencil used by invFun. -/
theorem integerFeedback_bijective_of_reading {J U F V : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (β : Module.Basis J ℝ U) (u : Module.Basis J ℝ F)
    (e : F ≃L[ℝ] V) (A : U →L[ℝ] StrongDual ℝ V)
    (det : Matrix.det (fun i l ↦ A (β l) (e (u i))) ≠ 0) : Function.Bijective A := by
  classical
  let H : Matrix J J ℝ := fun i l ↦ A (β l) (e (u i))
  let read (v : StrongDual ℝ V) (i : J) := v (e (u i))
  have injectiveRead : Function.Injective read := by
    intro v t same
    have h : v.toLinearMap = t.toLinearMap := (u.map e.toLinearEquiv).ext (fun i ↦ congrFun same i)
    ext x
    exact DFunLike.congr_fun h x
  have coords (a : J → ℝ) : read (A (β.equivFun.symm a)) = H.mulVec a := by
    funext i
    let row := (ContinuousLinearMap.apply ℝ ℝ (e (u i))).comp A
    change row (β.equivFun.symm a) = ∑ l, row (β l) * a l
    rw [β.equivFun_symm_apply,map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul,smul_eq_mul,mul_comm]
  have repr (x : U) : H.mulVec (β.equivFun x) = read (A x) := by
    simpa only [LinearEquiv.symm_apply_apply] using (coords (β.equivFun x)).symm
  have unit : IsUnit H := H.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr det)
  constructor
  · intro x y eq
    apply β.equivFun.injective
    apply Matrix.mulVec_injective_iff_isUnit.mpr unit
    rw [repr x,repr y,eq]
  · intro v
    obtain ⟨a,ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit (read v)
    exact ⟨β.equivFun.symm a,injectiveRead ((coords a).trans ha)⟩

/-- A finite family of ordinary integer prices, all bought for unit input
before the width and source are supplied, pays the descending-order ledger
for the exact repeated word. The determinant guard gives the inverse used
to restore each original amplitude. -/
theorem exists_integerReturn_geometry_budget
    {«ι» J S F : Type*} {n k : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
    (grade depth : ℕ) (P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ CtEffective : ℝ, 1 ≤ CtEffective ∧
    let N := grade+3+depth
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : «ι» →₀ ℤ) (φ : «ι» → Eu n → ℝ) (wavelength : «ι» → ℝ) (w : ℝ),
    0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (G : Eu n → Eu (criticalDim n)) (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k)
      (frame : Eu n → Eu k →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu k →L[ℝ] Eu k),
    ContDiffOn ℝ ∞ G Ω → (∀ x ∈ Ω, Function.Injective (fderiv ℝ G x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) G x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ G) y v z))) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ G
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ‖metricRowRightInverse (H x) (B x)‖ ≤ R_B) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    ∀ (K : Set (Eu n)), IsClosed K →
    ∀ (T : (Eu n → StrongDual ℝ S) × (Eu n → StrongDual ℝ S)) (u₀ : ℝ), 0 < u₀ →
      IntegerReturnInput Ω Z K ell N u₀ T →
      let rows := integerReturnRows j w G B mixed T
      let gain := CtEffective * (w/(ell*Δ))
      ∀ i ≤ depth, IntegerReturnInput Ω Z K ell (grade+3+(depth-i)) (gain^i*u₀) (rows i) := by
  classical
  choose C hC book using fun g : Fin (grade+3+depth) ↦
    exists_integerFeedback_unit_transport_price («ι» := «ι») (k := k) j β u g.val
      P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR hF hE hcG hG₀
  let total := ∑ g, C g
  have ht : 0 ≤ total := Finset.sum_nonneg fun g _ ↦ hC g
  refine ⟨max 1 (‖integerFeedbackStressRead j‖*total),le_max_left _ _,?_⟩
  intro N ell Δ hell hΔ hΔ₁ Ω Z openΩ sample m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁ G μ H
    B frame strength hG himm reserve hGj hH hs hshape row hrow hrowj hframe hstrength i₀ c hchart
    ξ mixed pencil det hframeval hright frameTable K closed T u₀ hu₀ initial
  have bij (z : Eu n) (hz : z ∈ Ω) : Function.Bijective (mixed z) := by
    apply integerFeedback_bijective_of_reading β u (c.fiberEquiv z (hchart hz)) (mixed z)
    have same : (fun i l ↦ mixed z (β l) (c.fiberEquiv z (hchart hz) (u i)) : Matrix J J ℝ) =
        fun i l ↦ pencil z (β l) (c.inclusion z (u i)) := by
      funext i l
      change mixedStressCovector j (ξ z) (β l) (c.fiberEquiv z (hchart hz) (u i) : S) =
        mixedStressCovector j (ξ z) (β l) (c.inclusion z (u i))
      rw [c.inclusion_eq z (hchart hz) (u i)]
    rw [same]
    exact abs_pos.mp (hΔ.trans_le (det z hz))
  apply integerReturnRows_finite_budget j G B mixed openΩ closed sample bij hell hΔ hw hu₀ ht grade depth T initial
  intro g _ high P input
  let q : Fin (grade+3+depth) := ⟨g,by omega⟩
  have orders : g+1 ≤ N := by dsimp [N]; omega
  have raw := book q ell Δ hell hΔ hΔ₁ Ω Z openΩ sample m φ wavelength w hw hwℓ hfast hm hφ hφ₀
    (fun i hi hi' ↦ hφ₁ i hi (hi'.trans orders)) G μ H B frame strength hG himm reserve
    (fun i hi ↦ hGj i (hi.trans orders)) hH hs hshape hrow (fun d hd hd' ↦ hrowj d hd (hd'.trans orders))
    hframe hstrength i₀ c hchart det hframeval hright (fun i hi ↦ frameTable i (hi.trans orders)) K P input
  have bigger : C q/(ell*Δ) ≤ total/(ell*Δ) := div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun q _ ↦ hC q) (Finset.mem_univ q)) (mul_nonneg hell.le hΔ.le)
  intro a b
  obtain ⟨sr,si,paid⟩ := raw a b
  refine ⟨sr,si,?_⟩
  intro i hi z hz
  have grow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bigger (norm_nonneg a)) (norm_nonneg b)
  exact ⟨((paid i hi z hz).1).trans grow,((paid i hi z hz).2).trans grow⟩


end CriticalEmbedding.Convergence
end


