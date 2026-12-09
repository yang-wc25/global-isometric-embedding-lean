import CriticalEmbedding.Convergence.PhysicalIntegerActiveCounts
import CriticalEmbedding.Convergence.PhysicalIntegerUnitPrices

/-!
# The character and support of a finite physical integer return

The position on one word is the actual modulation used by the mixed
inverse. Its two physical quadratures share a carrier at every feedback
application. Chart extension and summation act on spatial coefficients.
A formal material angle is left free until the physical chart is read.
-/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology TensorProduct
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1

variable {n : ℕ} {κ M : Type*} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
variable [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Label" => κ →₀ ℤ
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The same zero extension used in PlacedIntegerMode. It is defined
for real vectors and for complex coefficients. -/
def integerReturnPlace {V : Type*} [Zero V] (e : OpenPartialHomeomorph M X) (Ω : Set X) (f : X → V) : M → V := by
  classical
  exact e.source.indicator (Ω.indicator f ∘ (e : M → X))

theorem integerReturnPlace_apply {V : Type*} [Zero V] (e : OpenPartialHomeomorph M X) (Ω : Set X)
    (f : X → V) (x : M) :
    integerReturnPlace e Ω f x = if x ∈ e.source ∧ e x ∈ Ω then f (e x) else 0 := by
  classical
  by_cases hx : x ∈ e.source <;> by_cases hy : e x ∈ Ω <;> simp [integerReturnPlace,hx,hy]

def integerComplexEnvelope (P Q : X → Y) (c : Fin (criticalDim n)) (y : X) : ℂ :=
  (P y c : ℂ)+Complex.I*(Q y c : ℂ)

theorem integerModulatedPositions_complex (a : X → ℂ) (P Q : X → Y)
    (c : Fin (criticalDim n)) (y : X) :
    ((integerModulatedPositions a P Q).1 y c : ℂ) + Complex.I*((integerModulatedPositions a P Q).2 y c : ℂ) =
      a y*integerComplexEnvelope P Q c y := by
  let b := a y*integerComplexEnvelope P Q c y
  change (b.re:ℂ)+Complex.I*(b.im:ℂ) = b
  simpa only [mul_comm Complex.I] using Complex.re_add_im b

/-- Freeze an independent formal angle. The complete placed complex
position is its character times the zero-extended envelope. The angle
is absent from both spatial indicators. -/
theorem integerReturnPlace_formal_character (e : OpenPartialHomeomorph M X) (Ω : Set X)
    (label : Label) (θ : Label →+ ℝ) (P Q : X → Y) (x : M) (c : Fin (criticalDim n)) :
    let a : ℂ := Complex.exp ((θ label : ℂ)*Complex.I)
    let modes := integerModulatedPositions (fun _ ↦ a) P Q
    (integerReturnPlace e Ω modes.1 x c : ℂ)+Complex.I*(integerReturnPlace e Ω modes.2 x c : ℂ) =
      a*integerReturnPlace e Ω (integerComplexEnvelope P Q c) x := by
  classical
  intro a modes
  by_cases hx : x ∈ e.source ∧ e x ∈ Ω
  · simpa only [integerReturnPlace_apply,if_pos hx] using
      integerModulatedPositions_complex (fun _ ↦ a) P Q c (e x)
  · simp [integerReturnPlace_apply,hx]

/-- The physical positions use the evaluated material angle; inside the
native chart the exact factorization holds as a germ, with no regularity
or slow bound imposed on the envelope in this algebraic identity. -/
theorem integerReturnPlace_physical_germ (e : OpenPartialHomeomorph M X) (Ω : Set X) (openΩ : IsOpen Ω)
    (a : X → ℂ) (P Q : X → Y) (z : X) (hz : z ∈ Ω) (target : z ∈ e.target) (c : Fin (criticalDim n)) :
    let modes := integerModulatedPositions a P Q
    (fun y ↦ (integerReturnPlace e Ω modes.1 (e.symm y) c : ℂ)+Complex.I*(integerReturnPlace e Ω modes.2 (e.symm y) c : ℂ))
      =ᶠ[𝓝 z] (fun y ↦ a y*integerComplexEnvelope P Q c y) := by
  intro modes
  filter_upwards [openΩ.mem_nhds hz,e.open_target.mem_nhds target] with y hy hit
  have place : e.symm y ∈ e.source ∧ y ∈ Ω := ⟨e.map_target hit,hy⟩
  simp only [integerReturnPlace_apply,e.right_inv hit,if_pos place]
  exact integerModulatedPositions_complex a P Q c y

/-- Finite summation is performed before reading either quadrature. -/
theorem integerModulatedPositions_sum {«D» : Type*} (I : Finset «D») (a : X → ℂ) (P Q : «D» → X → Y) :
    (∑ j ∈ I, (integerModulatedPositions a (P j) (Q j)).1) = (integerModulatedPositions a (∑ j ∈ I, P j) (∑ j ∈ I, Q j)).1 ∧
    (∑ j ∈ I, (integerModulatedPositions a (P j) (Q j)).2) = (integerModulatedPositions a (∑ j ∈ I, P j) (∑ j ∈ I, Q j)).2 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    constructor <;> funext z <;> ext c <;> simp [integerModulatedPositions]
  | @insert j I hj ih =>
    simp only [Finset.sum_insert hj,ih.1,ih.2]
    constructor <;> funext z <;> ext c <;>
      simp [integerModulatedPositions,Complex.mul_re,Complex.mul_im] <;> ring

theorem integerReturnPlace_sum {«D» V : Type*} [AddCommMonoid V] (I : Finset «D»)
    (e : OpenPartialHomeomorph M X) (Ω : Set X) (U : «D» → X → V) :
    (∑ j ∈ I, integerReturnPlace e Ω (U j)) = integerReturnPlace e Ω (∑ j ∈ I, U j) := by
  classical
  funext x
  by_cases place : x ∈ e.source ∧ e x ∈ Ω <;> simp [integerReturnPlace_apply,place,Finset.sum_apply]

/-- Every feedback application may have a different envelope. The
finite sum still has precisely the original formal character. -/
theorem integerFiniteReturn_formal_character {«D» : Type*} (I : Finset «D») (e : OpenPartialHomeomorph M X) (Ω : Set X)
    (m : Label) (P Q : «D» → X → Y) (θ : Label →+ ℝ) (x : M) (c : Fin (criticalDim n)) :
    let a : ℂ := Complex.exp ((θ m : ℂ)*Complex.I)
    let R := ∑ j ∈ I, integerReturnPlace e Ω (integerModulatedPositions (fun _ ↦ a) (P j) (Q j)).1
    let T := ∑ j ∈ I, integerReturnPlace e Ω (integerModulatedPositions (fun _ ↦ a) (P j) (Q j)).2
    (R x c : ℂ)+Complex.I*(T x c : ℂ) =
      a*integerReturnPlace e Ω (integerComplexEnvelope (∑ j ∈ I,P j) (∑ j ∈ I,Q j) c) x := by
  intro a R T
  dsimp only [R,T]
  rw [integerReturnPlace_sum,integerReturnPlace_sum,(integerModulatedPositions_sum I (fun _ ↦ a) P Q).1,
    (integerModulatedPositions_sum I (fun _ ↦ a) P Q).2]
  exact integerReturnPlace_formal_character e Ω m θ _ _ x c

/-- Read C's demodulated physical full velocity directly from the same
placed finite sum. The differentiated carrier contributes its logarithmic
derivative; the cutoff, frame and each feedback envelope stay inside the
spatial derivative. -/
theorem finiteReturn_full_velocity {«D» : Type*} (I : Finset «D») (e : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (Ω : Set X) (openΩ : IsOpen Ω) (P Q : «D» → X → Y)
    (W : QuarticWeight n M) (phase : Fin W.count → X → ℂ) (i : Fin W.count)
    (WR : W.realField i = ∑ j ∈ I, integerReturnPlace e Ω (integerModulatedPositions (phase i) (P j) (Q j)).1)
    (WI : W.imagField i = ∑ j ∈ I, integerReturnPlace e Ω (integerModulatedPositions (phase i) (P j) (Q j)).2)
    (imSmooth : ContMDiff IM IY ∞ (W.imagField i))
    (z u : X) (hz : z ∈ Ω) (zt : z ∈ e.target) (c : Fin (criticalDim n))
    (reg : DifferentiableAt ℝ (integerComplexEnvelope (∑ j ∈ I, P j) (∑ j ∈ I, Q j) c) z)
    (phaseReg : DifferentiableAt ℝ (phase i) z) (nonzero : phase i z ≠ 0) :
    let C := integerComplexEnvelope (∑ j ∈ I,P j) (∑ j ∈ I,Q j) c
    weightFourierVelocity W phase e (some i) z u c =
      fderiv ℝ C z u+((phase i z)⁻¹*fderiv ℝ (phase i) z u)*C z := by
  intro C
  apply weightFourierVelocity_of_placed_envelope W phase e he i z u zt imSmooth c C reg phaseReg nonzero
  rw [WR,WI,integerReturnPlace_sum,integerReturnPlace_sum,(integerModulatedPositions_sum I (phase i) P Q).1,
    (integerModulatedPositions_sum I (phase i) P Q).2]
  exact integerReturnPlace_physical_germ e Ω openΩ (phase i) _ _ z hz zt c

section Inverse
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q : ℕ}
local notation "Rows" => (X → StrongDual ℝ S) × (X → StrongDual ℝ S)

/-- Vanishing of all real and imaginary binary products kills the entire
two stress duals. This is the first physical source, before applying the
mixing inverse or dividing by its determinant. -/
theorem integerReturnPrincipal_zero_at (j : S ≃ₗ[ℝ] SymmetricSquare X) (T : Rows) (y : X)
    (off : ∀ a b, integerReturnPrincipal j T a b y = 0) : T.1 y = 0 ∧ T.2 y = 0 := by
  have kill (U : StrongDual ℝ S) (h : ∀ a b, U (j.symm (symmetricSquareProduct X a b)) = 0) : U = 0 := by
    let L := U.toLinearMap.comp j.symm.toLinearMap
    have first : L.comp (symmetricSquareQuotient X) = 0 := by
      apply TensorProduct.ext'
      intro a b
      exact h a b
    have all : L = 0 := by
      apply LinearMap.ext
      intro t
      induction t using Submodule.Quotient.induction_on with
      | _ v => exact congrArg (fun P : X ⊗[ℝ] X →ₗ[ℝ] ℝ ↦ P v) first
    ext s
    have val := DFunLike.congr_fun all (j s)
    change U (j.symm (j s)) = 0 at val
    change U s = 0
    simpa only [j.symm_apply_apply] using val
  constructor
  · apply kill
    intro a b
    simpa [integerReturnPrincipal,Complex.mul_re] using congrArg Complex.re (off a b)
  · apply kill
    intro a b
    simpa [integerReturnPrincipal,Complex.mul_im] using congrArg Complex.im (off a b)

/-- No feedback source appears on an open set on which the initial
dual rows vanish. The mixed inverse is taken only on its actual guard.
The next LC source differentiates the zero covectors on that open set. -/
theorem integerReturnRows_zero_on (j : S ≃ₗ[ℝ] SymmetricSquare X) (w : ℝ) (G : X → Y)
    (B : X → S →L[ℝ] E q) (mixed : (y : X) → StrongDual ℝ X →L[ℝ] StrongDual ℝ (B y).ker)
    (T : Rows) (U : Set X) (openU : IsOpen U) (inj : ∀ y ∈ U, Injective (mixed y))
    (initial : ∀ y ∈ U, T.1 y = 0 ∧ T.2 y = 0) (d : ℕ) :
    let rows := integerReturnRows j w G B mixed T d
    (∀ y ∈ U, rows.1 y = 0 ∧ rows.2 y = 0) ∧
      ∀ y ∈ U, (integerReturnCovectors B mixed rows).1 y = 0 ∧ (integerReturnCovectors B mixed rows).2 y = 0 := by
  have cov (P : Rows) (hp : ∀ y ∈ U, P.1 y = 0 ∧ P.2 y = 0) :
      ∀ y ∈ U, (integerReturnCovectors B mixed P).1 y = 0 ∧ (integerReturnCovectors B mixed P).2 y = 0 := by
    intro y hy
    exact integerFeedback_inverse_support B mixed P.1 P.2 (K := ∅) inj (fun z hz _ ↦ hp z hz) y hy (by simp)
  induction d with
  | zero => exact ⟨initial,cov T initial⟩
  | succ d ih =>
    let rows := integerReturnRows j w G B mixed T d
    let C := integerReturnCovectors B mixed rows
    have step (y : X) (hy : y ∈ U) :
        integerFeedbackRow j w G C.1 y = 0 ∧ integerFeedbackRow j w G C.2 y = 0 := by
      exact ⟨integerFeedbackRow_support j w G C.1 openU isClosed_empty
          (fun z hz _ ↦ (ih.2 z hz).1) y hy (by simp),
        integerFeedbackRow_support j w G C.2 openU isClosed_empty
          (fun z hz _ ↦ (ih.2 z hz).2) y hy (by simp)⟩
    exact ⟨step,cov _ step⟩

/-- The literal finite geometry of the actual local inverse. Its output
envelopes are Homogeneity.integerCarrierEnvelopes of Feedback.integerReturnRows. -/
structure IntegerWordGeometry (S : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    (n q : ℕ) where
  quotient : S ≃ₗ[ℝ] SymmetricSquare (E n)
  frequency : E n → StrongDual ℝ (E n)
  metric : E n → S ≃L[ℝ] StrongDual ℝ S
  shape : E n → S →L[ℝ] E q
  frame : E n → E q →L[ℝ] E (criticalDim n)
  strength : E n → E q →L[ℝ] E q
  reference : E n → E (criticalDim n)
  slope : ℝ
  width : ℝ

namespace IntegerWordGeometry
variable («D» : IntegerWordGeometry S n q)

def mixed (y : X) : StrongDual ℝ X →L[ℝ] StrongDual ℝ («D».shape y).ker :=
  normedMixedStressPencil «D».quotient («D».shape y) («D».frequency y)

def rows (T : Rows) (d : ℕ) : Rows :=
  integerReturnRows «D».quotient «D».width «D».reference «D».shape «D».mixed T d

def envelopes (T : Rows) (d : ℕ) : (X → Y) × (X → Y) :=
  integerCarrierEnvelopes «D».quotient «D».frequency «D».metric «D».shape «D».frame «D».strength «D».reference
    «D».slope «D».width («D».rows T d)

def positions (T : Rows) (a : X → ℂ) (d : ℕ) : (X → Y) × (X → Y) :=
  integerModulatedPositions a («D».envelopes T d).1 («D».envelopes T d).2

theorem positions_zero_on (T : Rows) (a : X → ℂ) (U : Set X) (openU : IsOpen U)
    (inj : ∀ y ∈ U, Injective («D».mixed y)) (initial : ∀ y ∈ U, T.1 y = 0 ∧ T.2 y = 0)
    (d : ℕ) (y : X) (hy : y ∈ U) : («D».positions T a d).1 y = 0 ∧ («D».positions T a d).2 y = 0 := by
  let R := «D».rows T d
  let C := integerReturnCovectors «D».shape «D».mixed R
  have van := integerReturnRows_zero_on «D».quotient «D».width «D».reference «D».shape «D».mixed T U openU inj initial d
  have rows₀ : R.1 y = 0 ∧ R.2 y = 0 := van.1 y hy
  have cov₀ : C.1 y = 0 ∧ C.2 y = 0 := van.2 y hy
  have env₀ (sign : ℝ) :
      integerCarrierEnvelopeAt «D».quotient («D».frequency y) («D».metric y) («D».shape y) («D».frame y) («D».strength y)
        (fderiv ℝ «D».reference y) «D».slope «D».width sign 0 0 0 = 0 := by
    simpa only [zero_smul] using integerCarrierEnvelopeAt_source_smul «D».quotient
      («D».frequency y) («D».metric y) («D».shape y) («D».frame y) («D».strength y)
      (fderiv ℝ «D».reference y) «D».slope «D».width sign 0 0 0 0
  have left : («D».envelopes T d).1 y = 0 := by
    change integerCarrierEnvelopeAt _ _ _ _ _ _ _ _ _ _ (C.1 y) (C.2 y) (R.1 y) = 0
    rw [cov₀.1,cov₀.2,rows₀.1]; exact env₀ _
  have right : («D».envelopes T d).2 y = 0 := by
    change integerCarrierEnvelopeAt _ _ _ _ _ _ _ _ _ _ (C.2 y) (C.1 y) (R.2 y) = 0
    rw [cov₀.2,cov₀.1,rows₀.2]; exact env₀ _
  constructor <;> ext c <;> simp [positions,integerModulatedPositions,left,right]

end IntegerWordGeometry

/-- A coefficient of the true real Fourier table in the complex convention
Re(exp(iθ) (A-iB)). The opposite orientation is included in both slots. -/
def foldedIntegerSource (f : (Label →₀ ℝ) × (Label →₀ ℝ)) (m : Label) : ℂ :=
  ((f.1 m+f.1 (-m) : ℝ):ℂ)-Complex.I*((f.2 m-f.2 (-m) : ℝ):ℂ)

open scoped ComplexConjugate in
/-- Reversing a Fourier character conjugates the coefficient read from the same table. -/
theorem foldedIntegerSource_neg (f : (Label →₀ ℝ) × (Label →₀ ℝ)) (m : Label) :
    foldedIntegerSource f (-m) = conj (foldedIntegerSource f m) := by
  apply Complex.ext <;> simp [foldedIntegerSource, Complex.mul_re, Complex.mul_im] <;> ring

theorem foldedIntegerSource_ne_zero_iff (f : (Label →₀ ℝ) × (Label →₀ ℝ)) (m : Label) :
    foldedIntegerSource f m ≠ 0 ↔ f.1 m+f.1 (-m) ≠ 0 ∨ f.2 m-f.2 (-m) ≠ 0 := by
  classical
  constructor
  · intro h
    by_cases re : f.1 m+f.1 (-m) = 0
    · exact Or.inr (fun im ↦ h (by simp [foldedIntegerSource,re,im]))
    · exact Or.inl re
  · intro h vanish
    rcases h with re | im
    · exact re (by simpa [foldedIntegerSource,Complex.mul_re] using congrArg Complex.re vanish)
    · apply im
      have reverse : f.2 (-m) - f.2 m = 0 := by
        simpa [foldedIntegerSource,Complex.mul_im] using congrArg Complex.im vanish
      exact sub_eq_zero.mpr (sub_eq_zero.mp reverse).symm

private theorem actual_integer_word_source_support_of_zero
    («D» : IntegerWordGeometry S n q) (T : Rows) (depth : ℕ) (m : Label) (a : X → ℂ)
    (F : M → Y) (e ob : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (hob : ob ∈ maximalAtlas IM ∞ M)
    (Ω Z K : Set X) (openΩ : IsOpen Ω) (target : Ω ⊆ e.target)
    (injective : ∀ y ∈ Ω, Injective («D».mixed y)) (grade : ℕ) (value velocity error : ℝ)
    (principal transport : X → X → X → ℂ)
    (packet : PlacedIntegerMode F e Ω Z K «D».slope «D».width grade value velocity error a principal transport
      (∑ d : Fin (depth+1), («D».positions T a d.val).1) (∑ d : Fin (depth+1), («D».positions T a d.val).2))
    (source : X → X → X → (Label →₀ ℝ) × (Label →₀ ℝ))
    (O : Set X) (openO : IsOpen O) (obTarget : O ⊆ ob.target)
    (readZero : ∀ y ∈ Ω, e.symm y ∈ ob.source → ob (e.symm y) ∈ O →
      (∀ u v, foldedIntegerSource (source u v (ob (e.symm y))) m = 0) → T.1 y = 0 ∧ T.2 y = 0)
    (z : X) (hz : z ∈ O)
    (active : ob.symm z ∈ tsupport packet.mode.realField ∪ tsupport packet.mode.imagField) :
    ∃ y ∈ O, ∃ u v, foldedIntegerSource (source u v y) m ≠ 0 := by
  classical
  by_contra absent
  push_neg at absent
  let R := (ob : M → X) ∘ (e.symm : X → M)
  let G := e.target ∩ (e.symm : X → M) ⁻¹' ob.source
  let U := (G ∩ R ⁻¹' O) ∩ Ω
  have og : IsOpen G := e.isOpen_inter_preimage_symm ob.open_source
  have smooth : ContDiffOn ℝ ∞ R G := maximalTransition_contDiffOn hob he
  have op : IsOpen U := (smooth.continuousOn.isOpen_inter_preimage og openO).inter openΩ
  have first (y : X) (hy : y ∈ U) : T.1 y = 0 ∧ T.2 y = 0 := by
    exact readZero y hy.2 hy.1.1.2 hy.1.2 (fun u v ↦ absent (R y) hy.1.2 u v)
  have localZero (d : Fin (depth+1)) (y : X) (hy : y ∈ U) :=
    «D».positions_zero_on T a U op (fun y hy ↦ injective y hy.2) first d.val y hy
  have next (x : M) (hx : x ∈ ob.source) (inside : ob x ∈ O) :
      packet.mode.realField x = 0 ∧ packet.mode.imagField x = 0 := by
    rw [packet.realPlacement,packet.imagPlacement]
    change integerReturnPlace e Ω _ x = 0 ∧ integerReturnPlace e Ω _ x = 0
    rw [integerReturnPlace_apply,integerReturnPlace_apply]
    by_cases hit : x ∈ e.source ∧ e x ∈ Ω
    · have src : e.symm (e x) ∈ ob.source := (e.left_inv hit.1).symm ▸ hx
      have live : ob (e.symm (e x)) ∈ O := by rw [e.left_inv hit.1]; exact inside
      have atX : e x ∈ U := ⟨⟨⟨target hit.2,src⟩,live⟩,hit.2⟩
      simp only [if_pos hit,Finset.sum_apply]
      exact ⟨Finset.sum_eq_zero (fun d _ ↦ (localZero d (e x) atX).1),
        Finset.sum_eq_zero (fun d _ ↦ (localZero d (e x) atX).2)⟩
    · simp [hit]
  have point : ob.symm z ∈ ob.source := ob.map_target (obTarget hz)
  have neighborhood : ob.source ∩ (ob : M → X) ⁻¹' O ∈ 𝓝 (ob.symm z) :=
    inter_mem (ob.open_source.mem_nhds point)
      ((ob.continuousOn.continuousAt (ob.open_source.mem_nhds point))
        (openO.mem_nhds (by simpa only [ob.right_inv (obTarget hz)] using hz)))
  have realOff : packet.mode.realField =ᶠ[𝓝 (ob.symm z)] 0 :=
    Filter.eventuallyEq_of_mem neighborhood (fun x hx ↦ (next x hx.1 hx.2).1)
  have imagOff : packet.mode.imagField =ᶠ[𝓝 (ob.symm z)] 0 :=
    Filter.eventuallyEq_of_mem neighborhood (fun x hx ↦ (next x hx.1 hx.2).2)
  exact active.elim (notMem_tsupport_iff_eventuallyEq.mpr realOff) (notMem_tsupport_iff_eventuallyEq.mpr imagOff)


/-- If the elected scalar row is absent on the observer's open set, the
whole actual returned position has zero germ there. The initial reading
uses the same two pushed tangent slots as the Fourier forcing. The
observation chart need not be the solving chart. -/
theorem actual_integer_word_source_support
    («D» : IntegerWordGeometry S n q) (T : Rows) (depth : ℕ) (m : Label) (a : X → ℂ)
    (F : M → Y) (e ob : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (hob : ob ∈ maximalAtlas IM ∞ M)
    (Ω Z K : Set X) (openΩ : IsOpen Ω) (target : Ω ⊆ e.target)
    (injective : ∀ y ∈ Ω, Injective («D».mixed y)) (grade : ℕ) (value velocity error : ℝ)
    (principal transport : X → X → X → ℂ)
    (packet : PlacedIntegerMode F e Ω Z K «D».slope «D».width grade value velocity error a principal transport
      (∑ d : Fin (depth+1), («D».positions T a d.val).1) (∑ d : Fin (depth+1), («D».positions T a d.val).2))
    (source : X → X → X → (Label →₀ ℝ) × (Label →₀ ℝ)) (weight : X → ℂ)
    (O : Set X) (openO : IsOpen O) (obTarget : O ⊆ ob.target)
    (read : ∀ y ∈ Ω, e.symm y ∈ ob.source → ob (e.symm y) ∈ O → ∀ u v,
      let transition := (ob : M → X) ∘ (e.symm : X → M)
      integerReturnPrincipal «D».quotient T u v y = weight y *
        foldedIntegerSource (source (fderiv ℝ transition y u) (fderiv ℝ transition y v) (transition y)) m)
    (z : X) (hz : z ∈ O)
    (active : ob.symm z ∈ tsupport packet.mode.realField ∪ tsupport packet.mode.imagField) :
    ∃ y ∈ O, ∃ u v, foldedIntegerSource (source u v y) m ≠ 0 := by
  apply actual_integer_word_source_support_of_zero «D» T depth m a F e ob he hob Ω Z K openΩ target
    injective grade value velocity error principal transport packet source O openO obTarget _ z hz active
  intro y hy here inside absent
  apply integerReturnPrincipal_zero_at «D».quotient T y
  intro u v
  rw [read y hy here inside u v]
  exact mul_eq_zero_of_right _ (absent _ _)

end Inverse

section Selected
local notation "Forcing" => X → X → X → (Label →₀ ℝ) × (Label →₀ ℝ)

/-- Use all pairs of tangent directions at once. A chosen nonzero
orientation is a label of a genuinely nonzero coefficient on the
observation patch in at least one pair of directions. -/
def selectedReturnWordSet (P : Finset κ) (k : ℕ) (O : Set X) (f : Forcing) : Finset Label :=
  integerPatchActive P k {t : X × X × X | t.1 ∈ O} (fun t ↦ f t.2.1 t.2.2 t.1)

theorem selectedReturnWordSet_spec {P : Finset κ} {k : ℕ} {O : Set X} {f : Forcing}
    {m : Label} (hm : m ∈ selectedReturnWordSet P k O f) :
    m ≠ 0 ∧ m.support ⊆ P ∧ (∑ j ∈ m.support, |(m j : ℝ)|) ≤ (k:ℝ) ∧
      ∃ y ∈ O, ∃ u v, foldedIntegerSource (f u v y) m ≠ 0 := by
  classical
  have original := orientIntegerRows_subset _ hm
  obtain ⟨word,nz,t,hO,read⟩ := Finset.mem_filter.mp original
  have size := integerPrimaryWords_support_mass word
  exact ⟨nz,size.1,size.2,t.1,hO,t.2.1,t.2.2,(foldedIntegerSource_ne_zero_iff _ _).2 read⟩

theorem selectedReturnWordSet_complete {P : Finset κ} {k : ℕ} {O : Set X} {f : Forcing}
    (words : ∀ y ∈ O, ∀ u v, IntegerTableOn P k (f u v y)) {y : X} (hy : y ∈ O)
    (u v : X) {m : Label} (hm : m ≠ 0) (active : foldedIntegerSource (f u v y) m ≠ 0) :
    ∃! a, a ∈ selectedReturnWordSet P k O f ∧ (m = a ∨ m = -a) := by
  exact integerPatchActive_complete (O := {t : X × X × X | t.1 ∈ O})
    (f := fun t ↦ f t.2.1 t.2.2 t.1) (fun t ht ↦ words t.1 ht t.2.1 t.2.2)
    (z := (y,u,v)) hy hm ((foldedIntegerSource_ne_zero_iff _ _).1 active)

/-- Slot choices may repeat a source word on different physical pieces.
The number of actual modes is N; only the distinct material characters
are counted by selectedReturnWordSet. -/
theorem selectedPhysicalWeight_uses_source {N : ℕ} (P : Finset κ) (k : ℕ) (O : Set X) (f : Forcing)
    (pieces : Fin N → {m // m ∈ selectedReturnWordSet P k O f}) (w : Fin N → ℝ)
    (mean : QuarticMeanField n M) (mode : Fin N → QuarticModeField n M)
    (φ : κ → X → ℝ) (wavelength : κ → ℝ) (ob : OpenPartialHomeomorph M X) :
    let W := QuarticWeight.fromComponents w mean mode
    let lift := LiftedWeightCarriers.integer W (fun i ↦ (pieces i).1) φ wavelength
    PhysicalReturnUsesSource lift ob O f := by
  intro W lift z hz i _active
  obtain ⟨_,_,_,y,hy,u,v,nonzero⟩ := selectedReturnWordSet_spec (pieces i).2
  exact Or.inr ⟨y,hy,u,v,(foldedIntegerSource_ne_zero_iff _ _).1 nonzero⟩

/-- Costs over pieces count a repeated label once per physical piece,
with its actual multiplicity. The sum over distinct labels on the right
does not discard any component of the original position. -/
theorem selectedReturn_cost_by_piece {A : Type*} [DecidableEq A] {N : ℕ}
    (S : Finset A) (pieces : Fin N → {a // a ∈ S}) (u : Fin N → ℝ) :
    (∑ i, u i) = ∑ a ∈ S, ∑ i ∈ Finset.univ.filter (fun i => (pieces i).1 = a), u i := by
  classical
  calc
    _ = ∑ i, ∑ a ∈ S, if (pieces i).1 = a then u i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      symm
      rw [Finset.sum_eq_single (pieces i).1]
      · simp
      · intro a _ ne
        simp [Ne.symm ne]
      · exact fun out ↦ (out (pieces i).2).elim
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_filter]

end Selected

section Packets
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q : ℕ}
local notation "Rows" => (X → StrongDual ℝ S) × (X → StrongDual ℝ S)
local notation "Forcing" => X → X → X → (Label →₀ ℝ) × (Label →₀ ℝ)

/-- A piece of the actual combined packet from
exists_combinedIntegerWord_of_geometry. Its local sums, first principal
and surviving LC error are specified by the original physical inverse. -/
structure PhysicalReturnWordPiece (S : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (q : ℕ) (F : M → Y) (e : OpenPartialHomeomorph M X) (m : Label) (φ : κ → X → ℝ) («λ₀» : κ → ℝ) where
  geometry : IntegerWordGeometry S n q
  sameReference : geometry.reference = F ∘ (e.symm : X → M)
  firstSource : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)
  domain : Set X
  observed : Set X
  body : Set X
  openDomain : IsOpen domain
  inChart : domain ⊆ e.target
  depth : ℕ
  grade : ℕ
  value : ℝ
  velocity : ℝ
  error : ℝ
  paid :
    let carrier := materialIntegerPhase m φ «λ₀»
    let solved := geometry.rows firstSource
    let last := integerReturnCovectors geometry.shape geometry.mixed (solved depth)
    PlacedIntegerMode F e domain observed body geometry.slope geometry.width grade value velocity error
      carrier (integerReturnPrincipal geometry.quotient firstSource) (integerPacketLC F e last.1 last.2)
      (∑ d : Fin (depth+1), (geometry.positions firstSource carrier d.val).1)
      (∑ d : Fin (depth+1), (geometry.positions firstSource carrier d.val).2)

/-- The actual complex position is the parent formal character times the
sum of this inverse's unmodulated envelopes on its native buffer. -/
theorem _root_.CriticalEmbedding.Convergence.PhysicalReturnWordPiece.position_germ
    {F : M → Y} {e : OpenPartialHomeomorph M X} {m : Label} {φ : κ → X → ℝ}
    {wavelength : κ → ℝ} (piece : PhysicalReturnWordPiece S q F e m φ wavelength)
    (z : X) (hz : z ∈ piece.domain) (c : Fin (criticalDim n)) :
    let C : ℕ → (X → Y) × (X → Y) := fun d ↦ piece.geometry.envelopes piece.firstSource d
    (fun y ↦ (piece.paid.mode.realField (e.symm y) c : ℂ)+Complex.I*(piece.paid.mode.imagField (e.symm y) c : ℂ))
      =ᶠ[𝓝 z] (fun y ↦ materialIntegerPhase m φ wavelength y * integerComplexEnvelope
        (∑ j : Fin (piece.depth+1), (C j.val).1) (∑ j : Fin (piece.depth+1), (C j.val).2) c y) := by
  intro C
  rw [piece.paid.realPlacement,piece.paid.imagPlacement]
  let a := materialIntegerPhase m φ wavelength
  let P := fun d : Fin (piece.depth+1) ↦ (C d.val).1
  let Q := fun d : Fin (piece.depth+1) ↦ (C d.val).2
  have sum := integerModulatedPositions_sum Finset.univ a P Q
  change (fun y ↦ (integerReturnPlace e piece.domain (∑ j, (integerModulatedPositions a (P j) (Q j)).1) (e.symm y) c : ℂ) +
    Complex.I*(integerReturnPlace e piece.domain (∑ j, (integerModulatedPositions a (P j) (Q j)).2) (e.symm y) c : ℂ)) =ᶠ[𝓝 z] _
  rw [sum.1,sum.2]
  exact integerReturnPlace_physical_germ e piece.domain piece.openDomain a _ _ z hz (piece.inChart hz) c

/-- This packet's full chart velocity on the same physical mode of the
emerging weight. Its carrier is evaluated at the unchanged integer word. -/
theorem _root_.CriticalEmbedding.Convergence.PhysicalReturnWordPiece.full_velocity
    {F : M → Y} {e : OpenPartialHomeomorph M X} {m : Label} {φ : κ → X → ℝ}
    {wavelength : κ → ℝ} (piece : PhysicalReturnWordPiece S q F e m φ wavelength)
    (he : e ∈ maximalAtlas IM ∞ M) (W : QuarticWeight n M) (phase : Fin W.count → X → ℂ)
    (i : Fin W.count) (hr : W.realField i = piece.paid.mode.realField) (hi : W.imagField i = piece.paid.mode.imagField)
    (same : phase i = materialIntegerPhase m φ wavelength) (z u : X) (hz : z ∈ piece.domain) (c : Fin (criticalDim n))
    (phaseReg : DifferentiableAt ℝ (materialIntegerPhase m φ wavelength) z)
    (reg : DifferentiableAt ℝ (integerComplexEnvelope
      (∑ d : Fin (piece.depth+1), (piece.geometry.envelopes piece.firstSource d.val).1)
      (∑ d : Fin (piece.depth+1), (piece.geometry.envelopes piece.firstSource d.val).2) c) z) :
    let a := materialIntegerPhase m φ wavelength
    let C := integerComplexEnvelope (∑ d : Fin (piece.depth+1), (piece.geometry.envelopes piece.firstSource d.val).1)
      (∑ d : Fin (piece.depth+1), (piece.geometry.envelopes piece.firstSource d.val).2) c
    weightFourierVelocity W phase e (some i) z u c =
      fderiv ℝ C z u + ((a z)⁻¹*fderiv ℝ a z u)*C z := by
  intro a C
  have nz : a z ≠ 0 := fun h ↦ by
    have norm := materialIntegerPhase_unit m φ wavelength z
    change ‖a z‖ = 1 at norm
    rw [h,norm_zero] at norm
    exact zero_ne_one norm
  have actual := weightFourierVelocity_of_placed_envelope W phase e he i z u (piece.inChart hz)
    (by rw [hi]; exact piece.paid.imagSmooth) c C reg (by rw [same]; exact phaseReg) (by rw [same]; exact nz)
    (by rw [hr,hi,same]; exact piece.position_germ z hz c)
  simpa only [same] using actual


/-- From actual combined returns on a family of solving charts to the
physical source-use premise for any observing chart. The equality tested
at the first row is a two-slot Fourier coefficient identity. Its vanishing
propagates through every feedback and the zero extension. No support
hypothesis on the completed modes is required. -/
theorem actualWordWeight_uses_source {N : ℕ} (F : M → Y) (e : Fin N → OpenPartialHomeomorph M X)
    (he : ∀ i, e i ∈ maximalAtlas IM ∞ M) (m : Fin N → Label) (φ : Fin N → κ → X → ℝ)
    («λ₀» : Fin N → κ → ℝ) (p : ∀ i, PhysicalReturnWordPiece S q F (e i) (m i) (φ i) («λ₀» i))
    (mean : QuarticMeanField n M) (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (obφ : κ → X → ℝ) («obλ» : κ → ℝ) (O : Set X) (openO : IsOpen O) (inside : O ⊆ ob.target)
    (source : Forcing) (mask : Fin N → X → ℂ)
    (inverse : ∀ i y, y ∈ (p i).domain → Injective ((p i).geometry.mixed y))
    (first : ∀ i y, y ∈ (p i).domain → (e i).symm y ∈ ob.source → ob ((e i).symm y) ∈ O → ∀ u v,
      let R := (ob : M → X) ∘ ((e i).symm : X → M)
      integerReturnPrincipal (p i).geometry.quotient (p i).firstSource u v y = mask i y *
        foldedIntegerSource (source (fderiv ℝ R y u) (fderiv ℝ R y v) (R y)) (m i)) :
    let W := QuarticWeight.fromComponents (fun i ↦ (p i).geometry.width) mean (fun i ↦ (p i).paid.mode)
    PhysicalReturnUsesSource (LiftedWeightCarriers.integer W m obφ «obλ») ob O source := by
  intro W z hz i active
  right
  obtain ⟨y,hy,u,v,present⟩ := actual_integer_word_source_support (p i).geometry (p i).firstSource (p i).depth
    (m i) (materialIntegerPhase (m i) (φ i) («λ₀» i)) F (e i) ob (he i) hob
    (p i).domain (p i).observed (p i).body (p i).openDomain (p i).inChart (inverse i)
    (p i).grade (p i).value (p i).velocity (p i).error _ _ (p i).paid source (mask i) O openO inside (first i) z hz active
  exact ⟨y,hy,u,v,(foldedIntegerSource_ne_zero_iff _ _).1 present⟩

end Packets

section BinarySource
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev integerWordDualSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := ℝ)

attribute [local instance 2300] integerWordDualSeminorm

private abbrev integerWordFormSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ)

attribute [local instance 2300] integerWordFormSeminorm


local notation "Form" => ChartForm X
local notation "Forcing" => X → X → X → (Label →₀ ℝ) × (Label →₀ ℝ)

/-- The continuous real-linear operators whose values are exactly the
two full velocity coefficients defined in MeanFourierAssembly. -/
def fullIntegerVelocityOperators {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (z : X) (i : Option (Fin W.count)) : (X →L[ℝ] Y) × (X →L[ℝ] Y) :=
  let real := (actualVelocity (I := IM) (weightRealSlot W i) (e.symm z)).comp (inverseChartTangent e z)
  let imag := (actualVelocity (I := IM) (weightImagSlot W i) (e.symm z)).comp (inverseChartTangent e z)
  let a := (weightPhaseSlot T.phase i z)⁻¹
  (a.re • real-a.im • imag,(-a.im) • real-a.re • imag)

theorem fullIntegerVelocityOperators_apply {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (z u : X) (i : Option (Fin W.count)) :
    ((fullIntegerVelocityOperators T e z i).1 u,(fullIntegerVelocityOperators T e z i).2 u) =
      realVelocityCoefficients T e z u i := by
  apply Prod.ext <;> ext c <;>
    simp [fullIntegerVelocityOperators,realVelocityCoefficients,weightFourierVelocity,weightChartVelocity,
      demodulatedVelocity,Complex.mul_re,Complex.mul_im] <;> ring

private def pairVelocityForm (A B : X →L[ℝ] Y) : Form :=
  (innerSL ℝ (E := Y)).bilinearComp A B

/-- A single requested integer coefficient as a bilinear form. These
are the ordered sum/difference entries of C's original table, with the
continuous velocity operators applied only after selecting the row. -/
def integerGramBinary {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label) (e : OpenPartialHomeomorph M X)
    (z : X) (m : Label) : Form × Form := by
  classical
  let label := jointVelocityLabels ka kb
  let L : Option (Fin A.count) ⊕ Option (Fin B.count) → (X →L[ℝ] Y) × (X →L[ℝ] Y) :=
    Sum.elim (fullIntegerVelocityOperators pa e z) (fun _ ↦ 0)
  let R : Option (Fin A.count) ⊕ Option (Fin B.count) → (X →L[ℝ] Y) × (X →L[ℝ] Y) :=
    Sum.elim (fun _ ↦ 0) (fullIntegerVelocityOperators pb e z)
  exact ∑ i, ∑ j,
    let ac := pairVelocityForm (L i).1 (R j).1
    let bd := pairVelocityForm (L i).2 (R j).2
    let bc := pairVelocityForm (L i).2 (R j).1
    let ad := pairVelocityForm (L i).1 (R j).2
    ((if label i-label j = m then (1/2:ℝ) • (ac+bd) else 0) +
     (if label i+label j = m then (1/2:ℝ) • (ac-bd) else 0),
     (if label i-label j = m then (1/2:ℝ) • (bc-ad) else 0) +
     (if label i+label j = m then (1/2:ℝ) • (bc+ad) else 0))

theorem integerGramBinary_apply {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label) (e : OpenPartialHomeomorph M X)
    (z u v : X) (m : Label) :
    let G := integerGramBinary ka kb e z m
    let f := physicalGramCoefficients ka kb e z u v
    G.1 u v = f.1 m ∧ G.2 u v = f.2 m := by
  classical
  intro G f
  let L : Option (Fin A.count) ⊕ Option (Fin B.count) → (X →L[ℝ] Y) × (X →L[ℝ] Y) :=
    Sum.elim (fullIntegerVelocityOperators pa e z) (fun _ ↦ 0)
  let R : Option (Fin A.count) ⊕ Option (Fin B.count) → (X →L[ℝ] Y) × (X →L[ℝ] Y) :=
    Sum.elim (fun _ ↦ 0) (fullIntegerVelocityOperators pb e z)
  have left (i) : ((L i).1 u,(L i).2 u) = jointLeftVelocity (B := B) pa e z u i := by
    cases i with
    | inl i => exact fullIntegerVelocityOperators_apply pa e z u i
    | inr _ => rfl
  have right (i) : ((R i).1 v,(R i).2 v) = jointRightVelocity (A := A) pb e z v i := by
    cases i with
    | inl _ => rfl
    | inr i => exact fullIntegerVelocityOperators_apply pb e z v i
  constructor <;>
    simp only [G,f,integerGramBinary,physicalGramCoefficients,trigGramCoefficients,Prod.fst_sum,Prod.snd_sum,
      Finsupp.finsetSum_apply,Finsupp.add_apply,Finsupp.single_apply,ContinuousLinearMap.sum_apply] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> apply Finset.sum_congr rfl <;> intro j _ <;>
    rw [← left i,← right j] <;>
    by_cases hd : jointVelocityLabels ka kb i-jointVelocityLabels ka kb j = m <;>
    by_cases hs : jointVelocityLabels ka kb i+jointVelocityLabels ka kb j = m <;>
    simp only [hd,hs,if_true,if_false,L,R,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.zero_apply,ContinuousLinearMap.smul_apply,pairVelocityForm,
      ContinuousLinearMap.bilinearComp_apply,innerSL_apply_apply,smul_eq_mul] <;> ring

/-- Tensor form of the selected nonlinear forcing. Mean and sampling are
not involved in forming its coefficient at a given nonzero word. -/
def quarticIntegerBinary {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label)
    (kc : LiftedWeightCarriers pc Label) (ob : OpenPartialHomeomorph M X) (z : X) (m : Label) : Fin 3 → Form × Form
  | 0 => -integerGramBinary ka ka ob z m
  | 1 => -(integerGramBinary ka kb ob z m+integerGramBinary kb ka ob z m)
  | 2 => -(integerGramBinary ka kc ob z m+integerGramBinary kc ka ob z m+integerGramBinary kb kb ob z m)

theorem quarticIntegerBinary_apply {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label)
    (kc : LiftedWeightCarriers pc Label) (ob : OpenPartialHomeomorph M X) (z u v : X) (m : Label) (i : Fin 3) :
    let H := quarticIntegerBinary ka kb kc ob z m i
    let f := integerQuarticForcingTable ka kb kc ob u v z i
    H.1 u v = f.1 m ∧ H.2 u v = f.2 m := by
  have aa := integerGramBinary_apply ka ka ob z u v m
  have ab := integerGramBinary_apply ka kb ob z u v m
  have ba := integerGramBinary_apply kb ka ob z u v m
  have ac := integerGramBinary_apply ka kc ob z u v m
  have ca := integerGramBinary_apply kc ka ob z u v m
  have bb := integerGramBinary_apply kb kb ob z u v m
  have neg {x y : ℝ} (h : x = y) : -x = -y := congrArg (fun v : ℝ ↦ -v) h
  have add {x y x' y' : ℝ} (a : x = x') (b : y = y') : x+y = x'+y' := by rw [a,b]
  fin_cases i
  · exact ⟨neg aa.1,neg aa.2⟩
  · exact ⟨neg (add ab.1 ba.1),neg (add ab.2 ba.2)⟩
  · exact ⟨neg (add (add ac.1 ca.1) bb.1),neg (add (add ac.2 ca.2) bb.2)⟩

/-- Select the actual signed pair on the observer's chart, pull back both
slots to the solving chart, and hand its symmetric quotient to the same
mixed inverse. Real cosine and negative sine are the two input rows. -/
def quarticFoldedSourceRows {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label)
    (kc : LiftedWeightCarriers pc Label) (e ob : OpenPartialHomeomorph M X) (m : Label) (i : Fin 3)
    (mask : X → ℝ) : (X → StrongDual ℝ S) × (X → StrongDual ℝ S) :=
  let R := (ob : M → X) ∘ (e.symm : X → M)
  let read := fun (y : X) (H : Form) ↦ mask y • integerFeedbackStressRead j (H.bilinearComp (fderiv ℝ R y) (fderiv ℝ R y))
  let pos := fun y ↦ quarticIntegerBinary ka kb kc ob (R y) m i
  let neg := fun y ↦ quarticIntegerBinary ka kb kc ob (R y) (-m) i
  (fun y ↦ read y ((pos y).1+(neg y).1),fun y ↦ read y ((neg y).2-(pos y).2))

/-- Reversing the label fixes the real stress dual and negates the imaginary one
on the same pair of charts and with the same cutoff. -/
theorem quarticFoldedSourceRows_neg {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label)
    (kc : LiftedWeightCarriers pc Label) (e ob : OpenPartialHomeomorph M X) (m : Label) (i : Fin 3) (mask : X → ℝ) :
    let T := quarticFoldedSourceRows j ka kb kc e ob m i mask
    quarticFoldedSourceRows j ka kb kc e ob (-m) i mask = (T.1, -T.2) := by
  intro T
  apply Prod.ext
  · funext y
    simp only [T, quarticFoldedSourceRows, neg_neg, add_comm]
  · funext y
    have reverse (F G : Form) (L : X →L[ℝ] X) :
        (F-G).bilinearComp L L = -((G-F).bilinearComp L L) := by
      ext u v
      simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.neg_apply, neg_sub]
    simp only [T, quarticFoldedSourceRows, neg_neg, Pi.neg_apply]
    rw [reverse, map_neg, smul_neg]

/-- The opposite orientation keeps the full source price and its actual
support at every purchased derivative order. -/
theorem quarticFoldedSourceRows_neg_input {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label)
    (kc : LiftedWeightCarriers pc Label) (e ob : OpenPartialHomeomorph M X) (m : Label) (i : Fin 3) (mask : X → ℝ)
    {Ω Z K : Set X} {ell u : ℝ} {N : ℕ}
    (input : IntegerReturnInput Ω Z K ell N u (quarticFoldedSourceRows j ka kb kc e ob m i mask)) :
    IntegerReturnInput Ω Z K ell N u (quarticFoldedSourceRows j ka kb kc e ob (-m) i mask) := by
  let T := quarticFoldedSourceRows j ka kb kc e ob m i mask
  change IntegerReturnInput Ω Z K ell N u T at input
  rw [quarticFoldedSourceRows_neg]
  change IntegerReturnInput Ω Z K ell N u (T.1, -T.2)
  obtain ⟨sr,si,off,table⟩ := input
  refine ⟨sr,si.neg,?_,?_⟩
  · intro y hy outside
    refine ⟨(off y hy outside).1,?_⟩
    change -(T.2 y) = 0
    rw [(off y hy outside).2,neg_zero]
  · intro p hp z hz
    refine ⟨(table p hp z hz).1,?_⟩
    change ell^p * ‖iteratedFDeriv ℝ p (-T.2) z‖ ≤ u
    simpa only [iteratedFDeriv_neg_apply,norm_neg] using (table p hp z hz).2

/-- Exact binary products of the actual dual input. The trace of the
symmetric-square quotient is the average of the two ordered readings;
a source vanishing in every pair of slots therefore kills both rows. -/
theorem quarticFoldedSourceRows_principal {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label)
    (kc : LiftedWeightCarriers pc Label) (e ob : OpenPartialHomeomorph M X) (m : Label) (i : Fin 3) (mask : X → ℝ) (y a b : X) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let J := fderiv ℝ R y
    let f := fun u v ↦ integerQuarticForcingTable ka kb kc ob (J u) (J v) (R y) i
    integerReturnPrincipal j (quarticFoldedSourceRows j ka kb kc e ob m i mask) a b y =
      (mask y : ℂ)*(foldedIntegerSource (f a b) m+foldedIntegerSource (f b a) m)/2 := by
  intro R J f
  have posUV := quarticIntegerBinary_apply ka kb kc ob (R y) (J a) (J b) m i
  have negUV := quarticIntegerBinary_apply ka kb kc ob (R y) (J a) (J b) (-m) i
  have posVU := quarticIntegerBinary_apply ka kb kc ob (R y) (J b) (J a) m i
  have negVU := quarticIntegerBinary_apply ka kb kc ob (R y) (J b) (J a) (-m) i
  simp only [integerReturnPrincipal,quarticFoldedSourceRows,ContinuousLinearMap.smul_apply,smul_eq_mul,
    integerFeedbackStressRead_product,ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,foldedIntegerSource]
  dsimp only [R,J,f] at posUV negUV posVU negVU ⊢
  rw [posUV.1,negUV.1,posVU.1,negVU.1,negUV.2,posUV.2,negVU.2,posVU.2]
  push_cast
  ring

end BinarySource

section QuarticReturn
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q : ℕ}
local notation "Forcing" => X → X → X → (Label →₀ ℝ) × (Label →₀ ℝ)

/-- Give the actual previous Fourier row to each finite mixed inverse.
The constructed weight then satisfies the source-use premise on every
observation patch on this chart. No independent final support bound,
slow-envelope estimate, or identity for the already computed modes is
an input. Copies of a label are allowed and keep their respective prices. -/
theorem quartic_actual_feedback_uses_source
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label)
    (stage : Fin 3) (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (O : Set X) (openO : IsOpen O) (inside : O ⊆ ob.target)
    {N : ℕ} (F : M → Y) (e : Fin N → OpenPartialHomeomorph M X) (he : ∀ i, e i ∈ maximalAtlas IM ∞ M)
    («D» : Fin N → IntegerWordGeometry S n q) (sameReference : ∀ i, («D» i).reference = F ∘ ((e i).symm : X → M))
    (m : Fin N → Label) (φ : Fin N → κ → X → ℝ) («λ₀» : Fin N → κ → ℝ)
    (obφ : κ → X → ℝ) («obλ» : κ → ℝ) (mask : Fin N → X → ℝ) (Ω Z K : Fin N → Set X)
    (openΩ : ∀ i, IsOpen (Ω i)) (target : ∀ i, Ω i ⊆ (e i).target)
    (guard : ∀ i y, y ∈ Ω i → Injective ((«D» i).mixed y)) (depth grade : Fin N → ℕ)
    (value velocity error : Fin N → ℝ) (mean : QuarticMeanField n M) :
    let T := fun i ↦ quarticFoldedSourceRows («D» i).quotient ka kb kc (e i) ob (m i) stage (mask i)
    let carrier := fun i ↦ materialIntegerPhase (m i) (φ i) («λ₀» i)
    let last := fun i ↦ integerReturnCovectors («D» i).shape («D» i).mixed ((«D» i).rows (T i) (depth i))
    ∀ packet : ∀ i, PlacedIntegerMode F (e i) (Ω i) (Z i) (K i) («D» i).slope («D» i).width
      (grade i) (value i) (velocity i) (error i) (carrier i) (integerReturnPrincipal («D» i).quotient (T i))
      (integerPacketLC F (e i) (last i).1 (last i).2)
      (∑ d : Fin (depth i+1), ((«D» i).positions (T i) (carrier i) d.val).1)
      (∑ d : Fin (depth i+1), ((«D» i).positions (T i) (carrier i) d.val).2),
    let W := QuarticWeight.fromComponents (fun i ↦ («D» i).width) mean (fun i ↦ (packet i).mode)
    let source := fun u v y ↦ integerQuarticForcingTable ka kb kc ob u v y stage
    PhysicalReturnUsesSource (LiftedWeightCarriers.integer W m obφ «obλ») ob O source ∧
      ∀ i, ∃ piece : PhysicalReturnWordPiece S q F (e i) (m i) (φ i) («λ₀» i),
        piece.geometry = «D» i ∧ piece.firstSource = T i ∧ piece.paid.mode = (packet i).mode := by
  intro T carrier last packet W source
  constructor
  · intro z hz i active
    right
    have firstZero (y : X) (_hy : y ∈ Ω i) (_hit : (e i).symm y ∈ ob.source)
        (_inside : ob ((e i).symm y) ∈ O)
        (off : ∀ u v, foldedIntegerSource (source u v (ob ((e i).symm y))) (m i) = 0) :
        (T i).1 y = 0 ∧ (T i).2 y = 0 := by
      apply integerReturnPrincipal_zero_at («D» i).quotient (T i) y
      intro a b
      change integerReturnPrincipal («D» i).quotient
        (quarticFoldedSourceRows («D» i).quotient ka kb kc (e i) ob (m i) stage (mask i)) a b y = 0
      rw [quarticFoldedSourceRows_principal]
      let R := (ob : M → X) ∘ ((e i).symm : X → M)
      have ab := off (fderiv ℝ R y a) (fderiv ℝ R y b)
      have ba := off (fderiv ℝ R y b) (fderiv ℝ R y a)
      dsimp only [source,R] at ab ba
      simp only [Function.comp_apply,ab,ba,zero_add,mul_zero,zero_div]
    obtain ⟨y,hy,u,v,present⟩ := actual_integer_word_source_support_of_zero («D» i) (T i) (depth i)
      (m i) (carrier i) F (e i) ob (he i) hob (Ω i) (Z i) (K i) (openΩ i) (target i)
      (guard i) (grade i) (value i) (velocity i) (error i) _ _ (packet i) source O openO inside
      firstZero z hz active
    exact ⟨y,hy,u,v,(foldedIntegerSource_ne_zero_iff _ _).1 present⟩
  · intro i
    let piece : PhysicalReturnWordPiece S q F (e i) (m i) (φ i) («λ₀» i) :=
      { geometry := «D» i, sameReference := sameReference i, firstSource := T i,
        domain := Ω i, observed := Z i, body := K i, openDomain := openΩ i, inChart := target i,
        depth := depth i, grade := grade i, value := value i, velocity := velocity i, error := error i,
        paid := packet i }
    exact ⟨piece,rfl,rfl,rfl⟩

/-- Replacing the current weight by its paid return keeps all earlier
physical fields and the forcing for the present solve. -/
theorem quartic_return_preserves_prefix (weights : Fin 4 → QuarticWeight n M)
    (stage : Fin 4) (W : QuarticWeight n M) (T : SymmetricTensorSection (I := IM) (M := M)) :
    let newer := Function.update weights stage W
    (∀ i : Fin 4, i.val < stage.val → (newer i).field = (weights i).field) ∧
      (QuarticPacketFamily.ofWeights newer).forcing T stage =
        (QuarticPacketFamily.ofWeights weights).forcing T stage := by
  intro newer
  have earlier (i : Fin 4) (h : i.val < stage.val) : (newer i).field = (weights i).field := by
    have ne : i ≠ stage := fun e ↦ (Nat.lt_irrefl stage.val (e ▸ h))
    simp [newer,Function.update,ne]
  refine ⟨earlier,?_⟩
  exact QuarticPacketFamily.forcing_eq_of_prefix _ _ T stage earlier

end QuarticReturn

#print axioms integerFiniteReturn_formal_character
#print axioms integerReturnRows_zero_on
#print axioms actual_integer_word_source_support
#print axioms selectedPhysicalWeight_uses_source
#print axioms CriticalEmbedding.Convergence.PhysicalReturnWordPiece.full_velocity
#print axioms actualWordWeight_uses_source
#print axioms foldedIntegerSource_neg
#print axioms quarticFoldedSourceRows_neg
#print axioms quarticFoldedSourceRows_neg_input
#print axioms quarticFoldedSourceRows_principal
#print axioms quartic_actual_feedback_uses_source
#print axioms quartic_return_preserves_prefix

end CriticalEmbedding.Convergence
end
