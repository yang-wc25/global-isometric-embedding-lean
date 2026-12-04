import CriticalEmbedding.Foundations.Phase1.StressPhysicalReading
import Mathlib.Analysis.Complex.Basic

/-!
# Complex covectors on the real material tangent space

TeX 1939–1942 uses a real marked covector ξ and a right covector b₁+i b₂.
A complex covector is represented by its complex-valued real-linear
restriction to the original real vector space. Its real and imaginary parts
are genuine real covectors. The same real stress metric computes both parts
of the unique row coefficient.
-/

noncomputable section
open Filter Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Topology ContDiff TensorProduct

namespace CriticalEmbedding.Phase1

section Pencil

variable {S V W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Assemble the two real cotangent directions of a complex mark. -/
def complexCovectorOfParts (b₁ b₂ : StrongDual ℝ V) : V →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp b₁ + Complex.I • (Complex.ofRealCLM.comp b₂)

theorem complexCovectorOfParts_components (b₁ b₂ : StrongDual ℝ V) :
    Complex.reCLM.comp (complexCovectorOfParts b₁ b₂) = b₁ ∧
    Complex.imCLM.comp (complexCovectorOfParts b₁ b₂) = b₂ := by
  constructor
  · ext v
    change ((b₁ v : ℂ) + Complex.I * ↑(b₂ v)).re = b₁ v
    simp
  · ext v
    change ((b₁ v : ℂ) + Complex.I * ↑(b₂ v)).im = b₂ v
    simp

/-- Read a real contravariant tensor in the real direction ξ and the complex
covector b. This uses the actual quotient contraction in the ξ slot. -/
def complexMixedCovector (j : S ≃ₗ[ℝ] SymmetricSquare V) (ξ : StrongDual ℝ V) (b : V →L[ℝ] ℂ) :
    S →L[ℝ] ℂ := b.comp ((contractionKernelCovectorOperator j.toLinearMap) ξ)

theorem complexMixedCovector_components (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (ξ : StrongDual ℝ V) (b : V →L[ℝ] ℂ) :
    Complex.reCLM.comp (complexMixedCovector j ξ b) = mixedStressCovector j ξ (Complex.reCLM.comp b) ∧
    Complex.imCLM.comp (complexMixedCovector j ξ b) = mixedStressCovector j ξ (Complex.imCLM.comp b) := by
  constructor
  · ext q
    exact contractionKernelCovectorEval_symmetric (j q) (Complex.reCLM.comp b) ξ
  · ext q
    exact contractionKernelCovectorEval_symmetric (j q) (Complex.imCLM.comp b) ξ

/-- The complex-valued pencil on the original real shape kernel. -/
def complexMixedStressPencil (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : S →L[ℝ] W) (ξ : StrongDual ℝ V) :
    (V →L[ℝ] ℂ) →L[ℝ] B.ker →L[ℝ] ℂ :=
  ContinuousLinearMap.precomp ℂ ((contractionKernelCovectorOperator (j.toLinearMap.comp B.ker.subtype)) ξ)

@[simp] theorem complexMixedStressPencil_apply (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : S →L[ℝ] W)
    (ξ : StrongDual ℝ V) (b : V →L[ℝ] ℂ) (q : B.ker) :
    complexMixedStressPencil j B ξ b q = complexMixedCovector j ξ b q := rfl

/-- The genuine complex right-null equation is equivalent to the two real
right-null equations in the same original pencil. -/
theorem complexMixedStressPencil_ker_iff (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : S →L[ℝ] W)
    (ξ : StrongDual ℝ V) (b : V →L[ℝ] ℂ) :
    b ∈ (complexMixedStressPencil j B ξ).ker ↔
      Complex.reCLM.comp b ∈ (normedMixedStressPencil j B ξ).ker ∧
      Complex.imCLM.comp b ∈ (normedMixedStressPencil j B ξ).ker := by
  obtain ⟨hr, hi⟩ := complexMixedCovector_components j ξ b
  constructor
  · intro hb
    have hz (q : S) (hq : q ∈ B.ker) : complexMixedCovector j ξ b q = 0 :=
      congrArg (fun l : B.ker →L[ℝ] ℂ ↦ l ⟨q,hq⟩) (show complexMixedStressPencil j B ξ b = 0 from hb)
    constructor
    · apply (mem_normedMixedStressPencil_ker_iff ..).mpr
      intro q hq
      rw [← hr]
      exact congrArg Complex.re (hz q hq)
    · apply (mem_normedMixedStressPencil_ker_iff ..).mpr
      intro q hq
      rw [← hi]
      exact congrArg Complex.im (hz q hq)
  · rintro ⟨hbr, hbi⟩
    change complexMixedStressPencil j B ξ b = 0
    apply ContinuousLinearMap.ext
    intro q
    apply Complex.ext
    · calc
        _ = mixedStressCovector j ξ (Complex.reCLM.comp b) q := congrArg (fun l : StrongDual ℝ S ↦ l q) hr
        _ = 0 := ((mem_normedMixedStressPencil_ker_iff ..).mp hbr) q q.property
    · calc
        _ = mixedStressCovector j ξ (Complex.imCLM.comp b) q := congrArg (fun l : StrongDual ℝ S ↦ l q) hi
        _ = 0 := ((mem_normedMixedStressPencil_ker_iff ..).mp hbi) q q.property

theorem complexCovectorOfParts_mem_pencil_ker_iff (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (B : S →L[ℝ] W) (ξ b₁ b₂ : StrongDual ℝ V) :
    complexCovectorOfParts b₁ b₂ ∈ (complexMixedStressPencil j B ξ).ker ↔
      b₁ ∈ (normedMixedStressPencil j B ξ).ker ∧ b₂ ∈ (normedMixedStressPencil j B ξ).ker := by
  rw [complexMixedStressPencil_ker_iff, (complexCovectorOfParts_components b₁ b₂).1,
    (complexCovectorOfParts_components b₁ b₂).2]

end Pencil

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance complexPhysicalRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _

private local instance complexPhysicalSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance complexPhysicalTangentNormed (m : M) : NormedAddCommGroup (TangentSpace I m) :=
  inferInstanceAs (NormedAddCommGroup E)

private local instance complexPhysicalTangentSpace (m : M) : NormedSpace ℝ (TangentSpace I m) :=
  inferInstanceAs (NormedSpace ℝ E)

private local instance complexPhysicalTangentFinite (m : M) : FiniteDimensional ℝ (TangentSpace I m) :=
  inferInstanceAs (FiniteDimensional ℝ E)

private local instance complexPhysicalStressNormed (m : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber m) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance complexPhysicalStressSpace (m : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber m) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance complexPhysicalStressFinite (m : M) : FiniteDimensional ℝ ((stressBundleCore I M).Fiber m) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (m : M)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "C" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "jₘ" => stressFiberEquiv I M m

def complexStressPhysicalCoefficient (B : C m →L[ℝ] W) (ξ : StrongDual ℝ (TangentSpace I m))
    (b : TangentSpace I m →L[ℝ] ℂ) : W →L[ℝ] ℂ :=
  metricRowCoefficient (stressMetricFlat g m) B (complexMixedCovector jₘ ξ b)

/-- At the same material point both parts of the canonical coefficient come
from the same real Gram right inverse for the given tangent metric. -/
theorem complexStressPhysicalCoefficient_components (B : C m →L[ℝ] W) (ξ : StrongDual ℝ (TangentSpace I m))
    (b : TangentSpace I m →L[ℝ] ℂ) :
    Complex.reCLM.comp (complexStressPhysicalCoefficient g m B ξ b) =
        stressPhysicalCoefficient g m B ξ (Complex.reCLM.comp b) ∧
      Complex.imCLM.comp (complexStressPhysicalCoefficient g m B ξ b) =
        stressPhysicalCoefficient g m B ξ (Complex.imCLM.comp b) := by
  obtain ⟨hr, hi⟩ := complexMixedCovector_components jₘ ξ b
  constructor
  · ext w
    exact congrArg (fun l : StrongDual ℝ (C m) ↦ l (metricRowRightInverse (stressMetricFlat g m) B w)) hr
  · ext w
    exact congrArg (fun l : StrongDual ℝ (C m) ↦ l (metricRowRightInverse (stressMetricFlat g m) B w)) hi

private theorem complexPhysical_annihilates (B : C m →L[ℝ] W) (ξ : StrongDual ℝ (TangentSpace I m))
    (b : TangentSpace I m →L[ℝ] ℂ) (hb : b ∈ (complexMixedStressPencil jₘ B ξ).ker) :
    ∀ q ∈ B.ker, complexMixedCovector jₘ ξ b q = 0 := by
  intro q hq
  exact congrArg (fun l : B.ker →L[ℝ] ℂ ↦ l ⟨q,hq⟩) (show complexMixedStressPencil jₘ B ξ b = 0 from hb)

/-- The coefficient represents the physical reading on the whole real stress fiber. -/
theorem complexStressPhysicalCoefficient_iff (B : C m →L[ℝ] W) (hs : Function.Surjective B)
    (ξ : StrongDual ℝ (TangentSpace I m)) (b : TangentSpace I m →L[ℝ] ℂ)
    (hb : b ∈ (complexMixedStressPencil jₘ B ξ).ker) (e : W →L[ℝ] ℂ) :
    e.comp B = complexMixedCovector jₘ ξ b ↔ e = complexStressPhysicalCoefficient g m B ξ b := by
  have hc := metricRowCoefficient_comp (stressMetricFlat g m) (stressMetricForm_pos g m) B hs
    (complexMixedCovector jₘ ξ b) (complexPhysical_annihilates m B ξ b hb)
  constructor
  · intro he
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨q,rfl⟩ := hs w
    exact (congrArg (fun l : C m →L[ℝ] ℂ ↦ l q) he).trans
      (congrArg (fun l : C m →L[ℝ] ℂ ↦ l q) hc).symm
  · rintro rfl
    exact hc

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Material differentiation of the complex reading for any actual local kernel continuation. -/
theorem complexStressPhysicalCoefficient_derivative (B : X → C m →L[ℝ] W) (Q : X → C m) {x : X}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q x)
    (hzero : (fun y ↦ B y (Q y)) =ᶠ[𝓝 x] fun _ ↦ 0) (hs : Function.Surjective (B x))
    (ξ : StrongDual ℝ (TangentSpace I m)) (b : TangentSpace I m →L[ℝ] ℂ)
    (hb : b ∈ (complexMixedStressPencil jₘ (B x) ξ).ker) (k : X) :
    -b (((fderiv ℝ (fun y ↦ contractionKernelCovectorEval (jₘ (Q y))) x) k) ξ) =
      complexStressPhysicalCoefficient g m (B x) ξ b (fderiv ℝ B x k (Q x)) := by
  exact (congrArg (fun v : TangentSpace I m ↦ -b v)
    (fderiv_stress_contraction_apply jₘ Q hQ k ξ)).trans
    (metricRowCoefficient_kernel_section_reading B Q hB hQ hzero (stressMetricFlat g m)
      (stressMetricForm_pos g m) hs (complexMixedCovector jₘ ξ b)
      (complexPhysical_annihilates m (B x) ξ b hb) k)

theorem complexStressPhysicalCoefficient_derivative_components (B : X → C m →L[ℝ] W) (Q : X → C m) {x : X}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q x)
    (hzero : (fun y ↦ B y (Q y)) =ᶠ[𝓝 x] fun _ ↦ 0) (hs : Function.Surjective (B x))
    (ξ : StrongDual ℝ (TangentSpace I m)) (b : TangentSpace I m →L[ℝ] ℂ)
    (hb : b ∈ (complexMixedStressPencil jₘ (B x) ξ).ker) (k : X) :
    let z := -b (((fderiv ℝ (fun y ↦ contractionKernelCovectorEval (jₘ (Q y))) x) k) ξ)
    let w := fderiv ℝ B x k (Q x)
    z.re = stressPhysicalCoefficient g m (B x) ξ (Complex.reCLM.comp b) w ∧
      z.im = stressPhysicalCoefficient g m (B x) ξ (Complex.imCLM.comp b) w := by
  dsimp only
  rw [complexStressPhysicalCoefficient_derivative g m B Q hB hQ hzero hs ξ b hb k]
  obtain ⟨hr, hi⟩ := complexStressPhysicalCoefficient_components g m (B x) ξ b
  exact ⟨congrArg (fun l : StrongDual ℝ W ↦ l (fderiv ℝ B x k (Q x))) hr,
    congrArg (fun l : StrongDual ℝ W ↦ l (fderiv ℝ B x k (Q x))) hi⟩

end CriticalEmbedding.Phase1
