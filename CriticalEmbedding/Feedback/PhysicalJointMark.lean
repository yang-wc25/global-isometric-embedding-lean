import CriticalEmbedding.Feedback.PhysicalOriginalGain
import CriticalEmbedding.Feedback.PhysicalNativeShape
import CriticalEmbedding.Feedback.HistoryGaussianColumn

/-! Recover the original two covectors, the physical sheet and its
ratio from the mark at the very angle used for the sampling rule. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096
private abbrev markedMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev markedMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev markedMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] markedMapNorm markedMapSeminorm markedMapSpace

private abbrev markedMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev markedMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := markedMapNorm A B
  infer_instance

attribute [local instance 2300] markedMapOpNorm markedMapTopology

private abbrev markedDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] markedDualSeminorm

private abbrev markedFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev markedFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] markedFormNorm markedFormSeminorm

private abbrev markedFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] markedFormSpace

namespace SpatialGaussianFamily
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A I}
local notation "Pos" => {s : ℝ // 0 < s}
local notation "X" => CriticalEmbedding.E n
open CriticalEmbedding.SignedPencils.P04

private abbrev jointShapeNorm (n : ℕ) : NormedAddCommGroup (BroadShape n) := by
  let Y := CriticalEmbedding.E (criticalDim n)
  let H := ChartForm (CriticalEmbedding.E n)
  letI : NormedAddCommGroup H := markedFormNorm (CriticalEmbedding.E n)
  letI : NormedAddCommGroup (Y × Y) := @Prod.normedAddCommGroup Y Y _ _
  letI : NormedAddCommGroup (H × Y × Y) := @Prod.normedAddCommGroup H (Y × Y) _ _
  letI : NormedAddCommGroup (H × H × Y × Y) := @Prod.normedAddCommGroup H (H × Y × Y) _ _
  exact @Prod.normedAddCommGroup (StrongDual ℝ (CriticalEmbedding.E n)) (H × H × Y × Y) _ _

private abbrev jointShapeSemi (n : ℕ) : SeminormedAddCommGroup (BroadShape n) :=
  (jointShapeNorm n).toSeminormedAddCommGroup

attribute [local instance 2500] jointShapeNorm jointShapeSemi

private theorem reduce_single_shape (s : ℕ) (d : Pos) (v : BroadShape n) (h : s = 1) :
    singleHistoryMark (broadMark s d v) h = broadMark 1 d v := by
  subst s
  rfl

/-- Read the guard and spectral test at the submitted angle before
changing the cardinality of the polynomial index. The right covectors
are those of the same native sheet, including for zero coefficients. -/
theorem joint_mark_data {a : I} (unit : G.Coefficients a unitIntensity)
    (cylinder : unit.buffer = (Prod.snd : ℝ × X → X) ⁻¹' «D».domain)
    (single : (G.menu a).size = 1) (d : Pos) (z : X) (inside : z ∈ «D».domain) (θ : Kθ)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {k₀ : ℕ} {F₀ : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ₀ : ℝ}
    {N : NormalMeanChart S k₀ F₀ e σ₀} {basis : Module.Basis (Fin n) ℝ X}
    {ξ : X × Y → StrongDual ℝ X} {anchor : X × Y}
    (field : NativeAngularField N basis (fderiv ℝ N.row) ξ anchor)
    (offset : X → Y) (read : P →L[ℝ] Y) (ρ floor angular right : ℝ)
    (raw : unit.raw (θ.val,((d:ℝ),z)) =
      broadMark (G.menu a).size d (field.physicalShape offset z (ρ • read θ.val)))
    (guard : (z,offset z + ρ • read θ.val) ∈ field.guard)
    (frozen : ‖iteratedFDeriv ℝ 0 (field.physicalShape offset z) (ρ • read θ.val)‖ ≤ angular)
    (damping : ∀ y : X, floor*‖y‖^2 ≤ (field.physicalShape offset z (ρ • read θ.val)).2.1 y y)
    (pair : ∀ j, ‖field.right (z,offset z + ρ • read θ.val) j‖ ≤ right) :
    let p := (z,offset z + ρ • read θ.val)
    let β := field.right p
    let m := singleHistoryMark ((G.menu a).mark θ ((d:ℝ),z)) single
    m.frequency = ξ p ∧
    (∀ y, floor*‖y‖^2 ≤ m.damping y y) ∧
    ‖broadEntries 0 m‖ ≤ angular ∧ ‖β‖ ≤ right ∧
    m.realCoeff 0 = N.groundVector z m.frequency (β 0) ∧
    m.imagCoeff 0 = N.groundVector z m.frequency (β 1) ∧
    NativePhysicalSampleAt N.stress (N.metric z) basis (N.row z) (fderiv ℝ N.row z)
      m.frequency β (field.left p) (field.hessian p) ∧
    nativePhysicalRatio N.stress (N.metric z) basis (N.row z) (fderiv ℝ N.row z)
      m.frequency β (field.left p) (field.hessian p) =
    nativePhysicalRatio N.stress (N.metric z) basis (N.row z) (fderiv ℝ N.row z)
      (ξ p) (field.right p) (field.left p) (field.hessian p) := by
  intro p β m
  have live : ((d:ℝ),z) ∈ unit.buffer := by
    rw [cylinder]
    exact inside
  have eq : m = broadMark 1 d (field.physicalShape offset z (ρ • read θ.val)) := by
    dsimp only [m]
    rw [← unit.marks _ live θ,raw,reduce_single_shape]
  have bound : ‖β‖ ≤ right :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (pair 0))).mpr pair
  rw [norm_iteratedFDeriv_zero] at frozen
  rw [eq]
  exact ⟨rfl,damping,frozen,bound,rfl,rfl,field.physical p guard,rfl⟩

#print axioms joint_mark_data
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
