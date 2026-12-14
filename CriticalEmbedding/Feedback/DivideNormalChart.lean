import CriticalEmbedding.Feedback.PurchasedDraw
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import CriticalEmbedding.Convergence.PhysicalCarrierGeometry

/-! Dividing the actual immersion and its slope by the same scalar
does not change its shape reader, metric or normal frame. -/

noncomputable section
noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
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
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 2100000



local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)


theorem frame_scale_range (A : X →L[ℝ] Y) (a : ℝ) (ha : a ≠ 0) :
    LinearMap.range (a • A).toLinearMap = LinearMap.range A.toLinearMap := by
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨a • v,map_smul A a v⟩
  · rintro ⟨v,rfl⟩
    refine ⟨a⁻¹ • v,?_⟩
    change a • A (a⁻¹ • v) = A v
    rw [map_smul,smul_inv_smul₀ ha]

#print axioms frame_scale_range

private theorem scale_fderiv {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (g : A → B) (a : ℝ) (x : A) : fderiv ℝ (a • g) x = a • fderiv ℝ g x := by
  rw [fderiv_const_smul_field]
  rfl

private theorem same_normal_projection (P Q : Submodule ℝ Y)
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] (h : P = Q) :
    P.starProjection = Q.starProjection := by
  subst Q
  rfl

theorem frame_scale_second (f g : X → Y) (a : ℝ) (ha : a ≠ 0) (same : f = a • g)
    (x v w : X) :
    nativeSecondFormArray f x v w = a • nativeSecondFormArray g x v w := by
  have first : fderiv ℝ f = a • fderiv ℝ g := by
    funext z
    rw [same,fderiv_const_smul_field]
    all_goals rfl
  have second : fderiv ℝ (fderiv ℝ f) x = a • fderiv ℝ (fderiv ℝ g) x := by
    rw [first]
    exact scale_fderiv (fderiv ℝ g) a x
  have sameRange : firstJetNormal (fderiv ℝ f x) = firstJetNormal (fderiv ℝ g x) := by
    unfold firstJetNormal
    rw [first,Pi.smul_apply,frame_scale_range _ _ ha]
  change (firstJetNormal (fderiv ℝ f x)).starProjection (fderiv ℝ (fderiv ℝ f) x v w) =
    a • (firstJetNormal (fderiv ℝ g x)).starProjection (fderiv ℝ (fderiv ℝ g) x v w)
  rw [same_normal_projection _ _ sameRange,second]
  exact map_smul _ a _

#print axioms frame_scale_second


/-- Reuse the given chart after scaling the reference and slope.
All fields, including the metric reader and forcing, are inherited. -/
def divideNormalChart {G : M → Y} {τ : ℝ}
    (N : NormalMeanChart S k F ob σ) (a : ℝ) (ha : a ≠ 0)
    (placed : F = a • G) (slope : σ = a*τ) :
    NormalMeanChart S k G ob τ := by
  let f := F ∘ (ob.symm : X → M)
  let g := G ∘ (ob.symm : X → M)
  have same : f = a • g := by unfold f; rw [placed]; rfl
  refine {
    domain := N.domain, openDomain := N.openDomain, inside := N.inside
    support := N.support, compact := N.compact, buffered := N.buffered
    stress := N.stress, metric := N.metric, row := N.row, frame := N.frame, forcing := N.forcing
    metricSmooth := N.metricSmooth, rowSmooth := N.rowSmooth, frameSmooth := N.frameSmooth
    forcingSmooth := N.forcingSmooth, positive := N.positive, onto := N.onto
    vanishes := N.vanishes, normal := ?_, shape := ?_ }
  · intro z hz b
    have part : N.frame z b ∈ firstJetNormal (fderiv ℝ f z) := N.normal z hz b
    have first : fderiv ℝ f z = a • fderiv ℝ g z := by rw [same]; exact scale_fderiv g a z
    unfold firstJetNormal at part
    rw [first,frame_scale_range _ _ ha] at part
    exact part
  · intro z hz v w
    have read : N.row z (N.stress.symm (symmetricSquareProduct X v w)) =
        σ⁻¹ • (N.frame z).adjoint (nativeSecondFormArray f z v w) := N.shape z hz v w
    change N.row z (N.stress.symm (symmetricSquareProduct X v w)) =
      τ⁻¹ • (N.frame z).adjoint (nativeSecondFormArray g z v w)
    have eq : σ⁻¹*a = τ⁻¹ := by rw [slope,mul_inv_rev,mul_assoc,inv_mul_cancel₀ ha,mul_one]
    rw [read,frame_scale_second f g a ha same,map_smul,smul_smul,eq]

#print axioms divideNormalChart

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
