import CriticalEmbedding.Coefficients.OriginalInstalledFrameRows
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates
import GlobalEmbedding.Paper.SymmetricSquareLinearMap
import GlobalEmbedding.Paper.SymmetricBilinearDescendEvaluation
import CriticalEmbedding.Coefficients.OriginalHeldPencil
import CriticalEmbedding.SignedPencils.P04.ReferenceLeadingCubic
import CriticalEmbedding.SignedPencils.P04.PhysicalShapePhaseWindow
import CriticalEmbedding.SignedPencils.P04.ElectedNativeCubicBasis
import CriticalEmbedding.Stress.ReferenceNormalSprayLeadingRows
import CriticalEmbedding.SignedPencils.P04.RegisteredStressCoordinates

/-! The tensor chart of the full terminal operator carries both P04 jet tables.
Its position uses the contraction in the original tangent fiber. Its covector
uses the unique coefficient of the complete output in the same chart. -/

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress Bundle Manifold Set Function Module GlobalEmbedding.Paper
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open SignedPencils.P04 Endpoint
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup _

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

/- These are the two-slot symmetric pushforward, the polarization of the
actual stress quadratic, and its double-dual tangent. They depend only on
the original tangent chart, before any election of a material frame. -/
private theorem symmetric_square_inverse {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (e : U ≃ₗ[ℝ] V) :
    (symmetricSquareLinearMap e.symm.toLinearMap).comp (symmetricSquareLinearMap e.toLinearMap) =
      LinearMap.id := by
  have onTensor :
      ((symmetricSquareLinearMap e.symm.toLinearMap).comp (symmetricSquareLinearMap e.toLinearMap)).comp
        (symmetricSquareQuotient U) =
      (LinearMap.id : SymmetricSquare U →ₗ[ℝ] SymmetricSquare U).comp (symmetricSquareQuotient U) := by
    apply TensorProduct.ext'
    intro a b
    change symmetricSquareLinearMap e.symm.toLinearMap
      (symmetricSquareLinearMap e.toLinearMap (symmetricSquareProduct U a b))=symmetricSquareProduct U a b
    change symmetricSquareProduct U (e.symm (e a)) (e.symm (e b)) = symmetricSquareProduct U a b
    rw [e.symm_apply_apply, e.symm_apply_apply]
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ t => exact congrArg (fun L : U ⊗[ℝ] U →ₗ[ℝ] SymmetricSquare U => L t) onTensor

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [NormedSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

/-- A tensor in the original manifold fiber has its two slots pushed by
the actual derivative of this chart. Both directions descend through
the symmetric tensor quotient. -/
abbrev pencilChartEquiv (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) {c x : M}
    (hx : x∈(extChartAt IM c).source) : Old x ≃ₗ[ℝ] Fibre :=
  let e := (chart_tangent_equiv hx).choose.toLinearEquiv
  let square : SymmetricSquare (TangentSpace IM x) ≃ₗ[ℝ] SymmetricSquare Model :=
    { toLinearMap := symmetricSquareLinearMap e.toLinearMap
      invFun := symmetricSquareLinearMap e.symm.toLinearMap
      left_inv := fun a => DFunLike.congr_fun (symmetric_square_inverse e) a
      right_inv := fun a => DFunLike.congr_fun (symmetric_square_inverse e.symm) a }
  ((stressFiberEquiv IM M x).trans square).trans j.symm

abbrev pencilPolarRow (x : M) (ξ η : TangentSpace IM x →L[ℝ] ℝ) : Old x →ₗ[ℝ] ℝ :=
  (((HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x)).flip ξ).flip η)

abbrev pencilStressTangent (x : M) (Q : Old x) (η : TangentSpace IM x →L[ℝ] ℝ) : TangentSpace IM x :=
  let read := ((HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q).flip η).comp
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ (TangentSpace IM x) ≃ₗ[ℝ] (TangentSpace IM x →L[ℝ] ℝ)).toLinearMap
  (Module.evalEquiv ℝ (TangentSpace IM x)).symm read

theorem pencilStressTangent_read (x : M) (Q : Old x) (η ξ : TangentSpace IM x →L[ℝ] ℝ) :
    ξ (pencilStressTangent x Q η) = pencilPolarRow x ξ η Q := by
  let A := (LinearMap.toContinuousLinearMap : Module.Dual ℝ (TangentSpace IM x) ≃ₗ[ℝ] (TangentSpace IM x →L[ℝ] ℝ))
  let L := ((HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q).flip η).comp A.toLinearMap
  exact DFunLike.congr_fun ((Module.evalEquiv ℝ (TangentSpace IM x)).apply_symm_apply L) ξ.toLinearMap

private theorem supported_square_push {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (a : V →ₗ[ℝ] ℝ) (g : U →ₗ[ℝ] V)
    (t : SymmetricSquare U) :
    supportedRankCovectorSquare a (symmetricSquareLinearMap g t) =
      supportedRankCovectorSquare (a.comp g) t := by
  have eqn : (supportedRankCovectorSquare a).comp (symmetricSquareLinearMap g) =
      supportedRankCovectorSquare (a.comp g) := by
    apply (symmetricSquareRelations U).linearMap_qext
    apply TensorProduct.ext'
    intro u v
    change supportedRankCovectorSquare a
        (symmetricSquareLinearMap g (symmetricSquareProduct U u v)) =
      supportedRankCovectorSquare (a.comp g) (symmetricSquareProduct U u v)
    rw [symmetricSquareLinearMap_product,supportedRankCovectorSquare_product,
      supportedRankCovectorSquare_product] <;> rfl
  exact DFunLike.congr_fun eqn t

section Readings
variable {«S» : Type*} [NormedAddCommGroup «S»] [InnerProductSpace ℝ «S»] [FiniteDimensional ℝ «S»]
variable (j : «S» ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) {c x : M}
  (hx : x∈(extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c).source)

local notation "tangent" => (Exists.choose (chart_tangent_equiv hx))
local notation "tensor" => pencilChartEquiv j hx

/-- Both covectors are pulled through the actual derivative of the material
chart. This identity is on every tensor of the original stress fiber. -/
theorem originalChartTensorEquiv_mixed (Q : Old x) (u v : StrongDual ℝ Model) :
    mixedStressCovector j u v (tensor Q) =
      pencilPolarRow x (u.comp (tangent).toContinuousLinearMap) (v.comp (tangent).toContinuousLinearMap) Q := by
  let e := tangent
  let A := materialStressForm j (tensor Q)
  let B := HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q
  let pull (a : StrongDual ℝ Model) := a.comp e.toContinuousLinearMap
  have diagonal (a : StrongDual ℝ Model) : A a a = B (pull a) (pull a) := by
    change mixedStressCovector j a a (tensor Q) = _
    rw [← supported_square_eq_mixed_diagonal]
    have push : j (tensor Q) = symmetricSquareLinearMap e.toLinearMap (stressFiberEquiv IM M x Q) :=
      j.apply_symm_apply _
    rw [push,supported_square_push]
    exact ((Stress.referenceNormalSprayStressQuadratic_spec (I := IM) (M := M) x).2 Q (pull a)).symm.trans
      (HeldPencil.bilinear_diagonal (Stress.referenceNormalSprayStressQuadratic IM M x) Q (pull a)).symm
  have add : pull (u+v) = pull u+pull v := by ext a; rfl
  have ha : A v u=A u v := contractionKernelCovectorEval_symmetric _ v u
  have hb : B (pull v) (pull u)=B (pull u) (pull v) :=
    HeldPencil.bilinear_symm _ Q _ _
  have both := diagonal (u+v)
  rw [add] at both
  simp only [map_add,LinearMap.add_apply,ha,hb,diagonal u,diagonal v] at both
  change A u v=B (pull u) (pull v)
  linarith only [both]

/-- For an arbitrary terminal chart, push the original cotangent mark into
that chart before reading the contraction. -/
theorem originalChartTensorEquiv_covectors (Q : Old x) (a b : StrongDual ℝ (TangentSpace IM x)) :
    mixedStressCovector j (a.comp (tangent).symm.toContinuousLinearMap)
      (b.comp (tangent).symm.toContinuousLinearMap) (tensor Q) = pencilPolarRow x a b Q := by
  have cancel (u : StrongDual ℝ (TangentSpace IM x)) :
      (u.comp (tangent).symm.toContinuousLinearMap).comp (tangent).toContinuousLinearMap=u := by
    ext t
    change u ((tangent).symm (tangent t))=u t
    rw [(tangent).symm_apply_apply]
  simpa only [cancel] using originalChartTensorEquiv_mixed j hx Q
    (a.comp (tangent).symm.toContinuousLinearMap) (b.comp (tangent).symm.toContinuousLinearMap)

/-- P04's primal position contraction, tested in the nominated chart basis,
is the actual chart image of the original tangent vector. -/
theorem originalChartTensorEquiv_position (b : Basis (Fin n) ℝ Model)
    (Q : Old x) (v : StrongDual ℝ Model) (i : Fin n) :
    b.coord i (contractionKernelCovectorOperator j.toLinearMap v (tensor Q)) =
      b.coord i (tangent (pencilStressTangent x Q (v.comp (tangent).toContinuousLinearMap))) := by
  let u := (b.coord i).toContinuousLinearMap
  exact (originalChartTensorEquiv_mixed j hx Q u v).trans
    (pencilStressTangent_read x Q (v.comp (tangent).toContinuousLinearMap)
      (u.comp (tangent).toContinuousLinearMap)).symm

variable {h : ℕ}

/-- The complete named output of the original tensor operator in the terminal
chart. This is the operator appearing in `elected_packet_full_model_jet`. -/
def chartNamedShape (F : Old x →ₗ[ℝ] (Fin h → ℝ)) : «S» →L[ℝ] CriticalEmbedding.E h :=
  (EuclideanSpace.equiv (Fin h) ℝ).symm.toContinuousLinearMap.comp
    ((F.comp (tensor).symm.toLinearMap).toContinuousLinearMap)

theorem chartNamedShape_apply (F : Old x →ₗ[ℝ] (Fin h → ℝ)) (Q : Old x) (i : Fin h) :
    chartNamedShape j hx F (tensor Q) i=F Q i := by
  change F ((tensor).symm (tensor Q)) i=F Q i
  rw [(tensor).symm_apply_apply]

theorem chartNamedShape_onto (F : Old x →ₗ[ℝ] (Fin h → ℝ)) (onto : Surjective F) :
    Surjective (chartNamedShape j hx F) := by
  intro z
  obtain ⟨Q,hQ⟩ := onto ((EuclideanSpace.equiv (Fin h) ℝ) z)
  refine ⟨tensor Q,?_⟩
  ext i
  exact (chartNamedShape_apply j hx F Q i).trans (congrFun hQ i)

/-- The two literal kernel subtypes are identified by the symmetric tensor
pushforward, with inverse given by the inverse tangent chart. -/
def chartNamedKernelEquiv (F : Old x →ₗ[ℝ] (Fin h → ℝ)) :
    F.ker ≃ₗ[ℝ] (chartNamedShape j hx F).ker where
  toFun Q := ⟨tensor Q.val,by
    change chartNamedShape j hx F (tensor Q.val)=0
    ext i
    exact (chartNamedShape_apply j hx F Q.val i).trans (congrFun Q.property i)⟩
  invFun Q := ⟨(tensor).symm Q.val,by
    change F ((tensor).symm Q.val)=0
    funext i
    have read := chartNamedShape_apply j hx F ((tensor).symm Q.val) i
    rw [(tensor).apply_symm_apply] at read
    exact read.symm.trans (congrArg (fun y : CriticalEmbedding.E h => y i) Q.property)⟩
  left_inv Q := Subtype.ext ((tensor).symm_apply_apply Q.val)
  right_inv Q := Subtype.ext ((tensor).apply_symm_apply Q.val)
  map_add' p q := Subtype.ext ((tensor).map_add p.val q.val)
  map_smul' t p := Subtype.ext ((tensor).map_smul t p.val)

/-- Coefficients in the actual ordered normal output are a covector of that
Euclidean space, paired with each named component exactly once. -/
def chartOutputCovector (a : Fin h → ℝ) : StrongDual ℝ (CriticalEmbedding.E h) :=
  ∑ i : Fin h,a i • (EuclideanSpace.proj i)

theorem chartOutputCovector_apply (a : Fin h → ℝ) (z : CriticalEmbedding.E h) :
    chartOutputCovector a z = ∑ i,a i*z i := by
  simp [chartOutputCovector,ContinuousLinearMap.sum_apply,smul_eq_mul]

/-- The physical full-transpose solution equals the metric row computed
by P04. The proof also supplies the right-kernel test on its literal shape. -/
theorem chartNamedShape_coefficient (F : Old x →ₗ[ℝ] (Fin h → ℝ)) (onto : Surjective F)
    (metric : «S» ≃L[ℝ] StrongDual ℝ «S») (hm : ∀ Q : «S»,Q≠0 → 0<metric Q Q)
    (u v : StrongDual ℝ Model) (a : Fin h → ℝ)
    (read : ∀ Q : Old x,∑ i,a i*F Q i=
      pencilPolarRow x (u.comp (tangent).toContinuousLinearMap) (v.comp (tangent).toContinuousLinearMap) Q) :
    let C := chartNamedShape j hx F
    v∈(mixedStressPencil j C u).ker ∧
      metricRowCoefficient metric C (mixedStressCovector j u v)=chartOutputCovector a := by
  intro C
  have full : (chartOutputCovector a).comp C=mixedStressCovector j u v := by
    ext T
    obtain ⟨Q,rfl⟩ := (tensor).surjective T
    change chartOutputCovector a (chartNamedShape j hx F (tensor Q))=_
    rw [chartOutputCovector_apply]
    simp only [chartNamedShape_apply]
    exact (read Q).trans (originalChartTensorEquiv_mixed j hx Q u v).symm
  have right : v∈(normedMixedStressPencil j C u).ker := by
    apply (mem_normedMixedStressPencil_ker_iff j C u v).mpr
    intro T hT
    rw [← full]
    change chartOutputCovector a (C T)=0
    rw [show C T=0 from hT,map_zero]
  exact ⟨right,((mixedStressCovector_coefficient_iff j C (chartNamedShape_onto j hx F onto)
    metric hm u v right (chartOutputCovector a)).mp full).symm⟩

/-- The complete first jet uses the actual derivative supplied to P04:
all 96 stresses or any other finite set are evaluated by the same
complete transpose, and the first matrix is the physical position. -/
theorem chartShape_full_table {I : Type*} (F : Old x →ₗ[ℝ] (Fin h → ℝ)) (onto : Surjective F)
    (metric : «S» ≃L[ℝ] StrongDual ℝ «S») (hm : ∀ Q : «S»,Q≠0 → 0<metric Q Q)
    (b : Basis (Fin n) ℝ Model) (u v : StrongDual ℝ Model) (a : Fin h → ℝ)
    (read : ∀ Q : Old x,∑ i,a i*F Q i=
      pencilPolarRow x (u.comp (tangent).toContinuousLinearMap) (v.comp (tangent).toContinuousLinearMap) Q)
    (jet : Model →L[ℝ] «S» →L[ℝ] CriticalEmbedding.E h) (Q : I → Old x) :
    let table := fullShapeJetTableFor j metric b (chartNamedShape j hx F,jet) u v (fun k => tensor (Q k))
    (∀ i k,table.1 i k=b.coord i (tangent (pencilStressTangent x (Q k) (v.comp (tangent).toContinuousLinearMap)))) ∧
    ∀ i k,table.2 i k=∑ l,a l*(jet (b i) (tensor (Q k))) l := by
  intro table
  refine ⟨fun i k => originalChartTensorEquiv_position j hx b (Q k) v i,?_⟩
  intro i k
  change metricRowCoefficient metric (chartNamedShape j hx F) (mixedStressCovector j u v)
    (jet (b i) (tensor (Q k)))=_
  rw [(chartNamedShape_coefficient j hx F onto metric hm u v a read).2,chartOutputCovector_apply]

end Readings
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
