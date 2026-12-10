import CriticalEmbedding.Coefficients.OriginalInstalledFrameRows
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates
import GlobalEmbedding.Paper.SymmetricSquareLinearMap
import GlobalEmbedding.Paper.SymmetricBilinearDescendEvaluation

/-! # The terminal stress model on the elected four-part material history -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance nativeFourPartStressModelCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))


open Endpoint Convergence NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets

section TensorRead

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
    simp only [symmetricSquareLinearMap, symmetricBilinearDescend_product,
      LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ t => exact congrArg (fun L : U ⊗[ℝ] U →ₗ[ℝ] SymmetricSquare U => L t) onTensor

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [NormedSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

/-- A tensor in the original manifold fiber has its two slots pushed by
the actual derivative of this chart. Both directions descend through
the symmetric tensor quotient. -/
def originalChartTensorEquiv (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) {c x : M}
    (hx : x∈(extChartAt IM c).source) : Old x ≃ₗ[ℝ] Fibre :=
  let e := (chart_tangent_equiv hx).choose.toLinearEquiv
  let square : SymmetricSquare (TangentSpace IM x) ≃ₗ[ℝ] SymmetricSquare Model :=
    { toLinearMap := symmetricSquareLinearMap e.toLinearMap
      invFun := symmetricSquareLinearMap e.symm.toLinearMap
      left_inv := fun a => DFunLike.congr_fun (symmetric_square_inverse e) a
      right_inv := fun a => DFunLike.congr_fun (symmetric_square_inverse e.symm) a }
  ((stressFiberEquiv IM M x).trans square).trans j.symm

theorem originalChartTensorEquiv_product (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    {c x : M} (hx : x∈(extChartAt IM c).source) (b : Basis (Fin n) ℝ Model) (i k : Fin n) :
    originalChartTensorEquiv j hx
      (stressProductProbe (I := IM) x (materialChartBasis b hx i) (materialChartBasis b hx k)) =
      j.symm (symmetricSquareProduct Model (b i) (b k)) := by
  let e := (chart_tangent_equiv hx).choose
  change j.symm (symmetricSquareLinearMap e.toLinearMap ((stressFiberEquiv IM M x)
    ((stressFiberEquiv IM M x).symm (symmetricSquareProduct (TangentSpace IM x)
      (e.symm (b i)) (e.symm (b k))))))=_
  rw [LinearEquiv.apply_symm_apply]
  simp only [symmetricSquareLinearMap, symmetricBilinearDescend_product,
    LinearMap.comp_apply, LinearMap.compl₂_apply]
  change j.symm (symmetricSquareProduct Model (e (e.symm (b i))) (e (e.symm (b k))))=_
  rw [e.apply_symm_apply,e.apply_symm_apply]

variable {q p dimF : ℕ}

theorem stressRead_on_products (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (A : HeldShapeTensor n q)
    (symmetric : ∀ v w,A v w=A w v) (v w : Model) (i : Fin q) :
    terminalTensorStressRead j A (j.symm (symmetricSquareProduct Model v w)) i=(A v w) i := by
  rw [terminalTensorStressRead_coordinate,integerFeedbackStressRead_product]
  change (inner ℝ ((EuclideanSpace.basisFun (Fin q) ℝ) i) (A v w)+
    inner ℝ ((EuclideanSpace.basisFun (Fin q) ℝ) i) (A w v))/2=(A v w) i
  rw [symmetric w v,EuclideanSpace.basisFun_inner]
  ring

/-- The physical terminal contraction in material coordinates and the
double sum on the original fiber are equal for every original stress. -/
theorem original_frame_tensor_read (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) {c x : M}
    (hx : x∈(extChartAt IM c).source) (b : Basis (Fin n) ℝ Model) (A : HeldShapeTensor n q)
    (symmetric : ∀ v w,A v w=A w v) (Q : Old x) (i : Fin q) :
    terminalTensorStressRead j A (originalChartTensorEquiv j hx Q) i =
      installedFrameContraction b hx (fun v w => A v w) Q i := by
  let L : Old x →ₗ[ℝ] (Fin q → ℝ) := (EuclideanSpace.equiv (Fin q) ℝ).toLinearEquiv.toLinearMap.comp
    ((terminalTensorStressRead j A).toLinearMap.comp (originalChartTensorEquiv j hx).toLinearMap)
  have eq := installedFrameContraction_eq b hx (fun v w => A v w) L (by
    intro a k h
    change (A (b a) (b k)) h = terminalTensorStressRead j A
      (originalChartTensorEquiv j hx (stressProductProbe (I := IM) x (materialChartBasis b hx a) (materialChartBasis b hx k))) h
    rw [originalChartTensorEquiv_product,stressRead_on_products j A symmetric])
  exact (congrArg (fun f : Old x →ₗ[ℝ] (Fin q → ℝ) => f Q i) eq).symm

theorem original_packet_symmetric {Reg Lab : Type*} [Fintype Lab]
    (P : MainPacket Reg Lab n dimF p) (c : Model) (s : FiniteInstallationFamily.Scale) (y v w : Model) :
    packetAcceleration P c s y v w=packetAcceleration P c s y w v := by
  classical
  simp only [packetAcceleration,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  change fderiv ℝ (P.phase a.1) (c+(s:ℝ) • y) v • (fderiv ℝ (P.phase a.1) (c+(s:ℝ) • y) w • _) =
    fderiv ℝ (P.phase a.1) (c+(s:ℝ) • y) w • (fderiv ℝ (P.phase a.1) (c+(s:ℝ) • y) v • _)
  rw [smul_comm]

theorem full_frame_tensor_symmetric {Reg Lab : Type*} [Fintype Lab]
    (F : OldFrame n p q) (C : ℝ) (point : Model→Model) (P : MainPacket Reg Lab n dimF p)
    (c : Model) (s : FiniteInstallationFamily.Scale) (y v w : Model) :
    F.model C point y v w+F.reader C y (packetAcceleration P c s y v w) =
      F.model C point y w v+F.reader C y (packetAcceleration P c s y w v) := by
  have hs : F.model C point y v w=F.model C point y w v := by
    ext i
    simp only [oldFrame_model_coordinate]
    ring
  rw [hs,original_packet_symmetric P c s y v w]

end TensorRead

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
