import CriticalEmbedding.Coefficients.NativeGaussianFullPencil
import CriticalEmbedding.Coefficients.OriginalPrimitiveFrames
import CriticalEmbedding.Coefficients.NativeFullPacketSlowPrice

/-! Fixed stress coordinates for the complete shape and the smooth
paid-plus-ambient packet throughout the same material chart. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress Bundle Manifold Set Function Module GlobalEmbedding.Paper
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open SignedPencils.P04 Endpoint
open scoped Classical BigOperators TensorProduct InnerProductSpace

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


open Equatorial SmallEndpoint FrozenNormal ProbeRetraction Continuation Stress
open GlobalEmbedding.Upgrade Installation Installation.FiniteInstallationFamily
open NewBatch01 NativeStress

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Y" => StressCoordinateModel n

/-- The model tensor represented by an unordered primitive array uses
both ordered products and the original quotient normalization. -/
theorem originalChartTensorEquiv_primitives (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) {c x : M} (hx : x∈(extChartAt IM c).source) (v : Primitives) :
    originalChartTensorEquiv j hx ((originalStressCoordinates b hx).symm v) =
      ∑ i,∑ k,materialStressEntries n v i k • j.symm (symmetricSquareProduct Model (b i) (b k)) := by
  rw [originalStressCoordinates_synthesis,originalStressSynthesis_apply]
  simp only [map_sum,map_smul,originalChartTensorEquiv_product]

/-- This fixed change of domain is used at every variable point. -/
def chartMaterialStressFrame (j : S ≃ₗ[ℝ] SymmetricSquare Model) (b : Basis (Fin n) ℝ Model) (c : M) :
    Y ≃ₗ[ℝ] S :=
  let hc := mem_extChartAt_source (I := IM) c
  (originalStressFrame b c c hc).toLinearEquiv.trans (originalChartTensorEquiv j hc)

/-- The coordinate change between P04's tensor and the original slow
packet is constant across the chart, including every fast direction. -/
theorem chartMaterialStressFrame_original (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) {c x : M} (hx : x∈(extChartAt IM c).source) (Q : Y) :
    originalChartTensorEquiv j hx (originalStressFrame b c x hx Q)=chartMaterialStressFrame j b c Q := by
  let hc := mem_extChartAt_source (I := IM) c
  let p := modelPrimitiveCoordinates (I := IM) b c Q
  have identify {z : M} (hz : z∈(extChartAt IM c).source) :
      (originalStressCoordinates b hz).symm p=originalStressFrame b c z hz Q := by
    change (originalStressCoordinates b hz).symm (modelPrimitiveCoordinates (I := IM) b c Q)=_
    rw [modelPrimitiveCoordinates_original b hz,(originalStressCoordinates b hz).symm_apply_apply]
  change originalChartTensorEquiv j hx (originalStressFrame b c x hx Q)=
    originalChartTensorEquiv j hc (originalStressFrame b c c hc Q)
  rw [←identify hx,←identify hc,originalChartTensorEquiv_primitives,originalChartTensorEquiv_primitives]

theorem chartMaterialStressFrame_inverse (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) {c x : M} (hx : x∈(extChartAt IM c).source) (T : S) :
    (originalChartTensorEquiv j hx).symm T =
      originalStressFrame b c x hx ((chartMaterialStressFrame j b c).symm T) := by
  apply (originalChartTensorEquiv j hx).injective
  rw [LinearEquiv.apply_symm_apply,chartMaterialStressFrame_original,LinearEquiv.apply_symm_apply]

section Output
variable {N m h r : ℕ}
local notation "Obs" => (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)

/-- Read the named terminal output on the paid and ambient operators
through the true reference-normal projection. This map is only used at
the marked point. -/
def completeObservationMap (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) :
    Obs →L[ℝ] CriticalEmbedding.E h :=
  let paid := (EuclideanSpace.equiv (Fin (m+1)) ℝ).toLinearEquiv.toLinearMap.comp
    (LinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  let weak := W.orthogonalProjectionOnto.toLinearMap.comp
    (LinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  (EuclideanSpace.equiv (Fin h) ℝ).symm.toContinuousLinearMap.comp
    (completePacketOperator names b paid weak).toContinuousLinearMap

/-- Evaluate the full normal map on a value of the actual packet;
the orthogonal normal extension fixes this value exactly. -/
theorem completeObservationMap_on_packet {T : Type*} [AddCommGroup T] [Module ℝ T]
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : T →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : T →ₗ[ℝ] W) (t : T) :
    completeObservationMap names W b ((EuclideanSpace.equiv (Fin (m+1)) ℝ).symm (G t),(R t).val)=
      (EuclideanSpace.equiv (Fin h) ℝ).symm (completePacketOperator names b G R t) := by
  let value : Obs := ((EuclideanSpace.equiv (Fin (m+1)) ℝ).symm (G t),(R t).val)
  let pay := (EuclideanSpace.equiv (Fin (m+1)) ℝ).toLinearEquiv.toLinearMap.comp
    (LinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  let weak := W.orthogonalProjectionOnto.toLinearMap.comp
    (LinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  have samePaid : pay value = G t := (EuclideanSpace.equiv (Fin (m+1)) ℝ).apply_symm_apply _
  have sameWeak : weak value = R t := W.orthogonalProjectionOnto_mem_subspace_eq_self (R t)
  apply congrArg (EuclideanSpace.equiv (Fin h) ℝ).symm
  change (completePacketOperator names b pay weak) value=completePacketOperator names b G R t
  funext i
  obtain ⟨k,rfl⟩ := names.symm.surjective i
  rcases k with k | (⟨⟩ | k) <;>
    simp only [completePacketOperator,LinearMap.pi_apply,LinearMap.comp_apply,names.apply_symm_apply,
      LinearMap.proj_apply,samePaid,sameWeak]

/-- The linear reader of any central output measures both components
of the actual packet. Its central value is independent of how the
complete normal frame is extended off the marked point. -/
theorem completeObservationMap_row (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (e : Fin h → ℝ) (z : Obs) :
    chartOutputCovector e (completeObservationMap names W b z) =
      paidNormalCovector names e ((EuclideanSpace.equiv (Fin (m+1)) ℝ) z.1)+
      weakNormalCovector names b e (W.orthogonalProjectionOnto z.2) := by
  let pay := (EuclideanSpace.equiv (Fin (m+1)) ℝ).toLinearEquiv.toLinearMap.comp
    (LinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  let weak := W.orthogonalProjectionOnto.toLinearMap.comp
    (LinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  rw [chartOutputCovector_apply]
  exact completeNormalCoefficient_split names b pay weak e z

end Output
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
