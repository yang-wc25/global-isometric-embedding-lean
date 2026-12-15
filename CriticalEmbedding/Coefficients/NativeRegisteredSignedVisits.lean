import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates

/-!
# Physical signed readings on the fixed material shell

Choose the cells for each chart and sign before the observation frame,
the installed map and the stress in the measured kernel. The same cell
then supplies its spectral reading, an irrational physical sample and
the persistence neighborhood of that sample's input data.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress Bundle Manifold Set Function Module Filter Topology GlobalEmbedding.Paper
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open SignedPencils.P04 Endpoint
open Continuation Stress
open GlobalEmbedding.Upgrade
open Installation Installation.FiniteInstallationFamily
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open MeasureTheory Measure
open scoped Classical ContDiff BigOperators TensorProduct InnerProductSpace Topology NNReal
  Matrix.Norms.Elementwise ComplexOrder

variable {n N m h : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {f : M → CriticalEmbedding.E N}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "RefNormal" x:arg => normalSpace (I:=IM) f x
local notation "Yout" => CriticalEmbedding.E h
local notation "RawOut" => (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)
local notation "Column" => (S →L[ℝ] Yout)
local notation "FrameAt" x:arg => (CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal x)

/-- A test at a prescribed material point. The point may have been
specified in the original manifold before reading chart coordinates. -/
theorem registered_signed_visit_at {B : Set A} {mat : A → M}
    {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))}
    (room : ReferenceOutputRoom f B mat names)
    {j : S ≃ₗ[ℝ] SymmetricSquare Model} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis (Fin n) ℝ Model}
    {packet : A → S →L[ℝ] RawOut} {angular : A → Model →L[ℝ] S →L[ℝ] RawOut}
    {σ : A → S} {sg r : ℝ}
    {μ : B → ∀ d,Measure (NativeMarkSource 96 d)} {L : B → ∀ d,Set (NativeMarkSource 96 d)}
    (sample : room.sampled j metric e packet angular σ (fun _ ↦ sg) μ L r)
    (compact : ∀ z d, IsCompact (L z d)) (mass : ∀ z d, 0 < μ z d (L z d))
    (w : A) (hit : w ∈ room.core) (x : M) (same : mat w = x)
    (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))) (basis : FrameAt x)
    (C : Column) (D₁ : Model →L[ℝ] Column) (v : S) (stressNear : ‖v-σ w‖ < r)
    (close : let fr := completeObservationMap late (RefNormal x) basis
             dist (C,D₁) (fr.comp (packet w),((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp
               (angular w)) < r) :
    room.serves j metric e packet angular σ (fun _ ↦ sg) μ L r w C D₁ ∧
    (∃ angle : StrongDual ℝ Model, ∃ right : Fin 2 → StrongDual ℝ Model, ∃ left : Fin 2 → S,
      ∃ H : Matrix (Fin n) (Fin n) ℂ,
      let pair := nativePhysicalPair j metric e C D₁ angle right left
      let rate := nativePhysicalRatio j metric e C D₁ angle right left H
      r < sg*mixedStressCovector j angle angle v ∧ finrank ℝ (mixedStressPencil j C angle).ker = 2 ∧
      NativePhysicalSampleAt j metric e C D₁ angle right left H ∧ (phaseImaginaryWeight H).PosDef ∧
      (phaseRowGram pair.1 pair.2).PosDef ∧ Irrational rate ∧ OpenedScalarCorrection e angle H pair.1 pair.2) ∧
    room.servesNear j metric e packet angular σ (fun _ ↦ sg) μ L r w C D₁ v := by
  subst x
  have serves := room.serves_late_jet j metric e packet angular σ (fun _ ↦ sg) μ L r
    sample w hit late basis C D₁ close.le
  exact ⟨serves,serves.exists_signed_irrational_node compact mass v stressNear.le,
    room.servesNear_late_jet j metric e packet angular σ (fun _ ↦ sg) μ L r
      sample w hit late basis C D₁ v stressNear close⟩

/-- All chart centers and both signs use one interval of radii.
For a fixed chart, sign and shell mark, one member of the original
finite set works for every measured operator, derivative and stress
within the radius. No smooth choice of a measured frame is needed. -/
theorem registered_signed_visits {I : Type*} [Fintype I]
    (hf : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E N) ∞ f)
    (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E N) f x))
    (center : I → M) (point : I → A → Model) (smooth : ∀ i,ContDiff ℝ ∞ (point i))
    (B : I → Set A) (compact : ∀ i,IsCompact (B i))
    (inside : ∀ i,MapsTo (point i) (B i) (extChartAt IM (center i)).target)
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n)))
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ q : S,q≠0 → 0<metric q q) (e : Basis (Fin n) ℝ Model)
    (dim : finrank ℝ S=finrank ℝ Yout+finrank ℝ Model)
    (packet : I → A → S →L[ℝ] RawOut) (angular : I → A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : I → A → S) (hC : ∀ i,ContinuousOn (packet i) (B i))
    (hD : ∀ i,ContinuousOn (angular i) (B i)) (hσ : ∀ i,ContinuousOn (σ i) (B i))
    (win : ∀ i,∀ z∈B i, ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      ∃ b : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal ((extChartAt IM (center i)).symm (point i z)),
        let T := completeObservationMap names (RefNormal ((extChartAt IM (center i)).symm (point i z))) b
        T (packet i z (σ i z))=0 ∧ InstalledCubicSuccess j metric e (T.comp (packet i z))
          (((ContinuousLinearMap.compL ℝ S RawOut Yout) T).comp (angular i z)) (σ i z) sg)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (μ : (i : I) → B i → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i z d,(μ i z d).IsAddHaarMeasure)
    (L : (i : I) → B i → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i z d,IsCompact (L i z d))
    (mass : ∀ i z d,0 < μ i z d (L i z d)) :
    ∃ R > 0, ∀ i (sg : ℝ), sg = 1 ∨ sg = -1 →
      let mat := (extChartAt IM (center i)).symm ∘ point i
      ∃ J : Finset (ReferenceOutputRoom f (B i) mat names),
      (∀ z ∈ B i, ∃ room ∈ J, z ∈ room.core) ∧
      (∀ r, 0 < r → r ≤ R → ∀ room ∈ J, r ≤ room.margin ∧
        room.sampled j metric e (packet i) (angular i) (σ i) (fun _ ↦ sg) (μ i) (L i) r) ∧
      ∀ w ∈ B i, ∃ room ∈ J, w ∈ room.core ∧
        ∀ r, 0 < r → r ≤ R → ∀ x, mat w = x →
        ∀ (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))) (basis : FrameAt x)
          (C : Column) (D₁ : Model →L[ℝ] Column) (v : S), ‖v-σ i w‖ < r →
          let fr := completeObservationMap late (RefNormal x) basis
          dist (C,D₁) (fr.comp (packet i w),((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp
            (angular i w)) < r →
          room.serves j metric e (packet i) (angular i) (σ i) (fun _ ↦ sg) (μ i) (L i) r w C D₁ ∧
          (∃ angle : StrongDual ℝ Model, ∃ right : Fin 2 → StrongDual ℝ Model, ∃ left : Fin 2 → S,
            ∃ H : Matrix (Fin n) (Fin n) ℂ,
            let pair := nativePhysicalPair j metric e C D₁ angle right left
            let rate := nativePhysicalRatio j metric e C D₁ angle right left H
            r < sg*mixedStressCovector j angle angle v ∧ finrank ℝ (mixedStressPencil j C angle).ker = 2 ∧
            NativePhysicalSampleAt j metric e C D₁ angle right left H ∧ (phaseImaginaryWeight H).PosDef ∧
            (phaseRowGram pair.1 pair.2).PosDef ∧ Irrational rate ∧ OpenedScalarCorrection e angle H pair.1 pair.2) ∧
          room.servesNear j metric e (packet i) (angular i) (σ i) (fun _ ↦ sg) (μ i) (L i) r w C D₁ v := by
  obtain ⟨R,positiveR,issued⟩ := finite_original_signed_reference_sampling hf hi center point smooth
    B compact inside names j metric positive e dim packet angular σ hC hD hσ win g μ haar L supports
  refine ⟨R,positiveR,?_⟩
  intro i sg sign mat
  obtain ⟨J,cover,paid⟩ := issued i sg sign
  refine ⟨J,cover,paid,?_⟩
  intro w hw
  obtain ⟨room,member,hit⟩ := cover w hw
  refine ⟨room,member,hit,?_⟩
  intro r positiveRadius fits x same late basis C D₁ v nearStress fr close
  exact registered_signed_visit_at (sg:=sg) room (paid r positiveRadius fits room member).2
    (supports i) (mass i) w hit x same late basis C D₁ v nearStress close

#print axioms registered_signed_visit_at
#print axioms registered_signed_visits

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
