import CriticalEmbedding.Convergence.PhysicalQuarticSourceEntrance
import CriticalEmbedding.Convergence.PhysicalComparisonLowJets
import CriticalEmbedding.Convergence.PhysicalShapeRowInverse
import CriticalEmbedding.Convergence.PhysicalTerminalFrameStrength
import CriticalEmbedding.Convergence.PhysicalTerminalShapeRows
import CriticalEmbedding.Installation.ShapeResponse

/-! Recover the physical column estimates from an applied waveform and its frame budget. -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Installation.TerminalSampledShape

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q : ℕ}


section PerformedReferenceMaterials

private local instance performedFirstNorm :
    NormedAddCommGroup (Eu n →L[ℝ] Eu (criticalDim n)) := inferInstance
private local instance performedFirstSpace :
    NormedSpace ℝ (Eu n →L[ℝ] Eu (criticalDim n)) := inferInstance
private local instance performedHessNorm :
    NormedAddCommGroup (Eu n →L[ℝ] Eu n →L[ℝ] Eu (criticalDim n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance performedHessSpace :
    NormedSpace ℝ (Eu n →L[ℝ] Eu n →L[ℝ] Eu (criticalDim n)) := inferInstance

universe vMat uMat
variable {J m : ℕ} {M : Type uMat} {«ι» : Type vMat}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, CompleteSpace (W x)]

/-- The same applied last waveform and its already purchased frame budget
pay the old map and all physical columns on the original samples. The
reference's absolute second and third rows are those of the performed history. -/
theorem performed_reference_material_rows
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : {v : ℝ // 0 < v})
    (F : ℕ → M → E (criticalDim n)) (i : «ι») {z : E n}
    {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M} {sl : ℕ → ℝ}
    {T : TerminalFourierData Reg Res Mode (E n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (E n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor := Donor) (Copy := Copy) T data mat hist sh J q m
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    {F₀ E₀ Vr R : ℝ} (ops : TerminalFrameStrengthBudget app.window app.frame J F₀ E₀ Vr)
    (one : 1 ≤ J) (oneR : 1 ≤ R) (readerR : Vr ≤ R)
    (low : NativeReferenceSecondThird A c s (1/2) (F (m+1)))
    (O Z : Set (E n)) (observed : Z ⊆ A.observationSet c s i)
    (dom : MapsTo (fun y ↦ lastWaveOffset app.window.center (c i) s + y) O app.window.domain)
    (seen : MapsTo (fun y ↦ lastWaveOffset app.window.center (c i) s + y) Z app.window.observations) :
    let shift := fun y ↦ lastWaveOffset app.window.center (c i) s + y
    let f := nativeReferenceMap A c s (F (m+1)) i
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    let ν := physicalShapeColumns frame strength
    (∀ x ∈ Z, ‖ShapeResponse.rawHessian f x‖ ≤ R ∧ ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖ ≤ R) ∧
    (∀ j, ContDiffOn ℝ ∞ (ν j) O) ∧
    (∀ j, ∀ x ∈ O, ν j x ∈ firstJetNormal (fderiv ℝ f x)) ∧
    ∀ j, ∀ x ∈ Z, ‖ν j x‖ ≤ R ∧ ‖fderiv ℝ (ν j) x‖ ≤ R := by
  classical
  intro shift f frame strength ν
  let fc := nativePosition (F (m+1) ∘ ((A.chart i).symm : E n → M)) (c i) s
  let off := (s : ℝ)⁻¹ • F (m+1) ((A.chart i).symm (c i))
  have centered : fc = fun y ↦ f y - off := by funext y; exact smul_sub _ _ _
  have df : fderiv ℝ fc = fderiv ℝ f := by funext x; rw [centered, fderiv_sub_const]
  have ddf : ShapeResponse.rawHessian fc = ShapeResponse.rawHessian f :=
    congrArg (fderiv ℝ) df
  have dShift : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have col := terminal_carrier_column_budget app.window app.frame J app.shape.valid.μ_pos
    app.shape.valid.openDomain app.shape.valid.observed ops.reader
  obtain ⟨_, _, arrays⟩ := lastWave_native_arrays app
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have jet := low i x (observed hx)
    have norms := ShapeResponse.raw_jet_norms fc x
    have halfR : (1:ℝ)/2 ≤ R := (by norm_num : (1:ℝ)/2 ≤ 1).trans oneR
    simpa only [ddf] using And.intro (norms.1.le.trans (jet.1.trans halfR))
      (norms.2.le.trans (jet.2.trans halfR))
  · intro j
    exact (ops.frameReg.comp dShift.contDiffOn dom).clm_apply
      ((ops.strengthReg.comp dShift.contDiffOn dom).clm_apply contDiffOn_const)
  · intro j x hx
    rw [← df, (arrays x (dom hx)).1]
    change actualPolarOperator (firstJetNormal (fderiv ℝ (app.window.old+app.window.Z) (shift x))).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  · intro j x hx
    let v := terminalCarrierColumn app.window app.frame j
    have h₀ := (col j).2.2 0 (Nat.zero_le _) (shift x) (seen hx)
    have h₁ := (col j).2.2 1 one (shift x) (seen hx)
    change ‖v (shift x)‖ ≤ R ∧ ‖fderiv ℝ (fun y ↦ v (lastWaveOffset app.window.center (c i) s + y)) x‖ ≤ R
    rw [fderiv_comp_add_left]
    constructor
    · apply le_trans _ readerR
      simpa only [DonorGramJets.nativeScale, one_pow, one_mul, norm_iteratedFDeriv_zero] using h₀
    · apply le_trans _ readerR
      simpa only [DonorGramJets.nativeScale, one_pow, one_mul, norm_iteratedFDeriv_one] using h₁

end PerformedReferenceMaterials

#print axioms performed_reference_material_rows

end CriticalEmbedding.Installation.TerminalSampledShape
