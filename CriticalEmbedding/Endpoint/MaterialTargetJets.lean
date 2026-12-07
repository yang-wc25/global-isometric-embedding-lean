import CriticalEmbedding.Endpoint.SpatialMaterialRows
import CriticalEmbedding.Convergence.PhysicalIntegerFeedback
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates
import CriticalEmbedding.Convergence.UnsmoothedPhysicalMetricLimit

/-!
# The original tensor price in the degree-zero material mean

The tensor is read through the existing fixed stress operator in the same
chart. Its Taylor degree is zero while its observation derivative order is
arbitrary. The actual Gaussian diagonal uses the original spatial volume,
angular law and intensity history. Only the target component of the normal
source prices is discharged here; the original mask, row conditioning and
strength-bearing frame retain their actual inputs.

For an original metric residual, the original map and the comparison map
remain independent. The amplitude and operation divisor are applied once
through originalTransferDemand.
-/

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section FixedTargetReading

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}

/-- The global tensor and the fixed stress reader evaluate the same two chart slots. -/
theorem NormalMeanChart.readGlobalMeanTensor_eq_fixedStressRead
    (D : NormalMeanChart S k F e σ)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M)) :
    D.readGlobalMeanTensor T = integerFeedbackStressRead D.stress ∘ chartTensorField e T.val := by
  funext z
  apply D.nativeSlotMap_injective
  funext i
  let u := nativeSlotBasis n i.1
  let v := nativeSlotBasis n i.2
  change D.readGlobalMeanTensor T z (D.stress.symm (symmetricSquareProduct (E n) u v)) =
    integerFeedbackStressRead D.stress (chartTensorField e T.val z)
      (D.stress.symm (symmetricSquareProduct (E n) u v))
  rw [D.readGlobalMeanTensor_slot, integerFeedbackStressRead_product]
  simp only [chartTensorField_apply]
  let p := inverseChartTangent e z u
  let q := inverseChartTangent e z v
  change T.val (e.symm z) p q = (T.val (e.symm z) p q + T.val (e.symm z) q p) / 2
  rw [← (T.property (e.symm z)).eq p q]
  ring

/-- At Taylor degree zero the actual tensor price controls every observation order through N. -/
theorem NormalMeanChart.zeroGrade_forcingJet_of_chartTensor
    (D : NormalMeanChart S k F e σ)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (N : ℕ) (v : {r : ℝ // 0 < r}) (C_T : ℝ)
    (smooth : ContDiffOn ℝ ∞ (chartTensorField e T.val) D.domain)
    (price : WeightedJetBound N v D.domain (chartTensorField e T.val) C_T) :
    ForcingJet N v D.domain D.domain (D.gradeTarget T 0)
      (‖integerFeedbackStressRead D.stress‖ * C_T) := by
  have raw : ForcingJet N v D.domain D.domain (chartTensorField e T.val) C_T :=
    ⟨smooth, smooth.of_le (by simp), price.1, price.2⟩
  have zeroTarget : D.gradeTarget T 0 = D.readGlobalMeanTensor T := by
    funext z
    simp [NormalMeanChart.gradeTarget]
  rw [zeroTarget, D.readGlobalMeanTensor_eq_fixedStressRead T]
  exact ForcingJet.linear D.openDomain (by intro z hz; exact hz)
    (integerFeedbackStressRead D.stress) raw

/-- The actual prescribed residual of Fn is divided by amplitude squared
and h exactly once. Fn need not be the comparison map F underlying D. -/
theorem NormalMeanChart.zeroGrade_originalTransferDemand
    (D : NormalMeanChart S k F e σ) (g : Reference.Draft.Metric n M)
    (Fn : M → E (criticalDim n)) (amplitude h : ℝ)
    (hFn : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fn)
    (chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (N : ℕ) (v : {r : ℝ // 0 < r}) (C_R : ℝ)
    (price : WeightedJetBound N v D.domain (chartTensorField e (originalResidual g Fn)) C_R) :
    ForcingJet N v D.domain D.domain
      (D.gradeTarget (originalTransferDemand g Fn amplitude h) 0)
      (‖integerFeedbackStressRead D.stress‖ * (|h⁻¹ * (amplitude^2)⁻¹| * C_R)) := by
  let c : ℝ := h⁻¹ * (amplitude^2)⁻¹
  have equal : chartTensorField e (originalTransferDemand g Fn amplitude h).val =
      c • chartTensorField e (originalResidual g Fn) := by
    change chartTensorField e (h⁻¹ • ((amplitude^2)⁻¹ • originalResidual g Fn)) = _
    rw [chartTensorField_smul, chartTensorField_smul, smul_smul]
  have smooth := (chartTensorField_originalResidual_contDiffOn e chart g Fn hFn).mono D.inside
  have raw : ForcingJet N v D.domain D.domain (chartTensorField e (originalResidual g Fn)) C_R :=
    ⟨smooth, smooth.of_le (by simp), price.1, price.2⟩
  have scaled := ForcingJet.scale D.openDomain (by intro z hz; exact hz) c raw
  apply D.zeroGrade_forcingJet_of_chartTensor (originalTransferDemand g Fn amplitude h) N v
    (|c| * C_R)
  · rw [equal]
    exact scaled.smooth
  · rw [equal]
    exact ⟨scaled.budget.2.1, scaled.budget.2.2⟩

end FixedTargetReading

section NormalPosition

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "Pos" => {r : ℝ // 0 < r}
variable {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
  {D : NormalMeanChart S k F e σ}
local notation "Fc" => (F ∘ (e.symm : X → M))
variable {Ω : Type*} [MeasurableSpace Ω]
  {A : (z : D.domain) → PhysicalMeanCover D z.1 z.2 Ω}

namespace MaterialPrimaryTable

/-- Subtract the original degree-zero target using its original tensor budget. -/
theorem difference_zero_budget_of_chartTensor
    (table : MaterialPrimaryTable A) (μ : Measure X)
    (T : SymmetricTensorSection (I := IM) (M := M))
    (C : ℝ) (N : ℕ) (v : Pos)
    (native : ∀ z i l, (table.source z i l).nativeMeasure = μ)
    (h : table.DiagonalIntegrable μ T C 0)
    (rows : MaterialIntegralRows N v D.domain μ (table.diagonalIntegrand T C 0))
    (smoothDifference : ContDiffOn ℝ ∞ (D.materialMeanDifference A table T C 0) D.domain)
    (smoothTensor : ContDiffOn ℝ ∞ (chartTensorField e T.val) D.domain)
    (C_T : ℝ) (price : WeightedJetBound N v D.domain (chartTensorField e T.val) C_T) :
    WeightedJetBound N v D.domain (D.materialMeanDifference A table T C 0)
      (rows.price + ‖integerFeedbackStressRead D.stress‖ * C_T) := by
  have target := D.zeroGrade_forcingJet_of_chartTensor T N v C_T smoothTensor price
  exact table.difference_native_budget μ T C 0 N v native h rows smoothDifference
    target.budget.1 ⟨target.budget.2.1, target.budget.2.2⟩

end MaterialPrimaryTable

/-- Price the degree-zero physical normal position directly from the
observed chart tensor of the same material input. -/
def materialNormalSourcePrices_of_chartTensor
    (table : MaterialPrimaryTable A) (μ : Measure X)
    (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) (J : ℕ) (v : Pos) (cut : X → ℝ)
    (hw : ContDiffOn ℝ ∞ (D.materialMeanDifference A table T C 0) D.domain)
    (hc : ContDiffOn ℝ ∞ cut D.domain)
    (outside : ∀ z ∈ D.domain, z ∉ D.support → cut z = 0)
    (native : ∀ z i l, (table.source z i l).nativeMeasure = μ)
    (h : table.DiagonalIntegrable μ T C 0)
    (data : MaterialIntegralRows (J+1) v D.domain μ (table.diagonalIntegrand T C 0))
    (smooth : ContDiffOn ℝ ∞ (chartTensorField e T.val) D.domain)
    (tensorFee cutFee upper lower frameFee : ℝ) (rowFee : Fin k → ℝ)
    (tensor : WeightedJetBound (J+1) v D.domain (chartTensorField e T.val) tensorFee)
    (mask : WeightedJetBound (J+1) v D.domain cut cutFee)
    (positive : 0 < lower)
    (shape : ∀ i : Fin k, ContDiffOn ℝ ∞ (normalizedNormalShapeRow σ Fc
      (fun x ↦ D.frame x (EuclideanSpace.single i 1))) D.domain)
    (guard : ∀ z ∈ D.domain, normalRowEntryMap σ Fc
      (fun i x ↦ D.frame x (EuclideanSpace.single i 1)) z ∈ FirstJetClass.firstJets upper lower)
    (geometry : ∀ i : Fin k, WeightedJetBound (J+1) v D.domain (normalizedNormalShapeRow σ Fc
      (fun x ↦ D.frame x (EuclideanSpace.single i 1))) (rowFee i))
    (columns : JetBudget (J+1) v D.domain D.domain D.frame frameFee) :
    RealizedNormalMean.SourcePrices
      (D.withPrimaryDifference (D.materialMeanDifference A table T C 0) cut hw hc outside) J v := by
  let paid := D.zeroGrade_forcingJet_of_chartTensor T (J+1) v tensorFee smooth tensor
  exact materialNormalSourcePrices table μ T C 0 J v cut hw hc outside native h data
    paid.budget.1 (‖integerFeedbackStressRead D.stress‖ * tensorFee) cutFee upper lower frameFee
    rowFee ⟨paid.budget.2.1, paid.budget.2.2⟩ mask positive shape guard geometry columns

end NormalPosition

section SpatialZeroTarget

variable {n k : ℕ} {ι M I P : Type*} {S : Type} [Fintype ι] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) ι n M
local notation "Pos" => {r : ℝ // 0 < r}
local notation "IM" => 𝓘(ℝ, X)
variable {Kθ : Set P} {site : Site} {i : ι} {σ : ℝ} {F : M → V}
  {D : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : D.domain) → PhysicalMeanCover D z.1 z.2 Kθ}

namespace SpatialGaussianFamily

variable (G : SpatialGaussianFamily A I)
  (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
  (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ)
local notation "table" => (G.table pol)
local notation "history" => constructedMeanGrade A (fun z ↦ D.readGlobalMeanTensor T z.1) C table.operator

/-- The original degree-zero diagonal supplies its own integrability and
all-order regularity. Its fee precedes every later radius and tensor price. -/
theorem exists_zero_difference_price_of_chartTensor
    (coeff : ∀ a : I, G.Coefficients a ((history 0).2)) (N : ℕ)
    (smooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) D.domain) :
    ContDiffOn ℝ ∞ (D.materialMeanDifference A table T C 0) D.domain ∧
      ∃ fee ≥ 0, ∀ v : Pos, (v:ℝ) ≤ 1 → ∀ C_T : ℝ,
        WeightedJetBound N v D.domain (chartTensorField (site.chart i) T.val) C_T →
        WeightedJetBound N v D.domain (D.materialMeanDifference A table T C 0)
          (fee + ‖integerFeedbackStressRead D.stress‖ * C_T) := by
  let f := table.diagonalIntegrand T C 0
  have data (q : Fin (0+1)) (a : I) :
      G.Coefficients a ((history (0-q.val)).2) := by
    simpa only [Nat.zero_sub] using coeff a
  have purchase := fun m : ℕ ↦ G.exists_diagonal_rows pol T C 0 data m
  have regular : ContDiffOn ℝ ∞ (fun z ↦ ∫ y, f y z) D.domain := by
    apply materialIntegral_smooth D.openDomain
    intro m
    obtain ⟨_, _, all⟩ := (purchase m).2
    obtain ⟨rows, _⟩ := all ⟨1, one_pos⟩ le_rfl
    exact ⟨rows⟩
  have targetReg : ContDiffOn ℝ ∞ (D.gradeTarget T 0) D.domain := by
    have zero : D.gradeTarget T 0 = D.readGlobalMeanTensor T := by
      funext z
      simp [NormalMeanChart.gradeTarget]
    rw [zero, D.readGlobalMeanTensor_eq_fixedStressRead T]
    exact (integerFeedbackStressRead D.stress).contDiff.comp_contDiffOn smooth
  have hs : ContDiffOn ℝ ∞ (D.materialMeanDifference A table T C 0) D.domain := by
    apply (regular.sub targetReg).congr
    intro z hz
    exact table.difference_eq_nativeIntegral volume T C 0 (G.table_native pol) (purchase N).1 z hz
  obtain ⟨fee, hfee, pay⟩ := (purchase N).2
  refine ⟨hs, fee, hfee, ?_⟩
  intro v hv C_T chartFee
  obtain ⟨rows, hrows⟩ := pay v hv
  rw [← hrows]
  exact table.difference_zero_budget_of_chartTensor volume T C N v (G.table_native pol)
    (purchase N).1 rows hs smooth C_T chartFee

end SpatialGaussianFamily
end SpatialZeroTarget

end CriticalEmbedding.Endpoint
