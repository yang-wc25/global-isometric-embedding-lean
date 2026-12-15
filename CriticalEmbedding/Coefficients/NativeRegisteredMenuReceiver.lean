import CriticalEmbedding.Feedback.MenuHistoryPlan
import CriticalEmbedding.Convergence.NativeRegisteredOrderedReturns

/-!
# Prices and witnesses for a designated primary on its own grid

The book is fixed before the site. A tag can use a smaller primary
count and a smaller velocity coefficient. Both losses stay unchanged.
The primary and all three returns are assembled at the exact four
movement and comparison prices, with two unit charges at each return.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff NNReal BigOperators
open _root_.CriticalEmbedding.Endpoint Installation Convergence Convergence.Smoothing
  Correction.Phase1 Correction.IntegerCarriers Convergence.RegisteredGridSpectrum
  SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {L S J V M : Type*}
  [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The first coefficient buys the unit primary even for a zero tariff. -/
def registeredMenuMove (book:SpatialGridPriceBook) (r:ℕ) : Fin 4 → ℝ≥0 :=
  Fin.cases (max 1 (book.primaryK r)) (fun k ↦ (book.seed r).meanMovement k + 2)

def registeredMenuError (book:SpatialGridPriceBook) (r:ℕ) : Fin 4 → ℝ≥0 :=
  Fin.cases (max 1 (book.primaryFee r)) (fun k ↦ (book.seed r).meanError k + 2)

/-- The support partition and both subsequent observation widths belong
to this choice of stencil. The same primary is used in all the grids. -/
def registeredTaggedReceiver {Test:Type*} [Fintype Test]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (book : SpatialGridPriceBook) (r : ℕ) (base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (packet : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (loss : SamplingLosses Test) (price : SamplingPrices Test) : Prop :=
    let site := base.withMaterialPhases phase wave
    let geo : MixedPriceGeometry base.atlas := ⟨base.window,base.closed,base.inside⟩
    let anchor := sampledSeed base.atlas geo r loss price
    let par := earlySampling (q:=q) j dual basis base.atlas geo r loss
    let mesh : Pos := ⟨Real.sqrt (base.amplitude^blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
    ∀ (origins : L → X) (box : Finset (Fin n → ℤ))
      (stencil : ∀ a z, z ∈ tsupport (base.atlas.part a) →
        gridCardinalStencil (nativeChart (base.chart a) (origins a) mesh z) ⊆ box),
    let cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
    let part := physicalGridPartition base.atlas base.center base.scale origins mesh box stencil
    ∀ (sub : ∀ t, tsupport (part t) ⊆ (base.chart t.val.1).source)
      (P : PrimaryFeedbackComponents site (samplingGrade r) 1 1)
      (cover : MixedPrimaryCover site P.selected),
      P.selected.weight.mean = 0 →
      cover.countRate ≤ anchor.primaryCount.coefficient →
      (cover.loss:ℝ) ≤ (anchor.primaryCount.loss:ℝ)*(par.β+par.η) →
      (∀ k : Fin 3, ∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r+2*par.β →
        let width : Pos := ⟨Real.sqrt (base.amplitude^y),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
        ∀ a, ∀ z ∈ base.obs a, site.observedVelocityWindow P.selected a
          (quarticFeedbackSourceOrder (samplingGrade r) (nativeGridFeedbackDepth n r) k)
          width anchor.primary (par.β+par.η) 0 z) →
      registeredRoomPalettes base phase wave cover (fun t : ↥cuts ↦ t.val.1) part sub
        (fun t ↦ registeredWideWindow base origins mesh t.val.1 t.val.2) →
      registeredMissingReadingsOn (q:=q) j dual basis base phase wave r (samplingGrade r)
        (book.seed r) (book.inverse r) (book.kernel r) origins mesh (fun t : ↥cuts ↦ t.val.2)
        cover (fun t ↦ t.val.1) part sub true packet owner gap

local notation:max "returned" site:arg book:arg r:arg k:arg U:arg W:arg Z:arg out:arg =>
  (QuarticComponentSolve (site).chart (site).obs (k:Fin 3).succ
    (mixedLowerForcing (site).demand (U).weight (W).weight (Z).weight k)
    (site).reference (samplingGrade r) (Real.sqrt (site).amplitude) (site).σ (site).amplitude (site).δ
    ((((book).seed r).meanMovement k:ℝ)+2)
    ((((book).seed r).meanError k:ℝ)+2) {(out).weight})

/-- Singleton witnesses recombine without changing any previous field. -/
theorem registered_feedback_on_book
    (book:SpatialGridPriceBook) (r:ℕ) (base:MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase:(ℕ ⊕ ℕ) → M → ℝ) (wave:(ℕ ⊕ ℕ) → ℝ)
    (P:PrimaryFeedbackComponents (base.withMaterialPhases phase wave) (samplingGrade r) 1 1)
    (W₂ W₃ W₄:Weight)
    (two:returned base book r 0 P.selected P.selected P.selected W₂)
    (three:returned base book r 1 P.selected W₂ P.selected W₃)
    (four:returned base book r 2 P.selected W₂ W₃ W₄) :
    ∃ parts : FeedbackComponentWeights base (samplingGrade r)
        (registeredMenuMove book r) (registeredMenuError book r),
      parts.weights = ![P.selected.weight,W₂.weight,W₃.weight,W₄.weight] := by
  have width : 0 ≤ base.δ := Real.rpow_nonneg base.positive.le _
  have firstK : (1:ℝ) ≤ registeredMenuMove book r 0 := by
    change (1:ℝ) ≤ ((max 1 (book.primaryK r) : ℝ≥0):ℝ)
    exact_mod_cast (le_max_left (1:ℝ≥0) (book.primaryK r))
  have firstE : (1:ℝ) ≤ registeredMenuError book r 0 := by
    change (1:ℝ) ≤ ((max 1 (book.primaryFee r) : ℝ≥0):ℝ)
    exact_mod_cast (le_max_left (1:ℝ≥0) (book.primaryFee r))
  have km (k:Fin 3) : ((book.seed r).meanMovement k:ℝ)+2 ≤ registeredMenuMove book r k.succ := by
    change _ ≤ (((book.seed r).meanMovement k+2 : ℝ≥0):ℝ)
    simp
  have ke (k:Fin 3) : ((book.seed r).meanError k:ℝ)+2 ≤ registeredMenuError book r k.succ := by
    change _ ≤ (((book.seed r).meanError k+2 : ℝ≥0):ℝ)
    simp
  apply feedbackComponents_of_fixed_weights
  intro k
  fin_cases k
  · exact quarticComponentSolve_retain_field P.componentSolve le_rfl base.positive.le width firstK firstE rfl
  · exact quarticComponentSolve_retain_field two le_rfl base.positive.le width (km 0) (ke 0) rfl
  · exact quarticComponentSolve_retain_field three le_rfl base.positive.le width (km 1) (ke 1) rfl
  · exact quarticComponentSolve_retain_field four le_rfl base.positive.le width (km 2) (ke 2) rfl

#print axioms registeredMenuMove
#print axioms registeredMenuError
#print axioms registeredTaggedReceiver
#print axioms registered_feedback_on_book

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
