import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder
import CriticalEmbedding.Feedback.PhysicalMaterialGrades
import CriticalEmbedding.Feedback.StencilOrder

/-! # The original orders under the actual late physical prices

The spectral dimensions and powers precede the choice of the moment
order. Row, inverse and determinant prices may be paid later, but the
four loss inventories must stay the same. The first mean is already a
fixed-price mean in the early book. Its actual source, position and
velocity coefficients are retained by the late book.

The new amplitude gate is computed from those actual late prices.
It is not transported from an earlier, cheaper book.
-/

noncomputable section
open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Classical NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation Endpoint Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M Idx Test : Type*} [Fintype Idx] [DecidableEq Idx] [Fintype Test]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Pos" => {s : ℝ // 0 < s}

/-- The actual first-mean and sampled-primary prices supplied to the
installed mean. Its consumer applies `historyFirstBook` once. -/
def physicalSampledBook (atlas : BufferedScalarAtlas Idx n M) (win : MixedPriceGeometry atlas)
    (stage m : ℕ) (seed : NativeGridSeedCosts) (det : Fin 3 → Pos)
    (dimension : Test → ℕ) (power : Test → Pos) (rooms nodes : ℕ)
    (source position velocity mass intensity shape frequency : ℝ≥0) : NativeGridSeedCosts :=
  let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
  let billed := {seed with determinant := fun i =>
    ⟨2*(det i:ℝ),mul_pos (by norm_num) (det i).property⟩}
  let first := originalFirstMeanSeedCosts billed N source position velocity
  calibratedSpatialMomentGaussianSeedCosts first atlas win stage m rooms nodes
    dimension power mass intensity shape frequency

/-- The completed book, including the original mean's three payments
and the two determinant reserves used by the selected mixed words. -/
def physicalPaidBook (atlas : BufferedScalarAtlas Idx n M) (win : MixedPriceGeometry atlas)
    (stage m : ℕ) (seed : NativeGridSeedCosts) (det : Fin 3 → Pos)
    (dimension : Test → ℕ) (power : Test → Pos) (rooms nodes : ℕ)
    (source position velocity mass intensity shape frequency : ℝ≥0) : NativeGridSeedCosts :=
  let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
  historyFirstBook N (physicalSampledBook atlas win stage m seed det dimension power rooms nodes
    source position velocity mass intensity shape frequency)

theorem physical_paid_book (atlas : BufferedScalarAtlas Idx n M) (win : MixedPriceGeometry atlas)
    (stage m : ℕ) (seed : NativeGridSeedCosts) (det : Fin 3 → Pos)
    (dimension : Test → ℕ) (power : Test → Pos) (rooms nodes : ℕ)
    (source position velocity mass intensity shape frequency : ℝ≥0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let cost := physicalPaidBook atlas win stage m seed det dimension power rooms nodes
      source position velocity mass intensity shape frequency
    (cost.mean 0).loss = 0 ∧ (cost.mean 1).loss = (seed.mean 1).loss ∧
    (∀ i, (cost.det i:ℝ) = 2*(det i:ℝ) ∧ (cost.buffered.det i:ℝ) = 4*(det i:ℝ)) ∧
    source ≤ (cost.mean 0).coefficient ∧ position ≤ (cost.mean 0).coefficient ∧
    velocity ≤ (cost.mean 0).coefficient ∧
    (((N+3:ℕ):ℝ≥0)*(cost.mean 0).coefficient ≤ cost.meanMovement 0) ∧
    1 ≤ (cost.meanError 0:ℝ) := by
  intro N cost
  let billed := {seed with determinant := fun i =>
    (⟨2*(det i:ℝ),mul_pos (by norm_num) (det i).property⟩ : Pos)}
  let first := originalFirstMeanSeedCosts billed N source position velocity
  let sampled := calibratedSpatialMomentGaussianSeedCosts first atlas win stage m rooms nodes
    dimension power mass intensity shape frequency
  have bought := originalFirstMeanSeedCosts_paid billed N source position velocity
  have paid := history_first_book N sampled
  have keep : (first.mean 0).coefficient ≤ (cost.mean 0).coefficient := le_max_right _ _
  refine ⟨rfl,rfl,?_,bought.1.trans keep,bought.2.1.trans keep,
    bought.2.2.1.trans keep,paid.2.1,paid.2.2.1⟩
  intro i
  have exactPrice : (cost.det i:ℝ) = 2*(det i:ℝ) := rfl
  refine ⟨exactPrice,?_⟩
  rw [NativeGridSeedCosts.buffered_det,exactPrice]
  ring

variable {κ J S F : Type*} {q : ℕ} [DecidableEq κ] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)

/-- The old first mean has zero loss before any coefficient is replaced.
Thus the actual late inverse and determinant prices preserve the complete
chosen parameter, not just the inequalities it happens to satisfy. -/
theorem physical_rate_parameters (atlas : BufferedScalarAtlas Idx n M) (win : MixedPriceGeometry atlas)
    (stage m : ℕ) (seed : NativeGridSeedCosts) (zero : (seed.mean 0).loss = 0)
    (dimension : Test → ℕ) (power : Test → Pos)
    (early rates : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos) (rooms nodes : ℕ)
    (source position velocity mass intensity shape frequency : ℝ≥0) :
    let prior := calibratedSpatialMomentGaussianSeedCosts seed atlas win stage m 1 1
      dimension power 1 1 1 1
    let cost := physicalPaidBook atlas win stage m seed det dimension power rooms nodes
      source position velocity mass intensity shape frequency
    pricedGridParameters (κ:=κ) (q:=q) tensor dual basis atlas win stage m rates cost =
      pricedGridParameters (κ:=κ) (q:=q) tensor dual basis atlas win stage m early prior := by
  intro prior cost
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=κ) (Atlas₁:=Idx) (codim₁:=q) (Manifold₁:=M) tensor dual basis stage m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    fin_cases i
    · exact zero.symm
    · rfl

/-- Choose the actual positive-moment order and backward material grades
before the late geometric prices. Reuse exactly these choices, and buy
a fresh positive gate with the late book and its actual spectral fraction. -/
theorem physical_rate_orders (atlas : BufferedScalarAtlas Idx n M) (win : MixedPriceGeometry atlas)
    (stage m : ℕ) (seed : NativeGridSeedCosts) (zero : (seed.mean 0).loss = 0)
    (dimension : Test → ℕ) (power : Test → Pos) (early : Fin 3 → MixedInverseRates)
    (levels : ℕ) (positive : 0 < levels) (request : ℕ → Finset (ℕ × ℕ)) (old : ℕ) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let prior := calibratedSpatialMomentGaussianSeedCosts seed atlas win stage m 1 1
      dimension power 1 1 1 1
    let original := pricedGridParameters (κ:=κ) (q:=q) tensor dual basis atlas win stage m early prior
    let moment := (stencil_order original positive).choose
    let degree := fun _ : Fin levels => moment
    let grade := selectedMaterialGrade request original N moment degree
    let material := selectedMaterialOrder request original N moment degree old
    ∀ (rates : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos) (rooms nodes : ℕ)
      (source position velocity mass intensity shape frequency : ℝ≥0) (fraction : Pos),
    let cost := physicalPaidBook atlas win stage m seed det dimension power rooms nodes
      source position velocity mass intensity shape frequency
    let par := pricedGridParameters (κ:=κ) (q:=q) tensor dual basis atlas win stage m rates cost
    par = original ∧ (stencil_order par positive).choose = moment ∧
    selectedMaterialGrade request par N moment degree = grade ∧
    selectedMaterialOrder request par N moment degree old = material ∧
    selectedMaterialOrder request par N moment degree old + 1 = material + 1 ∧
    0 < moment ∧ blockExponent stage/640 ≤ stepExponent par levels * (moment:ℝ) ∧
    ∃ limit : Pos,
      (limit:ℝ) = pricedGridAmplitudeCap (κ:=κ) (q:=q) tensor dual basis
        atlas win stage m rates cost fraction ∧ (limit:ℝ) < 1 ∧
      (limit:ℝ) ≤ physicalFeedbackEntryCap stage (fraction:ℝ)⁻¹ 1 ∧
      (limit:ℝ) ≤ prepaidGridCap (κ:=κ) («ι»:=Idx) (q:=q) (M:=M) tensor dual basis
        stage m (nativeGridFeedbackDepth n stage) (fun i => (rates i).buffered)
        (cost.physicalAtlasPrices atlas win.window win.closed win.inside stage m) := by
  intro N prior original moment degree grade material rates det rooms nodes
    source position velocity mass intensity shape frequency fraction cost par
  have same : par = original := physical_rate_parameters (κ:=κ) (q:=q) tensor dual basis
    atlas win stage m seed zero dimension power early rates det rooms nodes
    source position velocity mass intensity shape frequency
  have choice : (stencil_order par positive).choose = moment :=
    congrArg (fun P => (stencil_order P positive).choose) same
  have grades : selectedMaterialGrade request par N moment degree = grade :=
    congrArg (fun P => selectedMaterialGrade request P N moment degree) same
  have orders : selectedMaterialOrder request par N moment degree old = material :=
    congrArg (fun P => selectedMaterialOrder request P N moment degree old) same
  have chosen := (stencil_order original positive).choose_spec
  have paid : blockExponent stage/640 ≤ stepExponent par levels * (moment:ℝ) := by
    rw [same]
    exact chosen.2
  have gate := pricedGridAmplitudeCap_spec (κ:=κ) (q:=q) tensor dual basis
    atlas win stage m rates cost fraction
  exact ⟨same,choice,grades,orders,congrArg (fun j : ℕ => j+1) orders,chosen.1,paid,
    ⟨_,gate.1⟩,rfl,gate.2.1,gate.2.2.1,gate.2.2.2⟩

#print axioms physical_paid_book
#print axioms physical_rate_parameters
#print axioms physical_rate_orders

end CriticalEmbedding.Feedback.PhysicalBand
