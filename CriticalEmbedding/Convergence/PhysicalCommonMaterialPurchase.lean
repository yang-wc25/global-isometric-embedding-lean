import CriticalEmbedding.Convergence.PhysicalSelectedGridStages
import CriticalEmbedding.Convergence.PhysicalRunConvergence
import CriticalEmbedding.Endpoint.GaussianPacketBounds
import CriticalEmbedding.Endpoint.PhysicalHermiteTransport
import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows

/-! One physical partition serves the three orders of the successive
quartic. Its early spectral fraction is the least of the three fractions,
and its determinant price is the largest of the three prices. The
chosen mesh and its finite truncation precede all three finite spectra. -/

noncomputable section
open Set Function Filter Metric Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

set_option quotPrecheck false

private local instance commonMaterialFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

set_option backward.isDefEq.respectTransparency false

section MaterialPairBound
open NewBatch09
variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

local notation "First" => X →L[ℝ] H
local notation "Hess" => X →L[ℝ] X →L[ℝ] H
local notation "Dual" => X →L[ℝ] ℝ
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

private local instance firstNorm : NormedAddCommGroup First := inferInstance
private local instance firstSpace : NormedSpace ℝ First := inferInstance
private local instance hessNorm : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
private local instance hessSpace : NormedSpace ℝ Hess := inferInstance
private local instance dualNorm : NormedAddCommGroup Dual := inferInstance
private local instance dualSpace : NormedSpace ℝ Dual := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance
private local instance pairedNorm : NormedAddCommGroup (Hess →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pairedSpace : NormedSpace ℝ (Hess →L[ℝ] Form) := inferInstance
private local instance operatorNorm : NormedAddCommGroup (H →L[ℝ] Hess →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup
private theorem materialPairBound (z : H) (Q : Hess) :
    ‖normalHessianPair z Q‖ ≤ ‖z‖ * ‖Q‖ := by
  calc
    _ ≤ ‖normalHessianPair (X := X) (H := H)‖ * ‖z‖ * ‖Q‖ :=
      (normalHessianPair (X := X) (H := H)).le_opNorm₂ z Q
    _ ≤ 1 * ‖z‖ * ‖Q‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right norm_normalHessianPair_le_one (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [one_mul]
end MaterialPairBound

variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}

def commonMaterialSpectralFraction (f : Fin 3 → Pos) : Pos :=
  ⟨min (f 0:ℝ) (min (f 1:ℝ) (f 2:ℝ)),lt_min (f 0).2 (lt_min (f 1).2 (f 2).2)⟩

def commonMaterialDeterminantPrice (p : Fin 3 → Pos) : Pos :=
  ⟨max (p 0:ℝ) (max (p 1:ℝ) (p 2:ℝ)),(p 0).2.trans_le (le_max_left _ _)⟩

/-- Reserve the fourth movement from the first normal rate that will be
installed. This update touches only the fourth movement entry. -/
def NativeGridSeedCosts.reserveFourthNormalMovementFor (K : NativeGridSeedCosts) (n r m : ℕ)
    (firstNormalRate : ForcingSeedRate) :
    NativeGridSeedCosts :=
  let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
  { K with
    meanMovement := fun i ↦
      if i = 2 then max (K.meanMovement 2) (((grade+3 : ℕ) : ℝ≥0)*firstNormalRate.coefficient)
      else K.meanMovement i }

/-- Reserve the fourth movement before choosing the block and its mesh.
The coefficient comes from the first normal rate of this same book. -/
def NativeGridSeedCosts.reserveFourthNormalMovement (K : NativeGridSeedCosts) (n r m : ℕ) :
    NativeGridSeedCosts :=
  K.reserveFourthNormalMovementFor n r m (K.mean 0)

/-- The fourth reserve may be purchased before installing both normal
rates. The purchase uses the first of those actual rates and gives the
same book in every field, including both movement entries. -/
theorem NativeGridSeedCosts.reserveFourthNormalMovement_install_mean_rates (K : NativeGridSeedCosts)
    (n r m : ℕ) (rates : Fin 2 → ForcingSeedRate) :
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
    let install := fun (base : NativeGridSeedCosts) ↦
      { base with mean := rates
                  meanMovement := fun i ↦ if i = 0 then
                    max (base.meanMovement 0) (((grade+3 : ℕ) : ℝ≥0)*(rates 0).coefficient)
                  else base.meanMovement i }
    install (K.reserveFourthNormalMovementFor n r m (rates 0)) =
      (install K).reserveFourthNormalMovement n r m := by
  intro grade install
  dsimp only [install,reserveFourthNormalMovement,reserveFourthNormalMovementFor]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem commonMaterialSpectralFraction_le (f : Fin 3 → Pos) (i : Fin 3) :
    (commonMaterialSpectralFraction f:ℝ) ≤ f i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem le_commonMaterialDeterminantPrice (p : Fin 3 → Pos) (i : Fin 3) :
    (p i:ℝ) ≤ commonMaterialDeterminantPrice p := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (u : Module.Basis J ℝ F)
variable (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts) (cost : NativeGridSeedCosts)
variable (terminalRow : Fin 3 → ℝ≥0)
local notation "frac" => commonMaterialSpectralFraction (fun i ↦ (kernel i).spectralFraction j β u (inverse i))
local notation "detPrice₀" => commonMaterialDeterminantPrice cost.determinant
local notation "kernelRates₀" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i))
local notation "buffered" => (fun i : Fin 3 ↦ (kernelRates₀ i).buffered)

/-- The single mesh fraction is defined from the fixed atlas and all
three material inverse costs. -/
def commonMaterialMeshFraction (A : BufferedScalarAtlas «ι» n M) : Pos :=
  materialGridFraction n ⟨A.radius,A.radius_pos⟩ frac detPrice₀

section CommonCap
variable (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A) (r m : ℕ)
local notation "d₄" => nativeGridFeedbackDepth n r
local notation "book₄" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β u m d₄ buffered
  (cost.physicalAtlasPrices A windows.window windows.closed windows.inside r m) (nativeGridCountRate «ι» n)
local notation "fee₄" => quarticGramSeedRate (quarticFeedbackSourceOrder m d₄ 2)
  ((book₄).2 0) ((book₄).2 1) ((book₄).2 2) 2
local notation "grid₄" => pricedGridAmplitudeCap (κ := κ) (q := q) j β u A windows r m kernelRates₀ cost
  (commonMaterialMeshFraction j β u inverse kernel cost A)

/-- The common cap pays the mesh, all six fast and slow unit returns, and
the normalized fourth source at its actual receiving order. -/
def commonMaterialGridCap : ℝ :=
  min grid₄ (fixedSourceThreshold ((fee₄).coefficient:ℝ) (blockExponent r/64) 1)

theorem commonMaterialGridCap_spec :
    let f := commonMaterialMeshFraction j β u inverse kernel cost A
    let limit := commonMaterialGridCap (κ := κ) (q := q) j β u inverse kernel cost A windows r m
    let K := cost.physicalAtlasPrices A windows.window windows.closed windows.inside r m
    0 < limit ∧ limit < 1 ∧ limit ≤ physicalFeedbackEntryCap r (f:ℝ)⁻¹ 1 ∧
      limit ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r m (nativeGridFeedbackDepth n r) buffered K := by
  intro f limit K
  have grid := pricedGridAmplitudeCap_spec (κ := κ) (q := q) j β u A windows r m kernelRates₀ cost
    (commonMaterialMeshFraction j β u inverse kernel cost A)
  have gain : 0 < blockExponent r/64 := div_pos (blockExponent_pos r) (by norm_num)
  have fourth := fixedSourceThreshold_spec (fee₄).coefficient.property gain (zero_lt_one : (0:ℝ) < 1)
  have below : limit ≤ grid₄ := min_le_left _ _
  exact ⟨lt_min grid.1 fourth.1,below.trans_lt grid.2.1,below.trans grid.2.2.1,below.trans grid.2.2.2⟩

/-- Every amplitude admitted by the common cap purchases the normalized
fourth coefficient of this same physical book for at most one. -/
theorem commonMaterialGridCap_fourth_price {h : ℝ} (positive : 0 < h)
    (cap : h ≤ commonMaterialGridCap (κ := κ) (q := q) j β u inverse kernel cost A windows r m) :
    ((fee₄).coefficient:ℝ)*h^(blockExponent r/64) ≤ 1 := by
  have gain : 0 < blockExponent r/64 := div_pos (blockExponent_pos r) (by norm_num)
  have fourth := fixedSourceThreshold_spec (fee₄).coefficient.property gain (zero_lt_one : (0:ℝ) < 1)
  have below : h ≤ fixedSourceThreshold ((fee₄).coefficient:ℝ) (blockExponent r/64) 1 :=
    cap.trans (min_le_right _ _)
  simpa only [one_mul,pow_one,mul_comm] using
    fourth.2.2 h 1 positive below zero_lt_one le_rfl 1 le_rfl ((fee₄).coefficient:ℝ) (fee₄).coefficient.property le_rfl

end CommonCap

variable (L : (MixedPhysicalSite κ «ι» n M)) {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
  {Fstar : M → (E (criticalDim n))} {σ : ℝ} {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
local notation "windows₀" => (⟨L.window,L.closed,L.inside⟩ : MixedPriceGeometry L.atlas)
variable (m : ℕ)
local notation "depth₀" => nativeGridFeedbackDepth n r
local notation "ord₀" => quarticFeedbackSourceOrder m depth₀
local notation "param₀" => pricedGridParameters (κ := κ) (q := q) j β u L.atlas windows₀ r m kernelRates₀ cost
local notation "limit₀" => commonMaterialGridCap (κ := κ) (q := q) j β u inverse kernel cost L.atlas windows₀ r m

/-- Purchase a mesh on the reached standard state once, then choose
one finite box for each origin family. Each of the three grades uses
the very same box, mask functions, phase register and mesh, including
when one of the three selected spectra is empty. -/
theorem PhysicalIterationStandard.exists_common_material_grid
    (std : PhysicalIterationStandard L.atlas L.center L.scale L.smallScale B metric Fstar σ r p)
    (same : L.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : L.amplitude ≤ limit₀) :
    let P := param₀
    let f := commonMaterialMeshFraction j β u inverse kernel cost L.atlas
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing L.amplitude p.width (B r).ε P.detLoss f ∧ (b:ℝ) ≤ 1 ∧
      (∀ y, y = blockExponent r ∨ y = blockExponent r+2*P.β → Real.sqrt (L.amplitude^y) ≤ b) ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ c z, z ∈ tsupport (L.atlas.part c) →
        gridCardinalStencil (nativeChart (L.chart c) (o c) b z) ⊆ box,
        ∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) L o b box j β u (inverse i) (kernel i)
          (ord₀ i) (L.amplitude^P.detLoss) (cost.det i) stencil := by
  intro P f
  have limits := commonMaterialGridCap_spec (κ := κ) (q := q) j β u inverse kernel cost L.atlas windows₀ r m
  have meshCap : p.amplitude ≤ physicalFeedbackEntryCap r (f:ℝ)⁻¹ 1 := by
    rw [← same]
    exact cap.trans limits.2.2.1
  obtain ⟨pos,small,collar,bands,size⟩ := std.material_grid_spacing exp P frac detPrice₀ meshCap
  let b : Pos := ⟨physicalGridSpacing p.amplitude p.width (B r).ε P.detLoss f,pos⟩
  refine ⟨b,by rw [same],small,fun y hy ↦ by rw [same]; exact bands y hy,?_⟩
  intro o
  obtain ⟨box,enough⟩ := exists_gridStencil_truncation L.atlas L.center L.scale o b
  refine ⟨box,enough,?_⟩
  intro i U V Z stage primary x Δ palette selected rad floors material
  have right (c) (l : ↥(selected c)) : 0 < Δ c l := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos L.positive P.detLoss).trans_le (floors c l).2) (cost.det i).2
  have locality (c) (l : ↥(selected c)) : rad ≤ ((kernel i).spectralFraction j β u (inverse i):ℝ)*Δ c l := by
    have threshold : p.amplitude^P.detLoss ≤ (detPrice₀:ℝ)*Δ c l := by
      rw [← same]
      exact (floors c l).2.trans (mul_le_mul_of_nonneg_right (le_commonMaterialDeterminantPrice cost.determinant i) (right c l).le)
    exact (size (Δ c l) threshold).trans (mul_le_mul_of_nonneg_right
      (commonMaterialSpectralFraction_le (fun k ↦ (kernel k).spectralFraction j β u (inverse k)) i) (right c l).le)
  exact exists_selected_material_grid_geometry L o b box enough j β u (inverse i) (kernel i) (ord₀ i) U V Z stage primary
    x Δ collar (fun c l ↦ ⟨right c l,(floors c l).1,locality c l⟩) material

section ActualStage
variable (site : (MixedPhysicalSite κ «ι» n M)) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
local notation "siteₐ" => site.withMaterialPhases phase wave
local notation "winₐ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "Pₐ" => pricedGridParameters (κ := κ) (q := q) j β u site.atlas winₐ r m kernelRates₀ cost
local notation "depthₐ" => nativeGridFeedbackDepth n r
variable (o : «ι» → (E n)) (b : Pos) (box : Finset (Fin n → ℤ))
local notation "Iₐ" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
local notation "Bₐ" => (fun c : Iₐ ↦ physicalGridSourceBody site.atlas site.center site.scale o b c.val.1 c.val.2)
local notation "centerₐ" => (fun c : Iₐ ↦ nativeGridCenter (o c.val.1) b c.val.2)
variable (U : (MixedPhysicalWeight κ n M)) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U) (V Z : (MixedPhysicalWeight κ n M)) (i : Fin 3)
local notation "Nₐ" => quarticFeedbackSourceOrder m depthₐ i
local notation "paletteₐ" => (fun c : Iₐ ↦ fourierCellPrimaryPalette siteₐ U cover c.val.1
  (nativeGridPaletteWindow siteₐ o b c.val.1 c.val.2))
local notation "labelsₐ" => (fun c : Iₐ ↦ selectedReturnWordSet (paletteₐ c) (i.val+2) (Bₐ c)
  ((siteₐ).forcing U V Z i c.val.1))

/-- The realized ingredients on one common mesh. Frequencies are
probed only on surviving words and their certified observing ball.
The determinant upper bound and reserve relate to that same word. -/
structure CommonGridMaterialData where
  exponent : Iₐ → Row → ℝ
  determinant : Iₐ → Row → ℝ
  band : ∀ c (l : ↥(labelsₐ c)), exponent c l = blockExponent r ∨ exponent c l = blockExponent r+2*(Pₐ).β
  determinantBudget : ∀ c (l : ↥(labelsₐ c)), determinant c l ≤ 1 ∧
    site.amplitude^(Pₐ).detLoss ≤ (cost.det i:ℝ)*determinant c l
  material : ∀ c (l : ↥(labelsₐ c)), closedBall (centerₐ c) (materialGridRadius n b) ⊆ (siteₐ).obs c.val.1 →
    MaterialGridCarrierSource (q := q) siteₐ j β u (inverse i) (kernel i) Nₐ c.val.1 l (centerₐ c) (materialGridRadius n b)
      (exponent c l) (determinant c l)
  mean : MaterialGridMeanData (q := q) j β u site phase wave r m kernelRates₀ cost U V Z i

/-- The material receipt identifies the word's row at a point from the
strengthened frame there. Only the composite operator acts on a column. -/
theorem MaterialGridWordReceipt.row_of_composed_frame
    {L : MixedPhysicalSite κ «ι» n M} {rates : MixedInverseRates} {fees : MaterialGridKernelCosts}
    {N : ℕ} {origin : «ι» → X} {mesh : Pos} {chart : «ι»} {cell : Fin n → ℤ}
    {label : Row} {exponent determinant : ℝ}
    {source : MaterialGridCarrierSource L j β u rates fees N chart label
      (nativeGridCenter (origin chart) mesh cell) (materialGridRadius n mesh) exponent determinant}
    {W : MixedIntegerWord κ «ι» S F n q}
    (receipt : MaterialGridWordReceipt L j β u rates fees N origin mesh chart cell label
      exponent determinant source W) (x : X) (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
    (same : (source.frame x).comp (source.strength x) = (frame x).comp (strength x)) :
    W.B x = physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart chart).symm : X → M)) frame strength x := by
  rw [receipt.row,Coefficients.ReachedShape.assembled_material_shape,Coefficients.ReachedShape.assembled_material_shape]
  apply congrArg (Coefficients.ReachedShape.assembleShapeRows q j)
  funext k
  have column := DFunLike.congr_fun same (EuclideanSpace.single k (1 : ℝ))
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b'
  change L.slope⁻¹ * inner ℝ (((source.frame x).comp (source.strength x)) (EuclideanSpace.single k 1)) _ =
    L.slope⁻¹ * inner ℝ (((frame x).comp (strength x)) (EuclideanSpace.single k 1)) _
  rw [column]

/-- Return the purchase's original observation ball and the complete receipt
for the same selected word. Its row and center kernel basis still refer to
the material supplier evaluated on that ball. -/
theorem CommonGridMaterialData.words_with_receipt
    («D» : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough) :
    ∀ c (l : ↥(labelsₐ c)), ∃ seen : closedBall (centerₐ c) (materialGridRadius n b) ⊆ (siteₐ).obs c.val.1,
      ∃ W : MixedIntegerWord κ «ι» S F n q,
      SelectedGridWordInput j β u site phase wave r m kernelRates₀ cost o b box U cover V Z i c l W ∧
        W.exponent = «D».exponent c l ∧ MaterialGridWordReceipt siteₐ j β u (inverse i) (kernel i) Nₐ o b
          c.val.1 c.val.2 l («D».exponent c l) («D».determinant c l) («D».material c l seen) W := by
  obtain ⟨_,seen,W,installed⟩ := purchase U V Z i cover «D».exponent «D».determinant «D».determinantBudget «D».material
  intro c l
  have row := installed c l (seen c l)
  refine ⟨seen c l,W c l,⟨row.origin,row.frequency,row.phase,row.wavelength,row.samples,
    row.outer.trans row.samples,?_,?_,?_,?_⟩,row.exponent,row⟩
  · intro z hz
    apply row.solving
    rw [row.samples]
    exact hz
  · rw [row.exponent]
    exact «D».band c l
  · rw [row.determinant]
    exact cost.buffered_floor i («D».determinantBudget c l).2
  · rw [row.origin]
    exact row.raw

section TerminalMeanPurchase
open CriticalEmbedding.Phase1 Correction.IntegerCarriers
local notation "ballₜ" => (fun c : Iₐ ↦ closedBall (centerₐ c) (materialGridRadius n b))
local notation "mapₜ" => (fun c : Iₐ ↦ (siteₐ).G ∘ (((siteₐ).chart c.val.1).symm : X → M))
local notation "vₜ" => Real.sqrt (site.amplitude^blockExponent r)

/-- Coarse terminal data for the surviving material words on one purchased grid. -/
structure CommonGridTerminalMeanGeometry (rowPrice : ℝ≥0) where
  exponent : Iₐ → Row → ℝ
  determinant : Iₐ → Row → ℝ
  band : ∀ c (l : ↥(labelsₐ c)), exponent c l = blockExponent r ∨ exponent c l = blockExponent r+2*(Pₐ).β
  detBudget : ∀ c (l : ↥(labelsₐ c)), determinant c l ≤ 1 ∧
      site.amplitude^(Pₐ).detLoss ≤ (cost.det i:ℝ)*determinant c l
  mean : MaterialGridMeanData (q := q) j β u site phase wave r m kernelRates₀ cost U V Z i
  block : TransferBlock
  book : CorrectionSourceObservation site.atlas block Nₐ
  phasePrice : ℝ≥0
  src : κ → «ι»
  letter : κ → StrongDual ℝ X
  offset : κ → ℝ
  phaseCap : (phasePrice:ℝ)*max 1 (block.transitionPrice:ℝ) ≤ (inverse i).phase
  jetCap : (phasePrice:ℝ)*(max 1 (block.transitionPrice:ℝ))^(Nₐ+1) ≤ (inverse i).phaseJet
  hessianCap : (phasePrice:ℝ)*(block.transitionPrice:ℝ)^2 ≤ (kernel i).hessian
  domain : ∀ c : Iₐ, ↥(labelsₐ c) → Set X
  frame : ∀ c : Iₐ, ↥(labelsₐ c) → X → E q →L[ℝ] Y
  strength : ∀ c : Iₐ, ↥(labelsₐ c) → X → E q →L[ℝ] E q
  centerKernel : ∀ c (l : ↥(labelsₐ c)),
      (physicalMaterialShapeRow j (siteₐ).slope (mapₜ c) (frame c l) (strength c l) (centerₐ c)).ker ≃ₗᵢ[ℝ] F
  nominal : ∀ c : Iₐ, ↥(labelsₐ c) → StrongDual ℝ X
  measured : ∀ c (l : ↥(labelsₐ c)), ballₜ c ⊆ (siteₐ).obs c.val.1 →
      let w := site.amplitude^exponent c l
      let row := physicalMaterialShapeRow j (siteₐ).slope (mapₜ c) (frame c l) (strength c l) (centerₐ c)
      let ξ := ∑ k ∈ l.val.support, ((l.val k:ℝ)*(w/(siteₐ).wavelength c.val.1 k)) •
        fderiv ℝ ((siteₐ).phase c.val.1 k) (centerₐ c)
      IsOpen (domain c l) ∧ ballₜ c ⊆ domain c l ∧ Real.sqrt w ≤ determinant c l ∧
      (∀ k ∈ l.val.support, w ≤ (siteₐ).wavelength c.val.1 k ∧ ‖letter k‖ ≤ phasePrice ∧
        ContDiffOn ℝ ∞ ((siteₐ).phase c.val.1 k) (domain c l)) ∧
      (∀ z ∈ ballₜ c, ∀ k ∈ l.val.support,
        src k ∈ site.atlas.part.fintsupport (((siteₐ).chart c.val.1).symm z) ∧
        (siteₐ).phase c.val.1 k =ᶠ[𝓝 z] materialAffinePhase site.atlas site.center site.scale
          (src k) (letter k) (offset k) ∘ (((siteₐ).chart c.val.1).symm : X → M)) ∧
      ‖Complex.ofRealCLM.comp (nominal c l)‖+1 ≤ (kernel i).angles ∧
      dist ξ (nominal c l) ≤ ((kernel i).spectralFraction j β u (inverse i):ℝ)*determinant c l ∧
      2*determinant c l ≤ |Matrix.det (fun k t ↦
        normedMixedStressPencil j row (nominal c l) (β t) ((centerKernel c l).symm (u k)))| ∧
      PhysicalSourceRowGeometry j (siteₐ).slope (mapₜ c) (frame c l) (strength c l) (domain c l) (ballₜ c)
        vₜ vₜ Nₐ (inverse i).immersion (inverse i).position rowPrice (inverse i).rightInverse
        (inverse i).frame (inverse i).strength

/-- A cubic word needs its measured geometry, while its mean is supplied by
the actual first return. -/
structure CommonGridTerminalWordGeometry (rowPrice : ℝ≥0) where
  exponent : Iₐ → Row → ℝ
  determinant : Iₐ → Row → ℝ
  band : ∀ c (l : ↥(labelsₐ c)), exponent c l = blockExponent r ∨ exponent c l = blockExponent r+2*(Pₐ).β
  detBudget : ∀ c (l : ↥(labelsₐ c)), determinant c l ≤ 1 ∧
      site.amplitude^(Pₐ).detLoss ≤ (cost.det i:ℝ)*determinant c l
  block : TransferBlock
  book : CorrectionSourceObservation site.atlas block Nₐ
  phasePrice : ℝ≥0
  src : κ → «ι»
  letter : κ → StrongDual ℝ X
  offset : κ → ℝ
  phaseCap : (phasePrice:ℝ)*max 1 (block.transitionPrice:ℝ) ≤ (inverse i).phase
  jetCap : (phasePrice:ℝ)*(max 1 (block.transitionPrice:ℝ))^(Nₐ+1) ≤ (inverse i).phaseJet
  hessianCap : (phasePrice:ℝ)*(block.transitionPrice:ℝ)^2 ≤ (kernel i).hessian
  domain : ∀ c : Iₐ, ↥(labelsₐ c) → Set X
  frame : ∀ c : Iₐ, ↥(labelsₐ c) → X → E q →L[ℝ] Y
  strength : ∀ c : Iₐ, ↥(labelsₐ c) → X → E q →L[ℝ] E q
  centerKernel : ∀ c (l : ↥(labelsₐ c)),
      (physicalMaterialShapeRow j (siteₐ).slope (mapₜ c) (frame c l) (strength c l) (centerₐ c)).ker ≃ₗᵢ[ℝ] F
  nominal : ∀ c : Iₐ, ↥(labelsₐ c) → StrongDual ℝ X
  measured : ∀ c (l : ↥(labelsₐ c)), ballₜ c ⊆ (siteₐ).obs c.val.1 →
      let w := site.amplitude^exponent c l
      let row := physicalMaterialShapeRow j (siteₐ).slope (mapₜ c) (frame c l) (strength c l) (centerₐ c)
      let ξ := ∑ k ∈ l.val.support, ((l.val k:ℝ)*(w/(siteₐ).wavelength c.val.1 k)) •
        fderiv ℝ ((siteₐ).phase c.val.1 k) (centerₐ c)
      IsOpen (domain c l) ∧ ballₜ c ⊆ domain c l ∧ Real.sqrt w ≤ determinant c l ∧
      (∀ k ∈ l.val.support, w ≤ (siteₐ).wavelength c.val.1 k ∧ ‖letter k‖ ≤ phasePrice ∧
        ContDiffOn ℝ ∞ ((siteₐ).phase c.val.1 k) (domain c l)) ∧
      (∀ z ∈ ballₜ c, ∀ k ∈ l.val.support,
        src k ∈ site.atlas.part.fintsupport (((siteₐ).chart c.val.1).symm z) ∧
        (siteₐ).phase c.val.1 k =ᶠ[𝓝 z] materialAffinePhase site.atlas site.center site.scale
          (src k) (letter k) (offset k) ∘ (((siteₐ).chart c.val.1).symm : X → M)) ∧
      ‖Complex.ofRealCLM.comp (nominal c l)‖+1 ≤ (kernel i).angles ∧
      dist ξ (nominal c l) ≤ ((kernel i).spectralFraction j β u (inverse i):ℝ)*determinant c l ∧
      2*determinant c l ≤ |Matrix.det (fun k t ↦
        normedMixedStressPencil j row (nominal c l) (β t) ((centerKernel c l).symm (u k)))| ∧
      PhysicalSourceRowGeometry j (siteₐ).slope (mapₜ c) (frame c l) (strength c l) (domain c l) (ballₜ c)
        vₜ vₜ Nₐ (inverse i).immersion (inverse i).position rowPrice (inverse i).rightInverse
        (inverse i).frame (inverse i).strength

/-- Attach the mean of the incoming physical forcing to its independently
measured nonzero words. -/
def CommonGridTerminalWordGeometry.withMean (rowPrice : ℝ≥0)
    (W : CommonGridTerminalWordGeometry (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i rowPrice)
    (mean : MaterialGridMeanData (q := q) j β u site phase wave r m kernelRates₀ cost U V Z i) :
    CommonGridTerminalMeanGeometry (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i rowPrice where
  mean := mean
  exponent := W.exponent
  determinant := W.determinant
  band := W.band
  detBudget := W.detBudget
  block := W.block
  book := W.book
  phasePrice := W.phasePrice
  src := W.src
  letter := W.letter
  offset := W.offset
  phaseCap := W.phaseCap
  jetCap := W.jetCap
  hessianCap := W.hessianCap
  domain := W.domain
  frame := W.frame
  strength := W.strength
  centerKernel := W.centerKernel
  nominal := W.nominal
  measured := W.measured

/-- Install the observed words of the common mesh from the terminal geometry
at the original coarse width. The actual affine phases and center pencils
determine the selected rows. The output retains the mean and the purchase
receipt of each word selected from that same geometry. -/
def CommonGridMaterialData.of_terminal_mean_geometry
    (exponent determinant : Iₐ → Row → ℝ)
    (band : ∀ c (l : ↥(labelsₐ c)), exponent c l = blockExponent r ∨ exponent c l = blockExponent r+2*(Pₐ).β)
    (detBudget : ∀ c (l : ↥(labelsₐ c)), determinant c l ≤ 1 ∧
      site.amplitude^(Pₐ).detLoss ≤ (cost.det i:ℝ)*determinant c l)
    (mean : MaterialGridMeanData (q := q) j β u site phase wave r m kernelRates₀ cost U V Z i)
    (block : TransferBlock) (book : CorrectionSourceObservation site.atlas block Nₐ)
    (rowPrice price : ℝ≥0) (rowCap : rowPrice ≤ (inverse i).shapeJet) (slopeCap : rowPrice ≤ (kernel i).rowSlope)
    (src : κ → «ι») (letter : κ → StrongDual ℝ X) (offset : κ → ℝ)
    (phaseCap : (price:ℝ)*max 1 (block.transitionPrice:ℝ) ≤ (inverse i).phase)
    (jetCap : (price:ℝ)*(max 1 (block.transitionPrice:ℝ))^(Nₐ+1) ≤ (inverse i).phaseJet)
    (hessianCap : (price:ℝ)*(block.transitionPrice:ℝ)^2 ≤ (kernel i).hessian)
    (domain : ∀ c : Iₐ, ↥(labelsₐ c) → Set X)
    (frame : ∀ c : Iₐ, ↥(labelsₐ c) → X → E q →L[ℝ] Y)
    (strength : ∀ c : Iₐ, ↥(labelsₐ c) → X → E q →L[ℝ] E q)
    (centerKernel : ∀ c (l : ↥(labelsₐ c)),
      (physicalMaterialShapeRow j (siteₐ).slope (mapₜ c) (frame c l) (strength c l) (centerₐ c)).ker ≃ₗᵢ[ℝ] F)
    (nominal : ∀ c : Iₐ, ↥(labelsₐ c) → StrongDual ℝ X)
    (measured : ∀ c (l : ↥(labelsₐ c)), ballₜ c ⊆ (siteₐ).obs c.val.1 →
      let w := site.amplitude^exponent c l
      let row := physicalMaterialShapeRow j (siteₐ).slope (mapₜ c) (frame c l) (strength c l) (centerₐ c)
      let ξ := ∑ k ∈ l.val.support, ((l.val k:ℝ)*(w/(siteₐ).wavelength c.val.1 k)) •
        fderiv ℝ ((siteₐ).phase c.val.1 k) (centerₐ c)
      IsOpen (domain c l) ∧ ballₜ c ⊆ domain c l ∧ Real.sqrt w ≤ determinant c l ∧
      (∀ k ∈ l.val.support, w ≤ (siteₐ).wavelength c.val.1 k ∧ ‖letter k‖ ≤ price ∧
        ContDiffOn ℝ ∞ ((siteₐ).phase c.val.1 k) (domain c l)) ∧
      (∀ z ∈ ballₜ c, ∀ k ∈ l.val.support,
        src k ∈ site.atlas.part.fintsupport (((siteₐ).chart c.val.1).symm z) ∧
        (siteₐ).phase c.val.1 k =ᶠ[𝓝 z] materialAffinePhase site.atlas site.center site.scale
          (src k) (letter k) (offset k) ∘ (((siteₐ).chart c.val.1).symm : X → M)) ∧
      ‖Complex.ofRealCLM.comp (nominal c l)‖+1 ≤ (kernel i).angles ∧
      dist ξ (nominal c l) ≤ ((kernel i).spectralFraction j β u (inverse i):ℝ)*determinant c l ∧
      2*determinant c l ≤ |Matrix.det (fun k t ↦
        normedMixedStressPencil j row (nominal c l) (β t) ((centerKernel c l).symm (u k)))| ∧
      PhysicalSourceRowGeometry j (siteₐ).slope (mapₜ c) (frame c l) (strength c l) (domain c l) (ballₜ c)
        vₜ vₜ Nₐ (inverse i).immersion (inverse i).position rowPrice (inverse i).rightInverse
        (inverse i).frame (inverse i).strength)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough) :
    {«D» : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i //
      «D».mean = mean ∧ «D».exponent = exponent ∧ «D».determinant = determinant ∧
      ∀ c (l : ↥(labelsₐ c)), ∃ seen : ballₜ c ⊆ (siteₐ).obs c.val.1, ∃ W : MixedIntegerWord κ «ι» S F n q,
        SelectedGridWordInput j β u site phase wave r m kernelRates₀ cost o b box U cover V Z i c l W ∧
        W.exponent = «D».exponent c l ∧ MaterialGridWordReceipt siteₐ j β u (inverse i) (kernel i) Nₐ o b
          c.val.1 c.val.2 l («D».exponent c l) («D».determinant c l) («D».material c l seen) W} := by
  have order : 1 ≤ Nₐ := by unfold quarticFeedbackSourceOrder; omega
  let «D» : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i := {
    exponent := exponent, determinant := determinant, band := band, determinantBudget := detBudget, mean := mean
    material := fun c l seen ↦ by
      obtain ⟨opened,inside,fits,letters,phases,angle,«near»,spectrum,coarse⟩ := measured c l seen
      have lower : blockExponent r ≤ exponent c l := by
        rcases band c l with h | h
        · exact h.ge
        · rw [h]; linarith only [(Pₐ).beta_pos]
      exact MaterialGridCarrierSource.of_terminal_mean_geometry siteₐ j β u (inverse i) (kernel i) Nₐ order
        rowPrice rowCap slopeCap r c.val.1 l (centerₐ c) (materialGridRadius n b) (exponent c l) (determinant c l)
        (materialGridRadius_pos n b).le lower (domain c l) opened inside seen (frame c l) (strength c l)
        block book src letter offset price (fun k hk ↦ (letters k hk).2.1)
        (fun z hz k hk ↦ (phases z hz k hk).1) (fun z hz k hk ↦ (phases z hz k hk).2)
        (fun k hk ↦ (letters k hk).2.2) phaseCap jetCap hessianCap fits (fun k hk ↦ (letters k hk).1)
        (centerKernel c l) (nominal c l) angle «near» spectrum coarse }
  exact ⟨«D»,rfl,rfl,rfl,«D».words_with_receipt j β u inverse kernel cost site phase wave r m o b box
    U cover V Z i enough purchase⟩

end TerminalMeanPurchase

/-- Each purchased word retains its material exponent together with its
selected chart, frequency, phase and determinant debit. -/
theorem CommonGridMaterialData.words_with_exponent
    («D» : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough) :
    ∀ c (l : ↥(labelsₐ c)), ∃ W : MixedIntegerWord κ «ι» S F n q,
      SelectedGridWordInput j β u site phase wave r m kernelRates₀ cost o b box U cover V Z i c l W ∧
        W.exponent = «D».exponent c l := by
  intro c l
  obtain ⟨_,W,entry,exponent,_⟩ := «D».words_with_receipt j β u inverse kernel cost site phase wave r m
    o b box U cover V Z i enough purchase c l
  exact ⟨W,entry,exponent⟩

/-- Install the acquired words and the mean on the common partition. -/
def CommonGridMaterialData.install
    («D» : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough) :
    SelectedMaterialGridForcing (q := q) j β u site phase wave r m kernelRates₀ cost o b box U cover V Z i := by
  refine ⟨?_,«D».mean⟩
  intro c l
  obtain ⟨W,entry,_⟩ := «D».words_with_exponent j β u inverse kernel cost site phase wave r m o b box U cover V Z i
    enough purchase c l
  exact ⟨W,entry⟩

local notation "Kₐ" => cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "countₐ" => nativeGridCountRate «ι» n
local notation "ratesₐ" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M)
  j β u r m depthₐ buffered Kₐ countₐ Pₐ
local notation "bookₐ" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M)
  j β u m depthₐ buffered Kₐ countₐ
local notation "fineₐ" => (blockExponent r+2*(Pₐ).β)
local notation "velₐ" => (fun (W : Weight) (old : Fin 3) ↦
  ∀ y : ℝ, (y = blockExponent r ∨ y = fineₐ) → ∀ a z, z ∈ (siteₐ).obs a →
    let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (siteₐ).observedVelocityWindow W a Nₐ w ((bookₐ).2 old) ((Pₐ).β+(Pₐ).η) old.val z)

/-- A selected cut and label retain the purchasing word, its observed ball,
and the row, sampling set and stress metric carried by the stage word. -/
def CommonGridMaterialData.PurchasedRow
    («D» : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (c : Iₐ) (label : Row) (row : X → S →L[ℝ] E q) (samples : Set X)
    (met : X → S ≃L[ℝ] StrongDual ℝ S) : Prop :=
  ∃ member : label ∈ labelsₐ c, ∃ seen : closedBall (centerₐ c) (materialGridRadius n b) ⊆ (siteₐ).obs c.val.1,
    ∃ W : MixedIntegerWord κ «ι» S F n q,
      MaterialGridWordReceipt siteₐ j β u (inverse i) (kernel i) Nₐ o b c.val.1 c.val.2 label
        («D».exponent c label) («D».determinant c label) («D».material c ⟨label,member⟩ seen) W ∧
        row = W.B ∧ samples = W.samples ∧ met = W.H

/-- The actual stage carries each material purchase through the update of the
word's forcing and seed. The installed row is the row in that receipt. -/
theorem CommonGridMaterialData.exists_stage_with_material_rows
    («D» : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough)
    (priorV : 1 ≤ i.val → (siteₐ).uses V ((siteₐ).forcing U U U 0))
    (priorZ : 2 ≤ i.val → (siteₐ).uses Z ((siteₐ).forcing U V U 1))
    (small : (b:ℝ) ≤ 1)
    (fits : ∀ y, y = blockExponent r ∨ y = fineₐ → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fineₐ)
    (cap : site.amplitude ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β u r m depthₐ buffered Kₐ)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((Pₐ).β+(Pₐ).η))
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : velₐ U 0) (second : 1 ≤ i.val → velₐ V 1) (third : 2 ≤ i.val → velₐ Z 2) :
    ∃ s : MixedStageInput (Cut := Iₐ) (q := q) j β u siteₐ (buffered i) (ratesₐ i)
        (quarticFeedbackBase m depthₐ i) depthₐ U V Z i cover,
      (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ «D».mean.summands).field ∧
      MaterialGridReturn j β u site phase wave r m kernelRates₀ cost box U cover s ∧
      (∀ a, (s.words a).label ∈ labelsₐ (s.cut a) ∧
        (s.words a).exponent = «D».exponent (s.cut a) (s.words a).label) ∧
      (∀ a, (s.words a).source = (s.cut a).val.1 ∧
        (s.words a).outerBody = physicalGridSourceBody site.atlas site.center site.scale o b
          (s.cut a).val.1 (s.cut a).val.2) ∧
      (∀ a, «D».PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i
        (s.cut a) (s.words a).label (s.words a).B (s.words a).samples (s.words a).H) ∧
      ((∀ c (l : ↥(labelsₐ c)), «D».exponent c l = blockExponent r) →
        ∀ a, (s.words a).exponent = blockExponent r) := by
  obtain ⟨s,mean,returned,selected,geometry,rows⟩ := exists_selected_material_grid_stage_with_rows
    j β u site phase wave r m kernelRates₀ cost o b box enough U cover V Z i «D».mean «D».exponent
    («D».PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (fun c l ↦ by
      obtain ⟨seen,W,entry,exponent,received⟩ := «D».words_with_receipt j β u inverse kernel cost site phase wave r m
        o b box U cover V Z i enough purchase c l
      exact ⟨W,entry,exponent,l.property,seen,W,received,rfl,rfl,rfl⟩)
    priorV priorZ small fits width cap loss carry primary second third
  exact ⟨s,mean,returned,selected,geometry,rows,fun old a ↦
    (selected a).2.trans (old (s.cut a) ⟨(s.words a).label,(selected a).1⟩)⟩

/-- Keep the source chart and physical outer body of each installed word
together with its exponent, mean and original grid receipt. -/
theorem CommonGridMaterialData.exists_stage_preserving_geometry
    («D» : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough)
    (priorV : 1 ≤ i.val → (siteₐ).uses V ((siteₐ).forcing U U U 0))
    (priorZ : 2 ≤ i.val → (siteₐ).uses Z ((siteₐ).forcing U V U 1))
    (small : (b:ℝ) ≤ 1)
    (fits : ∀ y, y = blockExponent r ∨ y = fineₐ → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fineₐ)
    (cap : site.amplitude ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β u r m depthₐ buffered Kₐ)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((Pₐ).β+(Pₐ).η))
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : velₐ U 0) (second : 1 ≤ i.val → velₐ V 1) (third : 2 ≤ i.val → velₐ Z 2) :
    ∃ s : MixedStageInput (Cut := Iₐ) (q := q) j β u siteₐ (buffered i) (ratesₐ i)
        (quarticFeedbackBase m depthₐ i) depthₐ U V Z i cover,
      (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ «D».mean.summands).field ∧
      MaterialGridReturn j β u site phase wave r m kernelRates₀ cost box U cover s ∧
      (∀ a, (s.words a).label ∈ labelsₐ (s.cut a) ∧
        (s.words a).exponent = «D».exponent (s.cut a) (s.words a).label) ∧
      (∀ a, (s.words a).source = (s.cut a).val.1 ∧
        (s.words a).outerBody = physicalGridSourceBody site.atlas site.center site.scale o b
          (s.cut a).val.1 (s.cut a).val.2) ∧
      ((∀ c (l : ↥(labelsₐ c)), «D».exponent c l = blockExponent r) →
        ∀ a, (s.words a).exponent = blockExponent r) := by
  obtain ⟨s,mean,returned,selected,geometry,_,coarse⟩ := «D».exists_stage_with_material_rows
    j β u inverse kernel cost site phase wave r m o b box U cover V Z i enough purchase
    priorV priorZ small fits width cap loss carry primary second third
  exact ⟨s,mean,returned,selected,geometry,coarse⟩

/-- The installed stage keeps each purchased exponent at its original cell
and frequency. If the surviving words all use the old width, every word of
this same realized stage uses that width. -/
theorem CommonGridMaterialData.exists_stage_preserving_exponent
    («D» : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough)
    (priorV : 1 ≤ i.val → (siteₐ).uses V ((siteₐ).forcing U U U 0))
    (priorZ : 2 ≤ i.val → (siteₐ).uses Z ((siteₐ).forcing U V U 1))
    (small : (b:ℝ) ≤ 1)
    (fits : ∀ y, y = blockExponent r ∨ y = fineₐ → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fineₐ)
    (cap : site.amplitude ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β u r m depthₐ buffered Kₐ)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((Pₐ).β+(Pₐ).η))
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : velₐ U 0) (second : 1 ≤ i.val → velₐ V 1) (third : 2 ≤ i.val → velₐ Z 2) :
    ∃ s : MixedStageInput (Cut := Iₐ) (q := q) j β u siteₐ (buffered i) (ratesₐ i)
        (quarticFeedbackBase m depthₐ i) depthₐ U V Z i cover,
      (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ «D».mean.summands).field ∧
      MaterialGridReturn j β u site phase wave r m kernelRates₀ cost box U cover s ∧
      (∀ a, (s.words a).label ∈ labelsₐ (s.cut a) ∧
        (s.words a).exponent = «D».exponent (s.cut a) (s.words a).label) ∧
      ((∀ c (l : ↥(labelsₐ c)), «D».exponent c l = blockExponent r) →
        ∀ a, (s.words a).exponent = blockExponent r) := by
  obtain ⟨s,mean,returned,selected,_,sameWidth⟩ :=
    «D».exists_stage_preserving_geometry j β u inverse kernel cost site phase wave r m o b box U cover V Z i
      enough purchase priorV priorZ small fits width cap loss carry primary second third
  exact ⟨s,mean,returned,selected,sameWidth⟩

/-- On a purchased mesh the selected material rows and their mean belong to
the same stage. The row receipt uses that stage word's metric and samples. -/
def TerminalMaterialGridStage (rowPrice : ℝ≥0) : Prop :=
  ∀ G : CommonGridTerminalMeanGeometry (q := q) j β u inverse kernel cost
      site phase wave r m o b box U cover V Z i rowPrice,
    (1 ≤ i.val → (siteₐ).uses V ((siteₐ).forcing U U U 0)) →
    (2 ≤ i.val → (siteₐ).uses Z ((siteₐ).forcing U V U 1)) →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((Pₐ).β+(Pₐ).η) →
    velₐ U 0 → (1 ≤ i.val → velₐ V 1) → (2 ≤ i.val → velₐ Z 2) →
    ∃ «D» : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i,
      «D».mean = G.mean ∧ «D».exponent = G.exponent ∧ «D».determinant = G.determinant ∧
      ∃ s : MixedStageInput (Cut := Iₐ) (q := q) j β u siteₐ (buffered i) (ratesₐ i)
          (quarticFeedbackBase m depthₐ i) depthₐ U V Z i cover,
        (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ G.mean.summands).field ∧
        MaterialGridReturn j β u site phase wave r m kernelRates₀ cost box U cover s ∧
        (∀ a, (s.words a).label ∈ labelsₐ (s.cut a) ∧
          (s.words a).exponent = G.exponent (s.cut a) (s.words a).label) ∧
        (∀ a, (s.words a).source = (s.cut a).val.1 ∧
          (s.words a).outerBody = physicalGridSourceBody site.atlas site.center site.scale o b
            (s.cut a).val.1 (s.cut a).val.2) ∧
        ∀ a, «D».PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i
          (s.cut a) (s.words a).label (s.words a).B (s.words a).samples (s.words a).H

section PrepaidTerminalRows
local notation "Rₜ" => (fun i : Fin 3 ↦ (terminalMaterialRowBooks (inverse i) (kernel i) (terminalRow i)).1)
local notation "Cₜ" => (fun i : Fin 3 ↦ (terminalMaterialRowBooks (inverse i) (kernel i) (terminalRow i)).2)
local notation "Pᵣ" => pricedGridParameters (κ := κ) (q := q) j β u site.atlas winₐ r m
  (fun i ↦ MaterialGridKernelCosts.rates u (Rₜ i)) cost

/-- Reserve the three coarse row prices before selecting the feedback parameters
and the common grid. The material on each subsequent selected label produces
the stage and the receipt of the very row installed on that label. -/
theorem PhysicalIterationStandard.exists_prepaid_terminal_material_stages
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : site.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β u Rₜ Cₜ cost site.atlas winₐ r m)
    (width : site.exponent = blockExponent r+2*(Pᵣ).β)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a) :
    let f := commonMaterialMeshFraction j β u Rₜ Cₜ cost site.atlas
    ∃ mesh : Pos, (mesh:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε (Pᵣ).detLoss f ∧
      (mesh:ℝ) ≤ 1 ∧
      (∀ y, y = blockExponent r ∨ y = blockExponent r+2*(Pᵣ).β → Real.sqrt (site.amplitude^y) ≤ mesh) ∧
      ∀ origin : «ι» → X, ∃ tile : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh z) ⊆ tile,
        (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) siteₐ origin mesh tile j β u (Rₜ i) (Cₜ i)
          (quarticFeedbackSourceOrder m depthₐ i) (site.amplitude^(Pᵣ).detLoss) (cost.det i) stencil) ∧
        ∀ (U : Weight) (cover : MixedPrimaryCover siteₐ U) (V Z : Weight) (i : Fin 3),
          TerminalMaterialGridStage (q := q) j β u Rₜ Cₜ cost site phase wave r m origin mesh tile
            U cover V Z i (terminalRow i) := by
  intro f
  have bounds := commonMaterialGridCap_spec (κ := κ) (q := q) j β u Rₜ Cₜ cost site.atlas winₐ r m
  obtain ⟨mesh,equal,small,fit,boxes⟩ := std.exists_common_material_grid j β u Rₜ Cₜ cost siteₐ m same exp cap
  refine ⟨mesh,equal,small,fit,?_⟩
  intro origin
  obtain ⟨tile,stencil,purchase⟩ := boxes origin
  refine ⟨tile,stencil,purchase,?_⟩
  intro U cover V Z i G priorV priorZ loss primary second third
  obtain ⟨«D»,hm,he,hd,_⟩ := CommonGridMaterialData.of_terminal_mean_geometry (q := q)
    j β u Rₜ Cₜ cost site phase wave r m origin mesh tile U cover V Z i
    G.exponent G.determinant G.band G.detBudget G.mean G.block G.book (terminalRow i) G.phasePrice
    (le_max_right (inverse i).shapeJet (terminalRow i)) (le_max_right (kernel i).rowSlope (terminalRow i))
    G.src G.letter G.offset G.phaseCap G.jetCap G.hessianCap G.domain G.frame G.strength
    G.centerKernel G.nominal G.measured stencil (purchase i)
  obtain ⟨s,ms,returned,selected,geometry,rows,_⟩ := «D».exists_stage_with_material_rows
    j β u Rₜ Cₜ cost site phase wave r m origin mesh tile U cover V Z i stencil (purchase i)
    priorV priorZ small fit width (cap.trans bounds.2.2.2) loss carry primary second third
  refine ⟨«D»,hm,he,hd,s,ms.trans ?_,returned,?_,geometry,rows⟩
  · exact congrArg (fun μ : MaterialGridMeanData (q := q) j β u site phase wave r m
        (fun l ↦ MaterialGridKernelCosts.rates u (Rₜ l)) cost U V Z i ↦
        (finiteNormalMean Finset.univ μ.summands).field) hm
  · intro a
    exact ⟨(selected a).1, (selected a).2.trans (congrFun (congrFun he (s.cut a)) (s.words a).label)⟩

end PrepaidTerminalRows

end ActualStage

section ThreeWeights
variable (site : (MixedPhysicalSite κ «ι» n M)) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (o : «ι» → (E n)) (b : Pos) (box : Finset (Fin n → ℤ))
local notation "L₃" => site.withMaterialPhases phase wave
local notation "w₃" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "P₃" => pricedGridParameters (κ := κ) (q := q) j β u site.atlas w₃ r m kernelRates₀ cost
local notation "d₃" => nativeGridFeedbackDepth n r
local notation "K₃" => cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "c₃" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r m d₃ buffered K₃ (nativeGridCountRate «ι» n) P₃
local notation "I₃" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
variable (U : (MixedPhysicalWeight κ n M)) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
local notation "raw₃" => CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover
local notation "stage₃" => (fun (i : Fin 3) (V Z : Weight) ↦ MixedStageInput (Cut := I₃) (q := q)
  j β u L₃ (buffered i) (c₃ i) (quarticFeedbackBase m d₃ i) d₃ U V Z i cover)
local notation "receipt₃" => MaterialGridReturn j β u site phase wave r m kernelRates₀ cost box U cover

/-- At the common mesh cap, the normalized fourth tensor of the two
realized returns has unit jet cost on each coarse observer window. -/
theorem MaterialGridReturn.normalized_fourth_tensor_under_common_cap
    (s : stage₃ 0 U U) (t : stage₃ 1 (s.output j β u) U) (hs : receipt₃ s)
    (geometry : ∀ l, let W := t.words l
      (W.exponent = blockExponent r ∨ W.exponent = blockExponent r+2*(P₃).β) ∧
      site.amplitude^(P₃).detLoss ≤ ((K₃).det 1:ℝ)*W.determinant ∧
      W.phase = (L₃).phase W.source ∧ W.wavelength = (L₃).wavelength W.source)
    (width : site.exponent = blockExponent r+2*(P₃).β)
    (cap : site.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β u inverse kernel cost site.atlas w₃ r m)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((P₃).β+(P₃).η))
    (primaryMean : U.weight.mean = 0)
    (primary : ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r+2*(P₃).β) →
      ∀ a z, z ∈ (L₃).obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β u m d₃ buffered K₃ (nativeGridCountRate «ι» n)
      (L₃).observedVelocityWindow U a (quarticFeedbackSourceOrder m d₃ 2) w (book.2 0) ((P₃).β+(P₃).η) 0 z)
    (a : «ι») (z : X) (hz : z ∈ (L₃).obs a) :
    let w : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
    let T := mixedFourthZeroTensor L₃ U (s.output j β u) (t.output j β u)
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L₃).chart a).target ∧
      ForcingJet (quarticFeedbackSourceOrder m d₃ 2) w O {z} (A₀⁻¹ • chartTensorField ((L₃).chart a) T.val) 1 := by
  intro w A₀ T
  have grid := commonMaterialGridCap_spec (κ := κ) (q := q) j β u inverse kernel cost site.atlas w₃ r m
  obtain ⟨O,opened,hit,inside,paid⟩ := MaterialGridReturn.normalized_fourth_tensor_of_modes
    j β u site phase wave r m kernelRates₀ cost box U cover s t hs geometry width (cap.trans grid.2.2.2)
    many loss primaryMean primary a z hz
  exact ⟨O,opened,hit,inside,paid.increase (commonMaterialGridCap_fourth_price
    (κ := κ) (q := q) j β u inverse kernel cost site.atlas w₃ r m site.positive cap)⟩

/-- Each source solver receives the preceding realized positions and
material receipts on the single common grid. Its deliverable is an
original center/mean source, before any selected inverse word exists. -/
structure CommonGridPrimitiveStages where
  first : raw₃ U U 0
  second : ∀ s : stage₃ 0 U U, receipt₃ s → Nonempty (raw₃ (s.output j β u) U 1)
  third : ∀ (s : stage₃ 0 U U) (t : stage₃ 1 (s.output j β u) U), receipt₃ s → receipt₃ t →
    Nonempty (raw₃ (s.output j β u) (t.output j β u) 2)

local notation "band₃" => (fun y : ℝ ↦ y = blockExponent r ∨ y = blockExponent r+2*(P₃).β)
local notation "order₃" => quarticFeedbackSourceOrder m d₃
local notation "vel₃" => (fun (V : Weight) (i old : Fin 3) ↦ ∀ y : ℝ, band₃ y → ∀ a z, z ∈ (L₃).obs a →
  let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β u m d₃ buffered K₃ (nativeGridCountRate «ι» n)
  (L₃).observedVelocityWindow V a (order₃ i) w (book.2 old) ((P₃).β+(P₃).η) old.val z)
local notation "supports₃" => (fun (i : Fin 3) (V Z : Weight) (s : stage₃ i V Z) ↦ ∀ a,
  let W := s.words a
  let cell := (s.cut a).val
  let mode := (s.piece j β u a).paid.mode
  let mask := physicalGridMask site.atlas site.center site.scale o b cell.1 cell.2
  W.body ⊆ W.samples ∧ W.samples = physicalGridSourceBody site.atlas site.center site.scale o b cell.1 cell.2 ∧
    ((L₃).chart W.source).symm '' W.samples = tsupport mask ∧
    tsupport mode.realField ∪ tsupport mode.imagField ⊆ tsupport mask)

local notation "rowReceipt₃" => (fun (i : Fin 3) (V Z : Weight) («D» : raw₃ V Z i) (s : stage₃ i V Z) ↦
  ∀ a, «D».PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i
    (s.cut a) (s.words a).label (s.words a).B (s.words a).samples (s.words a).H)

/-- Terminal measurements are requested on the preceding realized stages. The
cubic supplier measures only its words. Its mean comes from the first return. -/
structure CommonGridTerminalHistory where
  first : CommonGridTerminalMeanGeometry (q := q) j β u inverse kernel cost site phase wave r m
    o b box U cover U U 0 (terminalRow 0)
  second : ∀ (s : stage₃ 0 U U), receipt₃ s → ∀ «D» : raw₃ U U 0, rowReceipt₃ 0 U U «D» s →
    Nonempty (CommonGridTerminalWordGeometry (q := q) j β u inverse kernel cost site phase wave r m
      o b box U cover (s.output j β u) U 1 (terminalRow 1))
  third : ∀ (s : stage₃ 0 U U) (t : stage₃ 1 (s.output j β u) U), receipt₃ s → receipt₃ t →
    ∀ («D» : raw₃ U U 0) (E : raw₃ (s.output j β u) U 1),
    rowReceipt₃ 0 U U «D» s → rowReceipt₃ 1 (s.output j β u) U E t → (t.output j β u).weight.mean = 0 →
    Nonempty (CommonGridTerminalMeanGeometry (q := q) j β u inverse kernel cost site phase wave r m
      o b box U cover (s.output j β u) (t.output j β u) 2 (terminalRow 2))

/-- The fourth material supplier may use the paid normalized tensor of the
two preceding returns on the same charts and their actual row receipts. -/
structure CommonGridTerminalFourthSourceGeometry where
  first : CommonGridTerminalMeanGeometry (q := q) j β u inverse kernel cost site phase wave r m
    o b box U cover U U 0 (terminalRow 0)
  second : ∀ (s : stage₃ 0 U U), receipt₃ s → ∀ «D» : raw₃ U U 0, rowReceipt₃ 0 U U «D» s →
    Nonempty (CommonGridTerminalWordGeometry (q := q) j β u inverse kernel cost site phase wave r m
      o b box U cover (s.output j β u) U 1 (terminalRow 1))
  third : ∀ (s : stage₃ 0 U U) (t : stage₃ 1 (s.output j β u) U), receipt₃ s → receipt₃ t →
    ∀ («D» : raw₃ U U 0) (E : raw₃ (s.output j β u) U 1),
    rowReceipt₃ 0 U U «D» s → rowReceipt₃ 1 (s.output j β u) U E t → (t.output j β u).weight.mean = 0 →
    let T := mixedFourthZeroTensor L₃ U (s.output j β u) (t.output j β u)
    let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
    let w : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ a z, z ∈ (L₃).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L₃).chart a).target ∧
      ForcingJet (order₃ 2) w O {z} (A₀⁻¹ • chartTensorField ((L₃).chart a) T.val) 1) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
    Nonempty (CommonGridTerminalMeanGeometry (q := q) j β u inverse kernel cost site phase wave r m
      o b box U cover (s.output j β u) (t.output j β u) 2 (terminalRow 2))

/-- Physical readings and the strain error of the finite list placed for
the actual fourth tensor. Both estimates use the fourth entries of the
already chosen movement and error prices. -/
structure CommonGridFourthNormalMeans (V Z : Weight) where
  count : ℕ
  means : Fin count → QuarticMeanField n M
  movement : ∀ a z, z ∈ (L₃).obs a →
    meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ (((L₃).chart a).symm : X → M))
      z (quarticFeedbackBase m d₃ 2) (L₃).δ ≤
      (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*(L₃).δ^(-9/2:ℝ)
  reading : ∀ a z, z ∈ (L₃).obs a → ∃ (O : Set X) (read : Fin count → X → X → X → ℝ),
    IsOpen O ∧ z ∈ O ∧ ∀ l, NormalMeanReading (L₃).G ((L₃).chart a) (L₃).slope (means l) O (read l)
  strainError : ∀ a z, z ∈ (L₃).obs a → ∀ k ≤ quarticFeedbackBase m d₃ 2, ∀ v w : X,
    Nonempty (QuarticComponentJet (fun y ↦
      chartBilinCoefficient ((L₃).chart a) (mixedFourthZeroTensor L₃ U V Z).val v w y -
        quarticPacketComponent ((L₃).chart a) v w (linearStrain (I := IM) (L₃).slope (L₃).G
          (finiteNormalMean Finset.univ means).field) y) z k (L₃).δ
        (((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖v‖*‖w‖)))

/-- The quartic continuum is the global fourth zero tensor. Its formal
mean error is zero. The other error is exactly the measured strain
error of these placed fields, and their movement pays the fourth debit. -/
def CommonGridFourthNormalMeans.materialMean (V Z : Weight)
    (H : CommonGridFourthNormalMeans cost site phase wave r m U V Z) :
    MaterialGridMeanData (q := q) j β u site phase wave r m kernelRates₀ cost U V Z 2 := by
  classical
  have fourth : (Real.sqrt site.amplitude)^4 = site.amplitude^2 := by
    calc
      _ = ((Real.sqrt site.amplitude)^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt site.positive.le]
  have smoothG : ContMDiff IM 𝓘(ℝ,Y) ∞ (L₃).G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ ((L₃).scale : ℝ)⁻¹ • w) from
      contDiff_id.const_smul (((L₃).scale : ℝ)⁻¹)).contMDiff.comp (L₃).smooth
  refine {
    count := H.count, summands := H.means,
    value := fun _ _ ↦ (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*(L₃).δ^(-9/2:ℝ),
    error := fun _ _ _ ↦ (cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ),
    movement := H.movement, remaining := ?_, paidPosition := ?_, paidError := ?_, jets := ?_ }
  · intro a z hz k hk v w
    obtain ⟨O,read,opened,hit,seen⟩ := H.reading a z hz
    obtain ⟨jet⟩ := H.strainError a z hz k hk v w
    let continuum := chartBilinCoefficient ((L₃).chart a) (mixedFourthZeroTensor L₃ U V Z).val v w
    let error := ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖v‖*‖w‖)
    refine ⟨O,read,continuum,0,error,opened,hit,fun l _ ↦ seen l,(zero_add _).le,?_,?_⟩
    · let rem := fun y ↦ (mixedChartLift L₃ U V Z 2).formalMean a ((L₃).chart a) v w y-continuum y
      have eq : EqOn rem (0 : X → ℝ) ((L₃).chart a).target := fun y hy ↦
        sub_eq_zero.mpr (mixed_fourth_zero_tensor_mean site phase wave U V Z a y v w hy).symm
      have ht : z ∈ ((L₃).chart a).target :=
        nativeOuterCutoff_support_in_chart ((L₃).atlas.supportCutoff a) _ _ hz
      refine ⟨⟨((L₃).chart a).target,((L₃).chart a).open_target,ht,?_,?_⟩⟩
      · exact (show ContDiffOn ℝ k (0 : X → ℝ) ((L₃).chart a).target from contDiffOn_const).congr eq z ht
      · rw [eq.iteratedFDerivWithin (𝕜 := ℝ) k ht,iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero,mul_zero]
    · let W := jet.window ∩ O
      have openW : IsOpen W := jet.isOpen.inter opened
      have memW : z ∈ W := ⟨jet.mem,hit⟩
      have maximal : (L₃).chart a ∈ maximalAtlas IM ∞ M :=
        nativeChart_mem_maximalAtlas ((L₃).atlas.smoothChart a) ((L₃).center a) (L₃).scale
      have same : EqOn (fun y ↦ continuum y - ∑ l, read l v w y)
          (fun y ↦ continuum y - quarticPacketComponent ((L₃).chart a) v w
            (linearStrain (I := IM) (L₃).slope (L₃).G (finiteNormalMean Finset.univ H.means).field) y) W := by
        intro y hy
        have terms (l : Fin H.count) (_ : l ∈ (Finset.univ : Finset (Fin H.count))) :=
          (seen l).eq_strain smoothG maximal (L₃).slope_ne opened y hy.2 v w
        have total := (finite_normal_mean_strain Finset.univ H.means (L₃).G (L₃).slope).2
          (((L₃).chart a).symm y) (inverseChartTangent ((L₃).chart a) y v) (inverseChartTangent ((L₃).chart a) y w)
        exact congrArg (fun x : ℝ ↦ continuum y-x) (total.trans (Finset.sum_congr rfl terms)).symm
      refine ⟨⟨W,openW,memW,?_,?_⟩⟩
      · exact (jet.reg.mono (show W ⊆ jet.window from Set.inter_subset_left)).congr_of_mem
          (fun _ hy ↦ same hy) memW
      · rw [same.iteratedFDerivWithin (𝕜 := ℝ) k memW]
        exact jet.restrict_bound openW memW
  · intro a z hz
    change (Real.sqrt site.amplitude)^4 * _ ≤ (cost.meanMovement 2:ℝ)*
      (site.amplitude^(((3:ℝ)+1)/2-1/40)*(L₃).δ^(-3*(3:ℝ)/2))
    apply le_of_eq
    rw [fourth,show ((3:ℝ)+1)/2-1/40 = 2 + (-(1/40:ℝ)) by norm_num,
      show -3*(3:ℝ)/2 = -9/2 by norm_num,Real.rpow_add site.positive,Real.rpow_two]
    ring
  · intro a z hz k hk
    change (Real.sqrt site.amplitude)^4 * _ ≤ (cost.meanError 2:ℝ)*site.amplitude^(2+1/8:ℝ)
    apply le_of_eq
    rw [fourth,Real.rpow_add site.positive,Real.rpow_two]
    ring
  · intro l impossible
    have atEnd : l.val = 2 := congrArg Fin.val impossible
    have lt := l.isLt
    omega

/-- Install the observed finite means on these fourth words using a single
tensor estimate on each observer window. Evaluating that estimate in the
two tangent directions pays every scalar error in the material record. -/
def CommonGridTerminalWordGeometry.with_sampled_fourth_tensor (V Z : Weight) (rowPrice : ℝ≥0)
    (words : CommonGridTerminalWordGeometry (q := q) j β u inverse kernel cost
      site phase wave r m o b box U cover V Z 2 rowPrice)
    {count : ℕ} (means : Fin count → QuarticMeanField n M)
    (movement : ∀ a z, z ∈ (L₃).obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ (((L₃).chart a).symm : X → M))
        z (quarticFeedbackBase m d₃ 2) (L₃).δ ≤
        (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*(L₃).δ^(-9/2:ℝ))
    (reading : ∀ a z, z ∈ (L₃).obs a → ∃ (O : Set X) (read : Fin count → X → X → X → ℝ),
      IsOpen O ∧ z ∈ O ∧ ∀ l, NormalMeanReading (L₃).G ((L₃).chart a) (L₃).slope (means l) O (read l))
    (sampled : ∀ a z, z ∈ (L₃).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet (quarticFeedbackBase m d₃ 2) ⟨(L₃).δ,Real.rpow_pos_of_pos site.positive _⟩ O {z}
        (chartTensorField ((L₃).chart a) (mixedFourthZeroTensor L₃ U V Z).val -
          chartTensorField ((L₃).chart a) (linearStrain (I := IM) (L₃).slope (L₃).G
            (finiteNormalMean Finset.univ means).field))
        ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))) :
    CommonGridTerminalMeanGeometry (q := q) j β u inverse kernel cost site phase wave r m
      o b box U cover V Z 2 rowPrice := by
  let normal : CommonGridFourthNormalMeans cost site phase wave r m U V Z :=
    { count := count, means := means, movement := movement, reading := reading, strainError := by
        intro a z hz k hk v w
        obtain ⟨O,opened,hit,tensor⟩ := sampled a z hz
        have component := ForcingJet.bilinear_component opened (singleton_subset_iff.mpr hit) tensor v w
        refine ⟨⟨O,opened,hit,?_,?_⟩⟩
        · exact (component.smooth z hit).of_le (by simp)
        · rw [iteratedFDerivWithin_of_isOpen k opened hit]
          exact component.budget.2.2 k hk z (mem_singleton _) }
  exact words.withMean j β u inverse kernel cost site phase wave r m o b box U cover V Z 2 rowPrice
    (normal.materialMean (q := q) j β u inverse cost site phase wave r m U V Z)

section PrepaidFourthNormalMeans

local notation "K₄" => cost.reserveFourthNormalMovement n r m
local notation "P₄" => pricedGridParameters (κ := κ) (q := q) j β u site.atlas w₃ r m kernelRates₀ K₄
local notation "grade₄" => quarticFeedbackBase m d₃

/-- The earlier normal velocity contributes to the two mixed products of
the cubic source. Its loss is paid by stage one of the chosen seed book. -/
private theorem firstNormalRate_loss_paid :
    (((K₄).mean 0).loss:ℝ)*((P₄).β+(P₄).η) ≤ 1/160 := by
  let K := (K₄).physicalAtlasPrices site.atlas site.window site.closed site.inside r m
  let cuts := nativeGridCountRate «ι» n
  let B := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β u m d₃ buffered K cuts
  let g := quarticGramSeedRate (quarticFeedbackSourceOrder m d₃ 1) (B.2 0) (B.2 1) (B.2 2) 1
  have first : (K.mean 0).loss ≤ (B.2 1).loss := le_max_left _ _
  have product : (B.2 1).loss ≤ g.loss := by
    change _ ≤ max (0+(B.2 0).loss+(B.2 1).loss) (0+(B.2 1).loss+(B.2 0).loss)
    exact (le_add_of_nonneg_left zero_le).trans (le_max_left _ _)
  have stage : B.1 1 = foldedPhysicalSeedRate j (quarticFeedbackSourceOrder m d₃ 1) 1
      (K.mask 1) (B.2 0) (B.2 1) (B.2 2) 1 :=
    prepaidGridBook_stage (κ := κ) («ι» := «ι») (q := q) (M := M) j β u m d₃ buffered K cuts 1
  have folded : g.loss ≤ (B.1 1).loss := by
    rw [stage]
    change g.loss ≤ (0+(K.mask 1).loss)+max g.loss g.loss
    rw [max_self]
    exact le_add_of_nonneg_left zero_le
  have included : ((K.mean 0).loss:ℝ) ≤ 3*(K.primaryCount.loss:ℝ)+((B.1 1).loss:ℝ) :=
    (show ((K.mean 0).loss:ℝ) ≤ ((B.1 1).loss:ℝ) from first.trans (product.trans folded)).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) K.primaryCount.loss.property))
  let inventory := nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r m buffered K cuts
  have fee := physicalSamplingParameters_fee n r Finset.univ inventory (Finset.mem_univ (1 : Fin 3))
  change (3*(K.primaryCount.loss:ℝ)+((B.1 1).loss:ℝ))*((P₄).β+(P₄).η) ≤ 1/160 at fee
  exact (mul_le_mul_of_nonneg_right included (add_nonneg (P₄).beta_pos.le (P₄).eta_pos.le)).trans fee

/-- Pay the fourth movement from the original finite normal positions
and their first-stage velocity table at the coarse width. -/
theorem prepaid_fourth_normal_movement {count : ℕ} (means : Fin count → QuarticMeanField n M)
    (width : site.exponent = blockExponent r+2*(P₄).β)
    (jets : MaterialGridMeanJets (q := q) j β u site phase wave r m kernelRates₀ K₄ 0 means)
    (position : ∀ x : M, (∑ l, ‖(means l).field x‖) ≤ (((K₄).mean 0).coefficient:ℝ)*
      site.amplitude^(-(((K₄).mean 0).loss:ℝ)*((P₄).β+(P₄).η))*(L₃).δ^(-1:ℝ)) :
    ∀ a z, z ∈ (L₃).obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ (((L₃).chart a).symm : X → M))
        z (grade₄ 2) (L₃).δ ≤ ((K₄).meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*(L₃).δ^(-9/2:ℝ) := by
  classical
  intro a z hz
  let f := (finiteNormalMean Finset.univ means).field ∘ (((L₃).chart a).symm : X → M)
  let w := Real.sqrt (site.amplitude^(blockExponent r))
  let c : ℝ := ((K₄).mean 0).coefficient
  let gain := site.amplitude^(-(((K₄).mean 0).loss:ℝ)*((P₄).β+(P₄).η))
  let perOrder := c*gain*(L₃).δ^(-3/2:ℝ)
  have δpos : 0 < (L₃).δ := Real.rpow_pos_of_pos site.positive _
  have δone : (L₃).δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have cpos : 0 ≤ c := ((K₄).mean 0).coefficient.property
  have gainPos : 0 ≤ gain := Real.rpow_nonneg site.positive.le _
  have perPos : 0 ≤ perOrder := mul_nonneg (mul_nonneg cpos gainPos) (Real.rpow_nonneg δpos.le _)
  have grades : grade₄ 2 ≤ grade₄ 0 := (quarticFeedbackBase_values m d₃).2.2.le.trans (quarticFeedbackBase_ge m d₃ 0)
  have wider : (L₃).δ ≤ w := by
    calc
      (L₃).δ = (L₃).δ ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.sqrt (L₃).δ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge δpos δone (by norm_num)
      _ ≤ w := by
        apply Real.sqrt_le_sqrt
        apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        change blockExponent r ≤ site.exponent
        rw [width]
        linarith only [(P₄).beta_pos]
  have value : ‖f z‖ ≤ perOrder := calc
    _ = ‖∑ l, (means l).field (((L₃).chart a).symm z)‖ := by
      simp only [f,Function.comp_apply,finiteNormalMean,Finset.sum_apply]
    _ ≤ _ := norm_sum_le _ _
    _ ≤ c*gain*(L₃).δ^(-1:ℝ) := position _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge δpos δone (by norm_num : (-3/2:ℝ) ≤ -1)) (mul_nonneg cpos gainPos)
  obtain ⟨fees,paid,each⟩ := jets 0 rfl a z hz
  have total : (∑ l, fees l) ≤ perOrder := by
    have exp : -3*(((0 : Fin 2).val+1:ℕ):ℝ)/2 = (-3/2:ℝ) := by norm_num
    have bound := paid.bound
    rw [ForcingSeedRate.value,exp] at bound
    exact bound
  have readOrder (k : Fin (grade₄ 2+3)) :
      (L₃).δ^k.val*‖iteratedFDeriv ℝ k.val (fderiv ℝ f) z‖ ≤ perOrder := by
    have hk := k.isLt
    rw [norm_iteratedFDeriv_fderiv]
    exact (finiteNormalMean_observed_jet L₃ means a z hz k.val (L₃).δ w δpos.le wider fees
      (fun l ↦ each l k.val (by omega))).trans total
  have budget : meanObservationPrice f z (grade₄ 2) (L₃).δ ≤ ((grade₄ 0+3:ℕ):ℝ)*perOrder := by
    change max ‖f z‖ (∑ k : Fin (grade₄ 2+3), (L₃).δ^k.val*‖iteratedFDeriv ℝ k.val (fderiv ℝ f) z‖) ≤ _
    apply max_le
    · have one : (1:ℝ) ≤ ((grade₄ 0+3:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ grade₄ 0+3)
      exact value.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right one perPos)
    · calc
        _ ≤ ∑ _k : Fin (grade₄ 2+3), perOrder := Finset.sum_le_sum fun k _ ↦ readOrder k
        _ = ((grade₄ 2+3:ℕ):ℝ)*perOrder := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right grades 3) perPos
  have reserve : ((grade₄ 0+3:ℕ):ℝ)*c ≤ ((K₄).meanMovement 2:ℝ) := by
    have bought : ((grade₄ 0+3:ℕ):ℝ≥0)*((K₄).mean 0).coefficient ≤ (K₄).meanMovement 2 :=
      le_max_right (cost.meanMovement 2) _
    exact_mod_cast bought
  have loss := firstNormalRate_loss_paid (κ := κ) (q := q) j β u inverse cost site r m
  have hg : gain ≤ site.amplitude^(-(1/40:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [loss])
  have scale : (L₃).δ^(-3/2:ℝ) ≤ (L₃).δ^(-9/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge δpos δone (by norm_num)
  apply budget.trans
  calc
    ((grade₄ 0+3:ℕ):ℝ)*perOrder = (((grade₄ 0+3:ℕ):ℝ)*c)*gain*(L₃).δ^(-3/2:ℝ) := by
      dsimp only [perOrder]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul reserve hg gainPos ((K₄).meanMovement 2).property) scale
      (Real.rpow_nonneg δpos.le _) (mul_nonneg ((K₄).meanMovement 2).property (Real.rpow_nonneg site.positive.le _))

set_option synthInstance.maxHeartbeats 240000 in
/-- The exact strain and the paid broad normal fields determine the fourth
mean on the words selected with the reserved book. -/
def CommonGridTerminalWordGeometry.with_prepaid_exact_fourth_tensor (V Z : Weight) (rowPrice : ℝ≥0)
    (words : CommonGridTerminalWordGeometry (q := q) j β u inverse kernel K₄
      site phase wave r m o b box U cover V Z 2 rowPrice)
    {count : ℕ} (means : Fin count → QuarticMeanField n M)
    (width : site.exponent = blockExponent r+2*(P₄).β)
    (jets : MaterialGridMeanJets (q := q) j β u site phase wave r m kernelRates₀ K₄ 0 means)
    (position : ∀ x : M, (∑ l, ‖(means l).field x‖) ≤ (((K₄).mean 0).coefficient:ℝ)*
      site.amplitude^(-(((K₄).mean 0).loss:ℝ)*((P₄).β+(P₄).η))*(L₃).δ^(-1:ℝ))
    (reading : ∀ a z, z ∈ (L₃).obs a → ∃ (O : Set X) (read : Fin count → X → X → X → ℝ),
      IsOpen O ∧ z ∈ O ∧ ∀ l, NormalMeanReading (L₃).G ((L₃).chart a) (L₃).slope (means l) O (read l))
    (strain : ∀ a, EqOn (chartTensorField ((L₃).chart a) (linearStrain (I := IM) (L₃).slope (L₃).G
      (finiteNormalMean Finset.univ means).field))
      (chartTensorField ((L₃).chart a) (mixedFourthZeroTensor L₃ U V Z).val) ((L₃).chart a).target) :
    CommonGridTerminalMeanGeometry (q := q) j β u inverse kernel K₄ site phase wave r m
      o b box U cover V Z 2 rowPrice := by
  have move := prepaid_fourth_normal_movement (κ := κ) (q := q) j β u inverse cost site phase wave r m
    means width jets position
  apply words.with_sampled_fourth_tensor j β u inverse kernel K₄ site phase wave r m o b box U cover V Z
    rowPrice means move reading
  intro a z hz
  have hit : z ∈ ((L₃).chart a).target := nativeOuterCutoff_support_in_chart ((L₃).atlas.supportCutoff a) _ _ hz
  refine ⟨((L₃).chart a).target,((L₃).chart a).open_target,hit,?_⟩
  apply ForcingJet.congr ((L₃).chart a).open_target (singleton_subset_iff.mpr hit)
    (ForcingJet.zero.increase (mul_nonneg ((K₄).meanError 2).property (Real.rpow_nonneg site.positive.le _)))
  intro y hy
  exact sub_eq_zero.mpr ((strain a) hy).symm

end PrepaidFourthNormalMeans

/-- Use the actual fourth placements and their strain error after the
second return. The nonzero words, their tensor and their grid all come
from the same two realized stages. -/
def CommonGridTerminalFourthSourceGeometry.of_fourth_normal_means
    (first : CommonGridTerminalMeanGeometry (q := q) j β u inverse kernel cost site phase wave r m
      o b box U cover U U 0 (terminalRow 0))
    (second : ∀ (s : stage₃ 0 U U), receipt₃ s → ∀ «D» : raw₃ U U 0, rowReceipt₃ 0 U U «D» s →
      Nonempty (CommonGridTerminalWordGeometry (q := q) j β u inverse kernel cost site phase wave r m
        o b box U cover (s.output j β u) U 1 (terminalRow 1)))
    (place : ∀ (s : stage₃ 0 U U) (t : stage₃ 1 (s.output j β u) U), receipt₃ s → receipt₃ t →
      ∀ («D» : raw₃ U U 0) (E : raw₃ (s.output j β u) U 1),
      rowReceipt₃ 0 U U «D» s → rowReceipt₃ 1 (s.output j β u) U E t → (t.output j β u).weight.mean = 0 →
      let T := mixedFourthZeroTensor L₃ U (s.output j β u) (t.output j β u)
      let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
      let w : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (∀ a z, z ∈ (L₃).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L₃).chart a).target ∧
        ForcingJet (order₃ 2) w O {z} (A₀⁻¹ • chartTensorField ((L₃).chart a) T.val) 1) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (CommonGridTerminalWordGeometry (q := q) j β u inverse kernel cost site phase wave r m
        o b box U cover (s.output j β u) (t.output j β u) 2 (terminalRow 2) ×
        CommonGridFourthNormalMeans cost site phase wave r m U (s.output j β u) (t.output j β u))) :
    CommonGridTerminalFourthSourceGeometry (q := q) j β u inverse kernel cost terminalRow
      site phase wave r m o b box U cover where
  first := first
  second := second
  third := by
    intro s t hs ht «D» E rowsS rowsT zero
    refine fun paid regular ↦ ?_
    obtain ⟨⟨words,normal⟩⟩ := place s t hs ht «D» E rowsS rowsT zero paid regular
    exact ⟨words.withMean j β u inverse kernel cost site phase wave r m o b box U cover
      (s.output j β u) (t.output j β u) 2 (terminalRow 2)
      (normal.materialMean (q := q) j β u inverse cost site phase wave r m U (s.output j β u) (t.output j β u))⟩

/-- Use the band, determinant and material phase identities stored on the
actual second return to pay the fourth tensor and its global regularity. -/
def CommonGridTerminalHistory.of_fourth_source_geometry
    (G : CommonGridTerminalFourthSourceGeometry (q := q) j β u inverse kernel cost terminalRow
      site phase wave r m o b box U cover)
    (width : site.exponent = blockExponent r+2*(P₃).β)
    (cap : site.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q)
      j β u inverse kernel cost site.atlas w₃ r m)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((P₃).β+(P₃).η))
    (primaryMean : U.weight.mean = 0) (primary : vel₃ U 2 0) :
    CommonGridTerminalHistory (q := q) j β u inverse kernel cost terminalRow
      site phase wave r m o b box U cover where
  first := G.first
  second := G.second
  third := by
    intro s t hs ht «D» E rs rt zero
    have paid := MaterialGridReturn.normalized_fourth_tensor_under_common_cap
      (κ := κ) (q := q) (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel) (cost := cost)
      (site := site) (phase := phase) (wave := wave) (r := r) (m := m) (box := box) (U := U) (cover := cover)
      s t hs ht.1 width cap many loss primaryMean primary
    apply G.third s t hs ht «D» E rs rt zero paid
    intro ob maximal
    refine mixed_fourth_zero_tensor_regular L₃ U (s.output j β u) (t.output j β u) _ ?_ ob maximal
    intro a z hz
    obtain ⟨O,opened,hit,_,jet⟩ := paid a z hz
    exact ⟨O,opened,hit,jet.smooth⟩

/-- The paid factory at the run's fixed primary count uses the actual three
stage words, with their original receipts passed to the later suppliers. -/
theorem CommonGridTerminalHistory.exists_paid_stages
    (data : CommonGridTerminalHistory (q := q) j β u inverse kernel cost terminalRow site phase wave r m o b box U cover)
    (install : ∀ (V Z : Weight) (i : Fin 3), TerminalMaterialGridStage (q := q) j β u inverse kernel cost
      site phase wave r m o b box U cover V Z i (terminalRow i))
    (width : site.exponent = blockExponent r+2*(P₃).β)
    (cap : site.amplitude ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r m d₃ buffered K₃)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((P₃).β+(P₃).η))
    (primary : ∀ i : Fin 3, vel₃ U i 0) (primaryZero : U.weight.mean = 0) :
    let fee := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β u L₃ (buffered i) (c₃ i)
      (quarticFeedbackBase m d₃ i) d₃ (i.val+2) cost.primaryCount.coefficient
    ∃ (second : PaidQuarticStage L₃ (quarticFeedbackBase m d₃ 0) U U U 0 (fee 0))
      (third : PaidQuarticStage L₃ (quarticFeedbackBase m d₃ 1) U second.output U 1 (fee 1))
      (_fourth : PaidQuarticStage L₃ (quarticFeedbackBase m d₃ 2) U second.output third.output 2 (fee 2)),
      third.output.weight.mean = 0 := by
  classical
  intro fee
  obtain ⟨«D»,_,_,_,s,_,hs,_,_,rs⟩ := install U U 0 data.first (fun h ↦ by omega)
    (fun h ↦ by omega) loss (primary 0) (fun h ↦ by omega) (fun h ↦ by omega)
  let B := s.output j β u
  have readB (i : Fin 3) (before : (0 : Fin 2).castSucc < i) : vel₃ B i 1 :=
    MaterialGridReturn.observed j β u site phase wave r m kernelRates₀ cost box U cover (0 : Fin 2) i s hs
      width cap before (fun h ↦ by change 1 ≤ (0:ℕ) at h; omega) many loss
  let W := (data.second s hs «D» rs).some
  let mean := actualSecondReturn_cubicMeanData j β u site phase wave r m kernelRates₀ cost (buffered 0) (c₃ 0)
    (quarticFeedbackBase m d₃ 0) d₃ U U cover primaryZero s
  let cubic := W.withMean j β u inverse kernel cost site phase wave r m o b box U cover B U 1 (terminalRow 1) mean
  obtain ⟨E,_,_,_,t,sameMean,ht,_,_,rt⟩ := install B U 1 cubic
    (fun _ ↦ s.uses_source j β u) (fun h ↦ by omega) loss (primary 1)
    (fun _ ↦ readB 1 (by decide)) (fun h ↦ by omega)
  let C := t.output j β u
  have zero : C.weight.mean = 0 := by
    change (finiteNormalMean Finset.univ t.summands).field = 0
    rw [sameMean]
    let emptyMean : Fin 0 → QuarticMeanField n M := fun i ↦ Fin.elim0 i
    change (finiteNormalMean Finset.univ emptyMean).field = 0
    simp [finiteNormalMean]
  have readC : vel₃ C 2 2 := MaterialGridReturn.observed_of_zero_cubic_mean j β u site phase wave
    r m kernelRates₀ cost box U cover s t ht.1 width cap many loss zero
  obtain ⟨_,_,_,_,v,_,_,_,_,_⟩ := install B C 2 (data.third s t hs ht «D» E rs rt zero).some
    (fun _ ↦ s.uses_source j β u) (fun _ ↦ t.uses_source j β u) loss (primary 2)
    (fun _ ↦ readB 2 (by decide)) (fun _ ↦ readC)
  exact ⟨s.paidStage_at_primaryCount j β u cost.primaryCount.coefficient many,
    t.paidStage_at_primaryCount j β u cost.primaryCount.coefficient many,
    v.paidStage_at_primaryCount j β u cost.primaryCount.coefficient many,zero⟩

/-- Both placed branches live on the sampled mask of this word's original
purchase. The chart image of the sample is the entire physical mask support. -/
theorem CommonGridMaterialData.purchased_stage_support (i : Fin 3) (V Z : Weight)
    («D» : raw₃ V Z i) (s : stage₃ i V Z) (located : SelectedGridWordLocations site o b box s.cut s.words)
    (rows : ∀ a, «D».PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i
      (s.cut a) (s.words a).label (s.words a).B (s.words a).samples (s.words a).H) : supports₃ i V Z s := by
  intro a W cell mode mask
  obtain ⟨_,_,original,receipt,_,samplesEq,_⟩ := rows a
  have geometry := s.geometry a
  have body : W.body ⊆ W.samples :=
    (mixedWordBody_subset W.forcing geometry.compact.isClosed geometry.input.2.2.1).trans geometry.sampledBody
  have sampled : W.samples = physicalGridSourceBody site.atlas site.center site.scale o b cell.1 cell.2 :=
    samplesEq.trans receipt.samples
  have physical : ((L₃).chart W.source).symm '' W.samples = tsupport mask := by
    rw [(located a).1,samplesEq,← receipt.outer]
    exact receipt.physicalSupport
  have carried : ((L₃).chart W.source).symm '' W.body ⊆ tsupport mask :=
    (Set.image_mono body).trans physical.le
  exact ⟨body,sampled,physical,union_subset ((s.piece j β u a).paid.realSupport.trans carried)
    ((s.piece j β u a).paid.imagSupport.trans carried)⟩

/-- Each installed material word retains the Riesz metric of the original
purchase. Its metric and inverse therefore have unit jet budgets at every
order and observing width, also when the stress space is zero-dimensional. -/
theorem CommonGridMaterialData.purchased_stage_metric (i : Fin 3) (V Z : Weight)
    («D» : raw₃ V Z i) (s : stage₃ i V Z)
    (rows : ∀ a, «D».PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i
      (s.cut a) (s.words a).label (s.words a).B (s.words a).samples (s.words a).H) :
    ∀ a, let W := s.words a
      W.H = (fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) ∧
      ∀ (N : ℕ) (ell : Pos),
        ForcingJet N ell W.domain W.samples (fun x ↦ (W.H x).toContinuousLinearMap) 1 ∧
        ForcingJet N ell W.domain W.samples (fun x ↦ (W.H x).symm.toContinuousLinearMap) 1 := by
  intro a W
  obtain ⟨_,_,original,receipt,_,_,same⟩ := rows a
  have fixed : W.H = (fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) :=
    same.trans receipt.metric
  refine ⟨fixed,?_⟩
  intro N ell
  rw [fixed]
  constructor
  · apply (ForcingJet.const (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv.toContinuousLinearMap).increase
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact ((InnerProductSpace.toDual ℝ S).norm_map v).le
  · apply (ForcingJet.const (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv.symm.toContinuousLinearMap).increase
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact ((InnerProductSpace.toDual ℝ S).symm.norm_map v).le

/-- All three primitive material suppliers retain their purchased rows and
sampling sets on the same history. The second source uses the zero cubic mean
of the actual first return while keeping its original nonzero words. -/
theorem CommonGridPrimitiveStages.exists_history_with_purchased_rows
    (data : CommonGridPrimitiveStages (q := q) j β u inverse kernel cost site phase wave r m o b box U cover)
    (stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : ∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) L₃ o b box j β u (inverse i) (kernel i)
      (order₃ i) (site.amplitude^(P₃).detLoss) (cost.det i) stencil)
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, band₃ y → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = blockExponent r+2*(P₃).β)
    (cap : site.amplitude ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r m d₃ buffered K₃)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((P₃).β+(P₃).η))
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : ∀ i : Fin 3, vel₃ U i 0) (primaryZero : U.weight.mean = 0) :
    let rows := fun (i : Fin 3) (V Z : Weight) («D» : raw₃ V Z i) (s : stage₃ i V Z) ↦
      SelectedGridWordLocations site o b box s.cut s.words ∧
      (∀ a, «D».PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i
        (s.cut a) (s.words a).label (s.words a).B (s.words a).samples (s.words a).H) ∧ supports₃ i V Z s
    ∃ (s : stage₃ 0 U U) (hs : receipt₃ s) (t : stage₃ 1 (s.output j β u) U) (ht : receipt₃ t),
      ∃ v : stage₃ 2 (s.output j β u) (t.output j β u), receipt₃ v ∧ (t.output j β u).weight.mean = 0 ∧
        rows 0 U U data.first s ∧ rows 1 (s.output j β u) U (data.second s hs).some t ∧
        rows 2 (s.output j β u) (t.output j β u) (data.third s t hs ht).some v := by
  classical
  intro rows
  have build (i : Fin 3) (V Z : Weight) (material : raw₃ V Z i) :=
    material.exists_stage_with_material_rows j β u inverse kernel cost site phase wave r m o b box U cover V Z i
      stencil (purchase i)
  obtain ⟨s,_,hs,_,gs,rs,_⟩ := build 0 U U data.first (fun h ↦ by omega) (fun h ↦ by omega)
    small fits width cap loss carry (primary 0) (fun h ↦ by omega) (fun h ↦ by omega)
  let B := s.output j β u
  have useB := s.uses_source j β u
  have readB (i : Fin 3) (before : (0 : Fin 3) < i) : vel₃ B i 1 :=
    MaterialGridReturn.observed j β u site phase wave r m kernelRates₀ cost box U cover (0 : Fin 2) i s hs
      width cap before (fun h ↦ by change 1 ≤ (0:ℕ) at h; omega) many loss
  let second : raw₃ B U 1 :=
    { (data.second s hs).some with
      mean := actualSecondReturn_cubicMeanData j β u site phase wave r m kernelRates₀ cost (buffered 0) (c₃ 0)
        (quarticFeedbackBase m d₃ 0) d₃ U U cover primaryZero s}
  obtain ⟨t,sameMean,ht,_,gt,rt,_⟩ := build 1 B U second (fun _ ↦ useB) (fun h ↦ by omega)
    small fits width cap loss carry (primary 1) (fun _ ↦ readB 1 (by decide)) (fun h ↦ by omega)
  let C := t.output j β u
  have zero : C.weight.mean = 0 := by
    change (finiteNormalMean Finset.univ t.summands).field = 0
    rw [sameMean]
    let means : Fin 0 → QuarticMeanField n M := fun i ↦ Fin.elim0 i
    change (finiteNormalMean Finset.univ means).field = 0
    simp [finiteNormalMean]
  have readC : vel₃ C 2 2 := MaterialGridReturn.observed_of_zero_cubic_mean j β u site phase wave
    r m kernelRates₀ cost box U cover s t ht.1 width cap many loss zero
  obtain ⟨v,_,hv,_,gv,rv,_⟩ := build 2 B C (data.third s t hs ht).some (fun _ ↦ useB)
    (fun _ ↦ t.uses_source j β u) small fits width cap loss carry (primary 2)
    (fun _ ↦ readB 2 (by decide)) (fun _ ↦ readC)
  have supports := CommonGridMaterialData.purchased_stage_support (q := q) j β u inverse kernel cost site phase wave r m
    o b box U cover
  exact ⟨s,hs,t,ht,v,hv,zero,⟨gs,rs,supports 0 U U data.first s gs rs⟩,
    ⟨gt,rt,supports 1 B U second t gt rt⟩,⟨gv,rv,supports 2 B C (data.third s t hs ht).some v gv rv⟩⟩

/-- The middle solve supplies its selected words. The final material
solver sees the realized cubic mean and the unit jets of the same global
fourth source that it reads in its normal sampling charts. -/
structure CommonGridFourthSourceStages where
  first : raw₃ U U 0
  secondWords : ∀ s : stage₃ 0 U U, receipt₃ s → SelectedMaterialGridWords (q := q)
    j β u site phase wave r m kernelRates₀ cost o b box U cover (s.output j β u) U 1
  third : ∀ (s : stage₃ 0 U U) (t : stage₃ 1 (s.output j β u) U),
    receipt₃ s → receipt₃ t → (t.output j β u).weight.mean = 0 →
    let T := mixedFourthZeroTensor L₃ U (s.output j β u) (t.output j β u)
    let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
    let w : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ a z, z ∈ (L₃).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L₃).chart a).target ∧
      ForcingJet (quarticFeedbackSourceOrder m d₃ 2) w O {z} (A₀⁻¹ • chartTensorField ((L₃).chart a) T.val) 1) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
    Nonempty (raw₃ (s.output j β u) (t.output j β u) 2)

/-- The material factory already owns the first and fourth material records.
Use its actual middle words once, with the mean of the first return. Keep the
three original grid receipts, their locations and the corresponding paid
outputs on this same history. -/
theorem CommonGridFourthSourceStages.exists_paid_history
    (data : CommonGridFourthSourceStages (q := q) j β u inverse kernel cost site phase wave r m o b box U cover)
    (stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : ∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) L₃ o b box j β u (inverse i) (kernel i)
      (order₃ i) (site.amplitude^(P₃).detLoss) (cost.det i) stencil)
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, band₃ y → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = blockExponent r+2*(P₃).β)
    (cap : site.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β u inverse kernel cost site.atlas w₃ r m)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((P₃).β+(P₃).η))
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : ∀ i : Fin 3, vel₃ U i 0) (primaryZero : U.weight.mean = 0) :
    let fee := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β u L₃ (buffered i) (c₃ i)
      (quarticFeedbackBase m d₃ i) d₃ (i.val+2) cost.primaryCount.coefficient
    ∃ (s : stage₃ 0 U U) (t : stage₃ 1 (s.output j β u) U) (v : stage₃ 2 (s.output j β u) (t.output j β u)),
      receipt₃ s ∧ receipt₃ t ∧ receipt₃ v ∧ (t.output j β u).weight.mean = 0 ∧
      SelectedGridWordLocations site o b box s.cut s.words ∧
      SelectedGridWordLocations site o b box t.cut t.words ∧
      SelectedGridWordLocations site o b box v.cut v.words ∧
      ∃ (second : PaidQuarticStage L₃ (quarticFeedbackBase m d₃ 0) U U U 0 (fee 0))
        (third : PaidQuarticStage L₃ (quarticFeedbackBase m d₃ 1) U second.output U 1 (fee 1))
        (fourth : PaidQuarticStage L₃ (quarticFeedbackBase m d₃ 2) U second.output third.output 2 (fee 2)),
        second.output = s.output j β u ∧ third.output = t.output j β u ∧ fourth.output = v.output j β u := by
  intro fee
  let build (V Z : Weight) (i : Fin 3) («D» : raw₃ V Z i) :=
    «D».install j β u inverse kernel cost site phase wave r m o b box U cover V Z i stencil (purchase i)
  have bounds := commonMaterialGridCap_spec (κ := κ) (q := q) j β u inverse kernel cost site.atlas w₃ r m
  obtain ⟨s,hs,t,ht,zero,v,hv,ls,lt,lv⟩ := exists_selected_history_with_zero_cubic_mean_and_geometry
    j β u site phase wave r m kernelRates₀ cost o b box stencil U cover small fits width (cap.trans bounds.2.2.2)
    many loss carry primary (build U U 0 data.first) primaryZero data.secondWords (fun s t hs ht zero ↦ by
      have paid := MaterialGridReturn.normalized_fourth_tensor_under_common_cap
        (κ := κ) (q := q) (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel) (cost := cost)
        (site := site) (phase := phase) (wave := wave) (r := r) (m := m) (box := box) (U := U) (cover := cover)
        s t hs ht.1 width cap many loss primaryZero (primary 2)
      apply Nonempty.map (build (s.output j β u) (t.output j β u) 2)
      apply data.third s t hs ht zero paid
      intro ob maximal
      refine mixed_fourth_zero_tensor_regular L₃ U (s.output j β u) (t.output j β u) _ ?_ ob maximal
      intro a z hz
      obtain ⟨O,opened,hit,_,jet⟩ := paid a z hz
      exact ⟨O,opened,hit,jet.smooth⟩)
  exact ⟨s,t,v,hs,ht,hv,zero,ls,lt,lv,
    s.paidStage_at_primaryCount j β u cost.primaryCount.coefficient many,
    t.paidStage_at_primaryCount j β u cost.primaryCount.coefficient many,
    v.paidStage_at_primaryCount j β u cost.primaryCount.coefficient many,rfl,rfl,rfl⟩

/-- The data read after fixing the mesh consist of the primary, its original
fees, and the three measured geometries on the actual returned fields. -/
def TerminalMaterialRunReadings (out : ℕ) (K E₀ : ℝ) : Prop :=
  ∃ (U : Weight) (cover : MixedPrimaryCover L₃ U),
    cover.countRate ≤ cost.primaryCount.coefficient ∧
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((P₃).β+(P₃).η) ∧
    (∀ i : Fin 3, vel₃ U i 0) ∧ U.weight.mean = 0 ∧
    Nonempty (CommonGridTerminalHistory (q := q) j β u inverse kernel cost terminalRow site phase wave
      r m o b box U cover) ∧
    ∀ a z, z ∈ (L₃).obs a → Nonempty (QuarticWeightPrices 0 0 U.weight (L₃).reference ((L₃).chart a) z
      out (Real.sqrt site.amplitude) (L₃).σ site.amplitude (L₃).δ K E₀)

def TerminalFourthSourceRunReadings (out : ℕ) (K E₀ : ℝ) : Prop :=
  ∃ (U : Weight) (cover : MixedPrimaryCover L₃ U),
    cover.countRate ≤ cost.primaryCount.coefficient ∧
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((P₃).β+(P₃).η) ∧
    (∀ i : Fin 3, vel₃ U i 0) ∧ U.weight.mean = 0 ∧
    Nonempty (CommonGridTerminalFourthSourceGeometry (q := q) j β u inverse kernel cost terminalRow site phase wave
      r m o b box U cover) ∧
    ∀ a z, z ∈ (L₃).obs a → Nonempty (QuarticWeightPrices 0 0 U.weight (L₃).reference ((L₃).chart a) z
      out (Real.sqrt site.amplitude) (L₃).σ site.amplitude (L₃).δ K E₀)

def MaterialFactoryRunReadings (out : ℕ) (K E₀ : ℝ) : Prop :=
  ∃ (U : Weight) (cover : MixedPrimaryCover L₃ U),
    cover.countRate ≤ cost.primaryCount.coefficient ∧
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((P₃).β+(P₃).η) ∧
    (∀ i : Fin 3, vel₃ U i 0) ∧ U.weight.mean = 0 ∧
    Nonempty (CommonGridFourthSourceStages (q := q) j β u inverse kernel cost site phase wave
      r m o b box U cover) ∧
    ∀ a z, z ∈ (L₃).obs a → Nonempty (QuarticWeightPrices 0 0 U.weight (L₃).reference ((L₃).chart a) z
      out (Real.sqrt site.amplitude) (L₃).σ site.amplitude (L₃).δ K E₀)

end ThreeWeights

section TerminalRunFactory
variable (base : MixedPhysicalSite κ «ι» n M)
local notation "gwin" => (⟨base.window,base.closed,base.inside⟩ : MixedPriceGeometry base.atlas)
local notation "gR" => (fun i : Fin 3 ↦ (terminalMaterialRowBooks (inverse i) (kernel i) (terminalRow i)).1)
local notation "gC" => (fun i : Fin 3 ↦ (terminalMaterialRowBooks (inverse i) (kernel i) (terminalRow i)).2)
local notation "gRaw" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (gR i))
local notation "gP" => pricedGridParameters (κ := κ) (q := q) j β u base.atlas gwin r m gRaw cost

/-- Read only the elected mesh and its actual finite stencil. The early row
books are unchanged when the phase register and the origin are supplied. -/
def PhysicalIterationStandard.TerminalRunSupply
    (std : PhysicalIterationStandard base.atlas base.center base.scale base.smallScale B metric Fstar σ r p)
    (same : base.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : base.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β u gR gC cost base.atlas gwin r m)
    (width : base.exponent = blockExponent r+2*(gP).β)
    (carry : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a) (out : ℕ) (K E₀ : ℝ) : Prop :=
  ∃ (phase : κ → M → ℝ) (wave : κ → ℝ) (origin : «ι» → X),
    let grid := PhysicalIterationStandard.exists_prepaid_terminal_material_stages
      (κ := κ) (q := q) (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel)
      (cost := cost) (terminalRow := terminalRow) (site := base) (phase := phase) (wave := wave)
      (r := r) (m := m) std same exp cap width carry
    let mesh := grid.choose
    let boxes := grid.choose_spec.2.2.2 origin
    TerminalMaterialRunReadings (q := q) j β u gR gC cost terminalRow base phase wave r m origin mesh boxes.choose out K E₀

def PhysicalIterationStandard.TerminalFourthSourceSupply
    (std : PhysicalIterationStandard base.atlas base.center base.scale base.smallScale B metric Fstar σ r p)
    (same : base.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : base.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β u gR gC cost base.atlas gwin r m)
    (width : base.exponent = blockExponent r+2*(gP).β)
    (carry : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a) (out : ℕ) (K E₀ : ℝ) : Prop :=
  ∃ (phase : κ → M → ℝ) (wave : κ → ℝ) (origin : «ι» → X),
    let grid := PhysicalIterationStandard.exists_prepaid_terminal_material_stages
      (κ := κ) (q := q) (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel)
      (cost := cost) (terminalRow := terminalRow) (site := base) (phase := phase) (wave := wave)
      (r := r) (m := m) std same exp cap width carry
    let mesh := grid.choose
    let boxes := grid.choose_spec.2.2.2 origin
    TerminalFourthSourceRunReadings (q := q) j β u gR gC cost terminalRow base phase wave r m origin mesh boxes.choose out K E₀

/-- The original terminal run factory, using observations of the fourth
source on its actual chosen mesh. -/
theorem PhysicalIterationStandard.TerminalRunSupply.of_fourth_source_geometry
    {std : PhysicalIterationStandard base.atlas base.center base.scale base.smallScale B metric Fstar σ r p}
    {same : base.amplitude = p.amplitude} {exp : (B r).ε = blockExponent r/2048}
    {cap : base.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β u gR gC cost base.atlas gwin r m}
    {width : base.exponent = blockExponent r+2*(gP).β}
    {carry : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a} {out : ℕ} {K E₀ : ℝ}
    (read : PhysicalIterationStandard.TerminalFourthSourceSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
      (inverse := inverse) (kernel := kernel) (cost := cost) (terminalRow := terminalRow)
      (base := base) (m := m) std same exp cap width carry out K E₀) :
    PhysicalIterationStandard.TerminalRunSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
      (inverse := inverse) (kernel := kernel) (cost := cost) (terminalRow := terminalRow)
      (base := base) (m := m) std same exp cap width carry out K E₀ := by
  obtain ⟨phase,wave,origin,U,cover,many,loss,velocity,zero,⟨G⟩,primaryPaid⟩ := read
  refine ⟨phase,wave,origin,U,cover,many,loss,velocity,zero,⟨?_⟩,primaryPaid⟩
  exact CommonGridTerminalHistory.of_fourth_source_geometry
    (j := j) (β := β) (u := u) (inverse := gR) (kernel := gC) (cost := cost) (terminalRow := terminalRow)
    (site := base) (phase := phase) (wave := wave) (r := r) (m := m) (U := U) (cover := cover)
    (o := origin) (b := _) (box := _) G width cap many loss zero (velocity 2)

theorem PhysicalIterationStandard.TerminalRunSupply.paid
    {std : PhysicalIterationStandard base.atlas base.center base.scale base.smallScale B metric Fstar σ r p}
    {same : base.amplitude = p.amplitude} {exp : (B r).ε = blockExponent r/2048}
    {cap : base.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β u gR gC cost base.atlas gwin r m}
    {width : base.exponent = blockExponent r+2*(gP).β}
    {carry : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a} {out : ℕ} {K E₀ : ℝ}
    (read : PhysicalIterationStandard.TerminalRunSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
      (inverse := inverse) (kernel := kernel) (cost := cost) (terminalRow := terminalRow)
      (base := base) (m := m) std same exp cap width carry out K E₀) :
    ∃ (phase : κ → M → ℝ) (wave : κ → ℝ),
      let L := base.withMaterialPhases phase wave
      let rates := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r m (nativeGridFeedbackDepth n r)
        (fun i ↦ (gRaw i).buffered) (cost.physicalAtlasPrices base.atlas base.window base.closed base.inside r m)
        (nativeGridCountRate «ι» n) gP
      let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r)
      let fee := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β u L (gRaw i).buffered (rates i)
        (grade i) (nativeGridFeedbackDepth n r) (i.val+2) cost.primaryCount.coefficient
      ∃ (U : Weight) (second : PaidQuarticStage L (grade 0) U U U 0 (fee 0))
        (third : PaidQuarticStage L (grade 1) U second.output U 1 (fee 1))
        (_fourth : PaidQuarticStage L (grade 2) U second.output third.output 2 (fee 2)),
        third.output.weight.mean = 0 ∧ ∀ a z, z ∈ L.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight
          L.reference (L.chart a) z out (Real.sqrt base.amplitude) L.σ base.amplitude L.δ K E₀) := by
  classical
  obtain ⟨phase,wave,origin,h⟩ := read
  let grid := PhysicalIterationStandard.exists_prepaid_terminal_material_stages
    (κ := κ) (q := q) (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel)
    (cost := cost) (terminalRow := terminalRow) (site := base) (phase := phase) (wave := wave)
    (r := r) (m := m) std same exp cap width carry
  let mesh := grid.choose
  let boxes := grid.choose_spec.2.2.2 origin
  let tile := boxes.choose
  obtain ⟨U,cover,many,loss,velocity,zero,⟨G⟩,primary⟩ := h
  have selected := boxes.choose_spec.choose_spec.2 U cover
  have gridCap := commonMaterialGridCap_spec (κ := κ) (q := q) j β u gR gC cost base.atlas gwin r m
  obtain ⟨s,t,v,cubic⟩ := G.exists_paid_stages j β u gR gC cost terminalRow base phase wave r m
    origin mesh tile U cover selected width (cap.trans gridCap.2.2.2) many loss velocity zero
  exact ⟨phase,wave,U,s,t,v,cubic,primary⟩

/-- Receive the mesh, finite stencil and purchases on which the material
factory was actually realized. Its spacing uses the same three prepaid books. -/
def PhysicalIterationStandard.MaterialFactorySupply
    (std : PhysicalIterationStandard base.atlas base.center base.scale base.smallScale B metric Fstar σ r p)
    (out : ℕ) (K E₀ : ℝ) : Prop :=
  ∃ (phase : κ → M → ℝ) (wave : κ → ℝ) (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ)),
    (mesh:ℝ) = physicalGridSpacing base.amplitude p.width (B r).ε (gP).detLoss
      (commonMaterialMeshFraction j β u gR gC cost base.atlas) ∧
    ∃ stencil : ∀ a z, z ∈ tsupport (base.atlas.part a) →
      gridCardinalStencil (nativeChart (base.chart a) (origin a) mesh z) ⊆ box,
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) (base.withMaterialPhases phase wave)
        origin mesh box j β u (gR i) (gC i) (quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n r) i)
        (base.amplitude^(gP).detLoss) (cost.det i) stencil) ∧
      MaterialFactoryRunReadings (q := q) j β u gR gC cost base phase wave r m origin mesh box out K E₀

/-- The prices accepted by the prepaid physical step on the supplied
material grid, including the cubic mean identity of the elected return. -/
theorem PhysicalIterationStandard.MaterialFactorySupply.paid
    {std : PhysicalIterationStandard base.atlas base.center base.scale base.smallScale B metric Fstar σ r p}
    (same : base.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : base.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β u gR gC cost base.atlas gwin r m)
    (width : base.exponent = blockExponent r+2*(gP).β)
    (carry : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a) {out : ℕ} {K E₀ : ℝ}
    (read : PhysicalIterationStandard.MaterialFactorySupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
      (inverse := inverse) (kernel := kernel) (cost := cost) (terminalRow := terminalRow)
      (base := base) (m := m) std out K E₀) :
    ∃ (phase : κ → M → ℝ) (wave : κ → ℝ),
      let L := base.withMaterialPhases phase wave
      let rates := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r m (nativeGridFeedbackDepth n r)
        (fun i ↦ (gRaw i).buffered) (cost.physicalAtlasPrices base.atlas base.window base.closed base.inside r m)
        (nativeGridCountRate «ι» n) gP
      let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r)
      let fee := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β u L (gRaw i).buffered (rates i)
        (grade i) (nativeGridFeedbackDepth n r) (i.val+2) cost.primaryCount.coefficient
      ∃ (U : Weight) (second : PaidQuarticStage L (grade 0) U U U 0 (fee 0))
        (third : PaidQuarticStage L (grade 1) U second.output U 1 (fee 1))
        (_fourth : PaidQuarticStage L (grade 2) U second.output third.output 2 (fee 2)),
        third.output.weight.mean = 0 ∧ ∀ a z, z ∈ L.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight
          L.reference (L.chart a) z out (Real.sqrt base.amplitude) L.σ base.amplitude L.δ K E₀) := by
  obtain ⟨phase,wave,origin,mesh,box,spacing,stencil,purchase,U,cover,many,loss,velocity,zero,
    ⟨«D»⟩,primary⟩ := read
  have bounds := commonMaterialGridCap_spec (κ := κ) (q := q) j β u gR gC cost base.atlas gwin r m
  have meshCap : p.amplitude ≤ physicalFeedbackEntryCap r
      (commonMaterialMeshFraction j β u gR gC cost base.atlas:ℝ)⁻¹ 1 := by
    rw [← same]
    exact cap.trans bounds.2.2.1
  obtain ⟨_,small,_,bands,_⟩ := std.material_grid_spacing exp gP
    (commonMaterialSpectralFraction (fun i ↦ (gC i).spectralFraction j β u (gR i)))
    (commonMaterialDeterminantPrice cost.determinant) meshCap
  rw [same] at spacing
  have fits (y : ℝ) (band : y = blockExponent r ∨ y = blockExponent r+2*(gP).β) :
      Real.sqrt (base.amplitude^y) ≤ mesh := by
    rw [same]
    exact (bands y band).trans_eq spacing.symm
  obtain ⟨s,t,v,_,_,_,cubic,_,_,_,second,third,fourth,_,eqT,_⟩ :=
    «D».exists_paid_history j β u gR gC cost base phase wave r m origin mesh box U cover stencil purchase
      (spacing.trans_le small) fits width cap many loss carry velocity zero
  refine ⟨phase,wave,U,second,third,fourth,?_,primary⟩
  simpa only [eqT] using cubic

private theorem terminalPaidStages_of_fourth_source_or_material
    {std : PhysicalIterationStandard base.atlas base.center base.scale base.smallScale B metric Fstar σ r p}
    (same : base.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : base.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β u gR gC cost base.atlas gwin r m)
    (width : base.exponent = blockExponent r+2*(gP).β)
    (carry : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a) {out : ℕ} {K E₀ : ℝ}
    (read : PhysicalIterationStandard.TerminalFourthSourceSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
      (inverse := inverse) (kernel := kernel) (cost := cost) (terminalRow := terminalRow)
      (base := base) (m := m) std same exp cap width carry out K E₀ ∨
      PhysicalIterationStandard.MaterialFactorySupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
      (inverse := inverse) (kernel := kernel) (cost := cost) (terminalRow := terminalRow)
      (base := base) (m := m) std out K E₀) :
    ∃ (phase : κ → M → ℝ) (wave : κ → ℝ),
      let L := base.withMaterialPhases phase wave
      let rates := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r m (nativeGridFeedbackDepth n r)
        (fun i ↦ (gRaw i).buffered) (cost.physicalAtlasPrices base.atlas base.window base.closed base.inside r m)
        (nativeGridCountRate «ι» n) gP
      let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r)
      let fee := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β u L (gRaw i).buffered (rates i)
        (grade i) (nativeGridFeedbackDepth n r) (i.val+2) cost.primaryCount.coefficient
      ∃ (U : Weight) (second : PaidQuarticStage L (grade 0) U U U 0 (fee 0))
        (third : PaidQuarticStage L (grade 1) U second.output U 1 (fee 1))
        (_fourth : PaidQuarticStage L (grade 2) U second.output third.output 2 (fee 2)),
        third.output.weight.mean = 0 ∧ ∀ a z, z ∈ L.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight
          L.reference (L.chart a) z out (Real.sqrt base.amplitude) L.σ base.amplitude L.δ K E₀) := by
  rcases read with geometry | material
  · apply PhysicalIterationStandard.TerminalRunSupply.paid (κ := κ) (q := q) (j := j) (β := β) (u := u)
      (inverse := inverse) (kernel := kernel) (cost := cost) (terminalRow := terminalRow)
      (base := base) (m := m) (std := std) (same := same) (exp := exp) (cap := cap) (width := width) (carry := carry)
    exact PhysicalIterationStandard.TerminalRunSupply.of_fourth_source_geometry
      (κ := κ) (q := q) (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel)
      (cost := cost) (terminalRow := terminalRow) (base := base) (m := m) (std := std) geometry
  · exact PhysicalIterationStandard.MaterialFactorySupply.paid (κ := κ) (q := q) (j := j) (β := β) (u := u)
      (inverse := inverse) (kernel := kernel) (cost := cost) (terminalRow := terminalRow)
      (base := base) (m := m) (std := std) same exp cap width carry material

end TerminalRunFactory

section FixedMenu
variable {Θ Vₘ : Type*} [MeasurableSpace Θ] [NormedAddCommGroup Vₘ] [InnerProductSpace ℝ Vₘ]
  [FiniteDimensional ℝ Vₘ] {μ : Measure Θ} {φ : Θ → Vₘ} {N : ℕ}
local notation "Key" => (ℕ ⊕ ℕ)
variable {Index Param : Type*} [Fintype Index] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  (menu : PrimaryChirpedMenu Index Param n) (site : MixedPhysicalSite Key «ι» n M) (origin : Θ → «ι»)
  (center : Θ → (E n)) (ξ : Θ → StrongDual ℝ (E n)) (spatial : Θ → Pos)
  (target : ∀ θ, primaryCutoffBody menu.cutoff (center θ) (spatial θ) ⊆ (site.chart (origin θ)).target)
  (windows : ∀ θ, (site.chart (origin θ)).symm '' primaryCutoffBody menu.cutoff (center θ) (spatial θ) ⊆ site.window (origin θ))
  (coordinate : Θ → Param) (factor : Θ → ℝ) (rule : PositiveMomentRule μ φ N)
  (other : Key → M → ℝ) (oldWave : Key → ℝ)
local notation "materialₘ" => (fun θ ↦ menu.material site (origin θ) (center θ) (ξ θ) (spatial θ)
  (target θ) (windows θ) (coordinate θ) (factor θ))
local notation "φₘ" => fixedGaussianMaterial_phases site materialₘ rule other
local notation "λₘ" => fixedGaussianMaterial_waves site materialₘ rule oldWave
local notation "Lₘ" => site.withMaterialPhases φₘ λₘ
local notation "wₘ" => (fun t : Fin N ↦ ((spatial (rule.node t)):ℝ)^2)
local notation "cellsₘ" => (fixedLabelCells N)
local notation "marksₘ" => ((FixedGaussianMaterial.family materialₘ).select rule.node)
local notation "winₘ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
variable (freq : ℝ≥0)
local notation "dₘ" => nativeGridFeedbackDepth n r
local notation "ordₘ" => quarticFeedbackOrder m dₘ
local notation "rawₘ" => cost.withFixedMomentGaussian site.atlas winₘ r m N (menu.cutoffPrice (ordₘ+1)) (menu.gaussianSumPrice (ordₘ+1)) freq
local notation "Qₘ" => (rawₘ).physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "Pₘ" => pricedGridParameters (κ := Key) (q := q) j β u site.atlas winₘ r m kernelRates₀ rawₘ
local notation "cₘ" => prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M) j β u r m dₘ buffered Qₘ (nativeGridCountRate «ι» n) Pₘ
local notation "fₘ" => commonMaterialMeshFraction j β u inverse kernel rawₘ site.atlas
local notation "tₘ" => commonMaterialGridCap (κ := Key) (q := q) j β u inverse kernel rawₘ site.atlas winₘ r m
variable {K₀ E₀ : ℝ}
variable (primary :
  let material := fun θ : Θ ↦ menu.material site (origin θ) (center θ) (ξ θ) (spatial θ)
    (target θ) (windows θ) (coordinate θ) (factor θ)
  SampledPrimaryCosts (fixedLabelCells N) rule.indexMass id ((FixedGaussianMaterial.family material).select rule.node)
    (fun t : Fin N ↦ ((material (rule.node t)).width:ℝ)^2)
    (site.withMaterialPhases (fixedGaussianMaterial_phases site material rule other)
      (fixedGaussianMaterial_waves site material rule oldWave)) m (nativeGridFeedbackDepth n r) K₀ E₀)



section FixedMomentFactory
local notation "rowsₜ" => (fun i : Fin 3 ↦ (terminalMaterialRowBooks (inverse i) (kernel i) (terminalRow i)).1)
local notation "kernelsₜ" => (fun i : Fin 3 ↦ (terminalMaterialRowBooks (inverse i) (kernel i) (terminalRow i)).2)
local notation "ratesₜ" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (rowsₜ i))
local notation "paramsₜ" => pricedGridParameters (κ := Key) (q := q) j β u site.atlas winₘ r m ratesₜ rawₘ
local notation "fractionₜ" => commonMaterialMeshFraction j β u rowsₜ kernelsₜ rawₘ site.atlas
local notation "factoryₜ" => CommonGridFourthSourceStages (q := q) j β u rowsₜ kernelsₜ rawₘ site φₘ λₘ r m
local notation "supplyₜ" => PhysicalIterationStandard.MaterialFactorySupply (κ := Key) (q := q)
  (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel) (cost := rawₘ)
  (terminalRow := terminalRow) (base := site) (m := m)

/-- The sampled primary and its actual finite material menu pay all primary
readings of the run supplier on the factory's own terminal grid. -/
theorem PhysicalIterationStandard.MaterialFactorySupply.of_fixedMomentMenu
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    {out : ℕ} (order : out ≤ m) (o : «ι» → X) (b : Pos) (box : Finset (Fin n → ℤ))
    (spacing : (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε (paramsₜ).detLoss fractionₜ)
    (stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : ∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) Lₘ o b box j β u (rowsₜ i) (kernelsₜ i)
      (quarticFeedbackSourceOrder m dₘ i) (site.amplitude^(paramsₜ).detLoss) ((rawₘ).det i) stencil)
    (x : Fin N → ℝ) (radius : ∀ t, (spatial (rule.node t):ℝ) = Real.sqrt (site.amplitude^(x t)))
    (bands : ∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*(paramsₜ).β)
    (membership : ∀ t, coordinate (rule.node t) ∈ menu.parameters)
    (sizes : ∀ t, (spatial (rule.node t):ℝ) ∈ menu.kernelWidth)
    (factors : ∀ t, |factor (rule.node t)| ≤ 1) (frequency : ∀ t, ‖ξ (rule.node t)‖ ≤ freq)
    («D» : factoryₜ o b box ((primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected) (fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary)) : supplyₜ std out K₀ E₀ := by
  refine ⟨φₘ,λₘ,o,b,box,spacing,stencil,purchase,((primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected),(fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary),le_rfl,?_,?_,rfl,⟨«D»⟩,?_⟩
  · change (0:ℝ) ≤ 0*_
    simp
  · intro i y hy a z hz
    let chart := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m dₘ
    exact (fixedGaussianMaterial_primary_window site materialₘ rule other oldWave primary ordₘ
      (quarticFeedbackSourceOrder m dₘ i) (quarticFeedbackSourceOrder_le m dₘ i)
      (blockExponent r) (paramsₜ).β (paramsₜ).η (blockExponent_pos r).le
      (paramsₜ).beta_pos.le (paramsₜ).eta_pos.le x radius bands y hy
      (menu.cutoffPrice (ordₘ+1)) (menu.gaussianSumPrice (ordₘ+1)) freq chart
      (fun t ↦ menu.material_profile site (origin (rule.node t)) (center (rule.node t)) (ξ (rule.node t))
        (spatial (rule.node t)) (target (rule.node t)) (windows (rule.node t)) (ordₘ+1)
        (coordinate (rule.node t)) (membership t) (sizes t) (factor (rule.node t)) (factors t))
      frequency (returnedVelocityAtlasBudget_covers Lₘ m dₘ i) a z hz).2.2
  · obtain ⟨W,chosen,price⟩ := QuarticComponentSolve.exists_weight
      (primary.components cellsₘ rule.indexMass id marksₘ wₘ).componentSolve
    have same : W = (((primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected)).weight := chosen
    subst W
    exact fun a z hz ↦ ⟨(price a z hz).some.lower_order order⟩

/-- Buy the mesh and its three grades for the preselected moment tariff.
The terminal factory is read only on this purchased stencil. -/
theorem PhysicalIterationStandard.exists_fixedMoment_material_factory
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : site.amplitude ≤ commonMaterialGridCap (κ := Key) (q := q) j β u rowsₜ kernelsₜ rawₘ site.atlas winₘ r m)
    {out : ℕ} (order : out ≤ m)
    (x : Fin N → ℝ) (radius : ∀ t, (spatial (rule.node t):ℝ) = Real.sqrt (site.amplitude^(x t)))
    (bands : ∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*(paramsₜ).β)
    (membership : ∀ t, coordinate (rule.node t) ∈ menu.parameters)
    (sizes : ∀ t, (spatial (rule.node t):ℝ) ∈ menu.kernelWidth)
    (factors : ∀ t, |factor (rule.node t)| ≤ 1) (frequency : ∀ t, ‖ξ (rule.node t)‖ ≤ freq) :
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε (paramsₜ).detLoss fractionₜ ∧
      (b:ℝ) ≤ 1 ∧ (∀ y, y = blockExponent r ∨ y = blockExponent r+2*(paramsₜ).β →
        Real.sqrt (site.amplitude^y) ≤ b) ∧ ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ),
      ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) Lₘ o b box j β u (rowsₜ i) (kernelsₜ i)
        (quarticFeedbackSourceOrder m dₘ i) (site.amplitude^(paramsₜ).detLoss) ((rawₘ).det i) stencil) ∧
      (factoryₜ o b box ((primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected) (fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary) → supplyₜ std out K₀ E₀) := by
  obtain ⟨b,spacing,small,fit,chooseBox⟩ :=
    std.exists_common_material_grid j β u rowsₜ kernelsₜ rawₘ Lₘ m same exp cap
  refine ⟨b,spacing,small,fit,?_⟩
  intro o
  obtain ⟨box,stencil,purchase⟩ := chooseBox o
  refine ⟨box,stencil,purchase,fun «D» ↦ ?_⟩
  exact PhysicalIterationStandard.MaterialFactorySupply.of_fixedMomentMenu
    (q := q) (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel) (cost := cost)
    (terminalRow := terminalRow) (r := r) (m := m) (menu := menu) (site := site) (origin := origin)
    (center := center) (ξ := ξ) (spatial := spatial) (target := target) (windows := windows)
    (coordinate := coordinate) (factor := factor) (rule := rule) (other := other) (oldWave := oldWave)
    (freq := freq) (primary := primary) std order o b box spacing stencil purchase x radius bands
    membership sizes factors frequency «D»

#print axioms PhysicalIterationStandard.MaterialFactorySupply.of_fixedMomentMenu
#print axioms PhysicalIterationStandard.exists_fixedMoment_material_factory

local notation "bufferᵣ" => (⟨p.width*p.amplitude^(B r).ε,
  mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)⟩ : Pos)
local notation "ratioᵣ" => (fun θ : Θ ↦ (spatial θ:ℝ)/(bufferᵣ:ℝ))
local notation "materialᵣ" => (fun θ ↦ menu.material site (origin θ) (center θ) (ξ θ) (spatial θ)
  (target θ) (windows θ) (coordinate θ) (ratioᵣ θ))
local notation "phaseᵣ" => fixedGaussianMaterial_phases site materialᵣ rule other
local notation "waveᵣ" => fixedGaussianMaterial_waves site materialᵣ rule oldWave
local notation "Lᵣ" => site.withMaterialPhases phaseᵣ waveᵣ
local notation "marksᵣ" => ((FixedGaussianMaterial.family materialᵣ).select rule.node)

/-- Reconstruct the primary from its source-chart remainder on the
reached buffer and buy the terminal factory grid for that same primary. -/
theorem PhysicalIterationStandard.exists_reconstructed_fixedMoment_material_factory
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : site.amplitude ≤ commonMaterialGridCap (κ := Key) (q := q) j β u rowsₜ kernelsₜ rawₘ site.atlas winₘ r m)
    (width : site.exponent = blockExponent r+2*(paramsₜ).β) {out : ℕ} (order : out ≤ m)
    (parameters : ∀ θ, coordinate θ ∈ menu.parameters) (sizes : ∀ θ, (spatial θ:ℝ) ≤ menu.widthCap)
    (fit : ∀ θ, (spatial θ:ℝ) ≤ (bufferᵣ:ℝ)) (frequency : ∀ θ, ‖ξ θ‖ ≤ (freq:ℝ))
    (x : Fin N → ℝ) (radius : ∀ i, (spatial (rule.node i):ℝ) = Real.sqrt (site.amplitude^(x i)))
    (bands : ∀ i, x i = blockExponent r ∨ x i = blockExponent r+2*(paramsₜ).β) (roomFee : ℝ≥0) :
    let family := chirpedPacketMarks menu site origin center ξ spatial target windows coordinate bufferᵣ
      freq parameters sizes fit frequency rule other oldWave
    let native := (chirpedPacketModel menu freq).atlasPrice site.atlas site.window site.closed site.inside ordₘ
    let move := Real.sqrt N*native.price
    let error := Real.sqrt N*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*(roomFee:ℝ))
    family.ProjectionRemainder rule m (dₘ+1) bufferᵣ (roomFee:ℝ) →
    ∃ primary : SampledPrimaryCosts cellsₘ rule.indexMass id marksᵣ wₘ Lᵣ m dₘ move error,
      let U := (primary.components cellsₘ rule.indexMass id marksᵣ wₘ).selected
      let cover := fixedGaussianMaterial_primaryCover site materialᵣ rule other oldWave primary
      ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε (paramsₜ).detLoss fractionₜ ∧
        (b:ℝ) ≤ 1 ∧ (∀ y, y = blockExponent r ∨ y = blockExponent r+2*(paramsₜ).β →
          Real.sqrt (site.amplitude^y) ≤ b) ∧ ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ),
        ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
          gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
        (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) Lᵣ o b box j β u (rowsₜ i) (kernelsₜ i)
          (quarticFeedbackSourceOrder m dₘ i) (site.amplitude^(paramsₜ).detLoss) ((rawₘ).det i) stencil) ∧
        (CommonGridFourthSourceStages (q := q) j β u rowsₜ kernelsₜ rawₘ site phaseᵣ waveᵣ r m
          o b box U cover → supplyₜ std out move error) := by
  intro family native move error remainder
  have margin (i : Fin N) : ratioᵣ (rule.node i) ≤ site.amplitude^(physicalFeedbackMargin r) := by
    change (spatial (rule.node i):ℝ)/(p.width*p.amplitude^(B r).ε) ≤ _
    rw [radius i,same]
    apply gaussian_radius_buffer_margin std exp
    rcases bands i with h | h
    · exact h.ge
    · rw [h]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (paramsₜ).beta_pos.le)
  let bought := family.primaryCostsAndCover_of_reconstruction rule m dₘ r (dₘ+1) native
    (nativeGridDepth_pays_gaussianProjection (n := n) r) (paramsₜ).β (paramsₜ).beta_pos.le
    width x bands radius bufferᵣ margin (roomFee:ℝ) roomFee.property remainder
  let primary : SampledPrimaryCosts cellsₘ rule.indexMass id marksᵣ wₘ Lᵣ m dₘ move error := bought.1
  refine ⟨primary,?_⟩
  exact PhysicalIterationStandard.exists_fixedMoment_material_factory
    (q := q) (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel) (cost := cost)
    (terminalRow := terminalRow) (r := r) (m := m) (menu := menu) (site := site) (origin := origin)
    (center := center) (ξ := ξ) (spatial := spatial) (target := target) (windows := windows)
    (coordinate := coordinate) (factor := ratioᵣ) (rule := rule) (other := other) (oldWave := oldWave)
    (freq := freq) (primary := primary) std same exp cap order x radius bands (fun i ↦ parameters _)
    (fun i ↦ ⟨by linarith [(spatial (rule.node i)).property,sizes (rule.node i)],sizes _⟩)
    (fun i ↦ PrimaryChirpedMenu.buffer_ratio_admitted (fit (rule.node i))) (fun i ↦ frequency _)

#print axioms PhysicalIterationStandard.exists_reconstructed_fixedMoment_material_factory

end FixedMomentFactory

/-- On the reached mesh the cubic stage needs only its selected words.
The fourth material solver receives the normalized tensor at unit price,
and the quartic packet retains the cubic stage's zero mean. -/
theorem PhysicalIterationStandard.exists_common_material_quartic_with_unit_fourth_source
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : site.amplitude ≤ tₘ) (width : site.exponent = blockExponent r+2*(Pₘ).β)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (x : Fin N → ℝ) (radius : ∀ t, (spatial (rule.node t):ℝ) = Real.sqrt (site.amplitude^(x t)))
    (bands : ∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*(Pₘ).β)
    (membership : ∀ t, coordinate (rule.node t) ∈ menu.parameters)
    (sizes : ∀ t, (spatial (rule.node t):ℝ) ∈ menu.kernelWidth)
    (factors : ∀ t, |factor (rule.node t)| ≤ 1) (frequency : ∀ t, ‖ξ (rule.node t)‖ ≤ freq)
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas winₘ m dₘ buffered cₘ N K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε (Pₘ).detLoss fₘ ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) Lₘ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder m dₘ i) (site.amplitude^(Pₘ).detLoss) ((rawₘ).det i) stencil) ∧
      (CommonGridFourthSourceStages (q := q) j β u inverse kernel rawₘ site φₘ λₘ r m o b box ((primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected) (fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary) →
        ∃ pack : QuarticPacketFamily n M, pack.field 0 = (rule.weightField (FixedGaussianMaterial.family materialₘ) wₘ).field ∧
          pack.mean 2 = 0 ∧ ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference ((Lₘ).chart a) z block m
            (Real.sqrt site.amplitude) (Lₘ).σ site.amplitude (Lₘ).δ)) := by
  intro total budget
  have bound := commonMaterialGridCap_spec (κ := Key) (q := q) j β u inverse kernel rawₘ site.atlas winₘ r m
  have fourth := commonMaterialGridCap_fourth_price (κ := Key) (q := q)
    j β u inverse kernel rawₘ site.atlas winₘ r m site.positive cap
  obtain ⟨b,equal,small,fit,chooseBox⟩ := std.exists_common_material_grid j β u inverse kernel rawₘ Lₘ m same exp cap
  refine ⟨b,equal,?_⟩
  intro o
  obtain ⟨box,stencil,purchase⟩ := chooseBox o
  refine ⟨box,stencil,(physicalGridPartition_spec site.atlas site.center site.scale o b box stencil).2.2.1,purchase,?_⟩
  intro «D»
  have build (V Z : MixedPhysicalWeight Key n M) (i : Fin 3)
      (M₀ : CommonGridMaterialData (q := q) j β u inverse kernel rawₘ site φₘ λₘ r m o b box ((primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected) (fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary) V Z i) :=
    CommonGridMaterialData.install j β u inverse kernel rawₘ site φₘ λₘ r m o b box ((primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected) (fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary) V Z i M₀ stencil (purchase i)
  refine PrimaryChirpedMenu.exists_selected_quartic_with_zero_cubic_mean (q := q)
    (j := j) (β := β) (basis := u) (r := r) (m := m) (rawRates := kernelRates₀)
    (o := o) (b := b) (box := box) (menu := menu) (base := site) (origin := origin) (center := center) (ξ := ξ)
    (spatial := spatial) (target := target) (windows := windows) (coordinate := coordinate) (factor := factor)
    (rule := rule) (other := other) (oldWave := oldWave) (freq₀ := freq) (rawFee := cost) (prim := primary)
    stencil small fit width (cap.trans bound.2.2.2) carried x radius bands membership sizes factors frequency
    (build _ _ _ «D».first) «D».secondWords (fun s t hs ht zero priced regular ↦ ?_) block budget
  refine («D».third s t hs ht zero (fun a z hz ↦ ?_) regular).map (build _ _ _)
  obtain ⟨O,opened,hit,targetO,jet⟩ := priced a z hz
  exact ⟨O,opened,hit,targetO,jet.increase fourth⟩

/-- Realize the original three full material suppliers on the same
purchased mesh and finite stencil. -/
theorem PhysicalIterationStandard.exists_common_material_quartic
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : site.amplitude ≤ tₘ) (width : site.exponent = blockExponent r+2*(Pₘ).β)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (x : Fin N → ℝ) (radius : ∀ t, (spatial (rule.node t):ℝ) = Real.sqrt (site.amplitude^(x t)))
    (bands : ∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*(Pₘ).β)
    (membership : ∀ t, coordinate (rule.node t) ∈ menu.parameters)
    (sizes : ∀ t, (spatial (rule.node t):ℝ) ∈ menu.kernelWidth)
    (factors : ∀ t, |factor (rule.node t)| ≤ 1) (frequency : ∀ t, ‖ξ (rule.node t)‖ ≤ freq)
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas winₘ m dₘ buffered cₘ N K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε (Pₘ).detLoss fₘ ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (CommonGridPrimitiveStages (q := q) j β u inverse kernel rawₘ site φₘ λₘ r m o b box ((primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected) (fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary) →
        ∃ pack : QuarticPacketFamily n M, pack.field 0 = (rule.weightField (FixedGaussianMaterial.family materialₘ) wₘ).field ∧
          ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference ((Lₘ).chart a) z block m
            (Real.sqrt site.amplitude) (Lₘ).σ site.amplitude (Lₘ).δ)) := by
  intro total budget
  obtain ⟨b,equal,chooseBox⟩ :=
    PhysicalIterationStandard.exists_common_material_quartic_with_unit_fourth_source (q := q)
      (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel) (cost := cost)
      (m := m) (menu := menu) (site := site) (origin := origin) (center := center) (ξ := ξ)
      (spatial := spatial) (target := target) (windows := windows) (coordinate := coordinate)
      (factor := factor) (rule := rule) (other := other) (oldWave := oldWave) (freq := freq) (primary := primary)
      std same exp cap width carried x radius bands membership sizes factors frequency block budget
  refine ⟨b,equal,?_⟩
  intro o
  obtain ⟨box,stencil,count,purchase,assemble⟩ := chooseBox o
  refine ⟨box,stencil,count,?_⟩
  intro «D»
  obtain ⟨pack,first,_,prices⟩ := assemble ⟨«D».first,fun s hs ↦
    (CommonGridMaterialData.install j β u inverse kernel rawₘ site φₘ λₘ r m o b box ((primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected) (fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary)
      (s.output j β u) ((primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected) 1 («D».second s hs).some stencil (purchase 1)).word,
    fun s t hs ht _ _ _ ↦ «D».third s t hs ht⟩
  exact ⟨pack,first,prices⟩

end FixedMenu

section MetricValuePrices

open CriticalEmbedding.Phase1

/-- The word's original right inverse pays the fixed-metric inverse on its
own samples, even when the word's metric varies across the samples. -/
theorem exists_raw_metricRowRightInverse_value_price (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v : S, v ≠ 0 → 0 < met v v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {«D» : MixedIntegerWord κ «ι» S F n q}
      {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β₀ : Module.Basis J ℝ (StrongDual ℝ (E n))}
      {u₀ : Module.Basis J ℝ F} {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
      {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ} {N : ℕ},
      «D».Raw j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N →
      ∀ x ∈ «D».samples, ‖metricKernelProjection met («D».B x)‖ ≤ C ∧
        ‖metricRowRightInverse met («D».B x)‖ ≤ (1+C)*R_B := by
  obtain ⟨C,nonnegative,transfer⟩ := exists_metricRowRightInverse_transfer_price (W := E q) met positive
  refine ⟨C,nonnegative,?_⟩
  intro «D» j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N raw x hx
  have known := metricRowRightInverse_rightInverse («D».H x) (raw.positive x (raw.sample hx))
    («D».B x) (raw.surj x (raw.sample hx))
  obtain ⟨projection,_,inverse⟩ := transfer («D».B x) (metricRowRightInverse («D».H x) («D».B x)) known
  exact ⟨projection,inverse.trans (mul_le_mul_of_nonneg_left (raw.inverseValue x hx)
    (add_nonneg zero_le_one nonnegative))⟩

end MetricValuePrices

section HermiteSource

open Endpoint.PrimaryGaussianTransport Correction.IntegerCarriers

/-- A fixed Hermite operator and coordinate bound select the required jet order
before any word is read. The original compact body lies in the source grid
cell. Its distance to the Hermite center is charged in the support radius. -/
theorem exists_grid_word_untransport_L2_price
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ K N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
      ‖(m,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
      ∀ (L : Site) (o : «ι» → X) (mesh : Pos) (cell : Fin n → ℤ)
        («D» : MixedIntegerWord κ «ι» S F n q) (c : X) (ell d : Pos)
        (opened : IsOpen «D».domain) (inside : «D».samples ⊆ «D».domain)
        (compact : IsCompact «D».outerBody) (body : «D».outerBody ⊆ «D».samples),
      «D».outerBody ⊆ physicalGridSourceBody L.atlas L.center L.scale o mesh «D».source cell →
      ∀ (hu : 0 ≤ «D».seed)
        (paid : IntegerReturnInput «D».domain «D».samples «D».outerBody ell N «D».seed «D».forcing)
        (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ)
        (jp : ForcingJet N ell «D».domain «D».samples p P) (jq : ForcingJet N ell «D».domain «D».samples q' Q),
      let f := integerReturnInput_rescaledSchwartz opened inside compact body hu paid Lre Lim jp jq c d
      let radius := materialGridRadius n mesh + dist (nativeGridCenter (o «D».source) mesh cell) c
      let price := ‖Lre‖*((2:ℝ)^N*«D».seed*P) + ‖Lim‖*((2:ℝ)^N*«D».seed*Q)
      ‖(T (physicalSchwartzUntransport m ξ B e 0 f.1)).toLp 2 (volume : Measure X)‖ ≤
        C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price := by
  obtain ⟨K,N,C,hC,priceL2⟩ := physicalSchwartzUntransport_rescaledSource_L2_price T R hR
  refine ⟨K,N,C,hC,?_⟩
  intro m ξ B e hm he hei L o mesh cell «D» c ell d opened inside compact body inCell
    hu paid p q' Lre Lim P Q jp jq f radius price
  let source := integerReturnTestedSource «D».domain «D».forcing p q' Lre Lim
  have tested := integerReturnInput_tested_source_jets «D».domain «D».samples «D».outerBody opened inside
    compact.isClosed body ell ell N «D».seed hu «D».forcing paid p q' Lre Lim P Q jp jq
  have supported : tsupport source ⊆ closedBall c radius := by
    intro z hz
    have «near» := Metric.mem_ball.1 (physicalGridSourceBody_ball L o mesh «D».source cell (inCell (tested.2.1 hz)))
    exact Metric.mem_closedBall.2 ((dist_triangle z (nativeGridCenter (o «D».source) mesh cell) c).trans
      (add_le_add «near».le le_rfl))
  have nonnegative : 0 ≤ price := add_nonneg
    (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hu) jp.budget.2.1))
    (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hu) jq.budget.2.1))
  apply priceL2 m ξ B e hm he hei c d ell radius d.property ell.property source f.1 f.2 supported price nonnegative
  intro j hj z hz
  simpa only [div_self ell.property.ne',one_pow,one_mul] using tested.2.2.1 j hj z hz

/-- Price a whole rectangle of weighted output seminorms before choosing
the word. Both polynomial weights and ordinary derivatives of the fixed
operator are charged to its actual rescaled grid source. -/
theorem exists_grid_word_untransport_rectangle_price
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (hR : 1 ≤ R) (outWeight outOrder : ℕ) :
    ∃ K N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
      ‖(m,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
      ∀ (L : Site) (o : «ι» → X) (mesh : Pos) (cell : Fin n → ℤ)
        («D» : MixedIntegerWord κ «ι» S F n q) (c : X) (ell d : Pos)
        (opened : IsOpen «D».domain) (inside : «D».samples ⊆ «D».domain)
        (compact : IsCompact «D».outerBody) (body : «D».outerBody ⊆ «D».samples),
      «D».outerBody ⊆ physicalGridSourceBody L.atlas L.center L.scale o mesh «D».source cell →
      ∀ (hu : 0 ≤ «D».seed)
        (paid : IntegerReturnInput «D».domain «D».samples «D».outerBody ell N «D».seed «D».forcing)
        (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ)
        (jp : ForcingJet N ell «D».domain «D».samples p P) (jq : ForcingJet N ell «D».domain «D».samples q' Q),
      let f := integerReturnInput_rescaledSchwartz opened inside compact body hu paid Lre Lim jp jq c d
      let radius := materialGridRadius n mesh + dist (nativeGridCenter (o «D».source) mesh cell) c
      let price := ‖Lre‖*((2:ℝ)^N*«D».seed*P) + ‖Lim‖*((2:ℝ)^N*«D».seed*Q)
      ((Finset.Iic (outWeight,outOrder)).sup (schwartzSeminormFamily ℝ X ℂ))
          (T (physicalSchwartzUntransport m ξ B e 0 f.1)) ≤
        C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price := by
  classical
  let seminorms := schwartzSeminormFamily ℝ X ℂ
  let output : Finset (ℕ × ℕ) := Finset.Iic (outWeight,outOrder)
  choose inputs fee _hne operatorPrice using
    fun i : ℕ × ℕ ↦ physicalSchwartz_finite_seminorm_price T i.1 i.2
  let slots := output.biUnion inputs
  let opFee := ∑ i ∈ output, (fee i : ℝ)
  have ho : 0 ≤ opFee := Finset.sum_nonneg fun i _ ↦ (fee i).property
  have onOperator (v : SchwartzMap X ℂ) :
      (output.sup seminorms) (T v) ≤ opFee*(slots.sup seminorms) v := by
    apply Seminorm.finset_sup_apply_le (mul_nonneg ho (apply_nonneg _ _))
    intro i hi
    have subset : inputs i ⊆ slots := fun a ha ↦ Finset.mem_biUnion.mpr ⟨i,hi,ha⟩
    have unit : (fee i : ℝ) ≤ opFee := Finset.single_le_sum (fun j _ ↦ (fee j).property) hi
    have bound : seminorms i (T v) ≤ (fee i : ℝ)*((inputs i).sup seminorms) v := operatorPrice i v
    exact bound.trans (mul_le_mul unit (Seminorm.le_def.1 (Finset.sup_mono subset) v)
      (apply_nonneg _ _) ho)
  choose loss cost hc inversePrice using fun i : ℕ × ℕ ↦
    physicalSchwartzUntransport_centered_uniform_prices («X» := X) R hR i.1 i.2
  let K := slots.sup (fun i ↦ loss i+i.1)
  let N := slots.sup Prod.snd
  let invFee := ∑ i ∈ slots, cost i
  have hiFee : 0 ≤ invFee := Finset.sum_nonneg fun i _ ↦ hc i
  refine ⟨K,N,opFee*invFee,mul_nonneg ho hiFee,?_⟩
  intro m ξ B e hm he hei L o mesh cell «D» c ell d opened inside compact body inCell
    hu paid p q' Lre Lim P Q jp jq f radius price
  let source := integerReturnTestedSource «D».domain «D».forcing p q' Lre Lim
  have tested := integerReturnInput_tested_source_jets «D».domain «D».samples «D».outerBody opened inside
    compact.isClosed body ell ell N «D».seed hu «D».forcing paid p q' Lre Lim P Q jp jq
  have supported : tsupport source ⊆ closedBall c radius := by
    intro z hz
    have «near» := Metric.mem_ball.1 (physicalGridSourceBody_ball L o mesh «D».source cell (inCell (tested.2.1 hz)))
    exact Metric.mem_closedBall.2 ((dist_triangle z (nativeGridCenter (o «D».source) mesh cell) c).trans
      (add_le_add «near».le le_rfl))
  have nonnegative : 0 ≤ price := add_nonneg
    (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hu) jp.budget.2.1))
    (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hu) jq.budget.2.1))
  let v := physicalSchwartzUntransport m ξ B e 0 f.1
  let sourceBox := ((Finset.Iic (K,N)).sup seminorms) f.1
  have hbox : 0 ≤ sourceBox := apply_nonneg _ _
  have onInverse : (slots.sup seminorms) v ≤ invFee*sourceBox := by
    apply Seminorm.finset_sup_apply_le (mul_nonneg hiFee hbox)
    intro i hi
    have weight : loss i+i.1 ≤ K := Finset.le_sup (f := fun i => loss i+i.1) hi
    have order : i.2 ≤ N := Finset.le_sup hi
    have rectangle : Finset.Iic (loss i+i.1,i.2) ⊆ Finset.Iic (K,N) := by
      intro a ha
      have h := Finset.mem_Iic.mp ha
      exact Finset.mem_Iic.mpr ⟨h.1.trans weight,h.2.trans order⟩
    exact (inversePrice i m ξ B e hm he hei f.1).trans (mul_le_mul
      (Finset.single_le_sum (fun j _ ↦ hc j) hi)
      (Seminorm.le_def.1 (Finset.sup_mono rectangle) f.1) (apply_nonneg _ _) hiFee)
  have ratio : 1 ≤ max 1 ((d:ℝ)/(ell:ℝ)) := le_max_left _ _
  have sourcePrice : sourceBox ≤ (max 1 (radius/(d:ℝ)))^K*
      ((max 1 ((d:ℝ)/(ell:ℝ)))^N*price) := by
    apply physicalSchwartzRescaledSource_rectangle K N c d radius d.property source f.1 f.2 supported _
      (mul_nonneg (pow_nonneg (zero_le_one.trans ratio) _) nonnegative)
    intro j hj z hz
    have scale : ((d:ℝ)/(ell:ℝ))^j ≤ (max 1 ((d:ℝ)/(ell:ℝ)))^N :=
      (pow_le_pow_left₀ (div_nonneg d.property.le ell.property.le) (le_max_right _ _) j).trans
        (pow_le_pow_right₀ ratio hj)
    have input : (ell:ℝ)^j*‖iteratedFDeriv ℝ j source z‖ ≤ price := by
      simpa only [div_self ell.property.ne',one_pow,one_mul] using tested.2.2.1 j hj z hz
    calc
      _ = ((d:ℝ)/(ell:ℝ))^j*((ell:ℝ)^j*‖iteratedFDeriv ℝ j source z‖) := by
        rw [← mul_assoc,← mul_pow,div_mul_cancel₀ (d:ℝ) ell.property.ne']
      _ ≤ _ := mul_le_mul scale input
        (mul_nonneg (pow_nonneg ell.property.le _) (norm_nonneg _))
        (pow_nonneg (zero_le_one.trans ratio) _)
  have entire : (output.sup seminorms) (T v) ≤
      (opFee*invFee)*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price := by
    calc
      _ ≤ opFee*(invFee*((max 1 (radius/(d:ℝ)))^K*((max 1 ((d:ℝ)/(ell:ℝ)))^N*price))) :=
        (onOperator v).trans (mul_le_mul_of_nonneg_left
          (onInverse.trans (mul_le_mul_of_nonneg_left sourcePrice hiFee)) ho)
      _ = _ := by ring
  exact entire

private theorem grid_forcingJet_of_schwartz_seminorms (g : SchwartzMap X ℂ) (order : ℕ) (bound : ℝ)
    (paid : ∀ j ≤ order, SchwartzMap.seminorm ℝ 0 j g ≤ bound) :
    ForcingJet order ⟨1,one_pos⟩ univ univ (g : X → ℂ) bound := by
  have smooth : ContDiffOn ℝ ∞ (g : X → ℂ) univ := (g.smooth ⊤).contDiffOn
  refine ⟨smooth,smooth.of_le (by simp),(apply_nonneg _ _).trans (paid 0 (Nat.zero_le _)),?_⟩
  intro j hj z _
  have point := (SchwartzMap.le_seminorm ℝ 0 j g z).trans (paid j hj)
  simpa only [pow_zero,one_mul,one_pow] using point

/-- Buy a finite source order for every derivative of a fixed Hermite
operator up to the requested output order. The source is the actual
zero extension of the same tested rows, and its original grid support
pays the radius loss in the oscillator coordinates. -/
theorem exists_grid_word_untransport_jet_price
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (hR : 1 ≤ R) (outOrder : ℕ) :
    ∃ K N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
      ‖(m,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
      ∀ (L : Site) (o : «ι» → X) (mesh : Pos) (cell : Fin n → ℤ)
        («D» : MixedIntegerWord κ «ι» S F n q) (c : X) (ell d : Pos)
        (opened : IsOpen «D».domain) (inside : «D».samples ⊆ «D».domain)
        (compact : IsCompact «D».outerBody) (body : «D».outerBody ⊆ «D».samples),
      «D».outerBody ⊆ physicalGridSourceBody L.atlas L.center L.scale o mesh «D».source cell →
      ∀ (hu : 0 ≤ «D».seed)
        (paid : IntegerReturnInput «D».domain «D».samples «D».outerBody ell N «D».seed «D».forcing)
        (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ)
        (jp : ForcingJet N ell «D».domain «D».samples p P) (jq : ForcingJet N ell «D».domain «D».samples q' Q),
      let f := integerReturnInput_rescaledSchwartz opened inside compact body hu paid Lre Lim jp jq c d
      let radius := materialGridRadius n mesh + dist (nativeGridCenter (o «D».source) mesh cell) c
      let price := ‖Lre‖*((2:ℝ)^N*«D».seed*P) + ‖Lim‖*((2:ℝ)^N*«D».seed*Q)
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (T (physicalSchwartzUntransport m ξ B e 0 f.1) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price) := by
  classical
  obtain ⟨K,N,C,hC,receipt⟩ := exists_grid_word_untransport_rectangle_price
    (κ := κ) («ι» := «ι») (q := q) (S := S) (F := F) (M := M) T R hR 0 outOrder
  refine ⟨K,N,C,hC,?_⟩
  intro m ξ B e hm he hei L o mesh cell «D» c ell d opened inside compact body inCell
    hu paid p q' Lre Lim P Q jp jq f radius price
  have rectangle := receipt m ξ B e hm he hei L o mesh cell «D» c ell d opened inside compact body inCell
    hu paid p q' Lre Lim P Q jp jq
  let g := T (physicalSchwartzUntransport m ξ B e 0 f.1)
  apply grid_forcingJet_of_schwartz_seminorms g outOrder
  intro j hj
  have slot : ((0 : ℕ),j) ∈ Finset.Iic (0,outOrder) := Finset.mem_Iic.mpr ⟨le_rfl,hj⟩
  have below : SchwartzMap.seminorm ℝ 0 j g ≤
      ((Finset.Iic (0,outOrder)).sup (schwartzSeminormFamily ℝ X ℂ)) g :=
    Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily ℝ X ℂ) slot) g
  exact below.trans rectangle

/-- The fixed operator acts between the two physical coordinate changes.
The restoring chirp uses the polynomially weighted output seminorms at
every requested derivative order on that same intermediate profile. -/
theorem exists_grid_word_restored_jet_price
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (hR : 1 ≤ R) (outOrder : ℕ) :
    ∃ K N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
      ‖(m,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
      ∀ (L : Site) (o : «ι» → X) (mesh : Pos) (cell : Fin n → ℤ)
        («D» : MixedIntegerWord κ «ι» S F n q) (c : X) (ell d : Pos)
        (opened : IsOpen «D».domain) (inside : «D».samples ⊆ «D».domain)
        (compact : IsCompact «D».outerBody) (body : «D».outerBody ⊆ «D».samples),
      «D».outerBody ⊆ physicalGridSourceBody L.atlas L.center L.scale o mesh «D».source cell →
      ∀ (hu : 0 ≤ «D».seed)
        (paid : IntegerReturnInput «D».domain «D».samples «D».outerBody ell N «D».seed «D».forcing)
        (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ)
        (jp : ForcingJet N ell «D».domain «D».samples p P) (jq : ForcingJet N ell «D».domain «D».samples q' Q),
      let f := integerReturnInput_rescaledSchwartz opened inside compact body hu paid Lre Lim jp jq c d
      let radius := materialGridRadius n mesh + dist (nativeGridCenter (o «D».source) mesh cell) c
      let price := ‖Lre‖*((2:ℝ)^N*«D».seed*P) + ‖Lim‖*((2:ℝ)^N*«D».seed*Q)
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (physicalSchwartzTransport m ξ B e 0 (T (physicalSchwartzUntransport m ξ B e 0 f.1)) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price) := by
  classical
  choose loss fee positive restore using fun j : Fin (outOrder+1) ↦
    physicalSchwartzTransport_uniform_prices («X» := X) R hR 0 j.val
  let weight := Finset.univ.sup loss
  let restoreFee := ∑ j, fee j
  have nonnegative : 0 ≤ restoreFee := Finset.sum_nonneg fun j _ ↦ positive j
  obtain ⟨K,N,C,hC,receipt⟩ := exists_grid_word_untransport_rectangle_price
    (κ := κ) («ι» := «ι») (q := q) (S := S) (F := F) (M := M) T R hR weight outOrder
  refine ⟨K,N,restoreFee*C,mul_nonneg nonnegative hC,?_⟩
  intro m ξ B e hm he hei L o mesh cell «D» c ell d opened inside compact body inCell
    hu paid p q' Lre Lim P Q jp jq f radius price
  let g := T (physicalSchwartzUntransport m ξ B e 0 f.1)
  let seminorms := schwartzSeminormFamily ℝ X ℂ
  have rectangle : ((Finset.Iic (weight,outOrder)).sup seminorms) g ≤
      C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price :=
    receipt m ξ B e hm he hei L o mesh cell «D» c ell d opened inside compact body inCell
      hu paid p q' Lre Lim P Q jp jq
  apply grid_forcingJet_of_schwartz_seminorms (physicalSchwartzTransport m ξ B e 0 g) outOrder
  intro j hj
  let index : Fin (outOrder+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have weightBound : loss index ≤ weight := Finset.le_sup (f := loss) (Finset.mem_univ index)
  have sub : Finset.Iic (loss index+0,index.val) ⊆ Finset.Iic (weight,outOrder) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_Iic.mp hp
    exact Finset.mem_Iic.mpr ⟨h₁.trans (by simpa only [Nat.add_zero] using weightBound),h₂.trans hj⟩
  have feeBound : fee index ≤ restoreFee := Finset.single_le_sum (fun a _ ↦ positive a) (Finset.mem_univ index)
  calc
    _ ≤ fee index*((Finset.Iic (loss index+0,index.val)).sup seminorms) g := restore index m ξ B e 0 hm he hei g
    _ ≤ restoreFee*((Finset.Iic (weight,outOrder)).sup seminorms) g :=
      mul_le_mul feeBound (Seminorm.le_def.1 (Finset.sup_mono sub) g) (apply_nonneg _ _) nonnegative
    _ ≤ restoreFee*(C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price) :=
      mul_le_mul_of_nonneg_left rectangle nonnegative
    _ = _ := by ring

/-- Restore the installed word's tested forcing in its selected physical
cell. The operator chooses its input order before the stage supplies
its original seed, two rows and source chart at that order. -/
theorem exists_material_grid_return_restored_jets
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (hR : 1 ≤ R) (outOrder : ℕ) :
    ∃ K N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
      ‖(m,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
      ∀ (L : Site) (U V Z : Weight) (cover : MixedPrimaryCover L U) (i : Fin 3)
        (grade depth : ℕ) (inverse : MixedInverseRates) (rates : MixedStageRates) (box : Finset (Fin n → ℤ))
        (step : MixedStageInput (Cut := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))) (q := q)
          j β u L inverse rates (quarticFeedbackBase grade depth i) depth U V Z i cover)
        (o : «ι» → X) (mesh : Pos)
        (geometry : ∀ a, (step.words a).source = (step.cut a).val.1 ∧
          (step.words a).outerBody = physicalGridSourceBody L.atlas L.center L.scale o mesh
            (step.cut a).val.1 (step.cut a).val.2)
        (a : Fin step.count) (reserve : N ≤ quarticFeedbackSourceOrder grade depth i),
      let «D» := step.words a
      let cut := (step.cut a).val
      let raw := MixedIntegerWord.Raw.forcingOrder (step.geometry a) reserve
      let ell : Pos := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
      ∀ (c : X) (d : Pos) (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ)
        (jp : ForcingJet N ell «D».domain «D».samples p P) (jq : ForcingJet N ell «D».domain «D».samples q' Q),
      let f := integerReturnInput_rescaledSchwartz raw.openDomain raw.sample raw.compact raw.sampledBody
        raw.seed_pos.le raw.input Lre Lim jp jq c d
      let radius := materialGridRadius n mesh + dist (nativeGridCenter (o «D».source) mesh cut.2) c
      let price := ‖Lre‖*((2:ℝ)^N*«D».seed*P) + ‖Lim‖*((2:ℝ)^N*«D».seed*Q)
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (physicalSchwartzTransport m ξ B e 0 (T (physicalSchwartzUntransport m ξ B e 0 f.1)) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price) := by
  obtain ⟨K,N,C,hC,restore⟩ := exists_grid_word_restored_jet_price
    (κ := κ) («ι» := «ι») (q := q) (S := S) (F := F) (M := M) T R hR outOrder
  refine ⟨K,N,C,hC,?_⟩
  intro m ξ B e hm he hei L U V Z cover i grade depth inverse rates box step o mesh geometry a reserve
    «D» cut raw ell c d p q' Lre Lim P Q jp jq
  have inCell : «D».outerBody ⊆ physicalGridSourceBody L.atlas L.center L.scale o mesh «D».source cut.2 := by
    have sameChart : «D».source = cut.1 := (geometry a).1
    rw [sameChart]
    exact (geometry a).2.le
  exact restore m ξ B e hm he hei L o mesh cut.2 «D» c ell d raw.openDomain raw.sample raw.compact
    raw.sampledBody inCell raw.seed_pos.le raw.input p q' Lre Lim P Q jp jq

/-- The fixed operator chooses its source order before the common material
purchase. Every eligible word of the single resulting stage then carries
the restored jet estimate at the same exponent, seed, chart and cut. -/
theorem exists_common_material_stage_with_restored_jets
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (hR : 1 ≤ R) (outOrder : ℕ) :
    ∃ K N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (inv : Fin 3 → MixedInverseRates) (kern : Fin 3 → MaterialGridKernelCosts) (bills : NativeGridSeedCosts)
        (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
        (o : «ι» → X) (b : Pos) (box : Finset (Fin n → ℤ)) (U V Z : Weight) (i : Fin 3),
      let L := site.withMaterialPhases phase wave
      ∀ cover : MixedPrimaryCover L U,
      let depth := nativeGridFeedbackDepth n r
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates u (inv t)
      let bufferedRates := fun t : Fin 3 ↦ (rawRates t).buffered
      let Q₀ := bills.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
      let P₀ := pricedGridParameters (κ := κ) (q := q) j β u site.atlas
        (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m rawRates bills
      let rates := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r m depth bufferedRates Q₀ (nativeGridCountRate «ι» n) P₀
      let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β u m depth bufferedRates Q₀ (nativeGridCountRate «ι» n)
      let GOrder := quarticFeedbackSourceOrder m depth i
      let fine := blockExponent r+2*P₀.β
      let labels := fun c : Cuts ↦ selectedReturnWordSet
        (fourierCellPrimaryPalette L U cover c.val.1 (nativeGridPaletteWindow L o b c.val.1 c.val.2))
        (i.val+2) (physicalGridSourceBody site.atlas site.center site.scale o b c.val.1 c.val.2)
        (L.forcing U V Z i c.val.1)
      let vel := fun (W : Weight) (old : Fin 3) ↦
        ∀ y : ℝ, (y = blockExponent r ∨ y = fine) → ∀ a z, z ∈ L.obs a →
          let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
          L.observedVelocityWindow W a GOrder w (book.2 old) (P₀.β+P₀.η) old.val z
      ∀ (reserve : N ≤ GOrder) («D» : CommonGridMaterialData (q := q) j β u inv kern bills site phase wave r m o b box U cover V Z i)
      (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
      (purchase : PhysicalGridSelectedPurchase (q := q) L o b box j β u (inv i) (kern i) GOrder
        (site.amplitude^P₀.detLoss) (bills.det i) enough)
      (priorV : 1 ≤ i.val → L.uses V (L.forcing U U U 0))
      (priorZ : 2 ≤ i.val → L.uses Z (L.forcing U V U 1))
      (small : (b:ℝ) ≤ 1)
      (fits : ∀ y, y = blockExponent r ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
      (width : site.exponent = fine)
      (cap : site.amplitude ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M)
        j β u r m depth bufferedRates Q₀)
      (loss : (cover.loss:ℝ) ≤ (bills.primaryCount.loss:ℝ)*(P₀.β+P₀.η))
      (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
      (primary : vel U 0) (second : 1 ≤ i.val → vel V 1) (third : 2 ≤ i.val → vel Z 2),
      ∃ s : MixedStageInput (Cut := Cuts) (q := q) j β u L (bufferedRates i) (rates i)
          (quarticFeedbackBase m depth i) depth U V Z i cover,
        (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ «D».mean.summands).field ∧
        MaterialGridReturn j β u site phase wave r m rawRates bills box U cover s ∧
        (∀ a, (s.words a).label ∈ labels (s.cut a) ∧
          (s.words a).exponent = «D».exponent (s.cut a) (s.words a).label) ∧
        (∀ a, (s.words a).source = (s.cut a).val.1 ∧
          (s.words a).outerBody = physicalGridSourceBody site.atlas site.center site.scale o b
            (s.cut a).val.1 (s.cut a).val.2) ∧
      ∀ (shift : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
      ‖(shift,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
      ∀ a : Fin s.count,
      let W := s.words a
      let rawWord := MixedIntegerWord.Raw.forcingOrder (s.geometry a) reserve
      let ell : Pos := ⟨Real.sqrt (site.amplitude^W.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ (center : X) (d : Pos) (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ)
        (jp : ForcingJet N ell W.domain W.samples p P) (jq : ForcingJet N ell W.domain W.samples q' Q),
      let f := integerReturnInput_rescaledSchwartz rawWord.openDomain rawWord.sample rawWord.compact rawWord.sampledBody
        rawWord.seed_pos.le rawWord.input Lre Lim jp jq center d
      let radius := materialGridRadius n b + dist (nativeGridCenter (o W.source) b (s.cut a).val.2) center
      let price := ‖Lre‖*((2:ℝ)^N*W.seed*P) + ‖Lim‖*((2:ℝ)^N*W.seed*Q)
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (physicalSchwartzTransport shift ξ B e 0 (T (physicalSchwartzUntransport shift ξ B e 0 f.1)) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price) := by
  obtain ⟨K,N,C,hC,restore⟩ := exists_material_grid_return_restored_jets
    (κ := κ) («ι» := «ι») (q := q) (M := M) j β u T R hR outOrder
  refine ⟨K,N,C,hC,?_⟩
  intro inv kern bills site phase wave r m o b box U V Z i L cover depth Cuts rawRates bufferedRates Q₀
    P₀ rates book GOrder fine labels vel reserve «D» enough purchase priorV priorZ small fits width cap loss carry primary second third
  obtain ⟨s,mean,returned,selected,geometry,_⟩ :=
    «D».exists_stage_preserving_geometry j β u inv kern bills site phase wave r m o b box U cover V Z i
      enough purchase priorV priorZ small fits width cap loss carry primary second third
  refine ⟨s,mean,returned,selected,geometry,?_⟩
  intro shift ξ B e hm he hei a
  exact restore shift ξ B e hm he hei L U V Z cover i m depth (bufferedRates i) (rates i) box
    s o b geometry a reserve

/-- A tested source of this word is read pointwise at the original affine
scale. Its restored Hermite image is charged to the same support radius,
slow width and two test fees. -/
def MixedIntegerWord.RestoredGridHermiteJets («D» : MixedIntegerWord κ «ι» S F n q)
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (outOrder K demand : ℕ) (C : ℝ)
    (L : Site) (o : «ι» → X) (b : Pos) (cell : Fin n → ℤ) : Prop :=
  let ell : Pos := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
  ∀ (shift : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
    ‖(shift,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
  ∀ (c : X) (d : Pos) (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ),
    ForcingJet demand ell «D».domain «D».samples p P → ForcingJet demand ell «D».domain «D».samples q' Q →
    let radius := materialGridRadius n b + dist (nativeGridCenter (o «D».source) b cell) c
    let price := ‖Lre‖*((2:ℝ)^demand*«D».seed*P) + ‖Lim‖*((2:ℝ)^demand*«D».seed*Q)
    ∃ f : SchwartzMap X ℂ, (∀ y, f y = integerReturnTestedSource «D».domain «D».forcing p q' Lre Lim (c+(d:ℝ) • y)) ∧
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (physicalSchwartzTransport shift ξ B e 0 (T (physicalSchwartzUntransport shift ξ B e 0 f)) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^demand*price)

/-- Evaluate both original stress rows on fixed directions. Their norms pay
for all test derivatives in the same restored grid estimate. -/
def MixedIntegerWord.RestoredFixedGridHermiteJets («D» : MixedIntegerWord κ «ι» S F n q)
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (outOrder K demand : ℕ) (C : ℝ)
    (L : Site) (o : «ι» → X) (b : Pos) (cell : Fin n → ℤ) : Prop :=
  let ell : Pos := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
  ∀ (shift : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
    ‖(shift,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
  ∀ (c : X) (d : Pos) (u v : S) (Lre Lim : ℝ →L[ℝ] ℂ),
    let radius := materialGridRadius n b + dist (nativeGridCenter (o «D».source) b cell) c
    let price := ‖Lre‖*((2:ℝ)^demand*«D».seed*‖u‖) + ‖Lim‖*((2:ℝ)^demand*«D».seed*‖v‖)
    ∃ f : SchwartzMap X ℂ, (∀ y, f y = integerReturnTestedSource «D».domain «D».forcing (fun _ ↦ u) (fun _ ↦ v) Lre Lim (c+(d:ℝ) • y)) ∧
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (physicalSchwartzTransport shift ξ B e 0 (T (physicalSchwartzUntransport shift ξ B e 0 f)) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^demand*price)


section MaterialShapeBounds
set_option maxHeartbeats 1600000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev purchasedRowDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] purchasedRowDualSeminorm

private abbrev purchasedRowFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev purchasedRowFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] purchasedRowFormNorm purchasedRowFormSeminorm

private abbrev purchasedRowFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] purchasedRowFormSpace

private abbrev purchasedRowFormAddCommMonoid (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    AddCommMonoid (V →L[ℝ] V →L[ℝ] ℝ) :=
  (purchasedRowFormNorm V).toAddCommGroup.toAddCommMonoid

attribute [local instance 2400] purchasedRowFormAddCommMonoid

section SampledRowFloor
set_option synthInstance.maxHeartbeats 240000
open CriticalEmbedding.Phase1

/-- The paid metric right inverse bounds the adjoint of this word's actual
row from below at every sampled point. -/
theorem MixedIntegerWord.Raw.adjoint_floor {«D» : MixedIntegerWord κ «ι» S F n q}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β₀ : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {u₀ : Module.Basis J ℝ F} {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
    {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ} {N : ℕ}
    (raw : «D».Raw j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N)
    (z : E n) (hz : z ∈ «D».samples) (v : E q) :
    (1+R_B)⁻¹*‖v‖ ≤ ‖(«D».B z).adjoint v‖ := by
  let R := metricRowRightInverse («D».H z) («D».B z)
  have right : («D».B z).comp R = ContinuousLinearMap.id ℝ (E q) := by
    apply ContinuousLinearMap.ext
    intro w
    exact metricRowRightInverse_rightInverse («D».H z) (raw.positive z (raw.sample hz))
      («D».B z) (raw.surj z (raw.sample hz)) w
  have left := congrArg (fun T : E q →L[ℝ] E q ↦ T.adjoint) right
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at left
  have rb : ‖R‖ ≤ R_B := raw.inverseValue z hz
  have pos : 0 < 1+R_B := by linarith only [(norm_nonneg R).trans rb]
  apply (inv_mul_le_iff₀ pos).2
  calc
    ‖v‖ = ‖R.adjoint ((«D».B z).adjoint v)‖ :=
      (congrArg norm (DFunLike.congr_fun left v)).symm
    _ ≤ ‖R.adjoint‖*‖(«D».B z).adjoint v‖ := R.adjoint.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (((ContinuousLinearMap.adjoint.norm_map R).le.trans rb).trans (by linarith)) (norm_nonneg _)

open NewBatch09 Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget


/-- The raw product readings identify the installed row with the assembled
material row throughout the solving domain. -/
theorem MixedIntegerWord.Raw.eq_materialShapeRow {«D» : MixedIntegerWord κ «ι» S F n q}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β₀ : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {u₀ : Module.Basis J ℝ F} {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
    {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ} {N : ℕ}
    (raw : «D».Raw j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N) :
    EqOn «D».B (physicalMaterialShapeRow j₀ μ (G ∘ (e.symm : X → M)) «D».frame «D».strength) «D».domain := by
  classical
  let A := Coefficients.ReachedShape.assembleShapeRows q j₀
  let g := G ∘ (e.symm : X → M)
  let row := fun i : Fin q ↦ normalizedNormalShapeRow μ g (physicalShapeColumns «D».frame «D».strength i)
  let H := fun z (i : Fin q) ↦ row i z
  have joined : EqOn «D».B (A ∘ H) «D».domain := by
    intro x hx
    have observe (i : Fin q) (a b : X) :
        row i x a b = («D».B x (j₀.symm (symmetricSquareProduct X a b))) i := by
      calc
        row i x a b = _ := normalizedNormalShapeRow_frame_apply μ g «D».frame «D».strength i x a b
        _ = _ := by
          rw [raw.shape x hx a b,ContinuousLinearMap.adjoint_comp]
          change (((«D».strength x).adjoint ((«D».frame x).adjoint
            (nativeSecondFormArray g x a b))) i) / μ =
            μ⁻¹ * (((«D».strength x).adjoint ((«D».frame x).adjoint
              (nativeSecondFormArray g x a b))) i)
          rw [div_eq_mul_inv,mul_comm]
    let left := («D».B x).toLinearMap.comp j₀.symm.toLinearMap
    let right := (A (H x)).toLinearMap.comp j₀.symm.toLinearMap
    have onTensor : left.comp (symmetricSquareQuotient X) = right.comp (symmetricSquareQuotient X) := by
      apply TensorProduct.ext'
      intro a b
      ext i
      change («D».B x (j₀.symm (symmetricSquareProduct X a b))) i =
        integerFeedbackStressRead j₀ (row i x) (j₀.symm (symmetricSquareProduct X a b))
      rw [integerFeedbackStressRead_product,observe i a b,observe i b a,symmetricSquareProduct_comm X b a]
      ring
    have descended (t : SymmetricSquare X) : left t = right t := by
      induction t using Submodule.Quotient.induction_on with
      | _ t => exact DFunLike.congr_fun onTensor t
    apply ContinuousLinearMap.ext
    intro t
    have eq := descended (j₀ t)
    change «D».B x (j₀.symm (j₀ t)) = A (H x) (j₀.symm (j₀ t)) at eq
    simpa only [j₀.symm_apply_apply,Function.comp_apply] using eq
  exact joined

/-- At a sampled point the actual divided Hessian and both frame prices pay
the zeroth row. This uses the normality and the zeroth frame jet of that word. -/
theorem MixedIntegerWord.Raw.rowValue_of_dividedHessian {«D» : MixedIntegerWord κ «ι» S F n q}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β₀ : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {u₀ : Module.Basis J ℝ F} {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
    {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ Hcap : ℝ} {N : ℕ}
    (raw : «D».Raw j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N)
    (x : X) (hx : x ∈ «D».samples)
    (hessian : ‖μ⁻¹ • ShapeResponse.rawHessian (G ∘ (e.symm : X → M)) x‖ ≤ Hcap) :
    ‖«D».B x‖ ≤ ‖Coefficients.ReachedShape.assembleShapeRows q j₀‖*(F₀*E₀*Hcap) := by
  classical
  let A := Coefficients.ReachedShape.assembleShapeRows q j₀
  let g := G ∘ (e.symm : X → M)
  let pair := normalHessianPair («X» := X) (H := Y)
  have values : ‖«D».frame x‖ ≤ F₀ ∧ ‖«D».strength x‖ ≤ E₀ := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using raw.frameJet 0 (Nat.zero_le N) x hx
  have hF := (norm_nonneg _).trans values.1
  have hE := (norm_nonneg _).trans values.2
  have hH : 0 ≤ Hcap := (norm_nonneg (μ⁻¹ • ShapeResponse.rawHessian g x)).trans hessian
  rw [raw.eq_materialShapeRow (raw.sample hx),Coefficients.ReachedShape.assembled_material_shape]
  apply (A.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg A)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hF hE) hH)).mpr
  intro i
  let v : E q := EuclideanSpace.single i 1
  let col := physicalShapeColumns «D».frame «D».strength i
  have held : ‖«D».strength x v‖ ≤ E₀ := by
    simpa only [v,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] using
      ((«D».strength x).le_opNorm v).trans (mul_le_mul_of_nonneg_right values.2 (norm_nonneg v))
  have column : ‖col x‖ ≤ F₀*E₀ := ((«D».frame x).le_opNorm («D».strength x v)).trans
    (mul_le_mul values.1 held (norm_nonneg _) hF)
  have normal (z : X) (hz : z ∈ «D».domain) : col z ∈ firstJetNormal (fderiv ℝ g z) :=
    raw.normal z hz v
  have read : normalizedNormalShapeRow μ g col x = pair (col x) (μ⁻¹ • ShapeResponse.rawHessian g x) :=
    (normalizedNormalShapeRow_eqOn_hessian μ g col normal (raw.sample hx)).trans
      ((pair (col x)).map_smul μ⁻¹ (ShapeResponse.rawHessian g x)).symm
  change ‖normalizedNormalShapeRow μ g col x‖ ≤ _
  rw [read]
  exact (materialPairBound (col x) (μ⁻¹ • ShapeResponse.rawHessian g x)).trans
    (mul_le_mul column hessian (norm_nonneg (μ⁻¹ • ShapeResponse.rawHessian g x)) (mul_nonneg hF hE))





/-- Assembly of the paid shape components gives smoothness of the original
row and pays every positive order independently of its value. -/
theorem MixedIntegerWord.Raw.positive_row_jets {«D» : MixedIntegerWord κ «ι» S F n q}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β₀ : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {u₀ : Module.Basis J ℝ F} {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
    {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ} {N : ℕ}
    (raw : «D».Raw j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N)
    (hR : 0 ≤ R₀) :
    ContDiffOn ℝ ∞ «D».B «D».domain ∧ ∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ «D».samples,
      (Real.sqrt (h^«D».exponent))^d * ‖iteratedFDeriv ℝ d «D».B x‖ ≤
        ‖Coefficients.ReachedShape.assembleShapeRows q j₀‖*R₀ := by
  classical
  let A := Coefficients.ReachedShape.assembleShapeRows q j₀
  let g := G ∘ (e.symm : X → M)
  let row := fun i : Fin q ↦ normalizedNormalShapeRow μ g (physicalShapeColumns «D».frame «D».strength i)
  let H := fun z (i : Fin q) ↦ row i z
  have joined : EqOn «D».B (A ∘ H) «D».domain := raw.eq_materialShapeRow
  have reg : ContDiffOn ℝ ∞ H «D».domain := contDiffOn_pi.mpr raw.rowSmooth
  have smooth := A.contDiff.comp_contDiffOn reg
  refine ⟨smooth.congr joined,?_⟩
  intro d pos hd x hx
  rw [((joined.eventuallyEq_of_mem (raw.openDomain.mem_nhds (raw.sample hx))).iteratedFDeriv ℝ d).eq_of_nhds]
  have rt : ContDiffAt ℝ d H x := (reg.contDiffAt (raw.openDomain.mem_nhds (raw.sample hx))).of_le (by simp)
  have all : ‖iteratedFDeriv ℝ d H x‖ ≤ ∑ i, ‖iteratedFDeriv ℝ d (row i) x‖ := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    let pr : (Fin q → (X →L[ℝ] X →L[ℝ] ℝ)) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.proj i
    have read : (iteratedFDeriv ℝ d H x v) i = iteratedFDeriv ℝ d (row i) x v := by
      change pr.compContinuousMultilinearMap (iteratedFDeriv ℝ d H x) v = iteratedFDeriv ℝ d (pr ∘ H) x v
      rw [pr.iteratedFDeriv_comp_left rt le_rfl]
    rw [read]
    exact ((iteratedFDeriv ℝ d (row i) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun l ↦ ‖iteratedFDeriv ℝ d (row l) x‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)) (by positivity))
  rw [A.iteratedFDeriv_comp_left rt le_rfl]
  let δ := Real.sqrt (h^«D».exponent)
  calc
    _ ≤ δ^d*(‖A‖*∑ i, ‖iteratedFDeriv ℝ d (row i) x‖) :=
      mul_le_mul_of_nonneg_left ((A.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left all (norm_nonneg A))) (pow_nonneg (Real.sqrt_nonneg _) _)
    _ = ‖A‖*∑ i, δ^d*‖iteratedFDeriv ℝ d (row i) x‖ := by rw [← Finset.mul_sum]; ring
    _ ≤ ‖A‖*(R₀*«D».determinant) := mul_le_mul_of_nonneg_left (raw.rowJet d pos hd x hx) (norm_nonneg A)
    _ ≤ ‖A‖*R₀ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR raw.determinant_le_one) (norm_nonneg A)

/-- A separate value cap adds order zero to the original word's row jet. -/
theorem MixedIntegerWord.Raw.forcingRowJet_of_value {«D» : MixedIntegerWord κ «ι» S F n q}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β₀ : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {u₀ : Module.Basis J ℝ F} {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
    {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ B₀ : ℝ} {N : ℕ}
    (raw : «D».Raw j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N)
    (hpos : 0 < h) (hR : 0 ≤ R₀) (value : ∀ x ∈ «D».samples, ‖«D».B x‖ ≤ B₀) :
    ForcingJet N ⟨Real.sqrt (h^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos hpos _)⟩ «D».domain «D».samples «D».B
      (max 0 B₀ + ‖Coefficients.ReachedShape.assembleShapeRows q j₀‖*R₀) := by
  obtain ⟨smooth,paid⟩ := raw.positive_row_jets hR
  have nonneg := mul_nonneg (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows q j₀)) hR
  refine ⟨smooth,smooth.of_le (by simp),add_nonneg (le_max_left _ _) nonneg,?_⟩
  intro d hd x hx
  cases d with
  | zero =>
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    exact ((value x hx).trans (le_max_right _ _)).trans (le_add_of_nonneg_right nonneg)
  | succ d =>
    exact (paid _ (by omega) hd x hx).trans (le_add_of_nonneg_left (le_max_left _ _))

end SampledRowFloor

section ProjectedTests
set_option synthInstance.maxHeartbeats 240000
open CriticalEmbedding.Phase1
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The paid row and its right inverse in the chosen metric pay for the entire
moving projection, including the constant identity at order zero. -/
theorem ForcingJet.metricKernelProjection_of_rows
    (met : S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W)
    {N : ℕ} {ell : Pos} {U Z : Set X} (opened : IsOpen U) (inside : Z ⊆ U)
    {Mrow Minv : ℝ} (jb : ForcingJet N ell U Z row Mrow)
    (jr : ForcingJet N ell U Z (fun x ↦ metricRowRightInverse met (row x)) Minv) :
    ForcingJet N ell U Z (fun x ↦ metricKernelProjection met (row x))
      (1+(2:ℝ)^N*Minv*Mrow) := by
  have idBound : ‖ContinuousLinearMap.id ℝ S‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  have identityJet := (ForcingJet.const (N := N) (ell := ell) (U := U) (Z := Z)
    (ContinuousLinearMap.id ℝ S)).increase idBound
  have composed := ForcingJet.bilinear opened inside (ContinuousLinearMap.compL ℝ S W S)
    (ContinuousLinearMap.norm_compL_le ℝ S W S) jr jb
  apply ForcingJet.congr opened inside (ForcingJet.sub opened inside identityJet composed)
  intro x _
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- Both signed source rows at the original affine point are tested on the
same projected kernel vector. The factor one half enters each scalar read. -/
def MixedIntegerWord.RestoredProjectedGridHermiteJets («D» : MixedIntegerWord κ «ι» S F n q)
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (outOrder K demand : ℕ) (C : ℝ)
    (L : Site) (o : «ι» → X) (b : Pos) (cell : Fin n → ℤ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W) (projectionFee : ℝ) : Prop :=
  let ell : Pos := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
  ∀ (shift : ℝ) (ξ : X →L[ℝ] ℝ) (H : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
    ‖(shift,ξ,H,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
  ∀ (c : X) (d : Pos) (v : (row c).ker),
    let test := fun x ↦ metricKernelProjection met (row x) (v : S)
    let testFee := ‖(v : S)‖*projectionFee
    let re : ℝ →L[ℝ] ℂ := (1/2 : ℂ) • Complex.ofRealCLM
    let im : ℝ →L[ℝ] ℂ := (Complex.I/2) • Complex.ofRealCLM
    let radius := materialGridRadius n b + dist (nativeGridCenter (o «D».source) b cell) c
    let price := ‖re‖*((2:ℝ)^demand*«D».seed*testFee) + ‖im‖*((2:ℝ)^demand*«D».seed*testFee)
    ∃ f : SchwartzMap X ℂ,
      (∀ y, f y = «D».domain.indicator (fun x ↦
        ((«D».forcing.1 x (test x) : ℂ) + Complex.I*(«D».forcing.2 x (test x) : ℂ))/2) (c+(d:ℝ) • y)) ∧
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (physicalSchwartzTransport shift ξ H e 0 (T (physicalSchwartzUntransport shift ξ H e 0 f)) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^demand*price)

variable {«D» : MixedIntegerWord κ «ι» S F n q}
  {T : SchwartzMap (E n) ℂ →L[ℝ] SchwartzMap (E n) ℂ} {R C : ℝ} {outOrder K demand : ℕ}
  {L : MixedPhysicalSite κ «ι» n M} {o : «ι» → E n} {b : {t : ℝ // 0 < t}} {cell : Fin n → ℤ}

/-- The same restoration receipt serves every direction in the center kernel.
Only one operator field is priced, before evaluating either source row. -/
theorem MixedIntegerWord.RestoredGridHermiteJets.metricProjectedTests
    (restore : «D».RestoredGridHermiteJets T R outOrder K demand C L o b cell)
    (opened : IsOpen «D».domain) (inside : «D».samples ⊆ «D».domain)
    (met : S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W) {projectionFee : ℝ}
    (projection : ForcingJet demand
      ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
      «D».domain «D».samples (fun x ↦ metricKernelProjection met (row x)) projectionFee) :
    «D».RestoredProjectedGridHermiteJets T R outOrder K demand C L o b cell met row projectionFee := by
  classical
  delta MixedIntegerWord.RestoredProjectedGridHermiteJets
  intro ell shift ξ H e hm he hei c d v test testFee re im radius price
  let eval : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S (v : S)
  have evalBound : ‖eval‖ ≤ ‖(v : S)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro A
    exact (A.le_opNorm (v : S)).trans_eq (mul_comm _ _)
  have paid : ForcingJet demand ell «D».domain «D».samples test testFee :=
    (ForcingJet.linear opened inside eval projection).increase
      (mul_le_mul_of_nonneg_right evalBound projection.budget.2.1)
  obtain ⟨f,read,bound⟩ := restore shift ξ H e hm he hei c d test test re im testFee testFee paid paid
  refine ⟨f,?_,bound⟩
  intro y
  rw [read]
  by_cases hx : c+(d:ℝ) • y ∈ «D».domain
  · simp only [integerReturnTestedSource, Set.indicator_of_mem hx, re, im,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    let x := c+(d:ℝ) • y
    let a : ℂ := «D».forcing.1 x (test x)
    let a' : ℂ := «D».forcing.2 x (test x)
    change (1/2 : ℂ)*a+(Complex.I/2)*a' = (a+Complex.I*a')/2
    ring
  · simp [integerReturnTestedSource, hx]

theorem MixedIntegerWord.RestoredGridHermiteJets.metricProjectedTests_of_rows
    (restore : «D».RestoredGridHermiteJets T R outOrder K demand C L o b cell)
    (opened : IsOpen «D».domain) (inside : «D».samples ⊆ «D».domain)
    (met : S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W) {Mrow Minv : ℝ} :
    let ell : Pos := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    ForcingJet demand ell «D».domain «D».samples row Mrow →
    ForcingJet demand ell «D».domain «D».samples (fun x ↦ metricRowRightInverse met (row x)) Minv →
    «D».RestoredProjectedGridHermiteJets T R outOrder K demand C L o b cell met row
      (1+(2:ℝ)^demand*Minv*Mrow) := by
  intro ell rowPaid inversePaid
  exact restore.metricProjectedTests opened inside met row
    (ForcingJet.metricKernelProjection_of_rows met row opened inside rowPaid inversePaid)

private theorem exists_projection_composition_price {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (N : ℕ) (A Mrow : ℝ) (hA : 0 ≤ A) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (ell : Pos) (Ω Z : Set X) (row : X → S →L[ℝ] H),
    IsOpen Ω → Z ⊆ Ω → (∀ x ∈ Ω, Surjective (row x)) → ContDiffOn ℝ ∞ row Ω →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, (ell : ℝ)^i * ‖iteratedFDeriv ℝ i row x‖ ≤ Mrow) →
    (∀ x ∈ Z, ContDiffAt ℝ ∞ (metricKernelProjection met : (S →L[ℝ] H) → (S →L[ℝ] S)) (row x) ∧
      ∀ i ≤ N, ‖iteratedFDeriv ℝ i (metricKernelProjection met : (S →L[ℝ] H) → (S →L[ℝ] S)) (row x)‖ ≤ A) →
    ForcingJet N ell Ω Z (fun x ↦ metricKernelProjection met (row x)) fee := by
  obtain ⟨fee,hfee,pay⟩ := ForcingJet.exists_weighted_composition_price (n := n)
    (metricKernelProjection met : (S →L[ℝ] H) → (S →L[ℝ] S)) N A Mrow hA
  refine ⟨fee,hfee,?_⟩
  intro ell Ω Z row opened inside onto smoothRow
  exact pay ell Ω Z row opened inside smoothRow
    (contDiffOn_metricKernelProjection (fun _ ↦ met) row contDiffOn_const smoothRow
      (fun _ _ ↦ positive) onto)

/-- Buy a projection price before the word and its normal row are selected.
The chosen word supplies the adjoint floor from its original right-inverse cap.
The weighted chain rule uses the row derivatives at its own slow width. -/
theorem exists_raw_metricProjectedTests
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (Mrow R_B : ℝ) (N : ℕ) :
    ∃ projectionFee : ℝ, 0 ≤ projectionFee ∧
    ∀ («D» : MixedIntegerWord κ «ι» S F n q) (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ)
      (R : ℝ) (outOrder K : ℕ) (C : ℝ) (L : Site) (o : «ι» → X) (b : Pos) (cell : Fin n → ℤ)
      (e : OpenPartialHomeomorph M X) (G : M → Y) (μ P₀ P₁ R₀ V₀ F₀ E₀ cG G₀ : ℝ),
    let ell : Pos := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    «D».Raw j β u e G μ L.amplitude P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N →
    «D».RestoredGridHermiteJets T R outOrder K N C L o b cell →
    ForcingJet N ell «D».domain «D».samples «D».B Mrow →
    «D».RestoredProjectedGridHermiteJets T R outOrder K N C L o b cell met «D».B projectionFee := by
  classical
  let ρ := (1+max 0 R_B)⁻¹
  have floor : 0 < ρ := inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _))
  obtain ⟨A,hA,operator⟩ := exists_metricKernelProjection_derivative_price
    (W := E q) met positive Mrow ρ floor N
  obtain ⟨fee,hfee,pay⟩ := exists_projection_composition_price
    (H := E q) (n := n) met positive N A Mrow hA
  refine ⟨fee,hfee,?_⟩
  intro «D» T R outOrder K C L o b cell e G μ P₀ P₁ R₀ V₀ F₀ E₀ cG G₀ ell raw restore row
  apply restore.metricProjectedTests raw.openDomain raw.sample met «D».B
  apply pay ell «D».domain «D».samples «D».B raw.openDomain raw.sample raw.surj row.smooth
    (fun i _ hi ↦ row.budget.2.2 i hi)
  intro x hx
  have cap : ‖«D».B x‖ ≤ Mrow := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using row.budget.2.2 0 (Nat.zero_le _) x hx
  have rb : 0 ≤ R_B := (norm_nonneg _).trans (raw.inverseValue x hx)
  apply operator («D».B x) cap
  intro v
  simpa only [ρ,max_eq_right rb] using raw.adjoint_floor x hx v

/-- The original inverse-rate book pays every positive row order of the
selected word. A sampled zeroth-order cap then pays the moving kernel
tests in its original restoration receipt, at the price chosen before
the word, its chart and its sampling set. -/
theorem exists_raw_metricProjectedTests_of_row_value
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (B₀ : ℝ) (rates : MixedInverseRates) (N : ℕ) :
    ∃ projectionFee : ℝ, 0 ≤ projectionFee ∧
    ∀ («D» : MixedIntegerWord κ «ι» S F n q) (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ)
      (R : ℝ) (outOrder K : ℕ) (C : ℝ) (L : Site) (o : «ι» → X) (b : Pos) (cell : Fin n → ℤ)
      (e : OpenPartialHomeomorph M X) (G : M → Y) (μ : ℝ),
    rates.words j β u «D» e G μ L.amplitude N →
    «D».RestoredGridHermiteJets T R outOrder K N C L o b cell →
    (∀ x ∈ «D».samples, ‖«D».B x‖ ≤ B₀) →
    «D».RestoredProjectedGridHermiteJets T R outOrder K N C L o b cell met «D».B projectionFee := by
  let Mrow := max 0 B₀ + ‖Coefficients.ReachedShape.assembleShapeRows q j‖*(rates.shapeJet : ℝ)
  obtain ⟨fee,hfee,restore⟩ := exists_raw_metricProjectedTests
    (κ := κ) («ι» := «ι») (q := q) (M := M) j β u met positive Mrow rates.rightInverse N
  refine ⟨fee,hfee,?_⟩
  intro «D» T R outOrder K C L o b cell e G μ raw receipt value
  exact restore «D» T R outOrder K C L o b cell e G μ rates.phase rates.phaseJet rates.shapeJet
    rates.kernel rates.frame rates.strength rates.immersion rates.position raw receipt
    (MixedIntegerWord.Raw.forcingRowJet_of_value raw L.positive rates.shapeJet.2 value)

/-- Purchase the chosen metric's kernel projection before selecting a word.
The original inverse rates pay for the operator field at its physical width. -/
theorem exists_raw_metricKernelProjection_jet_price
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (rates : MixedInverseRates) (N : ℕ) :
    ∃ projectionFee : ℝ, 0 ≤ projectionFee ∧
    ∀ («D» : MixedIntegerWord κ «ι» S F n q) (e : OpenPartialHomeomorph M X) (G : M → Y)
      (μ h : ℝ) (hpos : 0 < h), rates.words j β u «D» e G μ h N →
    ForcingJet N ⟨Real.sqrt (h^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos hpos _)⟩
      «D».domain «D».samples (fun x ↦ metricKernelProjection met («D».B x)) projectionFee := by
  let Mrow := ‖Coefficients.ReachedShape.assembleShapeRows q j‖*(rates.shapeJet : ℝ)
  obtain ⟨fee,hfee,pay⟩ := exists_metricKernelProjection_field_jet_price
    (W := E q) (n := n) met positive rates.rightInverse Mrow N
  refine ⟨fee,hfee,?_⟩
  intro «D» e G μ h hpos raw
  let ell : Pos := ⟨Real.sqrt (h^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos hpos _)⟩
  obtain ⟨smooth,inner⟩ := MixedIntegerWord.Raw.positive_row_jets raw rates.shapeJet.2
  apply pay ell «D».domain «D».samples «D».B raw.openDomain raw.sample raw.surj smooth inner
  intro x hx
  let sectionAt := metricRowRightInverse («D».H x) («D».B x)
  refine ⟨sectionAt,?_,raw.inverseValue x hx⟩
  apply ContinuousLinearMap.ext
  intro v
  exact metricRowRightInverse_rightInverse («D».H x) (raw.positive x (raw.sample hx))
    («D».B x) (raw.surj x (raw.sample hx)) v

/-- For a fixed stress metric, the original right-inverse and positive-order
row prices pay for all projected tests before the physical site is selected.
Both real source rows and their restoration receipt belong to this word. -/
theorem exists_raw_metricProjectedTests_of_rates
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (rates : MixedInverseRates) (N : ℕ) :
    ∃ projectionFee : ℝ, 0 ≤ projectionFee ∧
    ∀ («D» : MixedIntegerWord κ «ι» S F n q) (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ)
      (R : ℝ) (outOrder K : ℕ) (C : ℝ) (L : Site) (o : «ι» → X) (b : Pos) (cell : Fin n → ℤ)
      (e : OpenPartialHomeomorph M X) (G : M → Y) (μ : ℝ),
    rates.words j β u «D» e G μ L.amplitude N →
    «D».RestoredGridHermiteJets T R outOrder K N C L o b cell →
    «D».RestoredProjectedGridHermiteJets T R outOrder K N C L o b cell met «D».B projectionFee := by
  obtain ⟨fee,hfee,pay⟩ := exists_raw_metricKernelProjection_jet_price
    (κ := κ) («ι» := «ι») (q := q) (M := M) j β u met positive rates N
  refine ⟨fee,hfee,?_⟩
  intro «D» T R outOrder K C L o b cell e G μ raw restore
  exact restore.metricProjectedTests raw.openDomain raw.sample met «D».B
    (pay «D» e G μ L.amplitude L.positive raw)

/-- The original inverse rates buy projected tests before the physical site,
its selected stage and every word in that stage are chosen. -/
theorem exists_uniform_stage_metricProjectedTests {Cut : Type*} [DecidableEq Cut]
    (rates : MixedInverseRates) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v : S, v ≠ 0 → 0 < met v v) (N : ℕ) :
    ∃ projectionFee : ℝ, 0 ≤ projectionFee ∧
    ∀ (L : Site) (stageRates : MixedStageRates) (grade depth : ℕ) (U V Z : Weight) (i : Fin 3)
      (cover : MixedPrimaryCover L U)
      (stage : MixedStageInput (Cut := Cut) (q := q) j β u L rates stageRates grade depth U V Z i cover),
    N ≤ grade+3+depth → ∀ (a : Fin stage.count)
      (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (outOrder K : ℕ) (C : ℝ)
      (o : «ι» → X) (b : Pos) (cell : Fin n → ℤ),
    let W := stage.words a
    W.RestoredGridHermiteJets T R outOrder K N C L o b cell →
    W.RestoredProjectedGridHermiteJets T R outOrder K N C L o b cell met W.B projectionFee := by
  obtain ⟨fee,hfee,buy⟩ := exists_raw_metricProjectedTests_of_rates
    (κ := κ) («ι» := «ι») (q := q) (M := M) j β u met positive rates N
  refine ⟨fee,hfee,?_⟩
  intro L stageRates grade depth U V Z i cover stage reserve a T R outOrder K C o b cell W receipt
  exact buy W T R outOrder K C L o b cell (L.chart W.source) L.G L.slope
    (MixedIntegerWord.Raw.forcingOrder (stage.geometry a) reserve) receipt

/-- Specialize the price chosen before the physical site to its actual stage. -/
theorem exists_stage_metricProjectedTests {Cut : Type*} [DecidableEq Cut]
    (L : Site) (rates : MixedInverseRates) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v : S, v ≠ 0 → 0 < met v v) (N : ℕ) :
    ∃ projectionFee : ℝ, 0 ≤ projectionFee ∧
    ∀ (stageRates : MixedStageRates) (grade depth : ℕ) (U V Z : Weight) (i : Fin 3)
      (cover : MixedPrimaryCover L U)
      (stage : MixedStageInput (Cut := Cut) (q := q) j β u L rates stageRates grade depth U V Z i cover),
    N ≤ grade+3+depth → ∀ (a : Fin stage.count)
      (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (outOrder K : ℕ) (C : ℝ)
      (o : «ι» → X) (b : Pos) (cell : Fin n → ℤ),
    let W := stage.words a
    W.RestoredGridHermiteJets T R outOrder K N C L o b cell →
    W.RestoredProjectedGridHermiteJets T R outOrder K N C L o b cell met W.B projectionFee := by
  obtain ⟨fee,hfee,pay⟩ := exists_uniform_stage_metricProjectedTests
    (κ := κ) («ι» := «ι») (q := q) (M := M) (Cut := Cut) j β u rates met positive N
  exact ⟨fee,hfee,pay L⟩

/-- The two physical rows of this word tested on a stress projected in the actual metric field, with
the original observation width and degree in the seed book. -/
def MixedIntegerWord.VaryingProjectedSourcePrice («D» : MixedIntegerWord κ «ι» S F n q)
    (met : X → S ≃L[ℝ] StrongDual ℝ S) (L : Site) (book : ForcingSeedRate) (τ : ℝ)
    (i : Fin 3) (N : ℕ) (fee : ℝ≥0) : Prop :=
    ∀ v : S,
    let ell : Pos := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    let test := fun x ↦ metricKernelProjection (met x) («D».B x) v
    let source := «D».domain.indicator (fun x ↦
      ((«D».forcing.1 x (test x) : ℂ) + Complex.I*(«D».forcing.2 x (test x) : ℂ))/2)
    let rate := (ForcingSeedRate.fixed fee).times book.positiveRate
    ContDiff ℝ ∞ source ∧ tsupport source ⊆ «D».outerBody ∧
      ∀ k ≤ N, ∀ z ∈ tsupport source,
        (∀ d : Pos, (d:ℝ)^k*‖iteratedFDeriv ℝ k source z‖ ≤
          ((d:ℝ)/(ell:ℝ))^k*(‖v‖*((fee:ℝ)*«D».seed))) ∧
        (‖v‖ ≤ 1 → rate.Pays L.amplitude L.δ τ i.val ((ell:ℝ)^k*‖iteratedFDeriv ℝ k source z‖))

/-- The two physical rows of this word tested on a projected stress, with
the original observation width and degree in the seed book. -/
def MixedIntegerWord.ProjectedSourcePrice («D» : MixedIntegerWord κ «ι» S F n q)
    (met : S ≃L[ℝ] StrongDual ℝ S) (L : Site) (book : ForcingSeedRate) (τ : ℝ)
    (i : Fin 3) (N : ℕ) (fee : ℝ≥0) : Prop :=
  «D».VaryingProjectedSourcePrice (fun _ ↦ met) L book τ i N fee

private theorem exists_prepaid_source_price_of_projected_jet
    (rates : MixedInverseRates) (N : ℕ) (projectionFee : ℝ) (hfee : 0 ≤ projectionFee) :
    ∃ fee : ℝ≥0, ∀ (Cut : Type*) [DecidableEq Cut] (L : Site) (book : ForcingSeedRate)
      (base : MixedStageRates) (τ : ℝ) (grade depth : ℕ) (U V Z : Weight) (i : Fin 3)
      (cover : MixedPrimaryCover L U)
      (stage : MixedStageInput (Cut := Cut) (q := q) j β u L rates (book.stageRates base τ)
        grade depth U V Z i cover), N ≤ grade+3+depth → ∀ a : Fin stage.count,
      let «D» := stage.words a
      ∀ met : X → S ≃L[ℝ] StrongDual ℝ S,
      let ell : Pos := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
      ForcingJet N ell «D».domain «D».samples (fun x ↦ metricKernelProjection (met x) («D».B x)) projectionFee →
      «D».VaryingProjectedSourcePrice met L book τ i N fee := by
  let re : ℝ →L[ℝ] ℂ := (1/2 : ℂ) • Complex.ofRealCLM
  let im : ℝ →L[ℝ] ℂ := (Complex.I/2) • Complex.ofRealCLM
  let fee : ℝ≥0 := (‖re‖₊+‖im‖₊)*(2:ℝ≥0)^N*projectionFee.toNNReal
  have feeEq : (fee:ℝ) = (‖re‖+‖im‖)*(2:ℝ)^N*projectionFee := by
    simp [fee,Real.coe_toNNReal _ hfee]
  refine ⟨fee,?_⟩
  intro Cut _ L book base τ grade depth U V Z i cover stage reserve a «D» met wordWidth projection
  intro v ell test source rate
  let raw := MixedIntegerWord.Raw.forcingOrder (stage.geometry a) reserve
  let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S v
  have evBound : ‖ev‖ ≤ ‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro A
    exact (A.le_opNorm v).trans_eq (mul_comm _ _)
  have jp : ForcingJet N ell «D».domain «D».samples test (‖v‖*projectionFee) :=
    (ForcingJet.linear raw.openDomain raw.sample ev projection).increase
      (mul_le_mul_of_nonneg_right evBound hfee)
  have tested := integerReturnInput_tested_source_jets «D».domain «D».samples «D».outerBody raw.openDomain
    raw.sample raw.compact.isClosed raw.sampledBody ell ell N «D».seed raw.seed_pos.le «D».forcing raw.input
    test test re im (‖v‖*projectionFee) (‖v‖*projectionFee) jp jp
  have same : integerReturnTestedSource «D».domain «D».forcing test test re im = source := by
    funext x
    by_cases hx : x ∈ «D».domain
    · simp only [integerReturnTestedSource,source,Set.indicator_of_mem hx,re,im,
        ContinuousLinearMap.smul_apply,smul_eq_mul]
      let p : ℂ := «D».forcing.1 x (test x)
      let q' : ℂ := «D».forcing.2 x (test x)
      change (1/2 : ℂ)*p+(Complex.I/2)*q' = (p+Complex.I*q')/2
      ring
    · simp [integerReturnTestedSource,source,hx]
  obtain ⟨smooth,support,width,_⟩ := tested
  rw [same] at smooth support width
  have old : book.positiveRate.Pays L.amplitude L.δ τ i.val «D».seed := by
    refine ⟨raw.seed_pos.le,?_⟩
    simpa only [ForcingSeedRate.value,ForcingSeedRate.stageRates,ForcingSeedRate.positiveRate,neg_mul]
      using stage.seedBound a
  have measured : ‖re‖*((2:ℝ)^N*«D».seed*(‖v‖*projectionFee)) +
      ‖im‖*((2:ℝ)^N*«D».seed*(‖v‖*projectionFee)) = ‖v‖*((fee:ℝ)*«D».seed) := by
    rw [feeEq]
    ring
  refine ⟨smooth,support,?_⟩
  intro k hk z hz
  have bound : (ell:ℝ)^k*‖iteratedFDeriv ℝ k source z‖ ≤ ‖v‖*((fee:ℝ)*«D».seed) := by
    simpa only [div_self ell.property.ne',one_pow,one_mul,measured] using width k hk z hz
  constructor
  · intro d
    calc
      _ = ((d:ℝ)/(ell:ℝ))^k*((ell:ℝ)^k*‖iteratedFDeriv ℝ k source z‖) := by
        rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ell.property.ne')]
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (pow_nonneg (div_nonneg d.property.le ell.property.le) _)
  · intro unit
    exact ForcingSeedRate.Pays.chart L.positive (Real.rpow_pos_of_pos L.positive _) old fee
      (mul_nonneg (pow_nonneg ell.property.le _) (norm_nonneg _))
      (bound.trans (mul_le_of_le_one_left (mul_nonneg fee.2 raw.seed_pos.le) unit))

/-- Buy the physical projected-source rate before choosing the cuts, site, word,
or stress metric field. The selected word pays its own row derivatives and right
inverse. The metric jet uses that same word's width and samples. -/
theorem exists_prepaid_varying_projected_source_price
    (rates : MixedInverseRates) (Mmetric c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ fee : ℝ≥0, ∀ (Cut : Type*) [DecidableEq Cut] (L : Site) (book : ForcingSeedRate)
      (base : MixedStageRates) (τ : ℝ) (grade depth : ℕ) (U V Z : Weight) (i : Fin 3)
      (cover : MixedPrimaryCover L U)
      (stage : MixedStageInput (Cut := Cut) (q := q) j β u L rates (book.stageRates base τ)
        grade depth U V Z i cover), N ≤ grade+3+depth → ∀ a : Fin stage.count,
      let «D» := stage.words a
      ∀ met : X → S ≃L[ℝ] StrongDual ℝ S,
      let ell : Pos := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
      (∀ x ∈ «D».domain, ∀ v : S, v ≠ 0 → 0 < met x v v) →
      (∀ x ∈ «D».samples, ∀ v : S, c * ‖v‖^2 ≤ met x v v) →
      ForcingJet N ell «D».domain «D».samples (fun x ↦ (met x).toContinuousLinearMap) Mmetric →
      «D».VaryingProjectedSourcePrice met L book τ i N fee := by
  let Mrow := ‖Coefficients.ReachedShape.assembleShapeRows q j‖*(rates.shapeJet : ℝ)
  obtain ⟨projectionFee,hfee,projection⟩ := exists_varying_metricKernelProjection_field_jet_price
    (S := S) (W := E q) (n := n) rates.rightInverse Mrow Mmetric c hc N
  obtain ⟨fee,pay⟩ := exists_prepaid_source_price_of_projected_jet
    (κ := κ) («ι» := «ι») (q := q) (M := M) j β u rates N projectionFee hfee
  refine ⟨fee,?_⟩
  intro Cut _ L book base τ grade depth U V Z i cover stage reserve a «D» met ell positive coercive metric
  let raw := MixedIntegerWord.Raw.forcingOrder (stage.geometry a) reserve
  obtain ⟨smooth,inner⟩ := MixedIntegerWord.Raw.positive_row_jets raw rates.shapeJet.2
  apply pay Cut L book base τ grade depth U V Z i cover stage reserve a met
  refine projection ell «D».domain «D».samples met «D».B raw.openDomain raw.sample positive raw.surj smooth inner
    ?_ coercive metric
  intro x hx
  refine ⟨metricRowRightInverse («D».H x) («D».B x),?_,raw.inverseValue x hx⟩
  apply ContinuousLinearMap.ext
  intro v
  exact metricRowRightInverse_rightInverse («D».H x) (raw.positive x (raw.sample hx)) («D».B x)
    (raw.surj x (raw.sample hx)) v

/-- The price precedes the finite truncation that determines the cut type. -/
theorem exists_prepaid_projected_source_price_before_cuts {Index : Type*} (cuts : Index → Type*)
    [∀ s, DecidableEq (cuts s)] (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v : S, v ≠ 0 → 0 < met v v) (rates : MixedInverseRates) (N : ℕ) :
    ∃ fee : ℝ≥0, ∀ (s : Index) (L : Site) (book : ForcingSeedRate) (base : MixedStageRates) (τ : ℝ)
      (grade depth : ℕ) (U V Z : Weight) (i : Fin 3) (cover : MixedPrimaryCover L U)
      (stage : MixedStageInput (Cut := cuts s) (q := q) j β u L rates (book.stageRates base τ)
        grade depth U V Z i cover), N ≤ grade+3+depth → ∀ a : Fin stage.count,
        (stage.words a).ProjectedSourcePrice met L book τ i N fee := by
  obtain ⟨projectionFee,hfee,projection⟩ := exists_raw_metricKernelProjection_jet_price
    (κ := κ) («ι» := «ι») (q := q) (M := M) j β u met positive rates N
  obtain ⟨fee,pay⟩ := exists_prepaid_source_price_of_projected_jet
    (κ := κ) («ι» := «ι») (q := q) (M := M) j β u rates N projectionFee hfee
  refine ⟨fee,?_⟩
  intro s L book base τ grade depth U V Z i cover stage reserve a
  let «D» := stage.words a
  exact pay (cuts s) L book base τ grade depth U V Z i cover stage reserve a (fun _ ↦ met)
    (projection «D» (L.chart «D».source) L.G L.slope L.amplitude L.positive
      (MixedIntegerWord.Raw.forcingOrder (stage.geometry a) reserve))

/-- Specialize the purchased tariff to one selected stage. -/
theorem exists_prepaid_stage_projected_source_price {Cut : Type*} [DecidableEq Cut]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (rates : MixedInverseRates) (N : ℕ) :
    ∃ fee : ℝ≥0, ∀ (L : Site) (book : ForcingSeedRate) (base : MixedStageRates) (τ : ℝ)
      (grade depth : ℕ) (U V Z : Weight) (i : Fin 3) (cover : MixedPrimaryCover L U)
      (stage : MixedStageInput (Cut := Cut) (q := q) j β u L rates (book.stageRates base τ)
        grade depth U V Z i cover), N ≤ grade+3+depth → ∀ a : Fin stage.count,
        (stage.words a).ProjectedSourcePrice met L book τ i N fee := by
  obtain ⟨fee,pay⟩ := exists_prepaid_projected_source_price_before_cuts
    (κ := κ) («ι» := «ι») (q := q) (M := M) j β u (fun _ : Unit ↦ Cut) met positive rates N
  exact ⟨fee,pay ()⟩

/-- The original chart metrics and the compact subsets on which their
sampled derivatives and quadratic lower bounds are measured. -/
structure CompactSourceMetricMenu (H S : Type*) (n : ℕ)
    [NormedAddCommGroup S] [NormedSpace ℝ S] where
  domain : H → Set (E n)
  samples : H → Set (E n)
  openDomain : ∀ h, IsOpen (domain h)
  compact : ∀ h, IsCompact (samples h)
  inside : ∀ h, samples h ⊆ domain h
  metric : H → E n → S ≃L[ℝ] StrongDual ℝ S
  smooth : ∀ h, ContDiffOn ℝ ∞ (fun x ↦ (metric h x).toContinuousLinearMap) (domain h)
  positive : ∀ h x, x ∈ domain h → ∀ v : S, v ≠ 0 → 0 < metric h x v v

/-- A word may use any menu chart that agrees with its chosen metric on
the original solving domain and contains the rescaled samples. -/
def CompactSourceMetricMenu.PricesWord {H : Type*} (models : CompactSourceMetricMenu H S n)
    («D» : MixedIntegerWord κ «ι» S F n q) (L : Site) (book : ForcingSeedRate)
    (τ : ℝ) (i : Fin 3) (N : ℕ) (fee : ℝ≥0) : Prop :=
  let ell := Real.sqrt (L.amplitude^«D».exponent)
  ∀ (h : H) (center : X) (zoom : Pos) (chosen : X → S ≃L[ℝ] StrongDual ℝ S),
    ell*(zoom:ℝ) ≤ 1 →
    MapsTo (fun x ↦ center+(zoom:ℝ) • x) «D».domain (models.domain h) →
    MapsTo (fun x ↦ center+(zoom:ℝ) • x) «D».samples (models.samples h) →
    EqOn (fun x ↦ (chosen x).toContinuousLinearMap)
      (fun x ↦ (models.metric h (center+(zoom:ℝ) • x)).toContinuousLinearMap) «D».domain →
    «D».VaryingProjectedSourcePrice chosen L book τ i N fee

section OriginalStressMenu

open CriticalEmbedding.Phase1 GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance menuStressRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance menuStressSquareNorm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

private local instance menuStressFiberNorm (x : M) :
    NormedAddCommGroup ((stressBundleCore 𝓘(ℝ,E n) M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (E n)))

private local instance menuStressFiberSpace (x : M) :
    NormedSpace ℝ ((stressBundleCore 𝓘(ℝ,E n) M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (E n)))

/-- Use the prescribed stress form in the original tangent chart containing each
buffered chart. The anchor and its material coordinates are fixed for the
entire chart. The stored cutoff fixes its compact sample set before rescaling. -/
def BufferedScalarAtlas.prescribedStressMetricMenu (A : BufferedScalarAtlas «ι» n M)
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (material : «ι» → S ≃ₗ[ℝ] SymmetricSquare X) (anchor : «ι» → M)
    (parent : ∀ i, (A.chart i).source ⊆ (chartAt X (anchor i)).source) :
    {models : CompactSourceMetricMenu «ι» S n //
      models.domain = (fun i ↦ (A.chart i).target) ∧
      models.samples = (fun i ↦ tsupport (A.cutoff i)) ∧
      ∀ i y, y ∈ (A.chart i).target → ∀ u v : S,
        let x := (A.chart i).symm y
        let tr := trivializationAt (SymmetricSquare X) (stressBundleCore IM M).Fiber (anchor i)
        models.metric i y u v = stressMetricForm g x
          (tr.symmL ℝ x (material i u)) (tr.symmL ℝ x (material i v))} := by
  classical
  letI : (stressBundleCore IM M).IsContMDiff IM ∞ := stressBundleCore_isContMDiff IM M
  let tr (i : «ι») := trivializationAt (SymmetricSquare X) (stressBundleCore IM M).Fiber (anchor i)
  let foot (i : «ι») (y : X) := (A.chart i).symm y
  have base (i : «ι») {y : X} (hy : y ∈ (A.chart i).target) : foot i y ∈ (tr i).baseSet := by
    change (A.chart i).symm y ∈ (chartAt X (anchor i)).source
    exact parent i ((A.chart i).map_target hy)
  let frame (i : «ι») (x : M) (hx : x ∈ (tr i).baseSet) :=
    (material i).toContinuousLinearEquiv.trans ((tr i).continuousLinearEquivAt ℝ x hx).symm
  let atX (i : «ι») (x : M) (hx : x ∈ (tr i).baseSet) : S ≃L[ℝ] StrongDual ℝ S :=
    ((frame i x hx).trans (stressMetricFlat g x)).trans
      ((frame i x hx).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  let met (i : «ι») (y : X) := if hx : foot i y ∈ (tr i).baseSet then atX i (foot i y) hx
    else atX i (anchor i) (mem_baseSet_trivializationAt _ _ _)
  have read (i : «ι») (y : X) (hy : y ∈ (A.chart i).target) (u v : S) :
      met i y u v = stressMetricForm g (foot i y)
        ((tr i).symmL ℝ (foot i y) (material i u)) ((tr i).symmL ℝ (foot i y) (material i v)) := by
    rw [show met i y = atX i (foot i y) (base i hy) from dif_pos (base i hy),
      (tr i).symmL_apply (base i hy), (tr i).symmL_apply (base i hy)]
    <;> rfl
  have smooth (i : «ι») : ContDiffOn ℝ ∞ (fun y ↦ (met i y).toContinuousLinearMap)
      (A.chart i).target := by
    intro y hy
    apply contDiffWithinAt_clm_apply.mpr
    intro u
    apply contDiffWithinAt_clm_apply.mpr
    intro v
    let sec (a : S) (x : M) := (tr i).symmL ℝ x (material i a)
    have sectionAt (a : S) : ContMDiffAt IM ((IM).prod 𝓘(ℝ,SymmetricSquare X)) ∞
        (fun x ↦ TotalSpace.mk' (SymmetricSquare X) x (sec a x)) (foot i y) :=
      contMDiffAt_inverse_frame_vector (IB := IM) (tr i) (base i hy) (material i a)
    have reg : ContMDiffAt IM ((IM).prod 𝓘(ℝ)) ∞
        (fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x
          (stressMetricCLM g x (sec u x) (sec v x))) (foot i y) :=
      ((contMDiff_stressMetricCLM g).contMDiffAt (x := foot i y)).clm_bundle_apply₂
        (sectionAt u) (sectionAt v)
    have scalar : ContMDiffAt IM 𝓘(ℝ) ∞
        (fun x ↦ stressMetricForm g x (sec u x) (sec v x)) (foot i y) :=
      (contMDiffAt_totalSpace.mp reg).2
    apply ContDiffAt.contDiffWithinAt
    apply ((scalar.comp y (contMDiffAt_symm_of_mem_maximalAtlas (A.smoothChart i) hy)).contDiffAt).congr_of_eventuallyEq
    filter_upwards [(A.chart i).open_target.mem_nhds hy] with y' hy'
    exact read i y' hy' u v
  have positive (i : «ι») (y : X) (hy : y ∈ (A.chart i).target) (u : S) (hu : u ≠ 0) :
      0 < met i y u u := by
    rw [show met i y = atX i (foot i y) (base i hy) from dif_pos (base i hy)]
    exact stressMetricForm_pos g _ _ ((frame i (foot i y) (base i hy)).map_ne_zero_iff.mpr hu)
  exact ⟨⟨fun i ↦ (A.chart i).target,fun i ↦ tsupport (A.cutoff i),
    fun i ↦ (A.chart i).open_target,A.compactCutoff,A.supportCutoff,met,smooth,positive⟩,
    rfl,rfl,read⟩

/-- Specialize the same purchased word to the physical stress form. Its scalar
read in the original chart identifies the moving metric on the solving domain. -/
theorem MixedIntegerWord.purchased_prescribed_stress_source_price
    («D» : MixedIntegerWord κ «ι» S F n q) (L : Site) (book : ForcingSeedRate)
    (τ : ℝ) (i : Fin 3) (N : ℕ) (fees : CompactSourceMetricMenu «ι» S n → ℝ≥0)
    (paid : ∀ models : CompactSourceMetricMenu «ι» S n, models.PricesWord «D» L book τ i N (fees models))
    (A : BufferedScalarAtlas «ι» n M)
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (material : «ι» → S ≃ₗ[ℝ] SymmetricSquare X) (anchor : «ι» → M)
    (parent : ∀ h, (A.chart h).source ⊆ (chartAt X (anchor h)).source)
    (h : «ι») (center : X) (zoom : Pos) (chosen : X → S ≃L[ℝ] StrongDual ℝ S)
    (scale : Real.sqrt (L.amplitude^«D».exponent)*(zoom:ℝ) ≤ 1)
    (domain : MapsTo (fun x ↦ center+(zoom:ℝ) • x) «D».domain (A.chart h).target)
    (samples : MapsTo (fun x ↦ center+(zoom:ℝ) • x) «D».samples (tsupport (A.cutoff h)))
    (read : ∀ x ∈ «D».domain, ∀ u v : S,
      let z := (A.chart h).symm (center+(zoom:ℝ) • x)
      let tr := trivializationAt (SymmetricSquare X) (stressBundleCore IM M).Fiber (anchor h)
      chosen x u v = stressMetricForm g z (tr.symmL ℝ z (material h u)) (tr.symmL ℝ z (material h v))) :
    «D».VaryingProjectedSourcePrice chosen L book τ i N
      (fees (BufferedScalarAtlas.prescribedStressMetricMenu A g material anchor parent).1) := by
  let source := BufferedScalarAtlas.prescribedStressMetricMenu A g material anchor parent
  apply paid source.1 h center zoom chosen scale
  · simpa only [source.2.1] using domain
  · simpa only [source.2.2.1] using samples
  · intro x hx
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact (read x hx u v).trans (source.2.2.2 h _ (domain hx) u v).symm

end OriginalStressMenu

universe uMetricCut

/-- The three menu fees are fixed before the cut type, physical site, or word.
The atlas index fixes the universe of its finite grid cuts. -/
theorem exists_compact_menu_stage_source_prices {ι₀ : Type uMetricCut} [Fintype ι₀] [DecidableEq ι₀]
    {H : Type*} [Fintype H]
    (models : CompactSourceMetricMenu H S n) (rates : Fin 3 → MixedInverseRates) (N : ℕ) :
    ∃ fees : Fin 3 → ℝ≥0, ∀ (i : Fin 3) (Cut : Type uMetricCut) [DecidableEq Cut]
      (L : MixedPhysicalSite κ ι₀ n M) (book : ForcingSeedRate) (base : MixedStageRates) (τ : ℝ)
      (grade depth : ℕ) (U V Z : Weight) (cover : MixedPrimaryCover L U)
      (stage : MixedStageInput (Cut := Cut) (q := q) j β u L (rates i) (book.stageRates base τ)
        grade depth U V Z i cover), N ≤ grade+3+depth → ∀ a : Fin stage.count,
      models.PricesWord (stage.words a) L book τ i N (fees i) := by
  obtain ⟨Mmetric,_,c,hc,metric⟩ := exists_compact_metric_menu_pullback_price
    N models.domain models.samples models.openDomain models.compact models.inside
    models.metric models.smooth models.positive
  choose fees pay using fun i : Fin 3 ↦ exists_prepaid_varying_projected_source_price
    (κ := κ) («ι» := ι₀) (q := q) (M := M) j β u (rates i) Mmetric c hc N
  refine ⟨fees,?_⟩
  intro i Cut _ L book base τ grade depth U V Z cover stage reserve a
  let «D» := stage.words a
  let ell : Pos := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
  intro h center zoom chosen scale maps samples same
  let raw := MixedIntegerWord.Raw.forcingOrder (stage.geometry a) reserve
  obtain ⟨jet,pos,floor⟩ := metric h center zoom ell «D».domain «D».samples chosen scale
    raw.openDomain raw.sample maps samples same
  exact pay i Cut L book base τ grade depth U V Z i cover stage reserve a chosen pos floor jet

/-- Apply the prepaid compact menu on the selected word's own atlas chart.
The raw chart domain, the stage band and the physical mask support supply the
three pullback bounds. The metric is evaluated on the original chart point. -/
theorem MixedStageInput.purchased_grid_metric_source_price
    {ι₀ : Type uMetricCut} [Fintype ι₀] [DecidableEq ι₀] (L : MixedPhysicalSite κ ι₀ n M)
    (menu : {models : CompactSourceMetricMenu ι₀ S n //
      models.domain = (fun h ↦ (L.atlas.chart h).target) ∧
      models.samples = (fun h ↦ tsupport (L.atlas.cutoff h))})
    (rates : Fin 3 → MixedInverseRates) (N : ℕ) {Cut : Type uMetricCut} [DecidableEq Cut]
    (book : ForcingSeedRate) (base : MixedStageRates) (τ : ℝ) (grade depth : ℕ)
    (U V Z : Weight) (i : Fin 3) (cover : MixedPrimaryCover L U)
    (stage : MixedStageInput (Cut := Cut) (q := q) j β u L (rates i) (book.stageRates base τ)
      grade depth U V Z i cover) (reserve : N ≤ grade+3+depth) (a : Fin stage.count)
    (o : ι₀ → X) (b : Pos) (m : Fin n → ℤ)
    (inCell : (stage.words a).samples ⊆ physicalGridSourceBody L.atlas L.center L.scale o b
      (stage.words a).source m) :
    let «D» := stage.words a
    let fees := (exists_compact_menu_stage_source_prices (κ := κ) (ι₀ := ι₀) (q := q) (M := M)
      j β u menu.1 rates N).choose
    «D».VaryingProjectedSourcePrice
      (fun x ↦ menu.1.metric «D».source (L.center «D».source+(L.scale : ℝ) • x)) L book τ i N (fees i) := by
  intro «D» fees
  have prepaidWord := (exists_compact_menu_stage_source_prices (κ := κ) (ι₀ := ι₀) (q := q) (M := M)
    j β u menu.1 rates N).choose_spec i Cut L book base τ grade depth U V Z cover stage reserve a
  apply prepaidWord «D».source (L.center «D».source) L.scale
    (fun x ↦ menu.1.metric «D».source (L.center «D».source+(L.scale : ℝ) • x))
  · have width : Real.sqrt (L.amplitude^«D».exponent) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (stage.band a).2.1
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) L.smallScale).trans width
  · rw [menu.2.1]
    exact fun x hx ↦ (stage.geometry a).inChart hx
  · rw [menu.2.2]
    intro x hx
    have seen := (physicalGridSourceBody_spec L.atlas L.center L.scale o b «D».source m L.smallScale).2.1
      (inCell hx)
    change x ∈ tsupport (nativeOuterCutoff (L.atlas.cutoff «D».source) (L.center «D».source) L.scale) at seen
    rw [nativeOuterCutoff_tsupport] at seen
    exact seen
  · intro x hx
    rfl

section PurchasedGridMetric

variable (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
  (r m : ℕ) (o : «ι» → X) (b : Pos) (box : Finset (Fin n → ℤ))
local notation "Lᵣ" => site.withMaterialPhases phase wave
local notation "winᵣ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "paramᵣ" => pricedGridParameters (κ := κ) (q := q) j β u site.atlas winᵣ r m kernelRates₀ cost
local notation "depthᵣ" => nativeGridFeedbackDepth n r
local notation "atlasᵣ" => cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "countᵣ" => nativeGridCountRate «ι» n
local notation "bookᵣ" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β u m depthᵣ buffered atlasᵣ countᵣ
local notation "ratesᵣ" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M)
  j β u r m depthᵣ buffered atlasᵣ countᵣ paramᵣ
local notation "cutsᵣ" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))

/-- Each of the three primitive suppliers has already paid for its word on
the physical grid cell. The receipt identifies precisely the samples on which
the menu tariff for its chart applies. -/
theorem CommonGridMaterialData.purchased_row_grid_metric_source_price
    (menu : {models : CompactSourceMetricMenu «ι» S n //
      models.domain = (fun h ↦ (site.atlas.chart h).target) ∧
      models.samples = (fun h ↦ tsupport (site.atlas.cutoff h))})
    (U V Z : Weight) (i : Fin 3) (cover : MixedPrimaryCover Lᵣ U)
    (data : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (stage : MixedStageInput (Cut := cutsᵣ) (q := q) j β u Lᵣ (buffered i) (ratesᵣ i)
      (quarticFeedbackBase m depthᵣ i) depthᵣ U V Z i cover)
    (a : Fin stage.count) (located : (stage.words a).source = (stage.cut a).val.1)
    (purchased : data.PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i
      (stage.cut a) (stage.words a).label (stage.words a).B (stage.words a).samples (stage.words a).H)
    (N : ℕ) (reserve : N ≤ quarticFeedbackSourceOrder m depthᵣ i) :
    let «D» := stage.words a
    let fees := (exists_compact_menu_stage_source_prices (κ := κ) (ι₀ := «ι») (q := q) (M := M)
      j β u menu.1 buffered N).choose
    «D».VaryingProjectedSourcePrice
      (fun x ↦ menu.1.metric «D».source (site.center «D».source+(site.scale:ℝ) • x)) Lᵣ
      ((bookᵣ).1 i) ((paramᵣ).β+(paramᵣ).η) i N (fees i) := by
  obtain ⟨_,_,original,receipt,_,samples,_⟩ := purchased
  have subset := (samples.trans receipt.samples).le
  rw [← located] at subset
  exact MixedStageInput.purchased_grid_metric_source_price j β u Lᵣ menu buffered N ((bookᵣ).1 i)
    (prepaidGridBase r atlasᵣ countᵣ i) ((paramᵣ).β+(paramᵣ).η) (quarticFeedbackBase m depthᵣ i)
    depthᵣ U V Z i cover stage reserve a _ _ (stage.cut a).val.2 subset



end PurchasedGridMetric

end ProjectedTests
end MaterialShapeBounds
end HermiteSource

section ReservedMaterialQuartic

open Endpoint.PrimaryGaussianTransport Correction.IntegerCarriers

variable {Θ Vₘ : Type*} [MeasurableSpace Θ] [NormedAddCommGroup Vₘ] [InnerProductSpace ℝ Vₘ]
  [FiniteDimensional ℝ Vₘ] {μ : Measure Θ} {φ : Θ → Vₘ} {N : ℕ}
local notation "Key" => (ℕ ⊕ ℕ)
variable {Index Param : Type*} [Fintype Index] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  (menu : PrimaryChirpedMenu Index Param n) (site : MixedPhysicalSite Key «ι» n M) (origin : Θ → «ι»)
  (center : Θ → (E n)) (ξ : Θ → StrongDual ℝ (E n)) (spatial : Θ → Pos)
  (target : ∀ θ, primaryCutoffBody menu.cutoff (center θ) (spatial θ) ⊆ (site.chart (origin θ)).target)
  (windows : ∀ θ, (site.chart (origin θ)).symm '' primaryCutoffBody menu.cutoff (center θ) (spatial θ) ⊆ site.window (origin θ))
  (coordinate : Θ → Param) (factor : Θ → ℝ) (rule : PositiveMomentRule μ φ N)
  (other : Key → M → ℝ) (oldWave : Key → ℝ)
local notation "materialₘ" => (fun θ ↦ menu.material site (origin θ) (center θ) (ξ θ) (spatial θ)
  (target θ) (windows θ) (coordinate θ) (factor θ))
local notation "φₘ" => fixedGaussianMaterial_phases site materialₘ rule other
local notation "λₘ" => fixedGaussianMaterial_waves site materialₘ rule oldWave
local notation "Lₘ" => site.withMaterialPhases φₘ λₘ
local notation "wₘ" => (fun t : Fin N ↦ ((spatial (rule.node t)):ℝ)^2)
local notation "cellsₘ" => (fixedLabelCells N)
local notation "marksₘ" => ((FixedGaussianMaterial.family materialₘ).select rule.node)
local notation "winₘ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
variable (freq : ℝ≥0)
local notation "dₘ" => nativeGridFeedbackDepth n r

/-- The same purchased three stages carry their fixed-metric receipts and a
tariff for each original compact metric menu. Evaluating the menu tariff
precedes the grid and stage choices. Each word then admits every affine chart
identification with that menu on its actual solving domain. -/
theorem PhysicalIterationStandard.exists_common_material_quartic_with_metric_menu_source_prices {H : Type*} [Fintype H]
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (hR : 1 ≤ R) (outOrder : ℕ)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (x : Fin N → ℝ) (radius : ∀ t, (spatial (rule.node t):ℝ) = Real.sqrt (site.amplitude^(x t)))
    (membership : ∀ t, coordinate (rule.node t) ∈ menu.parameters)
    (sizes : ∀ t, (spatial (rule.node t):ℝ) ∈ menu.kernelWidth)
    (factors : ∀ t, |factor (rule.node t)| ≤ 1) (frequency : ∀ t, ‖ξ (rule.node t)‖ ≤ freq) :
    ∃ K demand : ℕ, ∃ C : ℝ, ∃ fees : Fin 3 → ℝ≥0, 0 ≤ C ∧
      let menuFees := fun models : CompactSourceMetricMenu H S n ↦
        (exists_compact_menu_stage_source_prices (κ := Key) (ι₀ := «ι») (q := q) (M := M)
          j β u models buffered demand).choose
      let top := max m demand
      let order := quarticFeedbackOrder top dₘ
      let cutFee := menu.cutoffPrice (order+1)
      let shapeFee := menu.gaussianSumPrice (order+1)
      let bills := cost.withFixedMomentGaussian site.atlas winₘ r top N cutFee shapeFee freq
      let atlasFees := bills.physicalAtlasPrices site.atlas site.window site.closed site.inside r top
      let params := pricedGridParameters (κ := Key) (q := q) j β u site.atlas winₘ r top kernelRates₀ bills
      let rates := prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M)
        j β u r top dₘ buffered atlasFees (nativeGridCountRate «ι» n) params
      ∀ (K₀ E₀ : ℝ) (primary : SampledPrimaryCosts cellsₘ rule.indexMass id marksₘ wₘ Lₘ top dₘ K₀ E₀),
      let U := (primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected
      let cover := fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary
      site.amplitude ≤ commonMaterialGridCap (κ := Key) (q := q) j β u inverse kernel bills site.atlas winₘ r top →
      site.exponent = blockExponent r+2*params.β →
      (∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*params.β) →
      ∀ block : TransferBlock,
      let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas winₘ top dₘ buffered rates N K₀ E₀
      (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
      ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε params.detLoss
        (commonMaterialMeshFraction j β u inverse kernel bills site.atlas) ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) Lₘ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder top dₘ i) (site.amplitude^params.detLoss) (bills.det i) stencil) ∧
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      let stage := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) ↦
        MixedStageInput (Cut := Cuts) (q := q) j β u Lₘ (buffered i) (rates i) (quarticFeedbackBase top dₘ i) dₘ U V Z i cover
      let paid := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) (s : stage i V Z) ↦
        ∀ a, let W := s.words a; let cut := (s.cut a).val
          W.source = cut.1 ∧ W.outerBody = physicalGridSourceBody site.atlas site.center site.scale o b cut.1 cut.2 ∧
          0 < W.seed ∧ IntegerReturnInput W.domain W.samples W.outerBody (Real.sqrt (site.amplitude^W.exponent))
            demand W.seed W.forcing ∧
          W.seed ≤ ((rates i).seed:ℝ)*site.amplitude^(-(rates i).seedLoss)*(Lₘ).δ^(-3*(i.val:ℝ)/2) ∧
          W.RestoredGridHermiteJets T R outOrder K demand C Lₘ o b cut.2 ∧
          W.RestoredFixedGridHermiteJets T R outOrder K demand C Lₘ o b cut.2 ∧
          W.ProjectedSourcePrice met Lₘ
            ((prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M) j β u top dₘ buffered
              atlasFees (nativeGridCountRate «ι» n)).1 i) (params.β+params.η) i demand (fees i) ∧
          ∀ models : CompactSourceMetricMenu H S n, models.PricesWord W Lₘ
            ((prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M) j β u top dₘ buffered
              atlasFees (nativeGridCountRate «ι» n)).1 i) (params.β+params.η) i demand (menuFees models i)
      let result : Prop := ∃ s : stage 0 U U, MaterialGridReturn j β u site φₘ λₘ r top kernelRates₀ bills box U cover s ∧
        ∃ t : stage 1 (s.output j β u) U, MaterialGridReturn j β u site φₘ λₘ r top kernelRates₀ bills box U cover t ∧
        ∃ v : stage 2 (s.output j β u) (t.output j β u), MaterialGridReturn j β u site φₘ λₘ r top kernelRates₀ bills box U cover v ∧
          paid 0 U U s ∧ paid 1 (s.output j β u) U t ∧ paid 2 (s.output j β u) (t.output j β u) v ∧
          let pack := QuarticPacketFamily.ofWeights ![U.weight,(s.output j β u).weight,(t.output j β u).weight,(v.output j β u).weight]
          pack.field 0 = (rule.weightField (FixedGaussianMaterial.family materialₘ) wₘ).field ∧ pack.mean 2 = 0 ∧
          ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference
            ((Lₘ).chart a) z block m (Real.sqrt site.amplitude) (Lₘ).σ site.amplitude (Lₘ).δ)
      (CommonGridFourthSourceStages (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover → result) ∧
      (CommonGridPrimitiveStages (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover → result) := by
  let menuPay := fun (order : ℕ) (models : CompactSourceMetricMenu H S n) ↦
    (exists_compact_menu_stage_source_prices (κ := Key) (ι₀ := «ι») (q := q) (M := M)
      j β u models buffered order).choose_spec
  obtain ⟨K,demand,C,hC,restore⟩ := exists_material_grid_return_restored_jets
    (κ := Key) («ι» := «ι») (q := q) (M := M) j β u T R hR outOrder
  let cuts := fun box : Finset (Fin n → ℤ) ↦ ↥(Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
  letI cutEq : ∀ box, DecidableEq (cuts box) := fun box ↦
    inferInstanceAs (DecidableEq ↥(Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))))
  choose fees pay using fun i : Fin 3 ↦ exists_prepaid_projected_source_price_before_cuts
    (κ := Key) («ι» := «ι») (q := q) (M := M) j β u cuts met positive (buffered i) demand
  refine ⟨K,demand,C,fees,hC,?_⟩
  intro menuFees top order cutFee shapeFee bills atlasFees params rates K₀ E₀ primary U cover cap width bands block total budget
  have bound := commonMaterialGridCap_spec (κ := Key) (q := q) j β u inverse kernel bills site.atlas winₘ r top
  have fourth := commonMaterialGridCap_fourth_price (κ := Key) (q := q)
    j β u inverse kernel bills site.atlas winₘ r top site.positive cap
  obtain ⟨b,equal,small,fit,chooseBox⟩ := std.exists_common_material_grid j β u inverse kernel bills Lₘ top same exp cap
  refine ⟨b,equal,?_⟩
  intro o
  obtain ⟨box,stencil,purchase⟩ := chooseBox o
  refine ⟨box,stencil,(physicalGridPartition_spec site.atlas site.center site.scale o b box stencil).2.2.1,purchase,?_⟩
  intro Cuts stage paid result
  have build (V Z : MixedPhysicalWeight Key n M) (i : Fin 3)
      (data : CommonGridMaterialData (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover V Z i) :=
    data.install j β u inverse kernel bills site φₘ λₘ r top o b box U cover V Z i stencil (purchase i)
  have words (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) (s : stage i V Z)
      (geometry : ∀ a, (s.words a).source = (s.cut a).val.1 ∧ (s.words a).outerBody =
        physicalGridSourceBody site.atlas site.center site.scale o b (s.cut a).val.1 (s.cut a).val.2)
      (seeds : ∀ a, let W := s.words a; 0 < W.seed ∧
        IntegerReturnInput W.domain W.samples W.outerBody (Real.sqrt (site.amplitude^W.exponent)) demand W.seed W.forcing ∧
        W.seed ≤ ((rates i).seed:ℝ)*site.amplitude^(-(rates i).seedLoss)*(Lₘ).δ^(-3*(i.val:ℝ)/2)) : paid i V Z s := by
    intro a W cut
    refine ⟨(geometry a).1,(geometry a).2,(seeds a).1,(seeds a).2.1,(seeds a).2.2,?_⟩
    have reserved : demand ≤ quarticFeedbackSourceOrder top dₘ i := by
      have low : demand ≤ top := Nat.le_max_right m demand
      have grade := quarticFeedbackBase_ge top dₘ i
      unfold quarticFeedbackSourceOrder
      omega
    let rawWord := MixedIntegerWord.Raw.forcingOrder (s.geometry a) reserved
    refine ⟨?_,?_,?_⟩
    · delta MixedIntegerWord.RestoredGridHermiteJets
      intro ell shift ξ' B' e hm he hei c d p' q' Lre Lim P Q jp jq radius' price'
      let f := integerReturnInput_rescaledSchwartz rawWord.openDomain rawWord.sample rawWord.compact rawWord.sampledBody
        rawWord.seed_pos.le rawWord.input Lre Lim jp jq c d
      exact ⟨f.1,f.2,restore shift ξ' B' e hm he hei Lₘ U V Z cover i top dₘ (buffered i) (rates i)
        box s o b geometry a reserved c d p' q' Lre Lim P Q jp jq⟩
    · delta MixedIntegerWord.RestoredFixedGridHermiteJets
      intro ell shift ξ' B' e hm he hei c d u₀ v₀ Lre Lim radius' price'
      let f := integerReturnInput_fixed_rescaledSchwartz (ell := ell) (N := demand) rawWord.openDomain rawWord.sample rawWord.compact
        rawWord.sampledBody rawWord.seed_pos.le rawWord.input u₀ v₀ Lre Lim c d
      exact ⟨f.1,f.2,restore shift ξ' B' e hm he hei Lₘ U V Z cover i top dₘ (buffered i) (rates i)
        box s o b geometry a reserved c d (fun _ ↦ u₀) (fun _ ↦ v₀) Lre Lim ‖u₀‖ ‖v₀‖
        (ForcingJet.const u₀) (ForcingJet.const v₀)⟩
    · let book := prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M)
        j β u top dₘ buffered atlasFees (nativeGridCountRate «ι» n)
      refine ⟨pay i box Lₘ (book.1 i) (prepaidGridBase r atlasFees (nativeGridCountRate «ι» n) i)
        (params.β+params.η) (quarticFeedbackBase top dₘ i) dₘ U V Z i cover s reserved a,?_⟩
      intro models
      exact menuPay demand models i Cuts Lₘ (book.1 i) (prepaidGridBase r atlasFees (nativeGridCountRate «ι» n) i)
        (params.β+params.η) (quarticFeedbackBase top dₘ i) dₘ U V Z cover s reserved a
  have assemble (data : CommonGridFourthSourceStages (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover) :
      result := by
    obtain ⟨s,hs,t,ht,v,hv,gs,gt,gv,first,zero,ss,st,sv,prices⟩ :=
      exists_fixedMoment_selected_quartic_at_reserved_order_with_geometry (q := q)
        (j := j) (β := β) (basis := u) (r := r) (m := m) (demand := demand)
        (rawRates := kernelRates₀) (o := o) (b := b) (box := box) (base := site) («D» := materialₘ) (rule := rule)
        (other := other) (oldWave := oldWave) (cut₀ := cutFee) (shape₀ := shapeFee) (freq₀ := freq)
        (rawFee := cost) (reserved := primary) stencil small fit width (cap.trans bound.2.2.2)
        carried x radius bands
        (fun t ↦ menu.material_profile site (origin (rule.node t)) (center (rule.node t)) (ξ (rule.node t))
          (spatial (rule.node t)) (target (rule.node t)) (windows (rule.node t)) (order+1)
          (coordinate (rule.node t)) (membership t) (sizes t) (factor (rule.node t)) (factors t))
        frequency (build _ _ _ data.first) data.secondWords (fun s t hs ht zero priced regular ↦
          (data.third s t hs ht zero (fun a z hz ↦ by
            obtain ⟨O,op,hit,inChart,jet⟩ := priced a z hz
            exact ⟨O,op,hit,inChart,jet.increase fourth⟩) regular).map (build _ _ _)) block budget
    exact ⟨s,hs,t,ht,v,hv,words _ _ _ s gs ss,words _ _ _ t gt st,words _ _ _ v gv sv,first,zero,prices⟩
  refine ⟨assemble,fun data ↦ assemble ⟨data.first,?_,fun s t hs ht _ _ _ ↦ data.third s t hs ht⟩⟩
  exact fun s hs ↦ (build _ _ _ (data.second s hs).some).word

/-- Reserve the finite Hermite input order before the physical grid, the
marked primary purchase and the three selected solves. The four weights
pay the requested block order, and all three realized word lists retain
their source and restoration prices on that very mesh. -/
theorem PhysicalIterationStandard.exists_common_material_quartic_with_projected_source_prices
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (hR : 1 ≤ R) (outOrder : ℕ)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (x : Fin N → ℝ) (radius : ∀ t, (spatial (rule.node t):ℝ) = Real.sqrt (site.amplitude^(x t)))
    (membership : ∀ t, coordinate (rule.node t) ∈ menu.parameters)
    (sizes : ∀ t, (spatial (rule.node t):ℝ) ∈ menu.kernelWidth)
    (factors : ∀ t, |factor (rule.node t)| ≤ 1) (frequency : ∀ t, ‖ξ (rule.node t)‖ ≤ freq) :
    ∃ K demand : ℕ, ∃ C : ℝ, ∃ fees : Fin 3 → ℝ≥0, 0 ≤ C ∧
      let top := max m demand
      let order := quarticFeedbackOrder top dₘ
      let cutFee := menu.cutoffPrice (order+1)
      let shapeFee := menu.gaussianSumPrice (order+1)
      let bills := cost.withFixedMomentGaussian site.atlas winₘ r top N cutFee shapeFee freq
      let atlasFees := bills.physicalAtlasPrices site.atlas site.window site.closed site.inside r top
      let params := pricedGridParameters (κ := Key) (q := q) j β u site.atlas winₘ r top kernelRates₀ bills
      let rates := prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M)
        j β u r top dₘ buffered atlasFees (nativeGridCountRate «ι» n) params
      ∀ (K₀ E₀ : ℝ) (primary : SampledPrimaryCosts cellsₘ rule.indexMass id marksₘ wₘ Lₘ top dₘ K₀ E₀),
      let U := (primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected
      let cover := fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary
      site.amplitude ≤ commonMaterialGridCap (κ := Key) (q := q) j β u inverse kernel bills site.atlas winₘ r top →
      site.exponent = blockExponent r+2*params.β →
      (∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*params.β) →
      ∀ block : TransferBlock,
      let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas winₘ top dₘ buffered rates N K₀ E₀
      (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
      ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε params.detLoss
        (commonMaterialMeshFraction j β u inverse kernel bills site.atlas) ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) Lₘ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder top dₘ i) (site.amplitude^params.detLoss) (bills.det i) stencil) ∧
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      let stage := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) ↦
        MixedStageInput (Cut := Cuts) (q := q) j β u Lₘ (buffered i) (rates i) (quarticFeedbackBase top dₘ i) dₘ U V Z i cover
      let paid := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) (s : stage i V Z) ↦
        ∀ a, let W := s.words a; let cut := (s.cut a).val
          W.source = cut.1 ∧ W.outerBody = physicalGridSourceBody site.atlas site.center site.scale o b cut.1 cut.2 ∧
          0 < W.seed ∧ IntegerReturnInput W.domain W.samples W.outerBody (Real.sqrt (site.amplitude^W.exponent))
            demand W.seed W.forcing ∧
          W.seed ≤ ((rates i).seed:ℝ)*site.amplitude^(-(rates i).seedLoss)*(Lₘ).δ^(-3*(i.val:ℝ)/2) ∧
          W.RestoredGridHermiteJets T R outOrder K demand C Lₘ o b cut.2 ∧
          W.RestoredFixedGridHermiteJets T R outOrder K demand C Lₘ o b cut.2 ∧
          W.ProjectedSourcePrice met Lₘ
            ((prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M) j β u top dₘ buffered
              atlasFees (nativeGridCountRate «ι» n)).1 i) (params.β+params.η) i demand (fees i)
      let result : Prop := ∃ s : stage 0 U U, MaterialGridReturn j β u site φₘ λₘ r top kernelRates₀ bills box U cover s ∧
        ∃ t : stage 1 (s.output j β u) U, MaterialGridReturn j β u site φₘ λₘ r top kernelRates₀ bills box U cover t ∧
        ∃ v : stage 2 (s.output j β u) (t.output j β u), MaterialGridReturn j β u site φₘ λₘ r top kernelRates₀ bills box U cover v ∧
          paid 0 U U s ∧ paid 1 (s.output j β u) U t ∧ paid 2 (s.output j β u) (t.output j β u) v ∧
          let pack := QuarticPacketFamily.ofWeights ![U.weight,(s.output j β u).weight,(t.output j β u).weight,(v.output j β u).weight]
          pack.field 0 = (rule.weightField (FixedGaussianMaterial.family materialₘ) wₘ).field ∧ pack.mean 2 = 0 ∧
          ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference
            ((Lₘ).chart a) z block m (Real.sqrt site.amplitude) (Lₘ).σ site.amplitude (Lₘ).δ)
      (CommonGridFourthSourceStages (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover → result) ∧
      (CommonGridPrimitiveStages (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover → result) := by
  obtain ⟨K,demand,C,fees,hC,stages⟩ :=
    PhysicalIterationStandard.exists_common_material_quartic_with_metric_menu_source_prices (H := Unit) (q := q)
      (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel) (cost := cost)
      (m := m) (menu := menu) (site := site) (origin := origin) (center := center) (ξ := ξ)
      (spatial := spatial) (target := target) (windows := windows) (coordinate := coordinate)
      (factor := factor) (rule := rule) (other := other) (oldWave := oldWave) (freq := freq)
      std met positive T R hR outOrder same exp carried x radius membership sizes factors frequency
  refine ⟨K,demand,C,fees,hC,?_⟩
  intro top order cutFee shapeFee bills atlasFees params rates K₀ E₀ primary U cover cap width bands block total budget
  obtain ⟨b,equal,boxes⟩ := stages K₀ E₀ primary cap width bands block budget
  refine ⟨b,equal,?_⟩
  intro o
  obtain ⟨box,stencil,count,purchase,fourth,full⟩ := boxes o
  refine ⟨box,stencil,count,purchase,?_⟩
  intro Cuts stage paid result
  have withoutMenu {A B C «D» E P Q G H : Prop} :
      A ∧ B ∧ C ∧ «D» ∧ E ∧ P ∧ Q ∧ G ∧ H → A ∧ B ∧ C ∧ «D» ∧ E ∧ P ∧ Q ∧ G :=
    fun ⟨a,b,c,d,e,p,q',g,_⟩ ↦ ⟨a,b,c,d,e,p,q',g⟩
  constructor
  · intro data
    obtain ⟨s,hs,t,ht,v,hv,ws,wt,wv,prices⟩ := fourth data
    exact ⟨s,hs,t,ht,v,hv,fun a ↦ withoutMenu (ws a),fun a ↦ withoutMenu (wt a),
      fun a ↦ withoutMenu (wv a),prices⟩
  · intro data
    obtain ⟨s,hs,t,ht,v,hv,ws,wt,wv,prices⟩ := full data
    exact ⟨s,hs,t,ht,v,hv,fun a ↦ withoutMenu (ws a),fun a ↦ withoutMenu (wt a),
      fun a ↦ withoutMenu (wv a),prices⟩

/-- Keep the original restoration outputs of the purchased three-stage history. -/
theorem PhysicalIterationStandard.exists_common_material_quartic_with_fixed_restored_jets
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (hR : 1 ≤ R) (outOrder : ℕ)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (x : Fin N → ℝ) (radius : ∀ t, (spatial (rule.node t):ℝ) = Real.sqrt (site.amplitude^(x t)))
    (membership : ∀ t, coordinate (rule.node t) ∈ menu.parameters)
    (sizes : ∀ t, (spatial (rule.node t):ℝ) ∈ menu.kernelWidth)
    (factors : ∀ t, |factor (rule.node t)| ≤ 1) (frequency : ∀ t, ‖ξ (rule.node t)‖ ≤ freq) :
    ∃ K demand : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      let top := max m demand
      let order := quarticFeedbackOrder top dₘ
      let cutFee := menu.cutoffPrice (order+1)
      let shapeFee := menu.gaussianSumPrice (order+1)
      let bills := cost.withFixedMomentGaussian site.atlas winₘ r top N cutFee shapeFee freq
      let atlasFees := bills.physicalAtlasPrices site.atlas site.window site.closed site.inside r top
      let params := pricedGridParameters (κ := Key) (q := q) j β u site.atlas winₘ r top kernelRates₀ bills
      let rates := prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M)
        j β u r top dₘ buffered atlasFees (nativeGridCountRate «ι» n) params
      ∀ (K₀ E₀ : ℝ) (primary : SampledPrimaryCosts cellsₘ rule.indexMass id marksₘ wₘ Lₘ top dₘ K₀ E₀),
      let U := (primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected
      let cover := fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary
      site.amplitude ≤ commonMaterialGridCap (κ := Key) (q := q) j β u inverse kernel bills site.atlas winₘ r top →
      site.exponent = blockExponent r+2*params.β →
      (∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*params.β) →
      ∀ block : TransferBlock,
      let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas winₘ top dₘ buffered rates N K₀ E₀
      (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
      ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε params.detLoss
        (commonMaterialMeshFraction j β u inverse kernel bills site.atlas) ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) Lₘ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder top dₘ i) (site.amplitude^params.detLoss) (bills.det i) stencil) ∧
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      let stage := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) ↦
        MixedStageInput (Cut := Cuts) (q := q) j β u Lₘ (buffered i) (rates i) (quarticFeedbackBase top dₘ i) dₘ U V Z i cover
      let paid := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) (s : stage i V Z) ↦
        ∀ a, let W := s.words a; let cut := (s.cut a).val
          W.source = cut.1 ∧ W.outerBody = physicalGridSourceBody site.atlas site.center site.scale o b cut.1 cut.2 ∧
          0 < W.seed ∧ IntegerReturnInput W.domain W.samples W.outerBody (Real.sqrt (site.amplitude^W.exponent))
            demand W.seed W.forcing ∧
          W.seed ≤ ((rates i).seed:ℝ)*site.amplitude^(-(rates i).seedLoss)*(Lₘ).δ^(-3*(i.val:ℝ)/2) ∧
          W.RestoredGridHermiteJets T R outOrder K demand C Lₘ o b cut.2 ∧
          W.RestoredFixedGridHermiteJets T R outOrder K demand C Lₘ o b cut.2
      let result : Prop := ∃ s : stage 0 U U, MaterialGridReturn j β u site φₘ λₘ r top kernelRates₀ bills box U cover s ∧
        ∃ t : stage 1 (s.output j β u) U, MaterialGridReturn j β u site φₘ λₘ r top kernelRates₀ bills box U cover t ∧
        ∃ v : stage 2 (s.output j β u) (t.output j β u), MaterialGridReturn j β u site φₘ λₘ r top kernelRates₀ bills box U cover v ∧
          paid 0 U U s ∧ paid 1 (s.output j β u) U t ∧ paid 2 (s.output j β u) (t.output j β u) v ∧
          let pack := QuarticPacketFamily.ofWeights ![U.weight,(s.output j β u).weight,(t.output j β u).weight,(v.output j β u).weight]
          pack.field 0 = (rule.weightField (FixedGaussianMaterial.family materialₘ) wₘ).field ∧ pack.mean 2 = 0 ∧
          ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference
            ((Lₘ).chart a) z block m (Real.sqrt site.amplitude) (Lₘ).σ site.amplitude (Lₘ).δ)
      (CommonGridFourthSourceStages (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover → result) ∧
      (CommonGridPrimitiveStages (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover → result) := by
  let sto := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have hsto : ∀ v : S, v ≠ 0 → 0 < sto v v := fun _ hv ↦ real_inner_self_pos.mpr hv
  obtain ⟨K,demand,C,_fees,hC,stages⟩ :=
    PhysicalIterationStandard.exists_common_material_quartic_with_projected_source_prices (q := q)
      (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel) (cost := cost)
      (m := m) (menu := menu) (site := site) (origin := origin) (center := center) (ξ := ξ)
      (spatial := spatial) (target := target) (windows := windows) (coordinate := coordinate)
      (factor := factor) (rule := rule) (other := other) (oldWave := oldWave) (freq := freq)
      std sto hsto T R hR outOrder same exp carried x radius membership sizes factors frequency
  refine ⟨K,demand,C,hC,?_⟩
  intro top order cutFee shapeFee bills atlasFees params rates K₀ E₀ primary U cover cap width bands block total budget
  obtain ⟨b,equal,boxes⟩ := stages K₀ E₀ primary cap width bands block budget
  refine ⟨b,equal,?_⟩
  intro o
  obtain ⟨box,stencil,count,purchase,fourth,full⟩ := boxes o
  refine ⟨box,stencil,count,purchase,?_⟩
  intro Cuts stage paid result
  have withoutProjection {A B C «D» E P Q H : Prop} :
      A ∧ B ∧ C ∧ «D» ∧ E ∧ P ∧ Q ∧ H → A ∧ B ∧ C ∧ «D» ∧ E ∧ P ∧ Q :=
    fun ⟨a,b,c,d,e,p,q',_⟩ ↦ ⟨a,b,c,d,e,p,q'⟩
  constructor
  · intro data
    obtain ⟨s,hs,t,ht,v,hv,ws,wt,wv,prices⟩ := fourth data
    exact ⟨s,hs,t,ht,v,hv,fun a ↦ withoutProjection (ws a),fun a ↦ withoutProjection (wt a),
      fun a ↦ withoutProjection (wv a),prices⟩
  · intro data
    obtain ⟨s,hs,t,ht,v,hv,ws,wt,wv,prices⟩ := full data
    exact ⟨s,hs,t,ht,v,hv,fun a ↦ withoutProjection (ws a),fun a ↦ withoutProjection (wt a),
      fun a ↦ withoutProjection (wv a),prices⟩

/-- Project the variable-test estimates of the complete purchase while
retaining the same grid and selected three-stage history. -/
theorem PhysicalIterationStandard.exists_common_material_quartic_with_restored_jets
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (hR : 1 ≤ R) (outOrder : ℕ)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (x : Fin N → ℝ) (radius : ∀ t, (spatial (rule.node t):ℝ) = Real.sqrt (site.amplitude^(x t)))
    (membership : ∀ t, coordinate (rule.node t) ∈ menu.parameters)
    (sizes : ∀ t, (spatial (rule.node t):ℝ) ∈ menu.kernelWidth)
    (factors : ∀ t, |factor (rule.node t)| ≤ 1) (frequency : ∀ t, ‖ξ (rule.node t)‖ ≤ freq) :
    ∃ K demand : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      let top := max m demand
      let order := quarticFeedbackOrder top dₘ
      let cutFee := menu.cutoffPrice (order+1)
      let shapeFee := menu.gaussianSumPrice (order+1)
      let bills := cost.withFixedMomentGaussian site.atlas winₘ r top N cutFee shapeFee freq
      let atlasFees := bills.physicalAtlasPrices site.atlas site.window site.closed site.inside r top
      let params := pricedGridParameters (κ := Key) (q := q) j β u site.atlas winₘ r top kernelRates₀ bills
      let rates := prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M)
        j β u r top dₘ buffered atlasFees (nativeGridCountRate «ι» n) params
      ∀ (K₀ E₀ : ℝ) (primary : SampledPrimaryCosts cellsₘ rule.indexMass id marksₘ wₘ Lₘ top dₘ K₀ E₀),
      let U := (primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected
      let cover := fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary
      site.amplitude ≤ commonMaterialGridCap (κ := Key) (q := q) j β u inverse kernel bills site.atlas winₘ r top →
      site.exponent = blockExponent r+2*params.β →
      (∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*params.β) →
      ∀ block : TransferBlock,
      let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas winₘ top dₘ buffered rates N K₀ E₀
      (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
      ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε params.detLoss
        (commonMaterialMeshFraction j β u inverse kernel bills site.atlas) ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) Lₘ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder top dₘ i) (site.amplitude^params.detLoss) (bills.det i) stencil) ∧
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      let stage := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) ↦
        MixedStageInput (Cut := Cuts) (q := q) j β u Lₘ (buffered i) (rates i) (quarticFeedbackBase top dₘ i) dₘ U V Z i cover
      let paid := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) (s : stage i V Z) ↦
        ∀ a, let W := s.words a; let cut := (s.cut a).val
          W.source = cut.1 ∧ W.outerBody = physicalGridSourceBody site.atlas site.center site.scale o b cut.1 cut.2 ∧
          0 < W.seed ∧ IntegerReturnInput W.domain W.samples W.outerBody (Real.sqrt (site.amplitude^W.exponent))
            demand W.seed W.forcing ∧
          W.seed ≤ ((rates i).seed:ℝ)*site.amplitude^(-(rates i).seedLoss)*(Lₘ).δ^(-3*(i.val:ℝ)/2) ∧
          W.RestoredGridHermiteJets T R outOrder K demand C Lₘ o b cut.2
      let result : Prop := ∃ s : stage 0 U U, MaterialGridReturn j β u site φₘ λₘ r top kernelRates₀ bills box U cover s ∧
        ∃ t : stage 1 (s.output j β u) U, MaterialGridReturn j β u site φₘ λₘ r top kernelRates₀ bills box U cover t ∧
        ∃ v : stage 2 (s.output j β u) (t.output j β u), MaterialGridReturn j β u site φₘ λₘ r top kernelRates₀ bills box U cover v ∧
          paid 0 U U s ∧ paid 1 (s.output j β u) U t ∧ paid 2 (s.output j β u) (t.output j β u) v ∧
          let pack := QuarticPacketFamily.ofWeights ![U.weight,(s.output j β u).weight,(t.output j β u).weight,(v.output j β u).weight]
          pack.field 0 = (rule.weightField (FixedGaussianMaterial.family materialₘ) wₘ).field ∧ pack.mean 2 = 0 ∧
          ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference
            ((Lₘ).chart a) z block m (Real.sqrt site.amplitude) (Lₘ).σ site.amplitude (Lₘ).δ)
      (CommonGridFourthSourceStages (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover → result) ∧
      (CommonGridPrimitiveStages (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover → result) := by
  obtain ⟨K,demand,C,hC,stages⟩ :=
    PhysicalIterationStandard.exists_common_material_quartic_with_fixed_restored_jets (q := q)
      (j := j) (β := β) (u := u) (inverse := inverse) (kernel := kernel) (cost := cost)
      (m := m) (menu := menu) (site := site) (origin := origin) (center := center) (ξ := ξ)
      (spatial := spatial) (target := target) (windows := windows) (coordinate := coordinate)
      (factor := factor) (rule := rule) (other := other) (oldWave := oldWave) (freq := freq)
      std T R hR outOrder same exp carried x radius membership sizes factors frequency
  refine ⟨K,demand,C,hC,?_⟩
  intro top order cutFee shapeFee bills atlasFees params rates K₀ E₀ primary U cover cap width bands block total budget
  obtain ⟨b,equal,boxes⟩ := stages K₀ E₀ primary cap width bands block budget
  refine ⟨b,equal,?_⟩
  intro o
  obtain ⟨box,stencil,count,purchase,fourth,full⟩ := boxes o
  refine ⟨box,stencil,count,purchase,?_⟩
  intro Cuts stage paid result
  have variableTest {A B C «D» E P Q : Prop} :
      A ∧ B ∧ C ∧ «D» ∧ E ∧ P ∧ Q → A ∧ B ∧ C ∧ «D» ∧ E ∧ P :=
    fun ⟨a,b,c,d,e,z,_⟩ ↦ ⟨a,b,c,d,e,z⟩
  constructor
  · intro data
    obtain ⟨s,hs,t,ht,v,hv,ws,wt,wv,prices⟩ := fourth data
    exact ⟨s,hs,t,ht,v,hv,fun a ↦ variableTest (ws a),fun a ↦ variableTest (wt a),
      fun a ↦ variableTest (wv a),prices⟩
  · intro data
    obtain ⟨s,hs,t,ht,v,hv,ws,wt,wv,prices⟩ := full data
    exact ⟨s,hs,t,ht,v,hv,fun a ↦ variableTest (ws a),fun a ↦ variableTest (wt a),
      fun a ↦ variableTest (wv a),prices⟩

end ReservedMaterialQuartic

section PrepaidPhysicalRun
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

private local instance (priority := 2450) purchasedTangentGroup
    [bundle : RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace IM x) :=
  (bundle.g.toCore x).toNormedAddCommGroupOfTopology
    (bundle.g.continuousAt x) (bundle.g.isVonNBounded x)

private local instance (priority := 2450) purchasedTangentInner
    [bundle : RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    InnerProductSpace ℝ (TangentSpace IM x) :=
  .ofCoreOfTopology (bundle.g.toCore x) (bundle.g.continuousAt x) (bundle.g.isVonNBounded x)

private local instance (priority := 2450) purchasedTangentENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) : ENorm (TangentSpace IM x) :=
  (show ESeminormedAddMonoid (TangentSpace IM x) from
    SeminormedAddGroup.toESeminormedAddMonoid).toENorm

/-- The same prepaid blocks set the installation tolerance, receive the three
successive material stages, and control the physical series. At each guarded
state the stages refer to the smoothed demand and reference of that state. -/
theorem exists_prepaid_material_installation_run_with_metric {a : ℕ}
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) (project : Y →L[ℝ] E a) (H : M → E a)
    (hH : ContMDiff IM 𝓘(ℝ,E a) 1 H) (injective : Function.Injective H)
    (immersion : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,E a) H x)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins H d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (windows : MixedPriceGeometry A) (demand : ℕ → ℕ) (rows : ℕ → Fin 3 → MixedInverseRates)
        (costs : ℕ → NativeGridSeedCosts) (count primaryCount : ℕ → ℝ≥0)
        (primaryMove primaryError : ℕ → ℝ),
        let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
        let top := fun r ↦ max (output r) (demand r)
        let depth := nativeGridFeedbackDepth n
        let params := fun r ↦ nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M)
          j β u r (top r) (rows r) (costs r) (count r)
        let rates := fun r ↦ prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M)
          j β u r (top r) (depth r) (rows r) (costs r) (count r) (params r)
        let analytic := fun r ↦ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M)
          j β u r (top r) (depth r) (rows r) (costs r)
        let ha : ∀ r, 0 < analytic r := fun r ↦ (prepaidGridCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M)
          j β u r (top r) (depth r) (rows r) (costs r)).1
        ∃ B : ℕ → TransferBlock,
          (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
            CorrectionSourceObservation A (B r) (quarticFeedbackOrder (top r) (depth r))) ∧
          let threshold := physicalUniformThreshold A B analytic ρ hρ
          let h := physicalInitialAmplitude A B analytic ρ hρ
          let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
          let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (by norm_num)
          ∃ η allowance : ℝ, 0 < η ∧ 0 < allowance ∧
            ∀ (F₀ : ℕ → M → Y) (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
              (width : ℕ → Pos) (slope cost : ℕ → ℝ) (m J₀ : ℕ) (μ : ℝ),
              project ∘ F₀ 0 = H → ContMDiff IM 𝓘(ℝ,Y) ∞ (F₀ 0) → (B 0).grade ≤ J₀ →
              ∀ (hμ : 0 < μ) (hμ1 : μ ≤ 1), (∀ i < m, 0 < slope i) → (∀ i < m, (width i : ℝ) ≤ 1) →
              Endpoint.FiniteInstallationNativeSteps A F₀ m width slope cost →
              Endpoint.installationDerivativeCost slope cost m ≤ allowance →
              (∀ x v, |(originalResidual g (F₀ 0) x v v - ∑ i ∈ Finset.range m, debit i x v v)/μ^2| ≤
                η*g.inner x v v) →
              (∀ i < m, ∀ x v, |ActualMetricHistory.stageError F₀ debit slope i x v v| ≤
                initialStageTolerance μ slope m η i*g.inner x v v) →
              ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ F₀ 0) project (F₀ m) (cb/2) (db/4),
                I.K = m ∧ I.F = F₀ ∧ I.U = (fun i ↦ F₀ (i+1) - F₀ i) ∧
                ∃ smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ (F₀ m),
                ∀ cap : ℝ, 0 < cap → ∃ s : Pos, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
                ∀ c : «ι» → X,
                let σ := (s : ℝ)*μ
                (∀ r (p : PhysicalIterationState (n := n) (M := M)),
                  PhysicalIterationStandard A c s hs B g (F₀ m) σ r p →
                  p.amplitude ≤ threshold r → p.amplitude ≤ analytic r → ‖p.low A c s‖ < ρ →
                  let «D» := originalTransferDemand g (installedPosition (F₀ m) p.position σ) σ p.amplitude
                  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
                  let pair := smoothedCorrectionPair (B r).grade (p.width*p.amplitude^(B r).ε)
                    G.part G.chart G.cutoff p.position «D»
                  PhysicalImmersionGuard A c s μ upper floor (F₀ m) p.position →
                  PhysicalImmersionGuard A c s μ upper floor (F₀ m) pair.1 →
                  Reference.Draft.heightMargins (project ∘ installedPosition (F₀ m) p.position σ) d ((cb/2)/2) ((db/2)/2) →
                  Reference.Draft.heightMargins (project ∘ installedPosition (F₀ m) pair.1 σ) d ((cb/2)/2) ((db/2)/2) →
                  ∃ (phase : «ι» → κ → X → ℝ) (wave : «ι» → κ → ℝ),
                    let L := physicalMixedSite A windows c s hs (B r) g (F₀ m) smooth μ hμ hμ1
                      r (params r).β (params r).beta_pos.le (params r).fine_width p phase wave
                    let grade := quarticFeedbackBase (top r) (depth r)
                    let fee := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β u L (rows r i) (rates r i)
                      (grade i) (depth r) (i.val+2) (primaryCount r)
                    ∃ (U : Weight) (second : PaidQuarticStage L (grade 0) U U U 0 (fee 0))
                      (third : PaidQuarticStage L (grade 1) U second.output U 1 (fee 1))
                      (_fourth : PaidQuarticStage L (grade 2) U second.output third.output 2 (fee 2)),
                      ∀ a z, z ∈ L.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight L.reference (L.chart a) z
                        (output r) (Real.sqrt p.amplitude) L.σ p.amplitude L.δ (primaryMove r) (primaryError r))) →
                ∃ (entry : ℕ → ℕ) (state : ℕ → PhysicalIterationState (n := n) (M := M)),
                  entry 0 = 0 ∧ StrictMono entry ∧ state 0 = PhysicalIterationState.first h hp hsmall ∧
                  (∀ i, PhysicalFiniteStep A c s hs B g (F₀ m) σ (fun r ↦ (params r).β) threshold ρ
                    (stageIndex entry i) (state i) (state (i+1))) ∧
                  (∀ i, ‖(state i).low A c s‖ < ρ/4) ∧
                  let maps := fun i ↦ installedPosition (F₀ m) (state i).position σ
                  let moves := fun i ↦ σ • PhysicalIterationState.move (state i) (state (i+1))
                  let P := fun x ↦ maps 0 x + ∑' i, moves i x
                  let t := fun i ↦ ((B (stageIndex entry i)).velocityPrice : ℝ)*(state i).amplitude^(1/3 : ℝ)
                  let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                  let price := physicalRunMetricPrice A auxiliary
                  Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                    PhysicalRunHeightConvergence (fun i ↦ project ∘ maps i) (project ∘ P) d tail
                      (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_native_installation_guarded_quartic_run_with_metric A hA g auxiliary project H hH injective immersion
  refine ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro windows demand rows costs count primaryCount primaryMove primaryError output top depth params rates analytic ha
  obtain ⟨B,shape,observations,produce⟩ := exists_reserved_prepaid_grid_packets_and_steps (κ := κ) (q := q)
    j β u A windows demand rows costs count primaryCount primaryMove primaryError
  refine ⟨B,shape,?_⟩
  intro threshold h hp hsmall
  obtain ⟨η,allowance,hη,positive,install⟩ := run B (fun r ↦ (shape r).1) (fun r ↦ (shape r).2.1)
    (fun r ↦ (params r).β) analytic ha (fun r ↦ (params r).beta_pos.le) (fun r ↦ (params r).fine_width)
  refine ⟨η,allowance,hη,positive,?_⟩
  intro F₀ debit width slope cost m J₀ μ firstHeight rawSmooth grade hμ hμ1 slopes widths steps paid source errors
  obtain ⟨I,length,path,moves,scales⟩ :=
    install F₀ debit width slope cost m J₀ μ firstHeight rawSmooth grade hμ hμ1 slopes widths steps paid source errors
  have smooth := steps.smooth_prefix rawSmooth m le_rfl
  refine ⟨I,length,path,moves,smooth,?_⟩
  intro cap hcap
  obtain ⟨s,scap,hs,atCenter⟩ := scales cap hcap
  refine ⟨s,scap,hs,?_⟩
  intro c σ supply
  apply atCenter c (observations c s hs)
  intro r p standard entry low scale «D» G pair raw smoothed rawHeight smoothedHeight
  have small : p.amplitude ≤ analytic r :=
    entry.trans (physicalUniformThreshold_spec A B analytic ρ hρ ha r).2.2.1
  obtain ⟨phase,wave,U,second,third,fourth,primary⟩ :=
    supply r p standard entry small low raw smoothed rawHeight smoothedHeight
  exact (produce c s hs g (F₀ m) smooth μ hμ hμ1 threshold ρ r p phase wave
    U second third fourth primary standard entry low).1

private def purchasedSeedPath {V : Type*} (seed : M → V) (later : ℕ → M → V) : ℕ → M → V
  | 0 => seed
  | i + 1 => later i

/-- Start the installation at a constructed short embedding in the critical
dimension. Its fixed vertical readout is the same height throughout the
installation. A later history supplies only its maps after this first one. -/
theorem exists_short_seed_prepaid_material_run_with_metric (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ seed : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Y) seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins (project ∘ seed) d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (windows : MixedPriceGeometry A) (demand : ℕ → ℕ) (rows : ℕ → Fin 3 → MixedInverseRates)
        (costs : ℕ → NativeGridSeedCosts) (count primaryCount : ℕ → ℝ≥0)
        (primaryMove primaryError : ℕ → ℝ),
        let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
        let top := fun r ↦ max (output r) (demand r)
        let depth := nativeGridFeedbackDepth n
        let params := fun r ↦ nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M)
          j β u r (top r) (rows r) (costs r) (count r)
        let rates := fun r ↦ prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M)
          j β u r (top r) (depth r) (rows r) (costs r) (count r) (params r)
        let analytic := fun r ↦ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M)
          j β u r (top r) (depth r) (rows r) (costs r)
        let ha : ∀ r, 0 < analytic r := fun r ↦ (prepaidGridCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M)
          j β u r (top r) (depth r) (rows r) (costs r)).1
        ∃ B : ℕ → TransferBlock,
          (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
            CorrectionSourceObservation A (B r) (quarticFeedbackOrder (top r) (depth r))) ∧
          let threshold := physicalUniformThreshold A B analytic ρ hρ
          let h := physicalInitialAmplitude A B analytic ρ hρ
          let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
          let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (half_lt_self (zero_lt_one : (0 : ℝ) < 1))
          ∃ η allowance : ℝ, 0 < η ∧ 0 < allowance ∧
            ∀ (later : ℕ → M → Y) (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
              (width : ℕ → Pos) (slope cost : ℕ → ℝ) (m J₀ : ℕ) (μ : ℝ),

              (B 0).grade ≤ J₀ →
              ∀ (hμ : 0 < μ) (hμ1 : μ ≤ 1), (∀ i < m, 0 < slope i) → (∀ i < m, (width i : ℝ) ≤ 1) →
              Endpoint.FiniteInstallationNativeSteps A (purchasedSeedPath seed later) m width slope cost →
              Endpoint.installationDerivativeCost slope cost m ≤ allowance →
              (∀ x v, |(originalResidual g ((purchasedSeedPath seed later) 0) x v v - ∑ i ∈ Finset.range m, debit i x v v)/μ^2| ≤
                η*g.inner x v v) →
              (∀ i < m, ∀ x v, |ActualMetricHistory.stageError (purchasedSeedPath seed later) debit slope i x v v| ≤
                initialStageTolerance μ slope m η i*g.inner x v v) →
              ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ (purchasedSeedPath seed later) 0) project ((purchasedSeedPath seed later) m) (cb/2) (db/4),
                I.K = m ∧ I.F = (purchasedSeedPath seed later) ∧ I.U = (fun i ↦ (purchasedSeedPath seed later) (i+1) - (purchasedSeedPath seed later) i) ∧
                ∃ smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ ((purchasedSeedPath seed later) m),
                ∀ cap : ℝ, 0 < cap → ∃ s : Pos, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
                ∀ c : «ι» → X,
                let σ := (s : ℝ)*μ
                (∀ r (p : PhysicalIterationState (n := n) (M := M)),
                  PhysicalIterationStandard A c s hs B g ((purchasedSeedPath seed later) m) σ r p →
                  p.amplitude ≤ threshold r → p.amplitude ≤ analytic r → ‖p.low A c s‖ < ρ →
                  let «D» := originalTransferDemand g (installedPosition ((purchasedSeedPath seed later) m) p.position σ) σ p.amplitude
                  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
                  let pair := smoothedCorrectionPair (B r).grade (p.width*p.amplitude^(B r).ε)
                    G.part G.chart G.cutoff p.position «D»
                  PhysicalImmersionGuard A c s μ upper floor ((purchasedSeedPath seed later) m) p.position →
                  PhysicalImmersionGuard A c s μ upper floor ((purchasedSeedPath seed later) m) pair.1 →
                  Reference.Draft.heightMargins (project ∘ installedPosition ((purchasedSeedPath seed later) m) p.position σ) d ((cb/2)/2) ((db/2)/2) →
                  Reference.Draft.heightMargins (project ∘ installedPosition ((purchasedSeedPath seed later) m) pair.1 σ) d ((cb/2)/2) ((db/2)/2) →
                  ∃ (phase : «ι» → κ → X → ℝ) (wave : «ι» → κ → ℝ),
                    let L := physicalMixedSite A windows c s hs (B r) g ((purchasedSeedPath seed later) m) smooth μ hμ hμ1
                      r (params r).β (params r).beta_pos.le (params r).fine_width p phase wave
                    let grade := quarticFeedbackBase (top r) (depth r)
                    let fee := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β u L (rows r i) (rates r i)
                      (grade i) (depth r) (i.val+2) (primaryCount r)
                    ∃ (U : Weight) (second : PaidQuarticStage L (grade 0) U U U 0 (fee 0))
                      (third : PaidQuarticStage L (grade 1) U second.output U 1 (fee 1))
                      (_fourth : PaidQuarticStage L (grade 2) U second.output third.output 2 (fee 2)),
                      ∀ a z, z ∈ L.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight L.reference (L.chart a) z
                        (output r) (Real.sqrt p.amplitude) L.σ p.amplitude L.δ (primaryMove r) (primaryError r))) →
                ∃ (entry : ℕ → ℕ) (state : ℕ → PhysicalIterationState (n := n) (M := M)),
                  entry 0 = 0 ∧ StrictMono entry ∧ state 0 = PhysicalIterationState.first h hp hsmall ∧
                  (∀ i, PhysicalFiniteStep A c s hs B g ((purchasedSeedPath seed later) m) σ (fun r ↦ (params r).β) threshold ρ
                    (stageIndex entry i) (state i) (state (i+1))) ∧
                  (∀ i, ‖(state i).low A c s‖ < ρ/4) ∧
                  let maps := fun i ↦ installedPosition ((purchasedSeedPath seed later) m) (state i).position σ
                  let moves := fun i ↦ σ • PhysicalIterationState.move (state i) (state (i+1))
                  let P := fun x ↦ maps 0 x + ∑' i, moves i x
                  let t := fun i ↦ ((B (stageIndex entry i)).velocityPrice : ℝ)*(state i).amplitude^(1/3 : ℝ)
                  let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                  let price := physicalRunMetricPrice A auxiliary
                  Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                    PhysicalRunHeightConvergence (fun i ↦ project ∘ maps i) (project ∘ P) d tail
                      (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let project := Reference.criticalHeightReadout n hn
  obtain ⟨seed,height,read,smoothSeed,embedded,seedRank,reserve,smoothHeight,heightInjective,heightRank⟩ :=
    exists_short_critical_seed_with_height hn g
  obtain ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_prepaid_material_installation_run_with_metric (κ := κ) (q := q) j β u A hA g auxiliary project height
      (smoothHeight.of_le (by simp)) heightInjective heightRank
  refine ⟨seed,smoothSeed,embedded,
    seedRank,reserve,cb,db,upper,floor,ρ,?_,hu,hf,hρ,hρ1,?_⟩
  · rw [read]
    exact margins
  intro windows demand rows costs count primaryCount primaryMove primaryError output top depth params rates analytic ha
  obtain ⟨B,shape,install⟩ := run windows demand rows costs count primaryCount primaryMove primaryError
  refine ⟨B,shape,?_⟩
  intro threshold h hp hsmall
  obtain ⟨η,allowance,hη,positive,continueRun⟩ := install
  refine ⟨η,allowance,hη,positive,?_⟩
  intro later debit width slope cost m J₀ μ
  let F₀ : ℕ → M → Y := (purchasedSeedPath seed later)
  exact continueRun F₀ debit width slope cost m J₀ μ read smoothSeed

/-- Measure each smooth finite-prefix displacement on the actual atlas and
use those costs in the prepaid material run for the same short seed.
The derivative allowance and both metric error bounds are tested on
that finite path before the three successive material stages are used. -/
theorem exists_short_seed_prepaid_material_run_of_smooth_prefix (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ seed : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Y) seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins (project ∘ seed) d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (windows : MixedPriceGeometry A) (demand : ℕ → ℕ) (rows : ℕ → Fin 3 → MixedInverseRates)
        (costs : ℕ → NativeGridSeedCosts) (count primaryCount : ℕ → ℝ≥0)
        (primaryMove primaryError : ℕ → ℝ),
        let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
        let top := fun r ↦ max (output r) (demand r)
        let depth := nativeGridFeedbackDepth n
        let params := fun r ↦ nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M)
          j β u r (top r) (rows r) (costs r) (count r)
        let rates := fun r ↦ prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M)
          j β u r (top r) (depth r) (rows r) (costs r) (count r) (params r)
        let analytic := fun r ↦ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M)
          j β u r (top r) (depth r) (rows r) (costs r)
        let ha : ∀ r, 0 < analytic r := fun r ↦ (prepaidGridCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M)
          j β u r (top r) (depth r) (rows r) (costs r)).1
        ∃ B : ℕ → TransferBlock,
          (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
            CorrectionSourceObservation A (B r) (quarticFeedbackOrder (top r) (depth r))) ∧
          let threshold := physicalUniformThreshold A B analytic ρ hρ
          let h := physicalInitialAmplitude A B analytic ρ hρ
          let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
          let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (half_lt_self (zero_lt_one : (0 : ℝ) < 1))
          ∃ η allowance : ℝ, 0 < η ∧ 0 < allowance ∧
            ∀ (later : ℕ → M → Y) (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
              (width : ℕ → Pos) (slope : ℕ → ℝ) (m J₀ : ℕ) (μ : ℝ),


              (∀ i < m, ContMDiff IM 𝓘(ℝ,Y) ∞ (later i)) → (B 0).grade ≤ J₀ →
              ∀ (hμ : 0 < μ) (hμ1 : μ ≤ 1), (∀ i < m, 0 < slope i) → (∀ i < m, (width i : ℝ) ≤ 1) →
              Endpoint.installationDerivativeCost slope (fun i ↦ physicalInstallationNativeCost A ((purchasedSeedPath seed later) (i+1)-(purchasedSeedPath seed later) i) (width i) (slope i)) m ≤ allowance →
              (∀ x v, |(originalResidual g ((purchasedSeedPath seed later) 0) x v v - ∑ i ∈ Finset.range m, debit i x v v)/μ^2| ≤
                η*g.inner x v v) →
              (∀ i < m, ∀ x v, |ActualMetricHistory.stageError (purchasedSeedPath seed later) debit slope i x v v| ≤
                initialStageTolerance μ slope m η i*g.inner x v v) →
              ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ (purchasedSeedPath seed later) 0) project ((purchasedSeedPath seed later) m) (cb/2) (db/4),
                I.K = m ∧ I.F = (purchasedSeedPath seed later) ∧ I.U = (fun i ↦ (purchasedSeedPath seed later) (i+1) - (purchasedSeedPath seed later) i) ∧
                ∃ smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ ((purchasedSeedPath seed later) m),
                ∀ cap : ℝ, 0 < cap → ∃ s : Pos, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
                ∀ c : «ι» → X,
                let σ := (s : ℝ)*μ
                (∀ r (p : PhysicalIterationState (n := n) (M := M)),
                  PhysicalIterationStandard A c s hs B g ((purchasedSeedPath seed later) m) σ r p →
                  p.amplitude ≤ threshold r → p.amplitude ≤ analytic r → ‖p.low A c s‖ < ρ →
                  let «D» := originalTransferDemand g (installedPosition ((purchasedSeedPath seed later) m) p.position σ) σ p.amplitude
                  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
                  let pair := smoothedCorrectionPair (B r).grade (p.width*p.amplitude^(B r).ε)
                    G.part G.chart G.cutoff p.position «D»
                  PhysicalImmersionGuard A c s μ upper floor ((purchasedSeedPath seed later) m) p.position →
                  PhysicalImmersionGuard A c s μ upper floor ((purchasedSeedPath seed later) m) pair.1 →
                  Reference.Draft.heightMargins (project ∘ installedPosition ((purchasedSeedPath seed later) m) p.position σ) d ((cb/2)/2) ((db/2)/2) →
                  Reference.Draft.heightMargins (project ∘ installedPosition ((purchasedSeedPath seed later) m) pair.1 σ) d ((cb/2)/2) ((db/2)/2) →
                  ∃ (phase : «ι» → κ → X → ℝ) (wave : «ι» → κ → ℝ),
                    let L := physicalMixedSite A windows c s hs (B r) g ((purchasedSeedPath seed later) m) smooth μ hμ hμ1
                      r (params r).β (params r).beta_pos.le (params r).fine_width p phase wave
                    let grade := quarticFeedbackBase (top r) (depth r)
                    let fee := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β u L (rows r i) (rates r i)
                      (grade i) (depth r) (i.val+2) (primaryCount r)
                    ∃ (U : Weight) (second : PaidQuarticStage L (grade 0) U U U 0 (fee 0))
                      (third : PaidQuarticStage L (grade 1) U second.output U 1 (fee 1))
                      (_fourth : PaidQuarticStage L (grade 2) U second.output third.output 2 (fee 2)),
                      ∀ a z, z ∈ L.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight L.reference (L.chart a) z
                        (output r) (Real.sqrt p.amplitude) L.σ p.amplitude L.δ (primaryMove r) (primaryError r))) →
                ∃ (entry : ℕ → ℕ) (state : ℕ → PhysicalIterationState (n := n) (M := M)),
                  entry 0 = 0 ∧ StrictMono entry ∧ state 0 = PhysicalIterationState.first h hp hsmall ∧
                  (∀ i, PhysicalFiniteStep A c s hs B g ((purchasedSeedPath seed later) m) σ (fun r ↦ (params r).β) threshold ρ
                    (stageIndex entry i) (state i) (state (i+1))) ∧
                  (∀ i, ‖(state i).low A c s‖ < ρ/4) ∧
                  let maps := fun i ↦ installedPosition ((purchasedSeedPath seed later) m) (state i).position σ
                  let moves := fun i ↦ σ • PhysicalIterationState.move (state i) (state (i+1))
                  let P := fun x ↦ maps 0 x + ∑' i, moves i x
                  let t := fun i ↦ ((B (stageIndex entry i)).velocityPrice : ℝ)*(state i).amplitude^(1/3 : ℝ)
                  let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                  let price := physicalRunMetricPrice A auxiliary
                  Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                    PhysicalRunHeightConvergence (fun i ↦ project ∘ maps i) (project ∘ P) d tail
                      (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨seed,smoothSeed,embedded,seedRank,reserve,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_short_seed_prepaid_material_run_with_metric (κ := κ) (q := q) j β u hn A hA g auxiliary
  refine ⟨seed,smoothSeed,embedded,seedRank,reserve,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro windows demand rows costs count primaryCount primaryMove primaryError output top depth params rates analytic ha
  obtain ⟨B,shape,install⟩ := run windows demand rows costs count primaryCount primaryMove primaryError
  refine ⟨B,shape,?_⟩
  intro threshold h hp hsmall
  obtain ⟨η,allowance,hη,positive,continueRun⟩ := install
  refine ⟨η,allowance,hη,positive,?_⟩
  intro later debit width slope m J₀ μ regular grade hμ hμ1 slopes widths
  let F₀ : ℕ → M → Y := (purchasedSeedPath seed later)
  let cost := fun i ↦ physicalInstallationNativeCost A (F₀ (i+1)-F₀ i) (width i) (slope i)
  have prefixSmooth (j : ℕ) (hj : j ≤ m) : ContMDiff IM 𝓘(ℝ,Y) ∞ (F₀ j) := by
    cases j with
    | zero => exact smoothSeed
    | succ j => exact regular j (by omega)
  have steps := physicalInstallationNativeSteps_of_smooth_prefix A F₀ m width slope prefixSmooth
    (fun i hi ↦ (slopes i hi).ne')
  exact continueRun later debit width slope cost m J₀ μ grade hμ hμ1 slopes widths steps

/-- Start at the short critical seed and buy the physical grid cap before the
installation. After the guarded state is reached, the material factory reads
the measured rows and returns the packet for precisely that state's demand. -/
theorem exists_short_seed_terminal_material_run_of_smooth_prefix (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ seed : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Y) seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins (project ∘ seed) d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (windows : MixedPriceGeometry A) (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
        (demand : ℕ → ℕ) (baseRows : ℕ → Fin 3 → MixedInverseRates)
        (baseKernel : ℕ → Fin 3 → MaterialGridKernelCosts) (row : ℕ → Fin 3 → ℝ≥0)
        (bills : ℕ → NativeGridSeedCosts) (primaryMove primaryError : ℕ → ℝ),
        let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
        let top := fun r ↦ max (output r) (demand r)
        let inputRates := fun (r : ℕ) (i : Fin 3) ↦ MaterialGridKernelCosts.rates u (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1
        let params := fun (r : ℕ) ↦ pricedGridParameters (κ := κ) (q := q) j β u A windows r (top r) (inputRates r) (bills r)
        let analytic := fun (r : ℕ) ↦ commonMaterialGridCap (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)
        let ha : ∀ r, 0 < analytic r := fun r ↦ (commonMaterialGridCap_spec (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)).1
        ∃ B : ℕ → TransferBlock,
          ∃ shape : ∀ r : ℕ, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
            CorrectionSourceObservation A (B r) (quarticFeedbackOrder (top r) (nativeGridFeedbackDepth n r)),
          let threshold := physicalUniformThreshold A B analytic ρ hρ
          let h := physicalInitialAmplitude A B analytic ρ hρ
          let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
          let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (half_lt_self (zero_lt_one : (0 : ℝ) < 1))
          ∃ η allowance : ℝ, 0 < η ∧ 0 < allowance ∧
            ∀ (later : ℕ → M → Y) (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
              (width : ℕ → Pos) (slope : ℕ → ℝ) (m J₀ : ℕ) (μ : ℝ),


              (∀ i < m, ContMDiff IM 𝓘(ℝ,Y) ∞ (later i)) → (B 0).grade ≤ J₀ →
              ∀ (hμ : 0 < μ) (hμ1 : μ ≤ 1), (∀ i < m, 0 < slope i) → (∀ i < m, (width i : ℝ) ≤ 1) →
              Endpoint.installationDerivativeCost slope (fun i ↦ physicalInstallationNativeCost A ((purchasedSeedPath seed later) (i+1)-(purchasedSeedPath seed later) i) (width i) (slope i)) m ≤ allowance →
              (∀ x v, |(originalResidual g ((purchasedSeedPath seed later) 0) x v v - ∑ i ∈ Finset.range m, debit i x v v)/μ^2| ≤
                η*g.inner x v v) →
              (∀ i < m, ∀ x v, |ActualMetricHistory.stageError (purchasedSeedPath seed later) debit slope i x v v| ≤
                initialStageTolerance μ slope m η i*g.inner x v v) →
              ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ (purchasedSeedPath seed later) 0) project ((purchasedSeedPath seed later) m) (cb/2) (db/4),
                I.K = m ∧ I.F = (purchasedSeedPath seed later) ∧ I.U = (fun i ↦ (purchasedSeedPath seed later) (i+1) - (purchasedSeedPath seed later) i) ∧
                ∃ smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ ((purchasedSeedPath seed later) m),
                ∀ cap : ℝ, 0 < cap → ∃ s : Pos, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
                ∀ c : «ι» → X,
                let σ := (s : ℝ)*μ
                (∀ r (p : PhysicalIterationState (n := n) (M := M)),
                  ∀ std : PhysicalIterationStandard A c s hs B g ((purchasedSeedPath seed later) m) σ r p,
                  p.amplitude ≤ threshold r → ∀ small : p.amplitude ≤ analytic r, ‖p.low A c s‖ < ρ →
                  let «D» := originalTransferDemand g (installedPosition ((purchasedSeedPath seed later) m) p.position σ) σ p.amplitude
                  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
                  let pair := smoothedCorrectionPair (B r).grade (p.width*p.amplitude^(B r).ε)
                    G.part G.chart G.cutoff p.position «D»
                  PhysicalImmersionGuard A c s μ upper floor ((purchasedSeedPath seed later) m) p.position →
                  PhysicalImmersionGuard A c s μ upper floor ((purchasedSeedPath seed later) m) pair.1 →
                  Reference.Draft.heightMargins (project ∘ installedPosition ((purchasedSeedPath seed later) m) p.position σ) d ((cb/2)/2) ((db/2)/2) →
                  Reference.Draft.heightMargins (project ∘ installedPosition ((purchasedSeedPath seed later) m) pair.1 σ) d ((cb/2)/2) ((db/2)/2) →
                  let base := physicalMixedSite A windows c s hs (B r) g ((purchasedSeedPath seed later) m) smooth μ hμ hμ1
                    r (params r).β (params r).beta_pos.le (params r).fine_width p
                    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
                  PhysicalIterationStandard.TerminalRunSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
                    (inverse := baseRows r) (kernel := baseKernel r) (cost := bills r) (terminalRow := row r)
                    (base := base) (m := top r) std rfl (shape r).2.1 small rfl carry
                    (output r) (primaryMove r) (primaryError r)) →
                ∃ (entry : ℕ → ℕ) (state : ℕ → PhysicalIterationState (n := n) (M := M)),
                  entry 0 = 0 ∧ StrictMono entry ∧ state 0 = PhysicalIterationState.first h hp hsmall ∧
                  (∀ i, PhysicalFiniteStep A c s hs B g ((purchasedSeedPath seed later) m) σ (fun r ↦ (params r).β) threshold ρ
                    (stageIndex entry i) (state i) (state (i+1))) ∧
                  (∀ i, ‖(state i).low A c s‖ < ρ/4) ∧
                  let maps := fun i ↦ installedPosition ((purchasedSeedPath seed later) m) (state i).position σ
                  let moves := fun i ↦ σ • PhysicalIterationState.move (state i) (state (i+1))
                  let P := fun x ↦ maps 0 x + ∑' i, moves i x
                  let t := fun i ↦ ((B (stageIndex entry i)).velocityPrice : ℝ)*(state i).amplitude^(1/3 : ℝ)
                  let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                  let price := physicalRunMetricPrice A auxiliary
                  Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                    PhysicalRunHeightConvergence (fun i ↦ project ∘ maps i) (project ∘ P) d tail
                      (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let project := Reference.criticalHeightReadout n hn
  obtain ⟨seed,height,read,smoothSeed,embedded,seedRank,reserve,smoothHeight,heightInjective,heightRank⟩ :=
    exists_short_critical_seed_with_height hn g
  obtain ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_native_installation_guarded_quartic_run_with_metric A hA g auxiliary project height
      (smoothHeight.of_le (by simp)) heightInjective heightRank
  refine ⟨seed,smoothSeed,embedded,seedRank,reserve,cb,db,upper,floor,ρ,?_,hu,hf,hρ,hρ1,?_⟩
  · rw [read]
    exact margins
  intro windows carry demand baseRows baseKernel row bills primaryMove primaryError output top
    inputRates params analytic ha
  obtain ⟨B,shape,observations,produce⟩ := exists_reserved_prepaid_grid_packets_and_steps (κ := κ) (q := q)
    j β u A windows demand (fun r i ↦ (inputRates r i).buffered)
    (fun r ↦ (bills r).physicalAtlasPrices A windows.window windows.closed windows.inside r (top r))
    (fun _ ↦ nativeGridCountRate «ι» n) (fun r ↦ (bills r).primaryCount.coefficient) primaryMove primaryError
  refine ⟨B,shape,?_⟩
  intro threshold h hp hsmall
  obtain ⟨η,allowance,hη,positive,install⟩ := run B (fun r ↦ (shape r).1) (fun r ↦ (shape r).2.1)
    (fun r ↦ (params r).β) analytic ha (fun r ↦ (params r).beta_pos.le) (fun r ↦ (params r).fine_width)
  refine ⟨η,allowance,hη,positive,?_⟩
  intro later debit width slope m J₀ μ regular grade hμ hμ1 slopes widths paid source errors
  let F₀ : ℕ → M → Y := (purchasedSeedPath seed later)
  let cost := fun i ↦ physicalInstallationNativeCost A (F₀ (i+1)-F₀ i) (width i) (slope i)
  have prefixSmooth (i : ℕ) (hi : i ≤ m) : ContMDiff IM 𝓘(ℝ,Y) ∞ (F₀ i) := by
    cases i with
    | zero => exact smoothSeed
    | succ i => exact regular i (by omega)
  have steps := physicalInstallationNativeSteps_of_smooth_prefix A F₀ m width slope prefixSmooth
    (fun i hi ↦ (slopes i hi).ne')
  obtain ⟨I,length,path,moves,scales⟩ :=
    install F₀ debit width slope cost m J₀ μ read smoothSeed grade hμ hμ1 slopes widths steps paid source errors
  let smooth := prefixSmooth m le_rfl
  refine ⟨I,length,path,moves,smooth,?_⟩
  intro cap hcap
  obtain ⟨s,scap,hs,atCenter⟩ := scales cap hcap
  refine ⟨s,scap,hs,?_⟩
  intro c σ supply
  apply atCenter c (observations c s hs)
  intro r p standard entry low scale «D» G pair rawGuard smoothed rawHeight smoothedHeight
  have small : p.amplitude ≤ analytic r :=
    entry.trans (physicalUniformThreshold_spec A B analytic ρ hρ ha r).2.2.1
  let base := physicalMixedSite A windows c s hs (B r) g (F₀ m) smooth μ hμ hμ1
    r (params r).β (params r).beta_pos.le (params r).fine_width p
    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
  have ready := supply r p standard entry small low rawGuard smoothed rawHeight smoothedHeight
  obtain ⟨phase,wave,U,second,third,fourth,_,primary⟩ :=
    PhysicalIterationStandard.TerminalRunSupply.paid (κ := κ) (q := q) (j := j) (β := β) (u := u)
      (inverse := baseRows r) (kernel := baseKernel r) (cost := bills r) (terminalRow := row r)
      (base := base) (m := top r) (std := standard) (same := rfl) (exp := (shape r).2.1)
      (cap := small) (width := rfl) (carry := carry) ready
  exact (produce c s hs g (F₀ m) smooth μ hμ hμ1 threshold ρ r p
    (fun a k z ↦ phase k ((base.chart a).symm z)) (fun _ ↦ wave)
    U second third fourth primary standard entry low).1

/-- The prepaid terminal run buys the installation amplitude from its original
height allowance before the later maps, widths and slopes. The supplied chart
measurements price the displacement of that same finite installation. -/
theorem exists_short_seed_chart_priced_terminal_material_run_with_metric (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ seed : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Y) seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins (project ∘ seed) d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (windows : MixedPriceGeometry A) (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
        (demand : ℕ → ℕ) (baseRows : ℕ → Fin 3 → MixedInverseRates)
        (baseKernel : ℕ → Fin 3 → MaterialGridKernelCosts) (row : ℕ → Fin 3 → ℝ≥0)
        (bills : ℕ → NativeGridSeedCosts) (primaryMove primaryError : ℕ → ℝ),
        let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
        let top := fun r ↦ max (output r) (demand r)
        let inputRates := fun (r : ℕ) (i : Fin 3) ↦ MaterialGridKernelCosts.rates u (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1
        let params := fun (r : ℕ) ↦ pricedGridParameters (κ := κ) (q := q) j β u A windows r (top r) (inputRates r) (bills r)
        let analytic := fun (r : ℕ) ↦ commonMaterialGridCap (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)
        let ha : ∀ r, 0 < analytic r := fun r ↦ (commonMaterialGridCap_spec (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)).1
        ∃ B : ℕ → TransferBlock,
          ∃ shape : ∀ r : ℕ, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
            CorrectionSourceObservation A (B r) (quarticFeedbackOrder (top r) (nativeGridFeedbackDepth n r)),
          let threshold := physicalUniformThreshold A B analytic ρ hρ
          let h := physicalInitialAmplitude A B analytic ρ hρ
          let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
          let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (half_lt_self (zero_lt_one : (0 : ℝ) < 1))
          ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (rate : ℕ → ℝ≥0), ∃ ampCap : ℝ, 0 < ampCap ∧
            ∀ a : ℝ≥0, (a:ℝ) ≤ ampCap → ∀ (later : ℕ → M → Y)
              (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
              (width : ℕ → Pos) (slope : ℕ → ℝ) (J₀ : ℕ) (μ : ℝ),

              (∀ i < m, ContMDiff IM 𝓘(ℝ,Y) ∞ (later i)) → (B 0).grade ≤ J₀ →
              ∀ (hμ : 0 < μ) (hμ1 : μ ≤ 1), (∀ i < m, 0 < slope i) → (∀ i < m, (width i : ℝ) ≤ 1) →
              (∀ j < m, ∀ i z, z ∈ tsupport (A.cutoff i) →
                ‖((purchasedSeedPath seed later) (j+1)-(purchasedSeedPath seed later) j) ((A.chart i).symm z)‖ ≤ (width j:ℝ)*((a:ℝ)*rate j) ∧
                ‖fderiv ℝ (((purchasedSeedPath seed later) (j+1)-(purchasedSeedPath seed later) j) ∘ ((A.chart i).symm : X → M)) z‖ ≤ (a:ℝ)*rate j) →
              (∀ x v, |(originalResidual g ((purchasedSeedPath seed later) 0) x v v - ∑ i ∈ Finset.range m, debit i x v v)/μ^2| ≤
                η*g.inner x v v) →
              (∀ i < m, ∀ x v, |ActualMetricHistory.stageError (purchasedSeedPath seed later) debit slope i x v v| ≤
                initialStageTolerance μ slope m η i*g.inner x v v) →
              ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ (purchasedSeedPath seed later) 0) project ((purchasedSeedPath seed later) m) (cb/2) (db/4),
                I.K = m ∧ I.F = (purchasedSeedPath seed later) ∧ I.U = (fun i ↦ (purchasedSeedPath seed later) (i+1) - (purchasedSeedPath seed later) i) ∧
                ∃ smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ ((purchasedSeedPath seed later) m),
                ∀ cap : ℝ, 0 < cap → ∃ s : Pos, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
                ∀ c : «ι» → X,
                let σ := (s : ℝ)*μ
                (∀ r (p : PhysicalIterationState (n := n) (M := M)),
                  ∀ std : PhysicalIterationStandard A c s hs B g ((purchasedSeedPath seed later) m) σ r p,
                  p.amplitude ≤ threshold r → ∀ small : p.amplitude ≤ analytic r, ‖p.low A c s‖ < ρ →
                  let «D» := originalTransferDemand g (installedPosition ((purchasedSeedPath seed later) m) p.position σ) σ p.amplitude
                  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
                  let pair := smoothedCorrectionPair (B r).grade (p.width*p.amplitude^(B r).ε)
                    G.part G.chart G.cutoff p.position «D»
                  PhysicalImmersionGuard A c s μ upper floor ((purchasedSeedPath seed later) m) p.position →
                  PhysicalImmersionGuard A c s μ upper floor ((purchasedSeedPath seed later) m) pair.1 →
                  Reference.Draft.heightMargins (project ∘ installedPosition ((purchasedSeedPath seed later) m) p.position σ) d ((cb/2)/2) ((db/2)/2) →
                  Reference.Draft.heightMargins (project ∘ installedPosition ((purchasedSeedPath seed later) m) pair.1 σ) d ((cb/2)/2) ((db/2)/2) →
                  let base := physicalMixedSite A windows c s hs (B r) g ((purchasedSeedPath seed later) m) smooth μ hμ hμ1
                    r (params r).β (params r).beta_pos.le (params r).fine_width p
                    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
                  PhysicalIterationStandard.TerminalRunSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
                    (inverse := baseRows r) (kernel := baseKernel r) (cost := bills r) (terminalRow := row r)
                    (base := base) (m := top r) std rfl (shape r).2.1 small rfl carry
                    (output r) (primaryMove r) (primaryError r)) →
                ∃ (entry : ℕ → ℕ) (state : ℕ → PhysicalIterationState (n := n) (M := M)),
                  entry 0 = 0 ∧ StrictMono entry ∧ state 0 = PhysicalIterationState.first h hp hsmall ∧
                  (∀ i, PhysicalFiniteStep A c s hs B g ((purchasedSeedPath seed later) m) σ (fun r ↦ (params r).β) threshold ρ
                    (stageIndex entry i) (state i) (state (i+1))) ∧
                  (∀ i, ‖(state i).low A c s‖ < ρ/4) ∧
                  let maps := fun i ↦ installedPosition ((purchasedSeedPath seed later) m) (state i).position σ
                  let moves := fun i ↦ σ • PhysicalIterationState.move (state i) (state (i+1))
                  let P := fun x ↦ maps 0 x + ∑' i, moves i x
                  let t := fun i ↦ ((B (stageIndex entry i)).velocityPrice : ℝ)*(state i).amplitude^(1/3 : ℝ)
                  let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                  let price := physicalRunMetricPrice A auxiliary
                  Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                    PhysicalRunHeightConvergence (fun i ↦ project ∘ maps i) (project ∘ P) d tail
                      (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨seed,smoothSeed,embedded,seedRank,reserve,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_short_seed_terminal_material_run_of_smooth_prefix (κ := κ) (q := q) j β u hn A hA g auxiliary
  refine ⟨seed,smoothSeed,embedded,seedRank,reserve,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro windows carry demand baseRows baseKernel row bills primaryMove primaryError output top
    inputRates params analytic ha
  obtain ⟨B,shape,installed⟩ := run windows carry demand baseRows baseKernel row bills primaryMove primaryError
  refine ⟨B,shape,?_⟩
  intro threshold h hp hsmall
  obtain ⟨η,allowance,hη,positive,install⟩ := installed
  refine ⟨η,hη,?_⟩
  intro m rate
  obtain ⟨ampCap,hcap,buy⟩ := exists_physicalInstallation_chart_amplitude A m rate positive
  refine ⟨ampCap,hcap,?_⟩
  intro a small later debit width slope J₀ μ regular grade hμ hμ1 slopes widths measured
  let F₀ : ℕ → M → Y := (purchasedSeedPath seed later)
  have prefixSmooth (i : ℕ) (hi : i ≤ m) : ContMDiff IM 𝓘(ℝ,Y) ∞ (F₀ i) := by
    cases i with
    | zero => exact smoothSeed
    | succ i => exact regular i (by omega)
  have paid := buy a small F₀ width slope prefixSmooth slopes measured
  exact install later debit width slope m J₀ μ regular grade hμ hμ1 slopes widths paid

/-- The fourth terminal material supplier receives the normalized tensor of
the actual two returns at unit cost in the chart-priced run. -/
theorem exists_short_seed_chart_priced_terminal_run_with_fourth_source (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ seed : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Y) seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins (project ∘ seed) d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (windows : MixedPriceGeometry A) (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
        (demand : ℕ → ℕ) (baseRows : ℕ → Fin 3 → MixedInverseRates)
        (baseKernel : ℕ → Fin 3 → MaterialGridKernelCosts) (row : ℕ → Fin 3 → ℝ≥0)
        (bills : ℕ → NativeGridSeedCosts) (primaryMove primaryError : ℕ → ℝ),
        let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
        let top := fun r ↦ max (output r) (demand r)
        let inputRates := fun (r : ℕ) (i : Fin 3) ↦ MaterialGridKernelCosts.rates u (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1
        let params := fun (r : ℕ) ↦ pricedGridParameters (κ := κ) (q := q) j β u A windows r (top r) (inputRates r) (bills r)
        let analytic := fun (r : ℕ) ↦ commonMaterialGridCap (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)
        let ha : ∀ r, 0 < analytic r := fun r ↦ (commonMaterialGridCap_spec (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)).1
        ∃ B : ℕ → TransferBlock,
          ∃ shape : ∀ r : ℕ, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
            CorrectionSourceObservation A (B r) (quarticFeedbackOrder (top r) (nativeGridFeedbackDepth n r)),
          let threshold := physicalUniformThreshold A B analytic ρ hρ
          let h := physicalInitialAmplitude A B analytic ρ hρ
          let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
          let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (half_lt_self (zero_lt_one : (0 : ℝ) < 1))
          ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (rate : ℕ → ℝ≥0), ∃ ampCap : ℝ, 0 < ampCap ∧
            ∀ a : ℝ≥0, (a:ℝ) ≤ ampCap → ∀ (later : ℕ → M → Y)
              (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
              (width : ℕ → Pos) (slope : ℕ → ℝ) (J₀ : ℕ) (μ : ℝ),

              (∀ i < m, ContMDiff IM 𝓘(ℝ,Y) ∞ (later i)) → (B 0).grade ≤ J₀ →
              ∀ (hμ : 0 < μ) (hμ1 : μ ≤ 1), (∀ i < m, 0 < slope i) → (∀ i < m, (width i : ℝ) ≤ 1) →
              (∀ j < m, ∀ i z, z ∈ tsupport (A.cutoff i) →
                ‖((purchasedSeedPath seed later) (j+1)-(purchasedSeedPath seed later) j) ((A.chart i).symm z)‖ ≤ (width j:ℝ)*((a:ℝ)*rate j) ∧
                ‖fderiv ℝ (((purchasedSeedPath seed later) (j+1)-(purchasedSeedPath seed later) j) ∘ ((A.chart i).symm : X → M)) z‖ ≤ (a:ℝ)*rate j) →
              (∀ x v, |(originalResidual g ((purchasedSeedPath seed later) 0) x v v - ∑ i ∈ Finset.range m, debit i x v v)/μ^2| ≤
                η*g.inner x v v) →
              (∀ i < m, ∀ x v, |ActualMetricHistory.stageError (purchasedSeedPath seed later) debit slope i x v v| ≤
                initialStageTolerance μ slope m η i*g.inner x v v) →
              ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ (purchasedSeedPath seed later) 0) project ((purchasedSeedPath seed later) m) (cb/2) (db/4),
                I.K = m ∧ I.F = (purchasedSeedPath seed later) ∧ I.U = (fun i ↦ (purchasedSeedPath seed later) (i+1) - (purchasedSeedPath seed later) i) ∧
                ∃ smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ ((purchasedSeedPath seed later) m),
                ∀ cap : ℝ, 0 < cap → ∃ s : Pos, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
                ∀ c : «ι» → X,
                let σ := (s : ℝ)*μ
                (∀ r (p : PhysicalIterationState (n := n) (M := M)),
                  ∀ std : PhysicalIterationStandard A c s hs B g ((purchasedSeedPath seed later) m) σ r p,
                  p.amplitude ≤ threshold r → ∀ small : p.amplitude ≤ analytic r, ‖p.low A c s‖ < ρ →
                  let «D» := originalTransferDemand g (installedPosition ((purchasedSeedPath seed later) m) p.position σ) σ p.amplitude
                  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
                  let pair := smoothedCorrectionPair (B r).grade (p.width*p.amplitude^(B r).ε)
                    G.part G.chart G.cutoff p.position «D»
                  PhysicalImmersionGuard A c s μ upper floor ((purchasedSeedPath seed later) m) p.position →
                  PhysicalImmersionGuard A c s μ upper floor ((purchasedSeedPath seed later) m) pair.1 →
                  Reference.Draft.heightMargins (project ∘ installedPosition ((purchasedSeedPath seed later) m) p.position σ) d ((cb/2)/2) ((db/2)/2) →
                  Reference.Draft.heightMargins (project ∘ installedPosition ((purchasedSeedPath seed later) m) pair.1 σ) d ((cb/2)/2) ((db/2)/2) →
                  let base := physicalMixedSite A windows c s hs (B r) g ((purchasedSeedPath seed later) m) smooth μ hμ hμ1
                    r (params r).β (params r).beta_pos.le (params r).fine_width p
                    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
                  PhysicalIterationStandard.TerminalFourthSourceSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
                    (inverse := baseRows r) (kernel := baseKernel r) (cost := bills r) (terminalRow := row r)
                    (base := base) (m := top r) std rfl (shape r).2.1 small rfl carry
                    (output r) (primaryMove r) (primaryError r)) →
                ∃ (entry : ℕ → ℕ) (state : ℕ → PhysicalIterationState (n := n) (M := M)),
                  entry 0 = 0 ∧ StrictMono entry ∧ state 0 = PhysicalIterationState.first h hp hsmall ∧
                  (∀ i, PhysicalFiniteStep A c s hs B g ((purchasedSeedPath seed later) m) σ (fun r ↦ (params r).β) threshold ρ
                    (stageIndex entry i) (state i) (state (i+1))) ∧
                  (∀ i, ‖(state i).low A c s‖ < ρ/4) ∧
                  let maps := fun i ↦ installedPosition ((purchasedSeedPath seed later) m) (state i).position σ
                  let moves := fun i ↦ σ • PhysicalIterationState.move (state i) (state (i+1))
                  let P := fun x ↦ maps 0 x + ∑' i, moves i x
                  let t := fun i ↦ ((B (stageIndex entry i)).velocityPrice : ℝ)*(state i).amplitude^(1/3 : ℝ)
                  let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                  let price := physicalRunMetricPrice A auxiliary
                  Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                    PhysicalRunHeightConvergence (fun i ↦ project ∘ maps i) (project ∘ P) d tail
                      (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨seed,smoothSeed,embedded,seedRank,reserve,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_short_seed_chart_priced_terminal_material_run_with_metric (κ := κ) (q := q) j β u hn A hA g auxiliary
  refine ⟨seed,smoothSeed,embedded,seedRank,reserve,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro windows carry demand baseRows baseKernel row bills primaryMove primaryError output top
    inputRates params analytic ha
  obtain ⟨B,shape,installed⟩ := run windows carry demand baseRows baseKernel row bills primaryMove primaryError
  refine ⟨B,shape,?_⟩
  intro threshold h hp hsmall
  obtain ⟨η,positive,buy⟩ := installed
  refine ⟨η,positive,?_⟩
  intro m rate
  obtain ⟨ampCap,hcap,bounded⟩ := buy m rate
  refine ⟨ampCap,hcap,?_⟩
  intro a small later debit width slope J₀ μ regular grade hμ hμ1 slopes widths measured source errors
  let F₀ : ℕ → M → Y := (purchasedSeedPath seed later)
  obtain ⟨I,length,path,moves,smooth,scales⟩ :=
    bounded a small later debit width slope J₀ μ regular grade hμ hμ1 slopes widths measured source errors
  refine ⟨I,length,path,moves,smooth,?_⟩
  intro limit positiveLimit
  obtain ⟨s,scap,hs,atCenter⟩ := scales limit positiveLimit
  refine ⟨s,scap,hs,?_⟩
  intro c σ supply
  apply atCenter c
  intro r p std entry smallGrid low «D» G pair rawGuard smoothed rawHeight smoothedHeight
  let base := physicalMixedSite A windows c s hs (B r) g (F₀ m) smooth μ hμ hμ1
    r (params r).β (params r).beta_pos.le (params r).fine_width p
    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
  exact PhysicalIterationStandard.TerminalRunSupply.of_fourth_source_geometry
    (κ := κ) (q := q) (j := j) (β := β) (u := u) (inverse := baseRows r) (kernel := baseKernel r)
    (cost := bills r) (terminalRow := row r) (base := base) (m := top r) (std := std) (same := rfl)
    (exp := (shape r).2.1) (cap := smallGrid) (width := rfl) (carry := carry)
    (supply r p std entry smallGrid low rawGuard smoothed rawHeight smoothedHeight)

/-- Start at the original short seed and move its horizontal graph coordinates
while keeping the vertical height fixed. The same prepaid blocks receive the
terminal source factory and solve the guarded steps from this installation. -/
theorem exists_short_seed_fixed_height_terminal_run_with_fourth_source (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ seed : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Y) seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins (project ∘ seed) d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (windows : MixedPriceGeometry A) (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
        (demand : ℕ → ℕ) (baseRows : ℕ → Fin 3 → MixedInverseRates)
        (baseKernel : ℕ → Fin 3 → MaterialGridKernelCosts) (row : ℕ → Fin 3 → ℝ≥0)
        (bills : ℕ → NativeGridSeedCosts) (primaryMove primaryError : ℕ → ℝ),
        let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
        let top := fun r ↦ max (output r) (demand r)
        let inputRates := fun (r : ℕ) (i : Fin 3) ↦ MaterialGridKernelCosts.rates u (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1
        let params := fun (r : ℕ) ↦ pricedGridParameters (κ := κ) (q := q) j β u A windows r (top r) (inputRates r) (bills r)
        let analytic := fun (r : ℕ) ↦ commonMaterialGridCap (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)
        let ha : ∀ r, 0 < analytic r := fun r ↦ (commonMaterialGridCap_spec (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)).1
        ∃ B : ℕ → TransferBlock,
          ∃ shape : ∀ r : ℕ, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
            CorrectionSourceObservation A (B r) (quarticFeedbackOrder (top r) (nativeGridFeedbackDepth n r)),
          let threshold := physicalUniformThreshold A B analytic ρ hρ
          let h := physicalInitialAmplitude A B analytic ρ hρ
          let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
          let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (half_lt_self (zero_lt_one : (0 : ℝ) < 1))
          ∃ η : ℝ, 0 < η ∧ ∀ (horizontal : ℕ → M → E (2*n-1))
              (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
              (slope : ℕ → ℝ) (m : ℕ) (μ : ℝ),
              let vertical := project ∘ seed


              (0 < m → ContMDiff IM 𝓘(ℝ,E (2*n-1)) ∞ (horizontal (m-1))) →
              ∀ (hμ : 0 < μ) (hμ1 : μ ≤ 1), (∀ i < m, 0 < slope i) →
              (∀ x v, |(originalResidual g ((purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) 0) x v v - ∑ i ∈ Finset.range m, debit i x v v)/μ^2| ≤
                η*g.inner x v v) →
              (∀ i < m, ∀ x v, |ActualMetricHistory.stageError (purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) debit slope i x v v| ≤
                initialStageTolerance μ slope m η i*g.inner x v v) →
              ∃ I : Endpoint.FiniteInstallationTo auxiliary vertical project ((purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) m) (cb/2) (db/4),
                I.K = m ∧ I.F = (purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) ∧ I.U = (fun i ↦ (purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) (i+1) - (purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) i) ∧ I.lip = 0 ∧ I.value = 0 ∧
                ∃ smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ ((purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) m),
                ∀ cap : ℝ, 0 < cap → ∃ s : Pos, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
                ∀ c : «ι» → X,
                let σ := (s : ℝ)*μ
                (∀ r (p : PhysicalIterationState (n := n) (M := M)),
                  ∀ std : PhysicalIterationStandard A c s hs B g ((purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) m) σ r p,
                  p.amplitude ≤ threshold r → ∀ small : p.amplitude ≤ analytic r, ‖p.low A c s‖ < ρ →
                  let «D» := originalTransferDemand g (installedPosition ((purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) m) p.position σ) σ p.amplitude
                  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
                  let pair := smoothedCorrectionPair (B r).grade (p.width*p.amplitude^(B r).ε)
                    G.part G.chart G.cutoff p.position «D»
                  PhysicalImmersionGuard A c s μ upper floor ((purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) m) p.position →
                  PhysicalImmersionGuard A c s μ upper floor ((purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) m) pair.1 →
                  Reference.Draft.heightMargins (project ∘ installedPosition ((purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) m) p.position σ) d ((cb/2)/2) ((db/2)/2) →
                  Reference.Draft.heightMargins (project ∘ installedPosition ((purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) m) pair.1 σ) d ((cb/2)/2) ((db/2)/2) →
                  let base := physicalMixedSite A windows c s hs (B r) g ((purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) m) smooth μ hμ hμ1
                    r (params r).β (params r).beta_pos.le (params r).fine_width p
                    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
                  PhysicalIterationStandard.TerminalFourthSourceSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
                    (inverse := baseRows r) (kernel := baseKernel r) (cost := bills r) (terminalRow := row r)
                    (base := base) (m := top r) std rfl (shape r).2.1 small rfl carry
                    (output r) (primaryMove r) (primaryError r)) →
                ∃ (entry : ℕ → ℕ) (state : ℕ → PhysicalIterationState (n := n) (M := M)),
                  entry 0 = 0 ∧ StrictMono entry ∧ state 0 = PhysicalIterationState.first h hp hsmall ∧
                  (∀ i, PhysicalFiniteStep A c s hs B g ((purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) m) σ (fun r ↦ (params r).β) threshold ρ
                    (stageIndex entry i) (state i) (state (i+1))) ∧
                  (∀ i, ‖(state i).low A c s‖ < ρ/4) ∧
                  let maps := fun i ↦ installedPosition ((purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x))) m) (state i).position σ
                  let moves := fun i ↦ σ • PhysicalIterationState.move (state i) (state (i+1))
                  let P := fun x ↦ maps 0 x + ∑' i, moves i x
                  let t := fun i ↦ ((B (stageIndex entry i)).velocityPrice : ℝ)*(state i).amplitude^(1/3 : ℝ)
                  let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                  let price := physicalRunMetricPrice A auxiliary
                  Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                    PhysicalRunHeightConvergence (fun i ↦ project ∘ maps i) (project ∘ P) d tail
                      (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let project := Reference.criticalHeightReadout n hn
  obtain ⟨seed,height,read,smoothSeed,embedded,seedRank,reserve,smoothHeight,heightInjective,heightRank⟩ :=
    exists_short_critical_seed_with_height hn g
  subst height
  obtain ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_original_installation_guarded_quartic_run_with_metric A hA g auxiliary project (project ∘ seed)
      (smoothHeight.of_le (by simp)) heightInjective heightRank
  refine ⟨seed,smoothSeed,embedded,seedRank,reserve,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro windows carry demand baseRows baseKernel row bills primaryMove primaryError output top
    inputRates params analytic ha
  obtain ⟨B,shape,observations,produce⟩ := exists_reserved_prepaid_grid_packets_and_steps (κ := κ) (q := q)
    j β u A windows demand (fun r i ↦ (inputRates r i).buffered)
    (fun r ↦ (bills r).physicalAtlasPrices A windows.window windows.closed windows.inside r (top r))
    (fun _ ↦ nativeGridCountRate «ι» n) (fun r ↦ (bills r).primaryCount.coefficient) primaryMove primaryError
  refine ⟨B,shape,?_⟩
  intro threshold h hp hsmall
  obtain ⟨η,hη,install⟩ := run B (fun r ↦ (shape r).1) (fun r ↦ (shape r).2.1)
    (fun r ↦ (params r).β) analytic ha (fun r ↦ (params r).beta_pos.le) (fun r ↦ (params r).fine_width)
  refine ⟨η,hη,?_⟩
  intro horizontal debit slope m μ vertical regular hμ hμ1 slopes source errors
  let F₀ : ℕ → M → Y := (purchasedSeedPath seed (fun k x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal k) vertical 1 x)))
  have held (k : ℕ) (_ : k ≤ m) : project ∘ F₀ k = vertical := by
    cases k with
    | zero => rfl
    | succ k =>
      funext x
      exact (Reference.criticalHeightReadout_graph hn (horizontal k) vertical 1 x).trans (one_smul ℝ _)
  have smoothAt (k : ℕ)
      (last : 0 < k → ContMDiff IM 𝓘(ℝ,E (2*n-1)) ∞ (horizontal (k-1))) :
      ContMDiff IM 𝓘(ℝ,Y) ∞ (F₀ k) := by
    cases k with
    | zero => exact smoothSeed
    | succ k =>
      have hh : ContMDiff IM 𝓘(ℝ,E (2*n-1)) ∞ (horizontal k) := last (Nat.zero_lt_succ k)
      exact (Reference.criticalGraphCoordinates n hn).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp
        (Reference.contMDiff_referenceGraph hh smoothHeight 1)
  have smooth := smoothAt m regular
  obtain ⟨I,length,path,moves,lip,value⟩ :=
    exists_physicalInstallationTo_of_preserved_height auxiliary project vertical F₀ m
      (half_pos margins.1).le (div_nonneg margins.2.1.le (by norm_num : (0:ℝ) ≤ 4)) held
  refine ⟨I,length,path,moves,lip,value,smooth,?_⟩
  intro cap hcap
  obtain ⟨s,scap,hs,atCenter⟩ := install F₀ debit slope m (B 0).grade μ le_rfl smooth hμ hμ1 slopes source errors I cap hcap
  refine ⟨s,scap,hs,?_⟩
  intro c σ supply
  apply atCenter c (observations c s hs)
  intro r p standard entry low scale «D» G pair rawGuard smoothed rawHeight smoothedHeight
  have small : p.amplitude ≤ analytic r :=
    entry.trans (physicalUniformThreshold_spec A B analytic ρ hρ ha r).2.2.1
  let base := physicalMixedSite A windows c s hs (B r) g (F₀ m) smooth μ hμ hμ1
    r (params r).β (params r).beta_pos.le (params r).fine_width p
    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
  have ready := PhysicalIterationStandard.TerminalRunSupply.of_fourth_source_geometry
    (κ := κ) (q := q) (j := j) (β := β) (u := u) (inverse := baseRows r) (kernel := baseKernel r)
    (cost := bills r) (terminalRow := row r) (base := base) (m := top r) (std := standard) (same := rfl)
    (exp := (shape r).2.1) (cap := small) (width := rfl) (carry := carry)
    (supply r p standard entry small low rawGuard smoothed rawHeight smoothedHeight)
  obtain ⟨phase,wave,U,second,third,fourth,_,primary⟩ :=
    PhysicalIterationStandard.TerminalRunSupply.paid (κ := κ) (q := q) (j := j) (β := β) (u := u)
      (inverse := baseRows r) (kernel := baseKernel r) (cost := bills r) (terminalRow := row r)
      (base := base) (m := top r) (std := standard) (same := rfl) (exp := (shape r).2.1)
      (cap := small) (width := rfl) (carry := carry) ready
  exact (produce c s hs g (F₀ m) smooth μ hμ hμ1 threshold ρ r p
    (fun a k z ↦ phase k ((base.chart a).symm z)) (fun _ ↦ wave)
    U second third fourth primary standard entry low).1

section MaterialRunInitialJets

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) materialRunFormSeminorm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] : SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

/-- The fixed-height graph has controlled metric and initial native derivatives
on the radius of the installed run. Its material factory can read these bounds
at every center of the very same prepaid blocks. -/
theorem exists_short_seed_terminal_material_run_with_initial_jet_bounds (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ refUpper refFloor : ℝ, 0 < refUpper ∧ 0 < refFloor ∧
    ∃ seed : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Y) seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins (project ∘ seed) d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (windows : MixedPriceGeometry A) (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
        (demand : ℕ → ℕ) (baseRows : ℕ → Fin 3 → MixedInverseRates)
        (baseKernel : ℕ → Fin 3 → MaterialGridKernelCosts) (row : ℕ → Fin 3 → ℝ≥0)
        (bills : ℕ → NativeGridSeedCosts) (primaryMove primaryError : ℕ → ℝ),
        let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
        let top := fun r ↦ max (output r) (demand r)
        let inputRates := fun (r : ℕ) (i : Fin 3) ↦ MaterialGridKernelCosts.rates u (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1
        let params := fun (r : ℕ) ↦ pricedGridParameters (κ := κ) (q := q) j β u A windows r (top r) (inputRates r) (bills r)
        let analytic := fun (r : ℕ) ↦ commonMaterialGridCap (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)
        let ha : ∀ r, 0 < analytic r := fun r ↦ (commonMaterialGridCap_spec (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)).1
        ∃ B : ℕ → TransferBlock,
          ∃ shape : ∀ r : ℕ, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
            CorrectionSourceObservation A (B r) (quarticFeedbackOrder (top r) (nativeGridFeedbackDepth n r)),
          let threshold := physicalUniformThreshold A B analytic ρ hρ
          let h := physicalInitialAmplitude A B analytic ρ hρ
          let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
          let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (half_lt_self (zero_lt_one : (0 : ℝ) < 1))
          ∃ η : ℝ, 0 < η ∧ ∃ (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar),
            project ∘ Fstar = project ∘ seed ∧
            (∀ x v, |originalResidual g Fstar x v v| ≤ η*g.inner x v v) ∧
            (∀ x v, (1/2:ℝ)*g.inner x v v ≤ inducedMetric (I := IM) Fstar x v v ∧
              inducedMetric (I := IM) Fstar x v v ≤ g.inner x v v) ∧
            ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ seed) project Fstar (cb/2) (db/4),
              I.K = 0 ∧ I.F = (fun _ ↦ Fstar) ∧ I.U = 0 ∧ I.lip = 0 ∧ I.value = 0 ∧
                ∀ N : ℕ, ∀ cap : ℝ, 0 < cap → ∃ s : Pos, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
                ∀ c : «ι» → X,
                let initial : Prop := ∀ i, ∀ y ∈ A.observationSet c s i,
                  let native := nativePosition (Fstar ∘ ((A.chart i).symm : X → M)) (c i) s
                  fderiv ℝ native y ∈ FirstJetClass.firstJets refUpper refFloor ∧
                    (∀ k, 2 ≤ k → k ≤ max N (B 0).grade → ‖iteratedFDeriv ℝ k native y‖ ≤ h) ∧
                    ∀ k, 1 ≤ k → k ≤ max N (B 0).grade →
                      ‖iteratedFDeriv ℝ k (fun z ↦ chartTensorField (A.chart i) (originalResidual g Fstar)
                        (c i + (s:ℝ) • z)) y‖ ≤ h
                let σ := (s : ℝ)*(1 : ℝ)
                initial ∧ ((initial → ∀ r (p : PhysicalIterationState (n := n) (M := M)),
                  ∀ std : PhysicalIterationStandard A c s hs B g Fstar σ r p,
                  p.amplitude ≤ threshold r → ∀ small : p.amplitude ≤ analytic r, ‖p.low A c s‖ < ρ →
                  let «D» := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
                  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
                  let pair := smoothedCorrectionPair (B r).grade (p.width*p.amplitude^(B r).ε)
                    G.part G.chart G.cutoff p.position «D»
                  PhysicalImmersionGuard A c s 1 upper floor Fstar p.position →
                  PhysicalImmersionGuard A c s 1 upper floor Fstar pair.1 →
                  Reference.Draft.heightMargins (project ∘ installedPosition Fstar p.position σ) d ((cb/2)/2) ((db/2)/2) →
                  Reference.Draft.heightMargins (project ∘ installedPosition Fstar pair.1 σ) d ((cb/2)/2) ((db/2)/2) →
                  let base := physicalMixedSite A windows c s hs (B r) g Fstar smooth 1 zero_lt_one le_rfl
                    r (params r).β (params r).beta_pos.le (params r).fine_width p
                    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
                  PhysicalIterationStandard.TerminalFourthSourceSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
                    (inverse := baseRows r) (kernel := baseKernel r) (cost := bills r) (terminalRow := row r)
                    (base := base) (m := top r) (B := B) (metric := g) (Fstar := Fstar) (σ := σ) (r := r) (p := p) std rfl (shape r).2.1 small rfl carry
                    (output r) (primaryMove r) (primaryError r) ∨
                  PhysicalIterationStandard.MaterialFactorySupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
                    (inverse := baseRows r) (kernel := baseKernel r) (cost := bills r) (terminalRow := row r)
                    (base := base) (m := top r) (B := B) (metric := g) (Fstar := Fstar) (σ := σ) (r := r) (p := p) std (output r) (primaryMove r) (primaryError r)) →
                ∃ (entry : ℕ → ℕ) (state : ℕ → PhysicalIterationState (n := n) (M := M)),
                  entry 0 = 0 ∧ StrictMono entry ∧ state 0 = PhysicalIterationState.first h hp hsmall ∧
                  (∀ i, PhysicalFiniteStep A c s hs B g Fstar σ (fun r ↦ (params r).β) threshold ρ
                    (stageIndex entry i) (state i) (state (i+1))) ∧
                  (∀ i, ‖(state i).low A c s‖ < ρ/4) ∧
                  let maps := fun i ↦ installedPosition Fstar (state i).position σ
                  let moves := fun i ↦ σ • PhysicalIterationState.move (state i) (state (i+1))
                  let P := fun x ↦ maps 0 x + ∑' i, moves i x
                  let t := fun i ↦ ((B (stageIndex entry i)).velocityPrice : ℝ)*(state i).amplitude^(1/3 : ℝ)
                  let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                  let price := physicalRunMetricPrice A auxiliary
                  Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                    PhysicalRunHeightConvergence (fun i ↦ project ∘ maps i) (project ∘ P) d tail
                      (‖project‖*price) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2)) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let project := Reference.criticalHeightReadout n hn
  obtain ⟨refUpper,hUpper,refFloor,hFloor,first⟩ :=
    NativeEllipticity.exists_finite_native_firstJetClass g A.chart A.smoothChart
      (fun i ↦ tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff
  obtain ⟨seed,H,read,smoothSeed,embedded,seedRank,short,heightSmooth,heightInjective,heightRank⟩ :=
    exists_short_critical_seed_with_height hn g
  subst H
  obtain ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_original_installation_guarded_quartic_run_with_metric A hA g auxiliary project (project ∘ seed)
      (heightSmooth.of_le (by simp)) heightInjective heightRank
  refine ⟨refUpper,refFloor,hUpper,hFloor,seed,smoothSeed,embedded,seedRank,short,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro windows carry demand baseRows baseKernel row bills primaryMove primaryError output top
    inputRates params analytic ha
  obtain ⟨B,shape,observations,produce⟩ := exists_reserved_prepaid_grid_packets_and_steps (κ := κ) (q := q)
    j β u A windows demand (fun r i ↦ (inputRates r i).buffered)
    (fun r ↦ (bills r).physicalAtlasPrices A windows.window windows.closed windows.inside r (top r))
    (fun _ ↦ nativeGridCountRate «ι» n) (fun r ↦ (bills r).primaryCount.coefficient) primaryMove primaryError
  refine ⟨B,shape,?_⟩
  intro threshold h hp hsmall
  obtain ⟨η,hη,install⟩ := run B (fun r ↦ (shape r).1) (fun r ↦ (shape r).2.1)
    (fun r ↦ (params r).β) analytic ha (fun r ↦ (params r).beta_pos.le) (fun r ↦ (params r).fine_width)
  obtain ⟨Fstar,smooth,height,metricBounds⟩ := exists_small_residual_graph_with_metric_bounds
    hn g seed (project ∘ seed) rfl smoothSeed short heightSmooth η hη
  have accuracy := fun x v ↦ (metricBounds x v).1
  have relative (x : M) (v : TangentSpace IM x) :
      |originalResidual g Fstar x v v| ≤ (1/2:ℝ)*g.inner x v v := by
    obtain ⟨lower,upperBound⟩ := (metricBounds x v).2
    change |g.inner x v v - inducedMetric (I := IM) Fstar x v v| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr upperBound)]
    linarith only [lower]
  let F : ℕ → M → Y := fun _ ↦ Fstar
  let debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M := fun _ _ ↦ 0
  obtain ⟨I,length,path,moves,lip,value⟩ :=
    exists_physicalInstallationTo_of_preserved_height auxiliary project (project ∘ seed) F 0
      (half_pos margins.1).le (div_nonneg margins.2.1.le (by norm_num : (0:ℝ) ≤ 4)) (fun _ _ ↦ height)
  have still : I.U = 0 := by
    rw [moves]
    funext k x
    exact sub_self (Fstar x)
  refine ⟨η,hη,Fstar,smooth,height,accuracy,fun x v ↦ (metricBounds x v).2,I,length,path,still,lip,value,?_⟩
  intro N cap hcap
  obtain ⟨rad,hrad,slow⟩ := exists_finite_native_slow_radius Fstar smooth A.chart A.smoothChart
    (fun i ↦ chartTensorField (A.chart i) (originalResidual g Fstar))
    (fun i ↦ chartTensorField_originalResidual_contDiffOn (A.chart i) (A.smoothChart i) g Fstar smooth)
    (fun i ↦ tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff 1 h zero_lt_one hp (max N (B 0).grade)
  obtain ⟨s,hsize,hs,atCenter⟩ :=
    install F debit (fun _ ↦ 1) 0 (B 0).grade 1 le_rfl smooth zero_lt_one le_rfl
      (fun k hk ↦ (Nat.not_lt_zero k hk).elim)
      (fun x v ↦ by simpa only [F,Finset.range_zero,Finset.sum_empty,sub_zero,one_pow,div_one] using accuracy x v)
      (fun k hk ↦ (Nat.not_lt_zero k hk).elim) I (min cap rad) (lt_min hcap hrad)
  refine ⟨s,hsize.trans (min_le_left _ _),hs,?_⟩
  intro c initial σ
  have nativeJets : initial := by
    intro i y hy native
    have physical : c i + (s:ℝ) • y ∈ tsupport (A.cutoff i) := by
      change y ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at hy
      rwa [nativeOuterCutoff_tsupport] at hy
    obtain ⟨position,tensor⟩ := slow i s (hsize.trans (min_le_right _ _)) (c i) y physical
    refine ⟨first Fstar smooth relative i (c i) s y physical,?_,?_⟩
    · intro k hk horder
      simpa only [div_one] using position k hk horder
    · intro k hk horder
      simpa only [one_pow,inv_one,one_smul] using tensor k hk horder
  refine ⟨nativeJets,?_⟩
  intro factory
  have supply := factory nativeJets
  have packets : GuardedPhysicalQuarticPackets A c s hs B g Fstar 1 (fun r ↦ (params r).β)
      threshold ρ upper floor project (fun x y : M ↦ (riemannianEDist IM x y).toReal) ((cb/2)/2) ((db/2)/2) := by
    intro r p standard entry low scale «D» G pair rawGuard smoothed rawHeight smoothedHeight
    have small : p.amplitude ≤ analytic r :=
      entry.trans (physicalUniformThreshold_spec A B analytic ρ hρ ha r).2.2.1
    let base := physicalMixedSite A windows c s hs (B r) g Fstar smooth 1 zero_lt_one le_rfl
      r (params r).β (params r).beta_pos.le (params r).fine_width p
      (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
    obtain ⟨phase,wave,U,second,third,fourth,_,primary⟩ :=
      terminalPaidStages_of_fourth_source_or_material (κ := κ) (q := q) (j := j) (β := β) (u := u)
        (inverse := baseRows r) (kernel := baseKernel r) (cost := bills r) (terminalRow := row r)
        (base := base) (m := top r) (std := standard) rfl (shape r).2.1 small rfl carry
        (supply r p standard entry small low rawGuard smoothed rawHeight smoothedHeight)
    exact (produce c s hs g Fstar smooth 1 zero_lt_one le_rfl threshold ρ r p
      (fun a k z ↦ phase k ((base.chart a).symm z)) (fun _ ↦ wave)
      U second third fourth primary standard entry low).1
  simpa only [F,σ,mul_one] using atCenter c (observations c s hs) packets

/-- The data priced at one physical block before its grid is elected. -/
structure TerminalMaterialBlockPrices where
  demand : ℕ
  inverse : Fin 3 → MixedInverseRates
  kernel : Fin 3 → MaterialGridKernelCosts
  row : Fin 3 → ℝ≥0
  bills : NativeGridSeedCosts
  primaryMove : ℝ
  primaryError : ℝ

local notation "nextGradeₜ" => (fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1)))
local notation "topOrderₜ" => (fun (r : ℕ) (T : TerminalMaterialBlockPrices) ↦ max (nextGradeₜ r) T.demand)
local notation "terminalBooksₜ" => (fun (T : TerminalMaterialBlockPrices) (i : Fin 3) ↦
  terminalMaterialRowBooks (T.inverse i) (T.kernel i) (T.row i))
local notation "inputRatesₜ" => (fun (T : TerminalMaterialBlockPrices) (i : Fin 3) ↦
  MaterialGridKernelCosts.rates u (terminalBooksₜ T i).1)
local notation "parametersₜ" => (fun (A : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry A)
  (r : ℕ) (T : TerminalMaterialBlockPrices) ↦
  pricedGridParameters (κ := κ) (q := q) j β u A win r (topOrderₜ r T) (inputRatesₜ T) T.bills)
local notation "analyticCapₜ" => (fun (A : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry A)
  (r : ℕ) (T : TerminalMaterialBlockPrices) ↦
  commonMaterialGridCap (κ := κ) (q := q) j β u (fun i ↦ (terminalBooksₜ T i).1)
    (fun i ↦ (terminalBooksₜ T i).2) T.bills A win r (topOrderₜ r T))

/-- Pay the quartic return of the installed endpoint on its chosen blocks.
The common-grid cap and the installed amplitude are enforced on every
state requested by the finite exit system. -/
theorem quarticReturnAvailable_of_terminal_material_on_blocks
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
    (chosen : Endpoint.PhysicalTransferBlocks A) (plan : ℕ → TerminalMaterialBlockPrices)
    (shape : ∀ r, (chosen.block r).grade = Checks.outputGrade (blockExponent r) ∧
      (chosen.block r).ε = blockExponent r/2048)
    (source : ∀ r, CorrectionSourceObservation A (chosen.block r)
      (quarticFeedbackOrder (topOrderₜ r (plan r)) (nativeGridFeedbackDepth n r)))
    (c : «ι» → X) (s : Pos) (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M)
    (Fout : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1) (budget : ℕ → ℝ) (paid : ∀ r, 0 < budget r)
    (ρ : ℝ) (hρ : 0 < ρ) (h : ℝ) (hp : 0 < h)
    (entered : h ≤ Endpoint.finiteExitCap A chosen budget ρ hρ 0) :
    let params := fun r ↦ parametersₜ A windows r (plan r)
    let common := fun r ↦ analyticCapₜ A windows r (plan r)
    let rates := fun r ↦ prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r
      (topOrderₜ r (plan r)) (nativeGridFeedbackDepth n r) (fun i ↦ (inputRatesₜ (plan r) i).buffered)
      ((plan r).bills.physicalAtlasPrices A windows.window windows.closed windows.inside r (topOrderₜ r (plan r)))
      (nativeGridCountRate «ι» n) (params r)
    let total := fun r ↦ earlyMixedTotals (κ := κ) (q := q) j β u A windows (topOrderₜ r (plan r))
      (nativeGridFeedbackDepth n r) (fun i ↦ (inputRatesₜ (plan r) i).buffered) (rates r)
      (plan r).bills.primaryCount.coefficient (plan r).primaryMove (plan r).primaryError
    let analytic := fun r ↦ min (min (budget r) (common r)) h
    let cap := Endpoint.finiteExitCap A chosen analytic ρ hρ
    let σ := (s:ℝ)*μ
    (∀ r, 4*(total r).1 ≤ (chosen.block r).velocityPrice) →
    (∀ r, 4*(total r).2+2^(nextGradeₜ r)*(10*(total r).1^2) ≤ (chosen.block r).comparisonPrice) →
    h ≤ common 0 →
    (∀ r (p : PhysicalIterationState (n := n) (M := M))
      (std : PhysicalIterationStandard A c s hs chosen.block g Fout σ r p),
      p.amplitude ≤ h → p.amplitude ≤ Endpoint.finiteExitCap A chosen budget ρ hρ r →
      ∀ small : p.amplitude ≤ common r, ‖p.low A c s‖ < ρ →
      let base := physicalMixedSite A windows c s hs (chosen.block r) g Fout smooth μ hμ unit
        r (params r).β (params r).beta_pos.le (params r).fine_width p
        (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
      PhysicalIterationStandard.TerminalFourthSourceSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
        (inverse := (plan r).inverse) (kernel := (plan r).kernel) (cost := (plan r).bills) (terminalRow := (plan r).row)
        (base := base) (m := topOrderₜ r (plan r)) std rfl (shape r).2 small rfl carry
        (nextGradeₜ r) (plan r).primaryMove (plan r).primaryError ∨
      PhysicalIterationStandard.MaterialFactorySupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
        (inverse := (plan r).inverse) (kernel := (plan r).kernel) (cost := (plan r).bills) (terminalRow := (plan r).row)
        (base := base) (m := topOrderₜ r (plan r)) std (nextGradeₜ r) (plan r).primaryMove (plan r).primaryError) →
    (∀ r, 0 < analytic r) ∧ h ≤ cap 0 ∧
    Endpoint.QuarticReturnAvailable A c s hs chosen.block g Fout σ (fun r ↦ (params r).β) cap ρ ∧
      ((∀ i z, |A.cutoff i z| ≤ 1) →
        (Endpoint.finiteExitSystem A c s hs chosen.block g Fout σ (fun r ↦ (params r).β) cap ρ).Continuation cap ρ) := by
  intro params common rates total analytic cap σ move comparison first factory
  obtain ⟨_,observations,produce⟩ := reserved_prepaid_grid_packets_and_steps_on_blocks (κ := κ) (q := q)
    j β u A windows chosen.block (fun r ↦ (plan r).demand) (fun r i ↦ (inputRatesₜ (plan r) i).buffered)
    (fun r ↦ (plan r).bills.physicalAtlasPrices A windows.window windows.closed windows.inside r (topOrderₜ r (plan r)))
    (fun _ ↦ nativeGridCountRate «ι» n) (fun r ↦ (plan r).bills.primaryCount.coefficient)
    (fun r ↦ (plan r).primaryMove) (fun r ↦ (plan r).primaryError) shape move comparison source
  let joint := fun r ↦ min (budget r) (common r)
  have jointPos (r : ℕ) : 0 < joint r := lt_min (paid r)
    (commonMaterialGridCap_spec (κ := κ) (q := q) j β u (fun i ↦ (terminalBooksₜ (plan r) i).1)
      (fun i ↦ (terminalBooksₜ (plan r) i).2) (plan r).bills A windows r (topOrderₜ r (plan r))).1
  have pull (a b c d e : ℝ) :
      min (min (min (min a e) b) c) d = min (min (min (min a b) c) d) e := by
    simp only [min_assoc, min_left_comm, min_comm]
  have split (r : ℕ) : Endpoint.finiteExitCap A chosen joint ρ hρ r =
      min (Endpoint.finiteExitCap A chosen budget ρ hρ r) (common r) := by
    dsimp only [joint, Endpoint.finiteExitCap, Endpoint.localConstructionCap,
      Endpoint.PhysicalTransferBlocks.analyticCap, physicalUniformThreshold]
    exact pull (budget r) _ _ _ (common r)
  have start : h ≤ Endpoint.finiteExitCap A chosen joint ρ hρ 0 := (split 0).symm ▸ le_min entered first
  obtain ⟨positive,initial,available⟩ := quarticReturnAvailable_at_installed_amplitude A chosen c s hs
    g Fout σ (fun r ↦ (params r).β) joint jointPos ρ hρ h hp start (by
      intro r p std bound fits low
      obtain ⟨entry,small⟩ := le_min_iff.mp (fits.trans_eq (split r))
      let base := physicalMixedSite A windows c s hs (chosen.block r) g Fout smooth μ hμ unit
        r (params r).β (params r).beta_pos.le (params r).fine_width p
        (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
      obtain ⟨phase,wave,U,second,third,fourth,_,primary⟩ :=
        terminalPaidStages_of_fourth_source_or_material (κ := κ) (q := q) (j := j) (β := β) (u := u)
          (inverse := (plan r).inverse) (kernel := (plan r).kernel) (cost := (plan r).bills)
          (terminalRow := (plan r).row) (base := base) (m := topOrderₜ r (plan r)) (std := std)
          rfl (shape r).2 small rfl carry (factory r p std bound entry small low)
      exact (produce c s hs g Fout smooth μ hμ unit (Endpoint.finiteExitCap A chosen joint ρ hρ) ρ r p
        (fun a k z ↦ phase k ((base.chart a).symm z)) (fun _ ↦ wave)
        U second third fourth primary std fits low).1)
  refine ⟨positive,initial,available,fun hA ↦ ?_⟩
  exact Endpoint.finiteExitContinuation_of_quartic A hA chosen (fun r ↦ (shape r).1) (fun r ↦ (shape r).2)
    c s hs (observations c s hs) g Fout smooth σ (mul_pos s.property hμ).ne' analytic (fun r ↦ (params r).β)
    positive (fun r ↦ (params r).beta_pos.le) (fun r ↦ (params r).fine_width) ρ hρ available

#print axioms quarticReturnAvailable_of_terminal_material_on_blocks

/-- The initial graph and its chart radius use only the actual first material
purchase. The rest of the price sequence can be supplied at the attained
graph, radius and centers. Every reached step uses its own material factory. -/
theorem exists_short_seed_terminal_material_run_with_late_prices (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ refUpper refFloor : ℝ, 0 < refUpper ∧ 0 < refFloor ∧
    ∃ seed : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Y) seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins (project ∘ seed) d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (windows : MixedPriceGeometry A) (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
        (first : TerminalMaterialBlockPrices),
        let firstCap := analyticCapₜ A windows 0 first
        let positive : 0 < firstCap := (commonMaterialGridCap_spec (κ := κ) (q := q) j β u
          (fun i ↦ (terminalBooksₜ first i).1) (fun i ↦ (terminalBooksₜ first i).2) first.bills
          A windows 0 (topOrderₜ 0 first)).1
        let firstRates := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β u 0
          (topOrderₜ 0 first) (nativeGridFeedbackDepth n 0) (fun i ↦ (inputRatesₜ first i).buffered)
          (first.bills.physicalAtlasPrices A windows.window windows.closed windows.inside 0 (topOrderₜ 0 first))
          (nativeGridCountRate «ι» n) (parametersₜ A windows 0 first)
        let firstTotal := earlyMixedTotals (κ := κ) (q := q) j β u A windows (topOrderₜ 0 first)
          (nativeGridFeedbackDepth n 0) (fun i ↦ (inputRatesₜ first i).buffered) firstRates
          first.bills.primaryCount.coefficient first.primaryMove first.primaryError
        ∃ firstBlock : TransferBlock, firstBlock.grade = Checks.outputGrade (blockExponent 0) ∧
          firstBlock.ε = blockExponent 0/2048 ∧
          4*firstTotal.1 ≤ firstBlock.velocityPrice ∧
          4*firstTotal.2+2^(nextGradeₜ 0)*(10*firstTotal.1^2) ≤ firstBlock.comparisonPrice ∧
          CorrectionSourceObservation A firstBlock (quarticFeedbackOrder (topOrderₜ 0 first) (nativeGridFeedbackDepth n 0)) ∧
          let h := physicalInitialAmplitude A (fun _ ↦ firstBlock) (fun _ ↦ firstCap) ρ hρ
          let hp : 0 < h := (physicalInitialAmplitude_spec A (fun _ ↦ firstBlock) (fun _ ↦ firstCap)
            ρ hρ (fun _ ↦ positive)).1
          let hsmall : h < 1 := (physicalInitialAmplitude_spec A (fun _ ↦ firstBlock) (fun _ ↦ firstCap)
            ρ hρ (fun _ ↦ positive)).2.1.trans_lt (half_lt_self (zero_lt_one : (0 : ℝ) < 1))
          ∃ η : ℝ, 0 < η ∧ ∃ (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar),
            project ∘ Fstar = project ∘ seed ∧
            (∀ x v, |originalResidual g Fstar x v v| ≤ η*g.inner x v v) ∧
            (∀ x v, (1/2:ℝ)*g.inner x v v ≤ inducedMetric (I := IM) Fstar x v v ∧
              inducedMetric (I := IM) Fstar x v v ≤ g.inner x v v) ∧
            ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ seed) project Fstar (cb/2) (db/4),
              I.K = 0 ∧ I.F = (fun _ ↦ Fstar) ∧ I.U = 0 ∧ I.lip = 0 ∧ I.value = 0 ∧
                ∀ N : ℕ, ∀ cap : ℝ, 0 < cap → ∃ s : Pos, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
                ∀ c : «ι» → X,
                let initial : Prop := ∀ i, ∀ y ∈ A.observationSet c s i,
                  let native := nativePosition (Fstar ∘ ((A.chart i).symm : X → M)) (c i) s
                  fderiv ℝ native y ∈ FirstJetClass.firstJets refUpper refFloor ∧
                    (∀ k, 2 ≤ k → k ≤ max N firstBlock.grade → ‖iteratedFDeriv ℝ k native y‖ ≤ h) ∧
                    ∀ k, 1 ≤ k → k ≤ max N firstBlock.grade →
                      ‖iteratedFDeriv ℝ k (fun z ↦ chartTensorField (A.chart i) (originalResidual g Fstar)
                        (c i + (s:ℝ) • z)) y‖ ≤ h
                initial ∧ ∀ tail : ℕ → TerminalMaterialBlockPrices,
                let plan : ℕ → TerminalMaterialBlockPrices := fun k ↦ Nat.casesOn (motive := fun _ ↦ TerminalMaterialBlockPrices) k first tail
                let params := fun r ↦ parametersₜ A windows r (plan r)
                let analytic := fun r ↦ analyticCapₜ A windows r (plan r)
                ∃ B : ℕ → TransferBlock, B 0 = firstBlock ∧
                ∃ shape : ∀ r : ℕ, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
                    CorrectionSourceObservation A (B r) (quarticFeedbackOrder (topOrderₜ r (plan r)) (nativeGridFeedbackDepth n r)),
                let threshold := physicalUniformThreshold A B analytic ρ hρ
                let initialEntry := PhysicalEntryAtScale A c s hs B g Fstar 1 h hp hsmall threshold ρ (max N firstBlock.grade)
                let σ := (s : ℝ) * (1 : ℝ)
                physicalInitialAmplitude A B analytic ρ hρ = h ∧ initialEntry ∧
                ((initial → initialEntry → ∀ r (p : PhysicalIterationState (n := n) (M := M)),
                  ∀ std : PhysicalIterationStandard A c s hs B g Fstar σ r p,
                  p.amplitude ≤ threshold r → ∀ small : p.amplitude ≤ analytic r, ‖p.low A c s‖ < ρ →
                  let «D» := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
                  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
                  let pair := smoothedCorrectionPair (B r).grade (p.width*p.amplitude^(B r).ε)
                    G.part G.chart G.cutoff p.position «D»
                  PhysicalImmersionGuard A c s 1 upper floor Fstar p.position →
                  PhysicalImmersionGuard A c s 1 upper floor Fstar pair.1 →
                  Reference.Draft.heightMargins (project ∘ installedPosition Fstar p.position σ) d ((cb/2)/2) ((db/2)/2) →
                  Reference.Draft.heightMargins (project ∘ installedPosition Fstar pair.1 σ) d ((cb/2)/2) ((db/2)/2) →
                  let base := physicalMixedSite A windows c s hs (B r) g Fstar smooth 1 zero_lt_one le_rfl
                    r (params r).β (params r).beta_pos.le (params r).fine_width p
                    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
                  PhysicalIterationStandard.TerminalFourthSourceSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
                    (inverse := (plan r).inverse) (kernel := (plan r).kernel) (cost := (plan r).bills) (terminalRow := (plan r).row)
                    (base := base) (m := topOrderₜ r (plan r)) std rfl (shape r).2.1 small rfl carry
                    (nextGradeₜ r) ((plan r).primaryMove) ((plan r).primaryError) ∨
                  PhysicalIterationStandard.MaterialFactorySupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
                    (inverse := (plan r).inverse) (kernel := (plan r).kernel) (cost := (plan r).bills) (terminalRow := (plan r).row)
                    (base := base) (m := topOrderₜ r (plan r)) std (nextGradeₜ r) ((plan r).primaryMove) ((plan r).primaryError)) →
                ∃ (entry : ℕ → ℕ) (state : ℕ → PhysicalIterationState (n := n) (M := M)),
                  entry 0 = 0 ∧ StrictMono entry ∧ state 0 = PhysicalIterationState.first h hp hsmall ∧
                  (∀ i, PhysicalFiniteStep A c s hs B g Fstar σ (fun r ↦ (params r).β) threshold ρ
                    (stageIndex entry i) (state i) (state (i+1))) ∧
                  (∀ i, ‖(state i).low A c s‖ < ρ/4) ∧
                  let maps := fun i ↦ installedPosition Fstar (state i).position σ
                  let moves := fun i ↦ σ • PhysicalIterationState.move (state i) (state (i+1))
                  let P := fun x ↦ maps 0 x + ∑' i, moves i x
                  let t := fun i ↦ ((B (stageIndex entry i)).velocityPrice : ℝ)*(state i).amplitude^(1/3 : ℝ)
                  let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                  let price := physicalRunMetricPrice A auxiliary
                  Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                    PhysicalRunHeightConvergence (fun i ↦ project ∘ maps i) (project ∘ P) d tail
                      (‖project‖*price) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2)) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let project := Reference.criticalHeightReadout n hn
  obtain ⟨refUpper,refFloor,hUpper,hFloor,seed,H,read,smoothSeed,embedded,rank,short,_,_,_,
    cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,prepare⟩ :=
    exists_short_seed_guarded_run_with_late_blocks hn A hA g auxiliary
  subst H
  refine ⟨refUpper,refFloor,hUpper,hFloor,seed,smoothSeed,embedded,rank,short,
    cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro windows carry first firstCap positive firstRates firstTotal
  obtain ⟨firstBlock,grade,exponent,move,comparison,observeFirst,hcuts⟩ :=
    exists_reserved_prepaid_grid_block (κ := κ) (q := q) j β u A windows 0 (nextGradeₜ 0) first.demand
      (fun i ↦ (inputRatesₜ first i).buffered)
      (first.bills.physicalAtlasPrices A windows.window windows.closed windows.inside 0 (topOrderₜ 0 first))
      (nativeGridCountRate «ι» n) first.bills.primaryCount.coefficient first.primaryMove first.primaryError
  have _ := hcuts Unit
  refine ⟨firstBlock,grade,exponent,move,comparison,observeFirst,?_⟩
  intro h hp hsmall
  obtain ⟨η,hη,Fstar,smooth,height,accuracy,metricBounds,scales⟩ := prepare firstBlock firstCap positive
  let F : ℕ → M → Y := fun _ ↦ Fstar
  obtain ⟨I,length,path,moves,lip,value⟩ :=
    exists_physicalInstallationTo_of_preserved_height auxiliary project (project ∘ seed) F 0
      (half_pos margins.1).le (div_nonneg margins.2.1.le (by norm_num : (0:ℝ) ≤ 4)) (fun _ _ ↦ height)
  have still : I.U = 0 := by
    rw [moves]
    funext k x
    exact sub_self (Fstar x)
  refine ⟨η,hη,Fstar,smooth,height,accuracy,metricBounds,I,length,path,still,lip,value,?_⟩
  intro N cap hcap
  obtain ⟨s,scap,hs,centers⟩ := scales N cap hcap
  refine ⟨s,scap,hs,?_⟩
  intro c initial
  obtain ⟨nativeJets,tails⟩ := centers c
  refine ⟨nativeJets,?_⟩
  intro tail plan params analytic
  obtain ⟨B,sameFirst,shape,observations,produce⟩ :=
    exists_reserved_prepaid_grid_packets_and_steps_with_first (κ := κ) (q := q)
      j β u A windows firstBlock (fun r ↦ (plan r).demand) (fun r i ↦ (inputRatesₜ (plan r) i).buffered)
      (fun r ↦ (plan r).bills.physicalAtlasPrices A windows.window windows.closed windows.inside r (topOrderₜ r (plan r)))
      (fun _ ↦ nativeGridCountRate «ι» n) (fun r ↦ (plan r).bills.primaryCount.coefficient)
      (fun r ↦ (plan r).primaryMove) (fun r ↦ (plan r).primaryError) grade exponent move comparison observeFirst
  refine ⟨B,sameFirst,shape,?_⟩
  intro threshold initialEntry σ
  obtain ⟨amplitude,atScale,finish⟩ := tails B analytic sameFirst rfl
  refine ⟨amplitude,atScale,?_⟩
  intro factory
  have supply := factory nativeJets atScale
  have ha (r : ℕ) : 0 < analytic r :=
    (commonMaterialGridCap_spec (κ := κ) (q := q) j β u (fun i ↦ (terminalBooksₜ (plan r) i).1)
      (fun i ↦ (terminalBooksₜ (plan r) i).2) (plan r).bills A windows r (topOrderₜ r (plan r))).1
  have packets : GuardedPhysicalQuarticPackets A c s hs B g Fstar 1 (fun r ↦ (params r).β)
      threshold ρ upper floor project (fun x y : M ↦ (riemannianEDist IM x y).toReal) ((cb/2)/2) ((db/2)/2) := by
    intro r p standard entry low scale «D» G pair rawGuard smoothed rawHeight smoothedHeight
    have small : p.amplitude ≤ analytic r :=
      entry.trans (physicalUniformThreshold_spec A B analytic ρ hρ ha r).2.2.1
    let base := physicalMixedSite A windows c s hs (B r) g Fstar smooth 1 zero_lt_one le_rfl
      r (params r).β (params r).beta_pos.le (params r).fine_width p
      (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
    obtain ⟨phase,wave,U,second,third,fourth,_,primary⟩ :=
      terminalPaidStages_of_fourth_source_or_material (κ := κ) (q := q) (j := j) (β := β) (u := u)
        (inverse := (plan r).inverse) (kernel := (plan r).kernel) (cost := (plan r).bills)
        (terminalRow := (plan r).row) (base := base) (m := topOrderₜ r (plan r)) (std := standard)
        rfl (shape r).2.1 small rfl carry (supply r p standard entry small low rawGuard smoothed rawHeight smoothedHeight)
    exact (produce c s hs g Fstar smooth 1 zero_lt_one le_rfl threshold ρ r p
      (fun a k z ↦ phase k ((base.chart a).symm z)) (fun _ ↦ wave)
      U second third fourth primary standard entry low).1
  simpa only [σ,mul_one] using finish (fun r ↦ (params r).β) (fun r ↦ (shape r).1)
    (fun r ↦ (shape r).2.1) ha (fun r ↦ (params r).beta_pos.le) (fun r ↦ (params r).fine_width)
    (observations c s hs) packets

end MaterialRunInitialJets

/-- Either measured terminal geometry or a realized fourth-source material
factory on its own purchased grid solves the reached step. Both use the
blocks that determined the tolerance of the original fixed-height graph. -/
theorem exists_short_seed_small_residual_terminal_run_of_material_factory (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ seed : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Y) seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins (project ∘ seed) d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (windows : MixedPriceGeometry A) (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
        (demand : ℕ → ℕ) (baseRows : ℕ → Fin 3 → MixedInverseRates)
        (baseKernel : ℕ → Fin 3 → MaterialGridKernelCosts) (row : ℕ → Fin 3 → ℝ≥0)
        (bills : ℕ → NativeGridSeedCosts) (primaryMove primaryError : ℕ → ℝ),
        let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
        let top := fun r ↦ max (output r) (demand r)
        let inputRates := fun (r : ℕ) (i : Fin 3) ↦ MaterialGridKernelCosts.rates u (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1
        let params := fun (r : ℕ) ↦ pricedGridParameters (κ := κ) (q := q) j β u A windows r (top r) (inputRates r) (bills r)
        let analytic := fun (r : ℕ) ↦ commonMaterialGridCap (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)
        let ha : ∀ r, 0 < analytic r := fun r ↦ (commonMaterialGridCap_spec (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)).1
        ∃ B : ℕ → TransferBlock,
          ∃ shape : ∀ r : ℕ, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
            CorrectionSourceObservation A (B r) (quarticFeedbackOrder (top r) (nativeGridFeedbackDepth n r)),
          let threshold := physicalUniformThreshold A B analytic ρ hρ
          let h := physicalInitialAmplitude A B analytic ρ hρ
          let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
          let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (half_lt_self (zero_lt_one : (0 : ℝ) < 1))
          ∃ η : ℝ, 0 < η ∧ ∃ (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar),
            project ∘ Fstar = project ∘ seed ∧
            (∀ x v, |originalResidual g Fstar x v v| ≤ η*g.inner x v v) ∧
            ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ seed) project Fstar (cb/2) (db/4),
              I.K = 0 ∧ I.F = (fun _ ↦ Fstar) ∧ I.U = 0 ∧ I.lip = 0 ∧ I.value = 0 ∧
                ∀ cap : ℝ, 0 < cap → ∃ s : Pos, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
                ∀ c : «ι» → X,
                let σ := (s : ℝ)*(1 : ℝ)
                (∀ r (p : PhysicalIterationState (n := n) (M := M)),
                  ∀ std : PhysicalIterationStandard A c s hs B g Fstar σ r p,
                  p.amplitude ≤ threshold r → ∀ small : p.amplitude ≤ analytic r, ‖p.low A c s‖ < ρ →
                  let «D» := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
                  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
                  let pair := smoothedCorrectionPair (B r).grade (p.width*p.amplitude^(B r).ε)
                    G.part G.chart G.cutoff p.position «D»
                  PhysicalImmersionGuard A c s 1 upper floor Fstar p.position →
                  PhysicalImmersionGuard A c s 1 upper floor Fstar pair.1 →
                  Reference.Draft.heightMargins (project ∘ installedPosition Fstar p.position σ) d ((cb/2)/2) ((db/2)/2) →
                  Reference.Draft.heightMargins (project ∘ installedPosition Fstar pair.1 σ) d ((cb/2)/2) ((db/2)/2) →
                  let base := physicalMixedSite A windows c s hs (B r) g Fstar smooth 1 zero_lt_one le_rfl
                    r (params r).β (params r).beta_pos.le (params r).fine_width p
                    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
                  PhysicalIterationStandard.TerminalFourthSourceSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
                    (inverse := baseRows r) (kernel := baseKernel r) (cost := bills r) (terminalRow := row r)
                    (base := base) (m := top r) (B := B) (metric := g) (Fstar := Fstar) (σ := σ) (r := r) (p := p) std rfl (shape r).2.1 small rfl carry
                    (output r) (primaryMove r) (primaryError r) ∨
                  PhysicalIterationStandard.MaterialFactorySupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
                    (inverse := baseRows r) (kernel := baseKernel r) (cost := bills r) (terminalRow := row r)
                    (base := base) (m := top r) (B := B) (metric := g) (Fstar := Fstar) (σ := σ) (r := r) (p := p) std (output r) (primaryMove r) (primaryError r)) →
                ∃ (entry : ℕ → ℕ) (state : ℕ → PhysicalIterationState (n := n) (M := M)),
                  entry 0 = 0 ∧ StrictMono entry ∧ state 0 = PhysicalIterationState.first h hp hsmall ∧
                  (∀ i, PhysicalFiniteStep A c s hs B g Fstar σ (fun r ↦ (params r).β) threshold ρ
                    (stageIndex entry i) (state i) (state (i+1))) ∧
                  (∀ i, ‖(state i).low A c s‖ < ρ/4) ∧
                  let maps := fun i ↦ installedPosition Fstar (state i).position σ
                  let moves := fun i ↦ σ • PhysicalIterationState.move (state i) (state (i+1))
                  let P := fun x ↦ maps 0 x + ∑' i, moves i x
                  let t := fun i ↦ ((B (stageIndex entry i)).velocityPrice : ℝ)*(state i).amplitude^(1/3 : ℝ)
                  let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                  let price := physicalRunMetricPrice A auxiliary
                  Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                    PhysicalRunHeightConvergence (fun i ↦ project ∘ maps i) (project ∘ P) d tail
                      (‖project‖*price) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  obtain ⟨_,_,_,_,seed,smoothSeed,embedded,seedRank,short,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_short_seed_terminal_material_run_with_initial_jet_bounds (κ := κ) (q := q) j β u hn A hA g auxiliary
  refine ⟨seed,smoothSeed,embedded,seedRank,short,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro windows carry demand baseRows baseKernel row bills primaryMove primaryError output top
    inputRates params analytic ha
  obtain ⟨B,shape,installed⟩ := run windows carry demand baseRows baseKernel row bills primaryMove primaryError
  refine ⟨B,shape,?_⟩
  intro threshold h hp hsmall
  obtain ⟨η,hη,Fstar,smooth,height,accuracy,_,I,length,path,moves,lip,value,scales⟩ := installed
  refine ⟨η,hη,Fstar,smooth,height,accuracy,I,length,path,moves,lip,value,?_⟩
  intro cap hcap
  obtain ⟨s,scap,hs,atCenter⟩ := scales 0 cap hcap
  refine ⟨s,scap,hs,?_⟩
  intro c σ material
  exact (atCenter c).2 (fun _ ↦ material)

/-- Choose the actual initial graph to the tolerance of the prepaid blocks,
with the height of the original short seed. Its zero-step installation and
the terminal material solve use the same metric, graph and blocks. -/
theorem exists_short_seed_small_residual_terminal_run_with_fourth_source (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ seed : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Y) seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins (project ∘ seed) d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (windows : MixedPriceGeometry A) (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
        (demand : ℕ → ℕ) (baseRows : ℕ → Fin 3 → MixedInverseRates)
        (baseKernel : ℕ → Fin 3 → MaterialGridKernelCosts) (row : ℕ → Fin 3 → ℝ≥0)
        (bills : ℕ → NativeGridSeedCosts) (primaryMove primaryError : ℕ → ℝ),
        let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
        let top := fun r ↦ max (output r) (demand r)
        let inputRates := fun (r : ℕ) (i : Fin 3) ↦ MaterialGridKernelCosts.rates u (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1
        let params := fun (r : ℕ) ↦ pricedGridParameters (κ := κ) (q := q) j β u A windows r (top r) (inputRates r) (bills r)
        let analytic := fun (r : ℕ) ↦ commonMaterialGridCap (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)
        let ha : ∀ r, 0 < analytic r := fun r ↦ (commonMaterialGridCap_spec (κ := κ) (q := q)
          j β u (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).1)
            (fun i : Fin 3 ↦ (terminalMaterialRowBooks (baseRows r i) (baseKernel r i) (row r i)).2) (bills r) A windows r (top r)).1
        ∃ B : ℕ → TransferBlock,
          ∃ shape : ∀ r : ℕ, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
            CorrectionSourceObservation A (B r) (quarticFeedbackOrder (top r) (nativeGridFeedbackDepth n r)),
          let threshold := physicalUniformThreshold A B analytic ρ hρ
          let h := physicalInitialAmplitude A B analytic ρ hρ
          let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
          let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (half_lt_self (zero_lt_one : (0 : ℝ) < 1))
          ∃ η : ℝ, 0 < η ∧ ∃ (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar),
            project ∘ Fstar = project ∘ seed ∧
            (∀ x v, |originalResidual g Fstar x v v| ≤ η*g.inner x v v) ∧
            ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ seed) project Fstar (cb/2) (db/4),
              I.K = 0 ∧ I.F = (fun _ ↦ Fstar) ∧ I.U = 0 ∧ I.lip = 0 ∧ I.value = 0 ∧
                ∀ cap : ℝ, 0 < cap → ∃ s : Pos, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
                ∀ c : «ι» → X,
                let σ := (s : ℝ)*(1 : ℝ)
                (∀ r (p : PhysicalIterationState (n := n) (M := M)),
                  ∀ std : PhysicalIterationStandard A c s hs B g Fstar σ r p,
                  p.amplitude ≤ threshold r → ∀ small : p.amplitude ≤ analytic r, ‖p.low A c s‖ < ρ →
                  let «D» := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
                  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
                  let pair := smoothedCorrectionPair (B r).grade (p.width*p.amplitude^(B r).ε)
                    G.part G.chart G.cutoff p.position «D»
                  PhysicalImmersionGuard A c s 1 upper floor Fstar p.position →
                  PhysicalImmersionGuard A c s 1 upper floor Fstar pair.1 →
                  Reference.Draft.heightMargins (project ∘ installedPosition Fstar p.position σ) d ((cb/2)/2) ((db/2)/2) →
                  Reference.Draft.heightMargins (project ∘ installedPosition Fstar pair.1 σ) d ((cb/2)/2) ((db/2)/2) →
                  let base := physicalMixedSite A windows c s hs (B r) g Fstar smooth 1 zero_lt_one le_rfl
                    r (params r).β (params r).beta_pos.le (params r).fine_width p
                    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
                  PhysicalIterationStandard.TerminalFourthSourceSupply (κ := κ) (q := q) (j := j) (β := β) (u := u)
                    (inverse := baseRows r) (kernel := baseKernel r) (cost := bills r) (terminalRow := row r)
                    (base := base) (m := top r) (B := B) (metric := g) (Fstar := Fstar) (σ := σ) (r := r) (p := p) std rfl (shape r).2.1 small rfl carry
                    (output r) (primaryMove r) (primaryError r)) →
                ∃ (entry : ℕ → ℕ) (state : ℕ → PhysicalIterationState (n := n) (M := M)),
                  entry 0 = 0 ∧ StrictMono entry ∧ state 0 = PhysicalIterationState.first h hp hsmall ∧
                  (∀ i, PhysicalFiniteStep A c s hs B g Fstar σ (fun r ↦ (params r).β) threshold ρ
                    (stageIndex entry i) (state i) (state (i+1))) ∧
                  (∀ i, ‖(state i).low A c s‖ < ρ/4) ∧
                  let maps := fun i ↦ installedPosition Fstar (state i).position σ
                  let moves := fun i ↦ σ • PhysicalIterationState.move (state i) (state (i+1))
                  let P := fun x ↦ maps 0 x + ∑' i, moves i x
                  let t := fun i ↦ ((B (stageIndex entry i)).velocityPrice : ℝ)*(state i).amplitude^(1/3 : ℝ)
                  let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                  let price := physicalRunMetricPrice A auxiliary
                  Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                    PhysicalRunHeightConvergence (fun i ↦ project ∘ maps i) (project ∘ P) d tail
                      (‖project‖*price) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨seed,smoothSeed,embedded,seedRank,short,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_short_seed_small_residual_terminal_run_of_material_factory (κ := κ) (q := q) j β u hn A hA g auxiliary
  refine ⟨seed,smoothSeed,embedded,seedRank,short,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro windows carry demand baseRows baseKernel row bills primaryMove primaryError output top
    inputRates params analytic ha
  obtain ⟨B,shape,installed⟩ := run windows carry demand baseRows baseKernel row bills primaryMove primaryError
  refine ⟨B,shape,?_⟩
  intro threshold h hp hsmall
  obtain ⟨η,hη,Fstar,smooth,height,accurate,I,length,path,moves,lip,value,scales⟩ := installed
  refine ⟨η,hη,Fstar,smooth,height,accurate,I,length,path,moves,lip,value,?_⟩
  intro cap hcap
  obtain ⟨s,scap,hs,atCenter⟩ := scales cap hcap
  refine ⟨s,scap,hs,?_⟩
  intro c σ supply
  apply atCenter c
  intro r p std entry small low «D» G pair rawGuard smoothed rawHeight smoothedHeight
  exact Or.inl (supply r p std entry small low rawGuard smoothed rawHeight smoothedHeight)

end PrepaidPhysicalRun

#print axioms exists_prepaid_material_installation_run_with_metric
#print axioms exists_short_seed_prepaid_material_run_with_metric
#print axioms exists_short_seed_prepaid_material_run_of_smooth_prefix
#print axioms CommonGridTerminalHistory.exists_paid_stages
#print axioms PhysicalIterationStandard.TerminalRunSupply.paid
#print axioms exists_short_seed_terminal_material_run_of_smooth_prefix
#print axioms exists_short_seed_chart_priced_terminal_material_run_with_metric
#print axioms CommonGridTerminalHistory.of_fourth_source_geometry
#print axioms CommonGridFourthNormalMeans.materialMean
#print axioms CommonGridTerminalWordGeometry.with_sampled_fourth_tensor
#print axioms NativeGridSeedCosts.reserveFourthNormalMovement
#print axioms NativeGridSeedCosts.reserveFourthNormalMovementFor
#print axioms NativeGridSeedCosts.reserveFourthNormalMovement_install_mean_rates
#print axioms prepaid_fourth_normal_movement
#print axioms CommonGridTerminalWordGeometry.with_prepaid_exact_fourth_tensor
#print axioms CommonGridTerminalFourthSourceGeometry.of_fourth_normal_means
#print axioms PhysicalIterationStandard.TerminalRunSupply.of_fourth_source_geometry
#print axioms exists_short_seed_chart_priced_terminal_run_with_fourth_source
#print axioms exists_short_seed_fixed_height_terminal_run_with_fourth_source
#print axioms exists_short_seed_small_residual_terminal_run_with_fourth_source
#print axioms CommonGridFourthSourceStages.exists_paid_history
#print axioms PhysicalIterationStandard.MaterialFactorySupply.paid
#print axioms exists_short_seed_small_residual_terminal_run_of_material_factory
#print axioms exists_short_seed_terminal_material_run_with_initial_jet_bounds
#print axioms exists_short_seed_terminal_material_run_with_late_prices

#print axioms exists_raw_metricRowRightInverse_value_price
#print axioms MixedIntegerWord.Raw.adjoint_floor
#print axioms MixedIntegerWord.Raw.forcingRowJet_of_value
#print axioms MixedIntegerWord.Raw.positive_row_jets
#print axioms MixedIntegerWord.Raw.eq_materialShapeRow
#print axioms MixedIntegerWord.Raw.rowValue_of_dividedHessian
#print axioms ForcingJet.metricKernelProjection_of_rows
#print axioms MixedIntegerWord.RestoredGridHermiteJets.metricProjectedTests
#print axioms MixedIntegerWord.RestoredGridHermiteJets.metricProjectedTests_of_rows
#print axioms exists_raw_metricProjectedTests
#print axioms exists_raw_metricProjectedTests_of_row_value
#print axioms exists_raw_metricProjectedTests_of_rates
#print axioms exists_raw_metricKernelProjection_jet_price
#print axioms exists_prepaid_stage_projected_source_price
#print axioms exists_prepaid_projected_source_price_before_cuts
#print axioms exists_prepaid_varying_projected_source_price
#print axioms exists_compact_menu_stage_source_prices
#print axioms MixedStageInput.purchased_grid_metric_source_price
#print axioms CommonGridMaterialData.purchased_row_grid_metric_source_price
#print axioms BufferedScalarAtlas.prescribedStressMetricMenu
#print axioms MixedIntegerWord.purchased_prescribed_stress_source_price
#print axioms PhysicalIterationStandard.exists_common_material_quartic_with_projected_source_prices
#print axioms PhysicalIterationStandard.exists_common_material_quartic_with_metric_menu_source_prices
#print axioms CommonGridPrimitiveStages.exists_history_with_purchased_rows
#print axioms exists_stage_metricProjectedTests
#print axioms exists_uniform_stage_metricProjectedTests
#print axioms exists_grid_word_untransport_L2_price
#print axioms exists_grid_word_untransport_rectangle_price
#print axioms exists_grid_word_untransport_jet_price
#print axioms exists_grid_word_restored_jet_price
#print axioms exists_material_grid_return_restored_jets
#print axioms exists_common_material_stage_with_restored_jets
#print axioms PhysicalIterationStandard.exists_common_material_quartic_with_fixed_restored_jets
#print axioms PhysicalIterationStandard.exists_common_material_quartic_with_restored_jets
#print axioms CommonGridMaterialData.exists_stage_preserving_geometry
#print axioms CommonGridMaterialData.words_with_receipt
#print axioms CommonGridMaterialData.of_terminal_mean_geometry
#print axioms PhysicalIterationStandard.exists_prepaid_terminal_material_stages
#print axioms MaterialGridWordReceipt.row_of_composed_frame
#print axioms CommonGridMaterialData.exists_stage_with_material_rows
#print axioms commonMaterialGridCap_spec
#print axioms commonMaterialGridCap_fourth_price
#print axioms MaterialGridReturn.normalized_fourth_tensor_under_common_cap
#print axioms PhysicalIterationStandard.exists_common_material_grid
#print axioms CommonGridMaterialData.install
#print axioms CommonGridMaterialData.exists_stage_preserving_exponent
#print axioms PhysicalIterationStandard.exists_common_material_quartic_with_unit_fourth_source
#print axioms PhysicalIterationStandard.exists_common_material_quartic
end CriticalEmbedding.Convergence
end
