import CriticalEmbedding.Convergence.PhysicalSelectedGridStages
import CriticalEmbedding.Endpoint.PhysicalHermiteTransport
import CriticalEmbedding.Foundations.Phase1.KernelUniform
import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows
import CriticalEmbedding.SignedPencils.P03.FourPointKernelReconstruction

/-! One physical partition serves the three orders of the successive
quartic. Its early spectral fraction is the least of the three fractions,
and its determinant price is the largest of the three prices. The
chosen mesh and its finite truncation precede all three finite spectra. -/

noncomputable section
open Set Function Filter Metric Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

variable {κ ι J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ ι n M
local notation "Row" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}

def commonMaterialSpectralFraction (f : Fin 3 → Pos) : Pos :=
  ⟨min (f 0:ℝ) (min (f 1:ℝ) (f 2:ℝ)),lt_min (f 0).2 (lt_min (f 1).2 (f 2).2)⟩

def commonMaterialDeterminantPrice (p : Fin 3 → Pos) : Pos :=
  ⟨max (p 0:ℝ) (max (p 1:ℝ) (p 2:ℝ)),(p 0).2.trans_le (le_max_left _ _)⟩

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
local notation "frac" => commonMaterialSpectralFraction (fun i ↦ (kernel i).spectralFraction j β u (inverse i))
local notation "price" => commonMaterialDeterminantPrice cost.determinant
local notation "raw" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i))
local notation "buffered" => (fun i : Fin 3 ↦ (raw i).buffered)

/-- The single mesh fraction is defined from the fixed atlas and all
three material inverse costs. -/
def commonMaterialMeshFraction (A : BufferedScalarAtlas ι n M) : Pos :=
  materialGridFraction n ⟨A.radius,A.radius_pos⟩ frac price

section CommonCap
variable (A : BufferedScalarAtlas ι n M) (windows : MixedPriceGeometry A) (r m : ℕ)
local notation "d₄" => nativeGridFeedbackDepth n r
local notation "book₄" => prepaidGridBook (κ := κ) (ι := ι) (q := q) (M := M) j β u m d₄ buffered
  (cost.physicalAtlasPrices A windows.window windows.closed windows.inside r m) (nativeGridCountRate ι n)
local notation "fee₄" => quarticGramSeedRate (quarticFeedbackSourceOrder m d₄ 2)
  ((book₄).2 0) ((book₄).2 1) ((book₄).2 2) 2
local notation "grid₄" => pricedGridAmplitudeCap (κ := κ) (q := q) j β u A windows r m raw cost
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
      limit ≤ prepaidGridCap (κ := κ) (ι := ι) (q := q) (M := M) j β u r m (nativeGridFeedbackDepth n r) buffered K := by
  intro f limit K
  have grid := pricedGridAmplitudeCap_spec (κ := κ) (q := q) j β u A windows r m raw cost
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

variable (L : (MixedPhysicalSite κ ι n M)) {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
  {Fstar : M → (E (criticalDim n))} {σ : ℝ} {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
local notation "windows₀" => (⟨L.window,L.closed,L.inside⟩ : MixedPriceGeometry L.atlas)
variable (m : ℕ)
local notation "depth₀" => nativeGridFeedbackDepth n r
local notation "ord₀" => quarticFeedbackSourceOrder m depth₀
local notation "param₀" => pricedGridParameters (κ := κ) (q := q) j β u L.atlas windows₀ r m raw cost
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
      ∀ o : ι → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ c z, z ∈ tsupport (L.atlas.part c) →
        gridCardinalStencil (nativeChart (L.chart c) (o c) b z) ⊆ box,
        ∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) L o b box j β u (inverse i) (kernel i)
          (ord₀ i) (L.amplitude^P.detLoss) (cost.det i) stencil := by
  intro P f
  have limits := commonMaterialGridCap_spec (κ := κ) (q := q) j β u inverse kernel cost L.atlas windows₀ r m
  have meshCap : p.amplitude ≤ physicalFeedbackEntryCap r (f:ℝ)⁻¹ 1 := by
    rw [← same]
    exact cap.trans limits.2.2.1
  obtain ⟨pos,small,collar,bands,size⟩ := std.material_grid_spacing exp P frac price meshCap
  let b : Pos := ⟨physicalGridSpacing p.amplitude p.width (B r).ε P.detLoss f,pos⟩
  refine ⟨b,by rw [same],small,fun y hy ↦ by rw [same]; exact bands y hy,?_⟩
  intro o
  obtain ⟨box,enough⟩ := exists_gridStencil_truncation L.atlas L.center L.scale o b
  refine ⟨box,enough,?_⟩
  intro i U V Z stage primary x Δ palette selected rad floors material
  have right (c) (l : ↥(selected c)) : 0 < Δ c l := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos L.positive P.detLoss).trans_le (floors c l).2) (cost.det i).2
  have locality (c) (l : ↥(selected c)) : rad ≤ ((kernel i).spectralFraction j β u (inverse i):ℝ)*Δ c l := by
    have threshold : p.amplitude^P.detLoss ≤ (price:ℝ)*Δ c l := by
      rw [← same]
      exact (floors c l).2.trans (mul_le_mul_of_nonneg_right (le_commonMaterialDeterminantPrice cost.determinant i) (right c l).le)
    exact (size (Δ c l) threshold).trans (mul_le_mul_of_nonneg_right
      (commonMaterialSpectralFraction_le (fun k ↦ (kernel k).spectralFraction j β u (inverse k)) i) (right c l).le)
  exact exists_selected_material_grid_geometry L o b box enough j β u (inverse i) (kernel i) (ord₀ i) U V Z stage primary
    x Δ collar (fun c l ↦ ⟨right c l,(floors c l).1,locality c l⟩) material

section ActualStage
variable (site : (MixedPhysicalSite κ ι n M)) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
local notation "siteₐ" => site.withMaterialPhases phase wave
local notation "winₐ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "Pₐ" => pricedGridParameters (κ := κ) (q := q) j β u site.atlas winₐ r m raw cost
local notation "depthₐ" => nativeGridFeedbackDepth n r
variable (o : ι → (E n)) (b : Pos) (box : Finset (Fin n → ℤ))
local notation "Iₐ" => (Finset.univ ×ˢ box : Finset (ι × (Fin n → ℤ)))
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
    MaterialGridCarrierSource siteₐ j β u (inverse i) (kernel i) Nₐ c.val.1 l (centerₐ c) (materialGridRadius n b)
      (exponent c l) (determinant c l)
  mean : MaterialGridMeanData (q := q) j β u site phase wave r m raw cost U V Z i

/-- The material receipt identifies the word's row at a point from the
strengthened frame there. Only the composite operator acts on a column. -/
theorem MaterialGridWordReceipt.row_of_composed_frame
    {L : MixedPhysicalSite κ ι n M} {rates : MixedInverseRates} {fees : MaterialGridKernelCosts}
    {N : ℕ} {origin : ι → X} {mesh : Pos} {chart : ι} {cell : Fin n → ℤ}
    {label : Row} {exponent determinant : ℝ}
    {source : MaterialGridCarrierSource L j β u rates fees N chart label
      (nativeGridCenter (origin chart) mesh cell) (materialGridRadius n mesh) exponent determinant}
    {W : MixedIntegerWord κ ι S F n q}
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
    (D : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough) :
    ∀ c (l : ↥(labelsₐ c)), ∃ seen : closedBall (centerₐ c) (materialGridRadius n b) ⊆ (siteₐ).obs c.val.1,
      ∃ W : MixedIntegerWord κ ι S F n q,
      SelectedGridWordInput j β u site phase wave r m raw cost o b box U cover V Z i c l W ∧
        W.exponent = D.exponent c l ∧ MaterialGridWordReceipt siteₐ j β u (inverse i) (kernel i) Nₐ o b
          c.val.1 c.val.2 l (D.exponent c l) (D.determinant c l) (D.material c l seen) W := by
  obtain ⟨_,seen,W,installed⟩ := purchase U V Z i cover D.exponent D.determinant D.determinantBudget D.material
  intro c l
  have row := installed c l (seen c l)
  refine ⟨seen c l,W c l,⟨row.origin,row.frequency,row.phase,row.wavelength,row.samples,
    row.outer.trans row.samples,?_,?_,?_,?_⟩,row.exponent,row⟩
  · rw [← row.samples]
    exact row.solving
  · rw [row.exponent]
    exact D.band c l
  · rw [row.determinant]
    exact cost.buffered_floor i (D.determinantBudget c l).2
  · rw [row.origin]
    exact row.raw

/-- Each purchased word retains its material exponent together with its
selected chart, frequency, phase and determinant debit. -/
theorem CommonGridMaterialData.words_with_exponent
    (D : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough) :
    ∀ c (l : ↥(labelsₐ c)), ∃ W : MixedIntegerWord κ ι S F n q,
      SelectedGridWordInput j β u site phase wave r m raw cost o b box U cover V Z i c l W ∧
        W.exponent = D.exponent c l := by
  intro c l
  obtain ⟨_,W,entry,exponent,_⟩ := D.words_with_receipt j β u inverse kernel cost site phase wave r m
    o b box U cover V Z i enough purchase c l
  exact ⟨W,entry,exponent⟩

/-- Install the acquired words and the mean on the common partition. -/
def CommonGridMaterialData.install
    (D : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough) :
    SelectedMaterialGridForcing (q := q) j β u site phase wave r m raw cost o b box U cover V Z i := by
  refine ⟨?_,D.mean⟩
  intro c l
  obtain ⟨W,entry,_⟩ := D.words_with_exponent j β u inverse kernel cost site phase wave r m o b box U cover V Z i
    enough purchase c l
  exact ⟨W,entry⟩

local notation "Kₐ" => cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "countₐ" => nativeGridCountRate ι n
local notation "ratesₐ" => prepaidGridRates (κ := κ) (ι := ι) (q := q) (M := M)
  j β u r m depthₐ buffered Kₐ countₐ Pₐ
local notation "bookₐ" => prepaidGridBook (κ := κ) (ι := ι) (q := q) (M := M)
  j β u m depthₐ buffered Kₐ countₐ
local notation "fineₐ" => (blockExponent r+2*(Pₐ).β)
local notation "velₐ" => (fun (W : Weight) (old : Fin 3) ↦
  ∀ y : ℝ, (y = blockExponent r ∨ y = fineₐ) → ∀ a z, z ∈ (siteₐ).obs a →
    let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (siteₐ).observedVelocityWindow W a Nₐ w ((bookₐ).2 old) ((Pₐ).β+(Pₐ).η) old.val z)

/-- A selected cut and label retain the purchasing word, its observed ball,
and the row, sampling set and stress metric carried by the stage word. -/
def CommonGridMaterialData.PurchasedRow
    (D : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (c : Iₐ) (label : Row) (row : X → S →L[ℝ] E q) (samples : Set X)
    (met : X → S ≃L[ℝ] StrongDual ℝ S) : Prop :=
  ∃ member : label ∈ labelsₐ c, ∃ seen : closedBall (centerₐ c) (materialGridRadius n b) ⊆ (siteₐ).obs c.val.1,
    ∃ W : MixedIntegerWord κ ι S F n q,
      MaterialGridWordReceipt siteₐ j β u (inverse i) (kernel i) Nₐ o b c.val.1 c.val.2 label
        (D.exponent c label) (D.determinant c label) (D.material c ⟨label,member⟩ seen) W ∧
        row = W.B ∧ samples = W.samples ∧ met = W.H

/-- The actual stage carries each material purchase through the update of the
word's forcing and seed. The installed row is the row in that receipt. -/
theorem CommonGridMaterialData.exists_stage_with_material_rows
    (D : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough)
    (priorV : 1 ≤ i.val → (siteₐ).uses V ((siteₐ).forcing U U U 0))
    (priorZ : 2 ≤ i.val → (siteₐ).uses Z ((siteₐ).forcing U V U 1))
    (small : (b:ℝ) ≤ 1)
    (fits : ∀ y, y = blockExponent r ∨ y = fineₐ → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fineₐ)
    (cap : site.amplitude ≤ prepaidGridCap (κ := κ) (ι := ι) (q := q) (M := M)
      j β u r m depthₐ buffered Kₐ)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((Pₐ).β+(Pₐ).η))
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : velₐ U 0) (second : 1 ≤ i.val → velₐ V 1) (third : 2 ≤ i.val → velₐ Z 2) :
    ∃ s : MixedStageInput (Cut := Iₐ) (q := q) j β u siteₐ (buffered i) (ratesₐ i)
        (quarticFeedbackBase m depthₐ i) depthₐ U V Z i cover,
      (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ D.mean.summands).field ∧
      MaterialGridReturn j β u site phase wave r m raw cost box U cover s ∧
      (∀ a, (s.words a).label ∈ labelsₐ (s.cut a) ∧
        (s.words a).exponent = D.exponent (s.cut a) (s.words a).label) ∧
      (∀ a, (s.words a).source = (s.cut a).val.1 ∧
        (s.words a).outerBody = physicalGridSourceBody site.atlas site.center site.scale o b
          (s.cut a).val.1 (s.cut a).val.2) ∧
      (∀ a, D.PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i
        (s.cut a) (s.words a).label (s.words a).B (s.words a).samples (s.words a).H) ∧
      ((∀ c (l : ↥(labelsₐ c)), D.exponent c l = blockExponent r) →
        ∀ a, (s.words a).exponent = blockExponent r) := by
  obtain ⟨s,mean,returned,selected,geometry,rows⟩ := exists_selected_material_grid_stage_with_rows
    j β u site phase wave r m raw cost o b box enough U cover V Z i D.mean D.exponent
    (D.PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (fun c l ↦ by
      obtain ⟨seen,W,entry,exponent,received⟩ := D.words_with_receipt j β u inverse kernel cost site phase wave r m
        o b box U cover V Z i enough purchase c l
      exact ⟨W,entry,exponent,l.property,seen,W,received,rfl,rfl,rfl⟩)
    priorV priorZ small fits width cap loss carry primary second third
  exact ⟨s,mean,returned,selected,geometry,rows,fun old a ↦
    (selected a).2.trans (old (s.cut a) ⟨(s.words a).label,(selected a).1⟩)⟩

/-- Keep the source chart and physical outer body of each installed word
together with its exponent, mean and original grid receipt. -/
theorem CommonGridMaterialData.exists_stage_preserving_geometry
    (D : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough)
    (priorV : 1 ≤ i.val → (siteₐ).uses V ((siteₐ).forcing U U U 0))
    (priorZ : 2 ≤ i.val → (siteₐ).uses Z ((siteₐ).forcing U V U 1))
    (small : (b:ℝ) ≤ 1)
    (fits : ∀ y, y = blockExponent r ∨ y = fineₐ → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fineₐ)
    (cap : site.amplitude ≤ prepaidGridCap (κ := κ) (ι := ι) (q := q) (M := M)
      j β u r m depthₐ buffered Kₐ)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((Pₐ).β+(Pₐ).η))
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : velₐ U 0) (second : 1 ≤ i.val → velₐ V 1) (third : 2 ≤ i.val → velₐ Z 2) :
    ∃ s : MixedStageInput (Cut := Iₐ) (q := q) j β u siteₐ (buffered i) (ratesₐ i)
        (quarticFeedbackBase m depthₐ i) depthₐ U V Z i cover,
      (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ D.mean.summands).field ∧
      MaterialGridReturn j β u site phase wave r m raw cost box U cover s ∧
      (∀ a, (s.words a).label ∈ labelsₐ (s.cut a) ∧
        (s.words a).exponent = D.exponent (s.cut a) (s.words a).label) ∧
      (∀ a, (s.words a).source = (s.cut a).val.1 ∧
        (s.words a).outerBody = physicalGridSourceBody site.atlas site.center site.scale o b
          (s.cut a).val.1 (s.cut a).val.2) ∧
      ((∀ c (l : ↥(labelsₐ c)), D.exponent c l = blockExponent r) →
        ∀ a, (s.words a).exponent = blockExponent r) := by
  obtain ⟨s,mean,returned,selected,geometry,_,coarse⟩ := D.exists_stage_with_material_rows
    j β u inverse kernel cost site phase wave r m o b box U cover V Z i enough purchase
    priorV priorZ small fits width cap loss carry primary second third
  exact ⟨s,mean,returned,selected,geometry,coarse⟩

/-- The installed stage keeps each purchased exponent at its original cell
and frequency. If the surviving words all use the old width, every word of
this same realized stage uses that width. -/
theorem CommonGridMaterialData.exists_stage_preserving_exponent
    (D : CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover V Z i)
    (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : PhysicalGridSelectedPurchase (q := q) siteₐ o b box j β u (inverse i) (kernel i) Nₐ
      (site.amplitude^(Pₐ).detLoss) (cost.det i) enough)
    (priorV : 1 ≤ i.val → (siteₐ).uses V ((siteₐ).forcing U U U 0))
    (priorZ : 2 ≤ i.val → (siteₐ).uses Z ((siteₐ).forcing U V U 1))
    (small : (b:ℝ) ≤ 1)
    (fits : ∀ y, y = blockExponent r ∨ y = fineₐ → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fineₐ)
    (cap : site.amplitude ≤ prepaidGridCap (κ := κ) (ι := ι) (q := q) (M := M)
      j β u r m depthₐ buffered Kₐ)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((Pₐ).β+(Pₐ).η))
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : velₐ U 0) (second : 1 ≤ i.val → velₐ V 1) (third : 2 ≤ i.val → velₐ Z 2) :
    ∃ s : MixedStageInput (Cut := Iₐ) (q := q) j β u siteₐ (buffered i) (ratesₐ i)
        (quarticFeedbackBase m depthₐ i) depthₐ U V Z i cover,
      (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ D.mean.summands).field ∧
      MaterialGridReturn j β u site phase wave r m raw cost box U cover s ∧
      (∀ a, (s.words a).label ∈ labelsₐ (s.cut a) ∧
        (s.words a).exponent = D.exponent (s.cut a) (s.words a).label) ∧
      ((∀ c (l : ↥(labelsₐ c)), D.exponent c l = blockExponent r) →
        ∀ a, (s.words a).exponent = blockExponent r) := by
  obtain ⟨s,mean,returned,selected,_,sameWidth⟩ :=
    D.exists_stage_preserving_geometry j β u inverse kernel cost site phase wave r m o b box U cover V Z i
      enough purchase priorV priorZ small fits width cap loss carry primary second third
  exact ⟨s,mean,returned,selected,sameWidth⟩

end ActualStage

section ThreeWeights
variable (site : (MixedPhysicalSite κ ι n M)) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (o : ι → (E n)) (b : Pos) (box : Finset (Fin n → ℤ))
local notation "L₃" => site.withMaterialPhases phase wave
local notation "w₃" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "P₃" => pricedGridParameters (κ := κ) (q := q) j β u site.atlas w₃ r m raw cost
local notation "d₃" => nativeGridFeedbackDepth n r
local notation "K₃" => cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "c₃" => prepaidGridRates (κ := κ) (ι := ι) (q := q) (M := M) j β u r m d₃ buffered K₃ (nativeGridCountRate ι n) P₃
local notation "I₃" => (Finset.univ ×ˢ box : Finset (ι × (Fin n → ℤ)))
variable (U : (MixedPhysicalWeight κ n M)) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
local notation "raw₃" => CommonGridMaterialData (q := q) j β u inverse kernel cost site phase wave r m o b box U cover
local notation "stage₃" => (fun (i : Fin 3) (V Z : Weight) ↦ MixedStageInput (Cut := I₃) (q := q)
  j β u L₃ (buffered i) (c₃ i) (quarticFeedbackBase m d₃ i) d₃ U V Z i cover)
local notation "receipt₃" => MaterialGridReturn j β u site phase wave r m raw cost box U cover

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
      let book := prepaidGridBook (κ := κ) (ι := ι) (q := q) (M := M) j β u m d₃ buffered K₃ (nativeGridCountRate ι n)
      (L₃).observedVelocityWindow U a (quarticFeedbackSourceOrder m d₃ 2) w (book.2 0) ((P₃).β+(P₃).η) 0 z)
    (a : ι) (z : X) (hz : z ∈ (L₃).obs a) :
    let w : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
    let T := mixedFourthZeroTensor L₃ U (s.output j β u) (t.output j β u)
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L₃).chart a).target ∧
      ForcingJet (quarticFeedbackSourceOrder m d₃ 2) w O {z} (A₀⁻¹ • chartTensorField ((L₃).chart a) T.val) 1 := by
  intro w A₀ T
  have grid := commonMaterialGridCap_spec (κ := κ) (q := q) j β u inverse kernel cost site.atlas w₃ r m
  obtain ⟨O,opened,hit,inside,paid⟩ := MaterialGridReturn.normalized_fourth_tensor_of_modes
    j β u site phase wave r m raw cost box U cover s t hs geometry width (cap.trans grid.2.2.2)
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
  let book := prepaidGridBook (κ := κ) (ι := ι) (q := q) (M := M) j β u m d₃ buffered K₃ (nativeGridCountRate ι n)
  (L₃).observedVelocityWindow V a (order₃ i) w (book.2 old) ((P₃).β+(P₃).η) old.val z)
local notation "supports₃" => (fun (i : Fin 3) (V Z : Weight) (s : stage₃ i V Z) ↦ ∀ a,
  let W := s.words a
  let cell := (s.cut a).val
  let mode := (s.piece j β u a).paid.mode
  let mask := physicalGridMask site.atlas site.center site.scale o b cell.1 cell.2
  W.body ⊆ W.samples ∧ W.samples = physicalGridSourceBody site.atlas site.center site.scale o b cell.1 cell.2 ∧
    ((L₃).chart W.source).symm '' W.samples = tsupport mask ∧
    tsupport mode.realField ∪ tsupport mode.imagField ⊆ tsupport mask)

/-- Both placed branches live on the sampled mask of this word's original
purchase. The chart image of the sample is the entire physical mask support. -/
theorem CommonGridMaterialData.purchased_stage_support (i : Fin 3) (V Z : Weight)
    (D : raw₃ V Z i) (s : stage₃ i V Z) (located : SelectedGridWordLocations site o b box s.cut s.words)
    (rows : ∀ a, D.PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i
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
    (D : raw₃ V Z i) (s : stage₃ i V Z)
    (rows : ∀ a, D.PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i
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
    simpa only [one_mul] using ((InnerProductSpace.toDual ℝ S).norm_map v).le
  · apply (ForcingJet.const (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv.symm.toContinuousLinearMap).increase
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [one_mul] using ((InnerProductSpace.toDual ℝ S).symm.norm_map v).le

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
    (cap : site.amplitude ≤ prepaidGridCap (κ := κ) (ι := ι) (q := q) (M := M) j β u r m d₃ buffered K₃)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((P₃).β+(P₃).η))
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : ∀ i : Fin 3, vel₃ U i 0) (primaryZero : U.weight.mean = 0) :
    let rows := fun (i : Fin 3) (V Z : Weight) (D : raw₃ V Z i) (s : stage₃ i V Z) ↦
      SelectedGridWordLocations site o b box s.cut s.words ∧
      (∀ a, D.PurchasedRow j β u inverse kernel cost site phase wave r m o b box U cover V Z i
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
    MaterialGridReturn.observed j β u site phase wave r m raw cost box U cover (0 : Fin 2) i s hs
      width cap before (fun h ↦ by omega) many loss
  let second : raw₃ B U 1 := {(data.second s hs).some with mean :=
    actualSecondReturn_cubicMeanData j β u site phase wave r m raw cost (buffered 0) (c₃ 0)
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
    r m raw cost box U cover s t ht.1 width cap many loss zero
  obtain ⟨v,_,hv,_,gv,rv,_⟩ := build 2 B C (data.third s t hs ht).some (fun _ ↦ useB)
    (fun _ ↦ t.uses_source j β u) small fits width cap loss carry (primary 2)
    (fun _ ↦ readB 2 (by decide)) (fun _ ↦ readC)
  have supports := CommonGridMaterialData.purchased_stage_support j β u inverse kernel cost site phase wave r m
    o b box U cover
  exact ⟨s,hs,t,ht,v,hv,zero,⟨gs,rs,supports 0 U U data.first s gs rs⟩,
    ⟨gt,rt,supports 1 B U second t gt rt⟩,⟨gv,rv,supports 2 B C (data.third s t hs ht).some v gv rv⟩⟩

/-- The middle solve supplies its selected words. The final material
solver sees the realized cubic mean and the unit jets of the same global
fourth source that it reads in its normal sampling charts. -/
structure CommonGridFourthSourceStages where
  first : raw₃ U U 0
  secondWords : ∀ s : stage₃ 0 U U, receipt₃ s → SelectedMaterialGridWords
    j β u site phase wave r m raw cost o b box U cover (s.output j β u) U 1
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

end ThreeWeights

section FixedMenu
variable {Θ Vₘ : Type*} [MeasurableSpace Θ] [NormedAddCommGroup Vₘ] [InnerProductSpace ℝ Vₘ]
  [FiniteDimensional ℝ Vₘ] {μ : Measure Θ} {φ : Θ → Vₘ} {N : ℕ}
local notation "Key" => (ℕ ⊕ ℕ)
variable {Index Param : Type*} [Fintype Index] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  (menu : PrimaryChirpedMenu Index Param n) (site : MixedPhysicalSite Key ι n M) (origin : Θ → ι)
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
local notation "Pₘ" => pricedGridParameters (κ := Key) (q := q) j β u site.atlas winₘ r m raw rawₘ
local notation "cₘ" => prepaidGridRates (κ := Key) (ι := ι) (q := q) (M := M) j β u r m dₘ buffered Qₘ (nativeGridCountRate ι n) Pₘ
local notation "fₘ" => commonMaterialMeshFraction j β u inverse kernel rawₘ site.atlas
local notation "tₘ" => commonMaterialGridCap (κ := Key) (q := q) j β u inverse kernel rawₘ site.atlas winₘ r m
variable {K₀ E₀ : ℝ}
variable (primary : SampledPrimaryCosts cellsₘ rule.indexMass id marksₘ wₘ Lₘ m dₘ K₀ E₀)
local notation "chosenₘ" => (primary.components cellsₘ rule.indexMass id marksₘ wₘ).selected
local notation "coverₘ" => fixedGaussianMaterial_primaryCover site materialₘ rule other oldWave primary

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
      ∀ o : ι → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card ι*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) Lₘ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder m dₘ i) (site.amplitude^(Pₘ).detLoss) ((rawₘ).det i) stencil) ∧
      (CommonGridFourthSourceStages (q := q) j β u inverse kernel rawₘ site φₘ λₘ r m o b box chosenₘ coverₘ →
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
  intro D
  have build (V Z : MixedPhysicalWeight Key n M) (i : Fin 3)
      (M₀ : CommonGridMaterialData (q := q) j β u inverse kernel rawₘ site φₘ λₘ r m o b box chosenₘ coverₘ V Z i) :=
    CommonGridMaterialData.install j β u inverse kernel rawₘ site φₘ λₘ r m o b box chosenₘ coverₘ V Z i M₀ stencil (purchase i)
  refine PrimaryChirpedMenu.exists_selected_quartic_with_zero_cubic_mean (q := q)
    (j := j) (β := β) (basis := u) (r := r) (m := m) (rawRates := raw)
    (o := o) (b := b) (box := box) (menu := menu) (base := site) (origin := origin) (center := center) (ξ := ξ)
    (spatial := spatial) (target := target) (windows := windows) (coordinate := coordinate) (factor := factor)
    (rule := rule) (other := other) (oldWave := oldWave) (freq₀ := freq) (rawFee := cost) (prim := primary)
    stencil small fit width (cap.trans bound.2.2.2) carried x radius bands membership sizes factors frequency
    (build _ _ _ D.first) D.secondWords (fun s t hs ht zero priced regular ↦ ?_) block budget
  refine (D.third s t hs ht zero (fun a z hz ↦ ?_) regular).map (build _ _ _)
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
      ∀ o : ι → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card ι*2^n) ∧
      (CommonGridPrimitiveStages (q := q) j β u inverse kernel rawₘ site φₘ λₘ r m o b box chosenₘ coverₘ →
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
  intro D
  obtain ⟨pack,first,_,prices⟩ := assemble ⟨D.first,fun s hs ↦
    (CommonGridMaterialData.install j β u inverse kernel rawₘ site φₘ λₘ r m o b box chosenₘ coverₘ
      (s.output j β u) chosenₘ 1 (D.second s hs).some stencil (purchase 1)).word,
    fun s t hs ht _ _ _ ↦ D.third s t hs ht⟩
  exact ⟨pack,first,prices⟩

end FixedMenu

section MetricValuePrices

open CriticalEmbedding.Phase1

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- All surjective rows share a projection price fixed by the stress metric. -/
theorem exists_metricKernelProjection_value_price (met : V ≃L[ℝ] StrongDual ℝ V)
    (positive : ∀ v : V, v ≠ 0 → 0 < met v v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : V →L[ℝ] W, Surjective B → ‖metricKernelProjection met B‖ ≤ C := by
  obtain ⟨t,ht,bound⟩ := SignedPencils.P03.exists_uniform_inverse_riesz_block_norm_bound (W := W) met positive
  let J := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv
  let L := J.symm.toContinuousLinearMap.comp met.toContinuousLinearMap
  refine ⟨t*‖L‖,mul_nonneg ht.le (norm_nonneg _),?_⟩
  intro B onto
  let P := metricKernelProjection J B
  let H := P.comp (L.comp P) + (ContinuousLinearMap.id ℝ V - P)
  have factor : metricKernelProjection met B = H.inverse.comp (P.comp L) :=
    (SignedPencils.P03.metricKernelProjection_eq_inverse_riesz_block met positive B onto).2
  have one : ‖P‖ ≤ 1 := by
    have star : P = B.ker.starProjection := metricKernelProjection_eq_starProjection J (fun _ _ ↦ rfl) B onto
    rw [star]
    exact B.ker.starProjection_norm_le
  have innerBound : ‖P.comp L‖ ≤ ‖L‖ := (P.opNorm_comp_le L).trans
    ((mul_le_mul_of_nonneg_right one (norm_nonneg L)).trans_eq (one_mul _))
  rw [factor]
  exact (H.inverse.opNorm_comp_le _).trans
    (mul_le_mul (bound B onto) innerBound (norm_nonneg _) ht.le)

/-- Transfer the norm of any right inverse to the one in the fixed stress
metric. The same metric constant pays for every later choice of row. -/
theorem exists_metricRowRightInverse_transfer_price (met : V ≃L[ℝ] StrongDual ℝ V)
    (positive : ∀ v : V, v ≠ 0 → 0 < met v v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : V →L[ℝ] W) (R : W →L[ℝ] V), RightInverse R B →
      ‖metricKernelProjection met B‖ ≤ C ∧
      metricRowRightInverse met B = (ContinuousLinearMap.id ℝ V - metricKernelProjection met B).comp R ∧
      ‖metricRowRightInverse met B‖ ≤ (1+C)*‖R‖ := by
  obtain ⟨C,nonnegative,price⟩ := exists_metricKernelProjection_value_price (W := W) met positive
  refine ⟨C,nonnegative,?_⟩
  intro B R right
  let P := metricKernelProjection met B
  have paid : ‖P‖ ≤ C := price B right.surjective
  have difference (v : V) : (ContinuousLinearMap.id ℝ V - P) v = metricRowRightInverse met B (B v) := by
    change v - (v - met.symm (metricRowTranspose B ((metricRowGram met B).inverse (B v)))) =
      met.symm (metricRowTranspose B ((metricRowGram met B).inverse (B v)))
    exact sub_sub_cancel _ _
  have transfer : metricRowRightInverse met B = (ContinuousLinearMap.id ℝ V - P).comp R := by
    apply ContinuousLinearMap.ext
    intro w
    change metricRowRightInverse met B w = (ContinuousLinearMap.id ℝ V - P) (R w)
    rw [difference,right w]
  have one : ‖ContinuousLinearMap.id ℝ V‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  refine ⟨paid,transfer,?_⟩
  rw [transfer]
  exact ((ContinuousLinearMap.id ℝ V - P).opNorm_comp_le R).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add one paid)) (norm_nonneg R))

/-- The word's original right inverse pays the fixed-metric inverse on its
own samples, even when the word's metric varies across the samples. -/
theorem exists_raw_metricRowRightInverse_value_price (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v : S, v ≠ 0 → 0 < met v v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : MixedIntegerWord κ ι S F n q}
      {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β₀ : Module.Basis J ℝ (StrongDual ℝ (E n))}
      {u₀ : Module.Basis J ℝ F} {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
      {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ} {N : ℕ},
      D.Raw j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N →
      ∀ x ∈ D.samples, ‖metricKernelProjection met (D.B x)‖ ≤ C ∧
        ‖metricRowRightInverse met (D.B x)‖ ≤ (1+C)*R_B := by
  obtain ⟨C,nonnegative,transfer⟩ := exists_metricRowRightInverse_transfer_price (W := E q) met positive
  refine ⟨C,nonnegative,?_⟩
  intro D j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N raw x hx
  have known := metricRowRightInverse_rightInverse (D.H x) (raw.positive x (raw.sample hx))
    (D.B x) (raw.surj x (raw.sample hx))
  obtain ⟨projection,_,inverse⟩ := transfer (D.B x) (metricRowRightInverse (D.H x) (D.B x)) known
  exact ⟨projection,inverse.trans (mul_le_mul_of_nonneg_left (raw.inverseValue x hx)
    (add_nonneg zero_le_one nonnegative))⟩

end MetricValuePrices

section CompactProjection

open CriticalEmbedding.Phase1

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- With the stress metric fixed, an operator cap and a positive lower bound on
the adjoint buy all derivatives of the kernel projection through the requested
order, before a physical row is chosen. -/
theorem exists_metricKernelProjection_derivative_price (met : V ≃L[ℝ] StrongDual ℝ V)
    (positive : ∀ v : V, v ≠ 0 → 0 < met v v) (B₀ ρ : ℝ) (floor : 0 < ρ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : V →L[ℝ] W, ‖B‖ ≤ B₀ → (∀ w : W, ρ*‖w‖ ≤ ‖B.adjoint w‖) →
      ContDiffAt ℝ ∞ (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B ∧
        ∀ k ≤ N, ‖iteratedFDeriv ℝ k (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B‖ ≤ C := by
  classical
  let K : Set (V →L[ℝ] W) := closedBall 0 B₀ ∩ ⋂ w : W, {B : V →L[ℝ] W | ρ*‖w‖ ≤ ‖B.adjoint w‖}
  have compact : IsCompact K := by
    apply (isCompact_closedBall (0 : V →L[ℝ] W) B₀).of_isClosed_subset
    · apply isClosed_closedBall.inter
      apply isClosed_iInter
      intro w
      have read : Continuous (fun B : V →L[ℝ] W ↦ B.adjoint w) :=
        (ContinuousLinearMap.apply ℝ V w).continuous.comp
          (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := W)).continuous
      exact isClosed_le continuous_const read.norm
    · exact fun _ h ↦ h.1
  have onto (B : V →L[ℝ] W) (h : B ∈ K) : Surjective B := by
    have inj : Injective B.adjoint := by
      apply (injective_iff_map_eq_zero B.adjoint).2
      intro w zero
      have small : ρ*‖w‖ ≤ ‖B.adjoint w‖ := Set.mem_iInter.1 h.2 w
      rw [zero,norm_zero] at small
      by_contra ne
      exact (not_lt_of_ge small) (mul_pos floor (norm_pos_iff.mpr ne))
    let T := (B.comp B.adjoint).toLinearMap
    have injective : Injective T := B.self_comp_adjoint_injective_iff.2 inj
    have surjective := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) rfl).1 injective
    intro w
    obtain ⟨z,hz⟩ := surjective w
    exact ⟨B.adjoint z,hz⟩
  have smooth (B : V →L[ℝ] W) (hB : B ∈ K) :
      ContDiffAt ℝ ∞ (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B := by
    have transposed : ContDiffAt ℝ ∞ (metricRowTranspose : (V →L[ℝ] W) → _) B :=
      contDiff_metricRowTranspose.contDiffAt
    have gram : ContDiffAt ℝ ∞ (metricRowGram met : (V →L[ℝ] W) → _) B := by
      change ContDiffAt ℝ ∞ (fun D : V →L[ℝ] W ↦ D.comp
        (met.symm.toContinuousLinearMap.comp (metricRowTranspose D))) B
      exact contDiffAt_id.clm_comp (contDiffAt_const.clm_comp transposed)
    have inv : ContDiffAt ℝ ∞ (fun D : V →L[ℝ] W ↦ (metricRowGram met D).inverse) B :=
      ((metricRowGram_isInvertible met positive B (onto B hB)).contDiffAt_map_inverse (n := ∞)).comp B gram
    change ContDiffAt ℝ ∞ (fun D : V →L[ℝ] W ↦ ContinuousLinearMap.id ℝ V -
      met.symm.toContinuousLinearMap.comp ((metricRowTranspose D).comp ((metricRowGram met D).inverse.comp D))) B
    exact contDiffAt_const.sub
      (contDiffAt_const.clm_comp (transposed.clm_comp (inv.clm_comp contDiffAt_id)))
  have bounded (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K,
      ‖iteratedFDeriv ℝ k (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B‖ ≤ C := by
    have regular : ContinuousOn
        (fun B ↦ ‖iteratedFDeriv ℝ k (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B‖) K :=
      fun B hB ↦ ((smooth B hB).continuousAt_iteratedFDeriv (k := k) (by simp)).norm.continuousWithinAt
    obtain ⟨C,bound⟩ := compact.bddAbove_image regular
    exact ⟨max 0 C,le_max_left _ _,fun B hB ↦ (bound ⟨B,hB,rfl⟩).trans (le_max_right _ _)⟩
  choose price nonnegative paid using bounded
  refine ⟨∑ k ∈ Finset.range (N+1), price k,Finset.sum_nonneg (fun k _ ↦ nonnegative k),?_⟩
  intro B size lower
  have hB : B ∈ K :=
    ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using size,Set.mem_iInter.2 lower⟩
  exact ⟨smooth B hB,fun k hk ↦ (paid k B hB).trans
    (Finset.single_le_sum (fun l _ ↦ nonnegative l) (Finset.mem_range.mpr (by omega)))⟩

end CompactProjection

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
      ∀ (L : Site) (o : ι → X) (mesh : Pos) (cell : Fin n → ℤ)
        (D : MixedIntegerWord κ ι S F n q) (c : X) (ell d : Pos)
        (opened : IsOpen D.domain) (inside : D.samples ⊆ D.domain)
        (compact : IsCompact D.outerBody) (body : D.outerBody ⊆ D.samples),
      D.outerBody ⊆ physicalGridSourceBody L.atlas L.center L.scale o mesh D.source cell →
      ∀ (hu : 0 ≤ D.seed)
        (paid : IntegerReturnInput D.domain D.samples D.outerBody ell N D.seed D.forcing)
        (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ)
        (jp : ForcingJet N ell D.domain D.samples p P) (jq : ForcingJet N ell D.domain D.samples q' Q),
      let f := integerReturnInput_rescaledSchwartz opened inside compact body hu paid Lre Lim jp jq c d
      let radius := materialGridRadius n mesh + dist (nativeGridCenter (o D.source) mesh cell) c
      let price := ‖Lre‖*((2:ℝ)^N*D.seed*P) + ‖Lim‖*((2:ℝ)^N*D.seed*Q)
      ‖(T (physicalSchwartzUntransport m ξ B e 0 f.1)).toLp 2 (volume : Measure X)‖ ≤
        C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price := by
  obtain ⟨K,N,C,hC,priceL2⟩ := physicalSchwartzUntransport_rescaledSource_L2_price T R hR
  refine ⟨K,N,C,hC,?_⟩
  intro m ξ B e hm he hei L o mesh cell D c ell d opened inside compact body inCell
    hu paid p q' Lre Lim P Q jp jq f radius price
  let source := integerReturnTestedSource D.domain D.forcing p q' Lre Lim
  have tested := integerReturnInput_tested_source_jets D.domain D.samples D.outerBody opened inside
    compact.isClosed body ell ell N D.seed hu D.forcing paid p q' Lre Lim P Q jp jq
  have supported : tsupport source ⊆ closedBall c radius := by
    intro z hz
    have near := Metric.mem_ball.1 (physicalGridSourceBody_ball L o mesh D.source cell (inCell (tested.2.1 hz)))
    exact Metric.mem_closedBall.2 ((dist_triangle z (nativeGridCenter (o D.source) mesh cell) c).trans
      (add_le_add_right near.le _))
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
      ∀ (L : Site) (o : ι → X) (mesh : Pos) (cell : Fin n → ℤ)
        (D : MixedIntegerWord κ ι S F n q) (c : X) (ell d : Pos)
        (opened : IsOpen D.domain) (inside : D.samples ⊆ D.domain)
        (compact : IsCompact D.outerBody) (body : D.outerBody ⊆ D.samples),
      D.outerBody ⊆ physicalGridSourceBody L.atlas L.center L.scale o mesh D.source cell →
      ∀ (hu : 0 ≤ D.seed)
        (paid : IntegerReturnInput D.domain D.samples D.outerBody ell N D.seed D.forcing)
        (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ)
        (jp : ForcingJet N ell D.domain D.samples p P) (jq : ForcingJet N ell D.domain D.samples q' Q),
      let f := integerReturnInput_rescaledSchwartz opened inside compact body hu paid Lre Lim jp jq c d
      let radius := materialGridRadius n mesh + dist (nativeGridCenter (o D.source) mesh cell) c
      let price := ‖Lre‖*((2:ℝ)^N*D.seed*P) + ‖Lim‖*((2:ℝ)^N*D.seed*Q)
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
    physicalSchwartzUntransport_centered_uniform_prices (X := X) R hR i.1 i.2
  let K := slots.sup (fun i ↦ loss i+i.1)
  let N := slots.sup Prod.snd
  let invFee := ∑ i ∈ slots, cost i
  have hiFee : 0 ≤ invFee := Finset.sum_nonneg fun i _ ↦ hc i
  refine ⟨K,N,opFee*invFee,mul_nonneg ho hiFee,?_⟩
  intro m ξ B e hm he hei L o mesh cell D c ell d opened inside compact body inCell
    hu paid p q' Lre Lim P Q jp jq f radius price
  let source := integerReturnTestedSource D.domain D.forcing p q' Lre Lim
  have tested := integerReturnInput_tested_source_jets D.domain D.samples D.outerBody opened inside
    compact.isClosed body ell ell N D.seed hu D.forcing paid p q' Lre Lim P Q jp jq
  have supported : tsupport source ⊆ closedBall c radius := by
    intro z hz
    have near := Metric.mem_ball.1 (physicalGridSourceBody_ball L o mesh D.source cell (inCell (tested.2.1 hz)))
    exact Metric.mem_closedBall.2 ((dist_triangle z (nativeGridCenter (o D.source) mesh cell) c).trans
      (add_le_add_right near.le _))
  have nonnegative : 0 ≤ price := add_nonneg
    (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hu) jp.budget.2.1))
    (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hu) jq.budget.2.1))
  let v := physicalSchwartzUntransport m ξ B e 0 f.1
  let sourceBox := ((Finset.Iic (K,N)).sup seminorms) f.1
  have hbox : 0 ≤ sourceBox := apply_nonneg _ _
  have onInverse : (slots.sup seminorms) v ≤ invFee*sourceBox := by
    apply Seminorm.finset_sup_apply_le (mul_nonneg hiFee hbox)
    intro i hi
    have weight : loss i+i.1 ≤ K := Finset.le_sup hi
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
      ∀ (L : Site) (o : ι → X) (mesh : Pos) (cell : Fin n → ℤ)
        (D : MixedIntegerWord κ ι S F n q) (c : X) (ell d : Pos)
        (opened : IsOpen D.domain) (inside : D.samples ⊆ D.domain)
        (compact : IsCompact D.outerBody) (body : D.outerBody ⊆ D.samples),
      D.outerBody ⊆ physicalGridSourceBody L.atlas L.center L.scale o mesh D.source cell →
      ∀ (hu : 0 ≤ D.seed)
        (paid : IntegerReturnInput D.domain D.samples D.outerBody ell N D.seed D.forcing)
        (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ)
        (jp : ForcingJet N ell D.domain D.samples p P) (jq : ForcingJet N ell D.domain D.samples q' Q),
      let f := integerReturnInput_rescaledSchwartz opened inside compact body hu paid Lre Lim jp jq c d
      let radius := materialGridRadius n mesh + dist (nativeGridCenter (o D.source) mesh cell) c
      let price := ‖Lre‖*((2:ℝ)^N*D.seed*P) + ‖Lim‖*((2:ℝ)^N*D.seed*Q)
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (T (physicalSchwartzUntransport m ξ B e 0 f.1) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price) := by
  classical
  obtain ⟨K,N,C,hC,receipt⟩ := exists_grid_word_untransport_rectangle_price
    (κ := κ) (ι := ι) (q := q) (S := S) (F := F) (M := M) T R hR 0 outOrder
  refine ⟨K,N,C,hC,?_⟩
  intro m ξ B e hm he hei L o mesh cell D c ell d opened inside compact body inCell
    hu paid p q' Lre Lim P Q jp jq f radius price
  have rectangle := receipt m ξ B e hm he hei L o mesh cell D c ell d opened inside compact body inCell
    hu paid p q' Lre Lim P Q jp jq
  let g := T (physicalSchwartzUntransport m ξ B e 0 f.1)
  apply grid_forcingJet_of_schwartz_seminorms g outOrder
  intro j hj
  have slot : ((0 : ℕ),j) ∈ Finset.Iic (0,outOrder) := Finset.mem_Iic.mpr ⟨le_rfl,hj⟩
  have below : SchwartzMap.seminorm ℝ 0 j g ≤
      ((Finset.Iic (0,outOrder)).sup (schwartzSeminormFamily ℝ X ℂ)) g :=
    Seminorm.le_def.1 (Finset.le_sup slot) g
  exact below.trans rectangle

/-- The fixed operator acts between the two physical coordinate changes.
The restoring chirp uses the polynomially weighted output seminorms at
every requested derivative order on that same intermediate profile. -/
theorem exists_grid_word_restored_jet_price
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (hR : 1 ≤ R) (outOrder : ℕ) :
    ∃ K N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
      ‖(m,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
      ∀ (L : Site) (o : ι → X) (mesh : Pos) (cell : Fin n → ℤ)
        (D : MixedIntegerWord κ ι S F n q) (c : X) (ell d : Pos)
        (opened : IsOpen D.domain) (inside : D.samples ⊆ D.domain)
        (compact : IsCompact D.outerBody) (body : D.outerBody ⊆ D.samples),
      D.outerBody ⊆ physicalGridSourceBody L.atlas L.center L.scale o mesh D.source cell →
      ∀ (hu : 0 ≤ D.seed)
        (paid : IntegerReturnInput D.domain D.samples D.outerBody ell N D.seed D.forcing)
        (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ)
        (jp : ForcingJet N ell D.domain D.samples p P) (jq : ForcingJet N ell D.domain D.samples q' Q),
      let f := integerReturnInput_rescaledSchwartz opened inside compact body hu paid Lre Lim jp jq c d
      let radius := materialGridRadius n mesh + dist (nativeGridCenter (o D.source) mesh cell) c
      let price := ‖Lre‖*((2:ℝ)^N*D.seed*P) + ‖Lim‖*((2:ℝ)^N*D.seed*Q)
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (physicalSchwartzTransport m ξ B e 0 (T (physicalSchwartzUntransport m ξ B e 0 f.1)) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price) := by
  classical
  choose loss fee positive restore using fun j : Fin (outOrder+1) ↦
    physicalSchwartzTransport_uniform_prices (X := X) R hR 0 j.val
  let weight := Finset.univ.sup loss
  let restoreFee := ∑ j, fee j
  have nonnegative : 0 ≤ restoreFee := Finset.sum_nonneg fun j _ ↦ positive j
  obtain ⟨K,N,C,hC,receipt⟩ := exists_grid_word_untransport_rectangle_price
    (κ := κ) (ι := ι) (q := q) (S := S) (F := F) (M := M) T R hR weight outOrder
  refine ⟨K,N,restoreFee*C,mul_nonneg nonnegative hC,?_⟩
  intro m ξ B e hm he hei L o mesh cell D c ell d opened inside compact body inCell
    hu paid p q' Lre Lim P Q jp jq f radius price
  let g := T (physicalSchwartzUntransport m ξ B e 0 f.1)
  let seminorms := schwartzSeminormFamily ℝ X ℂ
  have rectangle : ((Finset.Iic (weight,outOrder)).sup seminorms) g ≤
      C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price :=
    receipt m ξ B e hm he hei L o mesh cell D c ell d opened inside compact body inCell
      hu paid p q' Lre Lim P Q jp jq
  apply grid_forcingJet_of_schwartz_seminorms (physicalSchwartzTransport m ξ B e 0 g) outOrder
  intro j hj
  let index : Fin (outOrder+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have weightBound : loss index ≤ weight := Finset.le_sup (Finset.mem_univ index)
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
        (step : MixedStageInput (Cut := (Finset.univ ×ˢ box : Finset (ι × (Fin n → ℤ)))) (q := q)
          j β u L inverse rates (quarticFeedbackBase grade depth i) depth U V Z i cover)
        (o : ι → X) (mesh : Pos)
        (geometry : ∀ a, (step.words a).source = (step.cut a).val.1 ∧
          (step.words a).outerBody = physicalGridSourceBody L.atlas L.center L.scale o mesh
            (step.cut a).val.1 (step.cut a).val.2)
        (a : Fin step.count) (reserve : N ≤ quarticFeedbackSourceOrder grade depth i),
      let D := step.words a
      let cut := (step.cut a).val
      let raw := MixedIntegerWord.Raw.forcingOrder (step.geometry a) reserve
      let ell : Pos := ⟨Real.sqrt (L.amplitude^D.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
      ∀ (c : X) (d : Pos) (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ)
        (jp : ForcingJet N ell D.domain D.samples p P) (jq : ForcingJet N ell D.domain D.samples q' Q),
      let f := integerReturnInput_rescaledSchwartz raw.openDomain raw.sample raw.compact raw.sampledBody
        raw.seed_pos.le raw.input Lre Lim jp jq c d
      let radius := materialGridRadius n mesh + dist (nativeGridCenter (o D.source) mesh cut.2) c
      let price := ‖Lre‖*((2:ℝ)^N*D.seed*P) + ‖Lim‖*((2:ℝ)^N*D.seed*Q)
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (physicalSchwartzTransport m ξ B e 0 (T (physicalSchwartzUntransport m ξ B e 0 f.1)) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^N*price) := by
  obtain ⟨K,N,C,hC,restore⟩ := exists_grid_word_restored_jet_price
    (κ := κ) (ι := ι) (q := q) (S := S) (F := F) (M := M) T R hR outOrder
  refine ⟨K,N,C,hC,?_⟩
  intro m ξ B e hm he hei L U V Z cover i grade depth inverse rates box step o mesh geometry a reserve
    D cut raw ell c d p q' Lre Lim P Q jp jq
  have inCell : D.outerBody ⊆ physicalGridSourceBody L.atlas L.center L.scale o mesh D.source cut.2 := by
    have sameChart : D.source = cut.1 := (geometry a).1
    rw [sameChart]
    exact (geometry a).2.le
  exact restore m ξ B e hm he hei L o mesh cut.2 D c ell d raw.openDomain raw.sample raw.compact
    raw.sampledBody inCell raw.seed_pos.le raw.input p q' Lre Lim P Q jp jq

/-- The fixed operator chooses its source order before the common material
purchase. Every eligible word of the single resulting stage then carries
the restored jet estimate at the same exponent, seed, chart and cut. -/
theorem exists_common_material_stage_with_restored_jets
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (hR : 1 ≤ R) (outOrder : ℕ) :
    ∃ K N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (inv : Fin 3 → MixedInverseRates) (kern : Fin 3 → MaterialGridKernelCosts) (bills : NativeGridSeedCosts)
        (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
        (o : ι → X) (b : Pos) (box : Finset (Fin n → ℤ)) (U V Z : Weight) (i : Fin 3),
      let L := site.withMaterialPhases phase wave
      ∀ cover : MixedPrimaryCover L U,
      let depth := nativeGridFeedbackDepth n r
      let Cuts := (Finset.univ ×ˢ box : Finset (ι × (Fin n → ℤ)))
      let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates u (inv t)
      let bufferedRates := fun t : Fin 3 ↦ (rawRates t).buffered
      let Q₀ := bills.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
      let P₀ := pricedGridParameters (κ := κ) (q := q) j β u site.atlas
        (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m rawRates bills
      let rates := prepaidGridRates (κ := κ) (ι := ι) (q := q) (M := M) j β u r m depth bufferedRates Q₀ (nativeGridCountRate ι n) P₀
      let book := prepaidGridBook (κ := κ) (ι := ι) (q := q) (M := M) j β u m depth bufferedRates Q₀ (nativeGridCountRate ι n)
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
      ∀ (reserve : N ≤ GOrder) (D : CommonGridMaterialData (q := q) j β u inv kern bills site phase wave r m o b box U cover V Z i)
      (enough : ∀ a z, z ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
      (purchase : PhysicalGridSelectedPurchase (q := q) L o b box j β u (inv i) (kern i) GOrder
        (site.amplitude^P₀.detLoss) (bills.det i) enough)
      (priorV : 1 ≤ i.val → L.uses V (L.forcing U U U 0))
      (priorZ : 2 ≤ i.val → L.uses Z (L.forcing U V U 1))
      (small : (b:ℝ) ≤ 1)
      (fits : ∀ y, y = blockExponent r ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
      (width : site.exponent = fine)
      (cap : site.amplitude ≤ prepaidGridCap (κ := κ) (ι := ι) (q := q) (M := M)
        j β u r m depth bufferedRates Q₀)
      (loss : (cover.loss:ℝ) ≤ (bills.primaryCount.loss:ℝ)*(P₀.β+P₀.η))
      (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
      (primary : vel U 0) (second : 1 ≤ i.val → vel V 1) (third : 2 ≤ i.val → vel Z 2),
      ∃ s : MixedStageInput (Cut := Cuts) (q := q) j β u L (bufferedRates i) (rates i)
          (quarticFeedbackBase m depth i) depth U V Z i cover,
        (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ D.mean.summands).field ∧
        MaterialGridReturn j β u site phase wave r m rawRates bills box U cover s ∧
        (∀ a, (s.words a).label ∈ labels (s.cut a) ∧
          (s.words a).exponent = D.exponent (s.cut a) (s.words a).label) ∧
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
    (κ := κ) (ι := ι) (q := q) (M := M) j β u T R hR outOrder
  refine ⟨K,N,C,hC,?_⟩
  intro inv kern bills site phase wave r m o b box U V Z i L cover depth Cuts rawRates bufferedRates Q₀
    P₀ rates book GOrder fine labels vel reserve D enough purchase priorV priorZ small fits width cap loss carry primary second third
  obtain ⟨s,mean,returned,selected,geometry,_⟩ :=
    D.exists_stage_preserving_geometry j β u inv kern bills site phase wave r m o b box U cover V Z i
      enough purchase priorV priorZ small fits width cap loss carry primary second third
  refine ⟨s,mean,returned,selected,geometry,?_⟩
  intro shift ξ B e hm he hei a
  exact restore shift ξ B e hm he hei L U V Z cover i m depth (bufferedRates i) (rates i) box
    s o b geometry a reserve

/-- A tested source of this word is read pointwise at the original affine
scale. Its restored Hermite image is charged to the same support radius,
slow width and two test fees. -/
def MixedIntegerWord.RestoredGridHermiteJets (D : MixedIntegerWord κ ι S F n q)
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (outOrder K demand : ℕ) (C : ℝ)
    (L : Site) (o : ι → X) (b : Pos) (cell : Fin n → ℤ) : Prop :=
  let ell : Pos := ⟨Real.sqrt (L.amplitude^D.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
  ∀ (shift : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
    ‖(shift,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
  ∀ (c : X) (d : Pos) (p q' : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P Q : ℝ),
    ForcingJet demand ell D.domain D.samples p P → ForcingJet demand ell D.domain D.samples q' Q →
    let radius := materialGridRadius n b + dist (nativeGridCenter (o D.source) b cell) c
    let price := ‖Lre‖*((2:ℝ)^demand*D.seed*P) + ‖Lim‖*((2:ℝ)^demand*D.seed*Q)
    ∃ f : SchwartzMap X ℂ, (∀ y, f y = integerReturnTestedSource D.domain D.forcing p q' Lre Lim (c+(d:ℝ) • y)) ∧
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (physicalSchwartzTransport shift ξ B e 0 (T (physicalSchwartzUntransport shift ξ B e 0 f)) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^demand*price)

/-- Evaluate both original stress rows on fixed directions. Their norms pay
for all test derivatives in the same restored grid estimate. -/
def MixedIntegerWord.RestoredFixedGridHermiteJets (D : MixedIntegerWord κ ι S F n q)
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (outOrder K demand : ℕ) (C : ℝ)
    (L : Site) (o : ι → X) (b : Pos) (cell : Fin n → ℤ) : Prop :=
  let ell : Pos := ⟨Real.sqrt (L.amplitude^D.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
  ∀ (shift : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
    ‖(shift,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
  ∀ (c : X) (d : Pos) (u v : S) (Lre Lim : ℝ →L[ℝ] ℂ),
    let radius := materialGridRadius n b + dist (nativeGridCenter (o D.source) b cell) c
    let price := ‖Lre‖*((2:ℝ)^demand*D.seed*‖u‖) + ‖Lim‖*((2:ℝ)^demand*D.seed*‖v‖)
    ∃ f : SchwartzMap X ℂ, (∀ y, f y = integerReturnTestedSource D.domain D.forcing (fun _ ↦ u) (fun _ ↦ v) Lre Lim (c+(d:ℝ) • y)) ∧
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (physicalSchwartzTransport shift ξ B e 0 (T (physicalSchwartzUntransport shift ξ B e 0 f)) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^demand*price)


section RowNormalization

open scoped InnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Normalize the row at one sample by a change of coordinates in its target.
The norm of that change is paid by the supplied right inverse. -/
theorem exists_row_left_normalization (B : V →L[ℝ] W) (R : W →L[ℝ] V)
    (right : B.comp R = ContinuousLinearMap.id ℝ W) :
    ∃ T : W ≃L[ℝ] W, ‖T.toContinuousLinearMap‖ ≤ ‖R‖ ∧
      ‖T.toContinuousLinearMap.comp B‖ ≤ 1 ∧
      ∀ w : W, ‖w‖ ≤ ‖(T.toContinuousLinearMap.comp B).adjoint w‖ := by
  classical
  let K : Submodule ℝ V := B.ker
  have solve (w : W) : B (R w) = w := DFunLike.congr_fun right w
  have onto : Surjective B := fun w ↦ ⟨R w,solve w⟩
  have dim : Module.finrank ℝ Kᗮ = Module.finrank ℝ W := by
    apply Submodule.finrank_add_finrank_orthogonal' (K := K)
    have rankNull := B.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top] at rankNull
    simpa only [K,add_comm] using rankNull
  let J : Kᗮ ≃ₗᵢ[ℝ] W :=
    (stdOrthonormalBasis ℝ Kᗮ).equiv (stdOrthonormalBasis ℝ W) (finCongr dim)
  let P : V →L[ℝ] Kᗮ := (Kᗮ).orthogonalProjectionOnto
  let U := J.toContinuousLinearEquiv.toContinuousLinearMap.comp (P.comp R)
  let H := (Kᗮ).subtypeL.comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have normalized (v : V) : U (B v) = J (P v) := by
    have mem : R (B v) - v ∈ K := by
      change B (R (B v) - v) = 0
      rw [map_sub,solve,sub_self]
    have killed : P (R (B v) - v) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (K.le_orthogonal_orthogonal mem)
    rw [map_sub] at killed
    exact congrArg J (sub_eq_zero.mp killed)
  have lift (w : W) : U (B (H w)) = w := by
    rw [normalized]
    change J ((Kᗮ).orthogonalProjectionOnto ((J.symm w : Kᗮ) : V)) = w
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,J.apply_symm_apply]
  have ontoU : Surjective U := fun w ↦ ⟨B (H w),lift w⟩
  have oneToOne : Injective U :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := U.toLinearMap) rfl).2 ontoU
  let T := (LinearEquiv.ofBijective U.toLinearMap ⟨oneToOne,ontoU⟩).toContinuousLinearEquiv
  have same : T.toContinuousLinearMap = U := by
    apply ContinuousLinearMap.ext
    intro w
    rfl
  refine ⟨T,?_⟩
  rw [same]
  refine ⟨?_,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R)
    intro w
    calc
      ‖U w‖ = ‖P (R w)‖ := J.norm_map _
      _ ≤ ‖R w‖ := (Kᗮ).norm_orthogonalProjectionOnto_apply_le _
      _ ≤ ‖R‖*‖w‖ := R.le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖U (B v)‖ ≤ 1*‖v‖
    rw [normalized,J.norm_map,one_mul]
    exact (Kᗮ).norm_orthogonalProjectionOnto_apply_le _
  · have contract : ‖H‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      change ‖J.symm w‖ ≤ 1*‖w‖
      rw [J.symm.norm_map,one_mul]
    have rightU : (U.comp B).comp H = ContinuousLinearMap.id ℝ W := by
      apply ContinuousLinearMap.ext
      exact lift
    have left := congrArg (fun Q : W →L[ℝ] W ↦ Q.adjoint) rightU
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at left
    intro w
    calc
      ‖w‖ = ‖H.adjoint ((U.comp B).adjoint w)‖ :=
        (congrArg norm (DFunLike.congr_fun left w)).symm
      _ ≤ ‖H.adjoint‖*‖(U.comp B).adjoint w‖ := H.adjoint.le_opNorm _
      _ ≤ 1*‖(U.comp B).adjoint w‖ := mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.adjoint.norm_map H).le.trans contract) (norm_nonneg _)
      _ = _ := one_mul _

end RowNormalization

section NormalizedProjectionPrice

open CriticalEmbedding.Phase1

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A bound on a right inverse pays all row derivatives of the fixed-metric kernel
projection. At each row a single change of target coordinates is held fixed on
an open neighborhood while differentiating. -/
theorem exists_metricKernelProjection_derivative_price_of_rightInverse
    (met : V ≃L[ℝ] StrongDual ℝ V) (positive : ∀ v : V, v ≠ 0 → 0 < met v v)
    (R_B : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : V →L[ℝ] W) (R : W →L[ℝ] V),
      B.comp R = ContinuousLinearMap.id ℝ W → ‖R‖ ≤ R_B →
      ContDiffAt ℝ ∞ (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B ∧
        ∀ k ≤ N, ‖iteratedFDeriv ℝ k (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B‖ ≤ C := by
  classical
  obtain ⟨A,hA,buy⟩ := exists_metricKernelProjection_derivative_price
    (W := W) met positive 1 1 zero_lt_one N
  let D := max 1 R_B
  have one : 1 ≤ D := le_max_left _ _
  have nonnegative : 0 ≤ D := zero_le_one.trans one
  refine ⟨A*D^N,mul_nonneg hA (pow_nonneg nonnegative _),?_⟩
  intro B R right paid
  obtain ⟨T,changeCost,normalized,lower⟩ := exists_row_left_normalization B R right
  let g : (V →L[ℝ] W) →L[ℝ] (V →L[ℝ] W) := ContinuousLinearMap.compL ℝ V W W T.toContinuousLinearMap
  have cost : ‖g‖ ≤ D := by
    apply g.opNorm_le_bound nonnegative
    intro S
    exact (T.toContinuousLinearMap.opNorm_comp_le S).trans (mul_le_mul_of_nonneg_right
      (changeCost.trans (paid.trans (le_max_right _ _))) (norm_nonneg _))
  let proj := (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V))
  have known := buy (g B) normalized (fun w ↦ by simpa only [one_mul] using lower w)
  have inv : (B.comp R).IsInvertible := by
    rw [right]
    exact ⟨ContinuousLinearEquiv.refl ℝ W,rfl⟩
  have around : Continuous (fun S : V →L[ℝ] W ↦ S.comp R) := continuous_id.clm_comp_const R
  have near : ∀ᶠ S : V →L[ℝ] W in 𝓝 B, (S.comp R).IsInvertible :=
    around.continuousAt.preimage_mem_nhds inv.eventually_nhds
  have same : proj =ᶠ[𝓝 B] proj ∘ g := by
    filter_upwards [near] with S hS
    have onto : Surjective S := fun w ↦ ⟨R ((S.comp R).inverse w),hS.self_apply_inverse w⟩
    have onto' : Surjective (g S) := T.surjective.comp onto
    apply ContinuousLinearMap.ext
    intro v
    exact metricKernelProjection_change met met positive positive S (g S) onto onto'
      (ContinuousLinearEquiv.refl ℝ V) T (fun _ _ ↦ rfl) (fun _ ↦ rfl) v
  refine ⟨(known.1.comp B g.contDiff.contDiffAt).congr_of_eventuallyEq same,?_⟩
  intro k hk
  obtain ⟨nbhd,nearby,reg⟩ := known.1.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O,hO,openO,pointO⟩ := mem_nhds_iff.mp nearby
  have openU := openO.preimage g.continuous
  have pointU : B ∈ g ⁻¹' O := pointO
  have chain := g.iteratedFDerivWithin_comp_right (reg.mono hO) openO.uniqueDiffOn
    openU.uniqueDiffOn pointO (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k openU pointU,
    iteratedFDerivWithin_of_isOpen k openO pointO] at chain
  change ‖iteratedFDeriv ℝ k proj B‖ ≤ A*D^N
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds,chain]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k proj (g B)‖*‖g‖^k := by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (iteratedFDeriv ℝ k proj (g B)).norm_compContinuousLinearMap_le (fun _ : Fin k ↦ g)
    _ ≤ A*D^N := mul_le_mul (known.2 k hk)
      ((pow_le_pow_left₀ (norm_nonneg _) cost k).trans (pow_le_pow_right₀ one hk))
      (pow_nonneg (norm_nonneg _) _) hA

end NormalizedProjectionPrice

section SampledRowFloor
open CriticalEmbedding.Phase1

/-- The paid metric right inverse bounds the adjoint of this word's actual
row from below at every sampled point. -/
theorem MixedIntegerWord.Raw.adjoint_floor {D : MixedIntegerWord κ ι S F n q}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β₀ : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {u₀ : Module.Basis J ℝ F} {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
    {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ} {N : ℕ}
    (raw : D.Raw j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N)
    (z : E n) (hz : z ∈ D.samples) (v : E q) :
    (1+R_B)⁻¹*‖v‖ ≤ ‖(D.B z).adjoint v‖ := by
  let R := metricRowRightInverse (D.H z) (D.B z)
  have right : (D.B z).comp R = ContinuousLinearMap.id ℝ (E q) := by
    apply ContinuousLinearMap.ext
    intro w
    exact metricRowRightInverse_rightInverse (D.H z) (raw.positive z (raw.sample hz))
      (D.B z) (raw.surj z (raw.sample hz)) w
  have left := congrArg (fun T : E q →L[ℝ] E q ↦ T.adjoint) right
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at left
  have rb : ‖R‖ ≤ R_B := raw.inverseValue z hz
  have pos : 0 < 1+R_B := by linarith only [(norm_nonneg R).trans rb]
  apply (inv_mul_le_iff₀ pos).2
  calc
    ‖v‖ = ‖R.adjoint ((D.B z).adjoint v)‖ :=
      (congrArg norm (DFunLike.congr_fun left v)).symm
    _ ≤ ‖R.adjoint‖*‖(D.B z).adjoint v‖ := R.adjoint.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (((ContinuousLinearMap.adjoint.norm_map R).le.trans rb).trans (by linarith)) (norm_nonneg _)

open NewBatch09 Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The raw product readings identify the installed row with the assembled
material row throughout the solving domain. -/
theorem MixedIntegerWord.Raw.eq_materialShapeRow {D : MixedIntegerWord κ ι S F n q}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β₀ : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {u₀ : Module.Basis J ℝ F} {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
    {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ} {N : ℕ}
    (raw : D.Raw j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N) :
    EqOn D.B (physicalMaterialShapeRow j₀ μ (G ∘ (e.symm : X → M)) D.frame D.strength) D.domain := by
  classical
  let A := Coefficients.ReachedShape.assembleShapeRows q j₀
  let g := G ∘ (e.symm : X → M)
  let row := fun i : Fin q ↦ normalizedNormalShapeRow μ g (physicalShapeColumns D.frame D.strength i)
  let H := fun z (i : Fin q) ↦ row i z
  have joined : EqOn D.B (A ∘ H) D.domain := by
    intro x hx
    have observe (i : Fin q) (a b : X) :
        row i x a b = (D.B x (j₀.symm (symmetricSquareProduct X a b))) i := by
      calc
        row i x a b = _ := normalizedNormalShapeRow_frame_apply μ g D.frame D.strength i x a b
        _ = _ := by
          rw [raw.shape x hx a b,ContinuousLinearMap.adjoint_comp]
          change _ / μ = μ⁻¹ * _
          rw [div_eq_mul_inv,mul_comm]
    let left := (D.B x).toLinearMap.comp j₀.symm.toLinearMap
    let right := (A (H x)).toLinearMap.comp j₀.symm.toLinearMap
    have onTensor : left.comp (symmetricSquareQuotient X) = right.comp (symmetricSquareQuotient X) := by
      apply TensorProduct.ext'
      intro a b
      ext i
      change (D.B x (j₀.symm (symmetricSquareProduct X a b))) i =
        integerFeedbackStressRead j₀ (row i x) (j₀.symm (symmetricSquareProduct X a b))
      rw [integerFeedbackStressRead_product,observe i a b,observe i b a,symmetricSquareProduct_comm X b a]
      ring
    have descended (t : SymmetricSquare X) : left t = right t := by
      induction t using Submodule.Quotient.induction_on with
      | _ t => exact DFunLike.congr_fun onTensor t
    apply ContinuousLinearMap.ext
    intro t
    have eq := descended (j₀ t)
    change D.B x (j₀.symm (j₀ t)) = A (H x) (j₀.symm (j₀ t)) at eq
    simpa only [j₀.symm_apply_apply,Function.comp_apply] using eq
  exact joined

/-- At a sampled point the actual divided Hessian and both frame prices pay
the zeroth row. This uses the normality and the zeroth frame jet of that word. -/
theorem MixedIntegerWord.Raw.rowValue_of_dividedHessian {D : MixedIntegerWord κ ι S F n q}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β₀ : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {u₀ : Module.Basis J ℝ F} {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
    {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ Hcap : ℝ} {N : ℕ}
    (raw : D.Raw j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N)
    (x : X) (hx : x ∈ D.samples)
    (hessian : ‖μ⁻¹ • ShapeResponse.rawHessian (G ∘ (e.symm : X → M)) x‖ ≤ Hcap) :
    ‖D.B x‖ ≤ ‖Coefficients.ReachedShape.assembleShapeRows q j₀‖*(F₀*E₀*Hcap) := by
  classical
  let A := Coefficients.ReachedShape.assembleShapeRows q j₀
  let g := G ∘ (e.symm : X → M)
  let pair := normalHessianPair («X» := X) (H := Y)
  have values : ‖D.frame x‖ ≤ F₀ ∧ ‖D.strength x‖ ≤ E₀ := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using raw.frameJet 0 (Nat.zero_le N) x hx
  have hF := (norm_nonneg _).trans values.1
  have hE := (norm_nonneg _).trans values.2
  have hH := (norm_nonneg _).trans hessian
  rw [raw.eq_materialShapeRow (raw.sample hx),Coefficients.ReachedShape.assembled_material_shape]
  apply (A.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg A)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hF hE) hH)).mpr
  intro i
  let v : E q := EuclideanSpace.single i 1
  let col := physicalShapeColumns D.frame D.strength i
  have held : ‖D.strength x v‖ ≤ E₀ := by
    simpa only [v,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] using
      ((D.strength x).le_opNorm v).trans (mul_le_mul_of_nonneg_right values.2 (norm_nonneg v))
  have column : ‖col x‖ ≤ F₀*E₀ := ((D.frame x).le_opNorm (D.strength x v)).trans
    (mul_le_mul values.1 held (norm_nonneg _) hF)
  have normal (z : X) (hz : z ∈ D.domain) : col z ∈ firstJetNormal (fderiv ℝ g z) :=
    raw.normal z hz v
  have read : normalizedNormalShapeRow μ g col x = pair (col x) (μ⁻¹ • ShapeResponse.rawHessian g x) :=
    (normalizedNormalShapeRow_eqOn_hessian μ g col normal (raw.sample hx)).trans
      ((pair (col x)).map_smul μ⁻¹ (ShapeResponse.rawHessian g x)).symm
  change ‖normalizedNormalShapeRow μ g col x‖ ≤ _
  rw [read]
  calc
    _ ≤ ‖pair‖*‖col x‖*‖μ⁻¹ • ShapeResponse.rawHessian g x‖ := pair.le_opNorm₂ _ _
    _ ≤ (1*(F₀*E₀))*Hcap := mul_le_mul
      (mul_le_mul (norm_normalHessianPair_le_one («X» := X) (H := Y)) column (norm_nonneg _) zero_le_one)
      hessian (norm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hF hE))
    _ = _ := by rw [one_mul]

/-- Assembly of the paid shape components gives smoothness of the original
row and pays every positive order independently of its value. -/
theorem MixedIntegerWord.Raw.positive_row_jets {D : MixedIntegerWord κ ι S F n q}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β₀ : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {u₀ : Module.Basis J ℝ F} {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
    {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ} {N : ℕ}
    (raw : D.Raw j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N)
    (hR : 0 ≤ R₀) :
    ContDiffOn ℝ ∞ D.B D.domain ∧ ∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ D.samples,
      (Real.sqrt (h^D.exponent))^d * ‖iteratedFDeriv ℝ d D.B x‖ ≤
        ‖Coefficients.ReachedShape.assembleShapeRows q j₀‖*R₀ := by
  classical
  let A := Coefficients.ReachedShape.assembleShapeRows q j₀
  let g := G ∘ (e.symm : X → M)
  let row := fun i : Fin q ↦ normalizedNormalShapeRow μ g (physicalShapeColumns D.frame D.strength i)
  let H := fun z (i : Fin q) ↦ row i z
  have joined : EqOn D.B (A ∘ H) D.domain := raw.eq_materialShapeRow
  have reg : ContDiffOn ℝ ∞ H D.domain := contDiffOn_pi.mpr raw.rowSmooth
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
  let δ := Real.sqrt (h^D.exponent)
  calc
    _ ≤ δ^d*(‖A‖*∑ i, ‖iteratedFDeriv ℝ d (row i) x‖) :=
      mul_le_mul_of_nonneg_left ((A.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left all (norm_nonneg A))) (pow_nonneg (Real.sqrt_nonneg _) _)
    _ = ‖A‖*∑ i, δ^d*‖iteratedFDeriv ℝ d (row i) x‖ := by rw [← Finset.mul_sum]; ring
    _ ≤ ‖A‖*(R₀*D.determinant) := mul_le_mul_of_nonneg_left (raw.rowJet d pos hd x hx) (norm_nonneg A)
    _ ≤ ‖A‖*R₀ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR raw.determinant_le_one) (norm_nonneg A)

/-- A separate value cap adds order zero to the original word's row jet. -/
theorem MixedIntegerWord.Raw.forcingRowJet_of_value {D : MixedIntegerWord κ ι S F n q}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β₀ : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {u₀ : Module.Basis J ℝ F} {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
    {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ B₀ : ℝ} {N : ℕ}
    (raw : D.Raw j₀ β₀ u₀ e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N)
    (hpos : 0 < h) (hR : 0 ≤ R₀) (value : ∀ x ∈ D.samples, ‖D.B x‖ ≤ B₀) :
    ForcingJet N ⟨Real.sqrt (h^D.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos hpos _)⟩ D.domain D.samples D.B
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
def MixedIntegerWord.RestoredProjectedGridHermiteJets (D : MixedIntegerWord κ ι S F n q)
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (R : ℝ) (outOrder K demand : ℕ) (C : ℝ)
    (L : Site) (o : ι → X) (b : Pos) (cell : Fin n → ℤ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W) (projectionFee : ℝ) : Prop :=
  let ell : Pos := ⟨Real.sqrt (L.amplitude^D.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
  ∀ (shift : ℝ) (ξ : X →L[ℝ] ℝ) (H : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
    ‖(shift,ξ,H,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
  ∀ (c : X) (d : Pos) (v : (row c).ker),
    let test := fun x ↦ metricKernelProjection met (row x) (v : S)
    let testFee := ‖(v : S)‖*projectionFee
    let re : ℝ →L[ℝ] ℂ := (1/2 : ℂ) • Complex.ofRealCLM
    let im : ℝ →L[ℝ] ℂ := (Complex.I/2) • Complex.ofRealCLM
    let radius := materialGridRadius n b + dist (nativeGridCenter (o D.source) b cell) c
    let price := ‖re‖*((2:ℝ)^demand*D.seed*testFee) + ‖im‖*((2:ℝ)^demand*D.seed*testFee)
    ∃ f : SchwartzMap X ℂ,
      (∀ y, f y = D.domain.indicator (fun x ↦
        ((D.forcing.1 x (test x) : ℂ) + Complex.I*(D.forcing.2 x (test x) : ℂ))/2) (c+(d:ℝ) • y)) ∧
      ForcingJet outOrder ⟨1,one_pos⟩ univ univ
        (physicalSchwartzTransport shift ξ H e 0 (T (physicalSchwartzUntransport shift ξ H e 0 f)) : X → ℂ)
        (C*(max 1 (radius/(d:ℝ)))^K*(max 1 ((d:ℝ)/(ell:ℝ)))^demand*price)

variable {D : MixedIntegerWord κ ι S F n q}
  {T : SchwartzMap (E n) ℂ →L[ℝ] SchwartzMap (E n) ℂ} {R C : ℝ} {outOrder K demand : ℕ}
  {L : MixedPhysicalSite κ ι n M} {o : ι → E n} {b : {t : ℝ // 0 < t}} {cell : Fin n → ℤ}

/-- The same restoration receipt serves every direction in the center kernel.
Only one operator field is priced, before evaluating either source row. -/
theorem MixedIntegerWord.RestoredGridHermiteJets.metricProjectedTests
    (restore : D.RestoredGridHermiteJets T R outOrder K demand C L o b cell)
    (opened : IsOpen D.domain) (inside : D.samples ⊆ D.domain)
    (met : S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W) {projectionFee : ℝ}
    (projection : ForcingJet demand
      ⟨Real.sqrt (L.amplitude^D.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
      D.domain D.samples (fun x ↦ metricKernelProjection met (row x)) projectionFee) :
    D.RestoredProjectedGridHermiteJets T R outOrder K demand C L o b cell met row projectionFee := by
  classical
  intro ell shift ξ H e hm he hei c d v test testFee re im radius price
  let eval : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S (v : S)
  have evalBound : ‖eval‖ ≤ ‖(v : S)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro A
    exact (A.le_opNorm (v : S)).trans_eq (mul_comm _ _)
  have paid : ForcingJet demand ell D.domain D.samples test testFee :=
    (ForcingJet.linear opened inside eval projection).increase
      (mul_le_mul_of_nonneg_right evalBound projection.budget.2.1)
  obtain ⟨f,read,bound⟩ := restore shift ξ H e hm he hei c d test test re im testFee testFee paid paid
  refine ⟨f,?_,bound⟩
  intro y
  rw [read]
  by_cases hx : c+(d:ℝ) • y ∈ D.domain
  · simp only [integerReturnTestedSource, Set.indicator_of_mem hx, re, im,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    let x := c+(d:ℝ) • y
    let a : ℂ := D.forcing.1 x (test x)
    let a' : ℂ := D.forcing.2 x (test x)
    change (1/2 : ℂ)*a+(Complex.I/2)*a' = (a+Complex.I*a')/2
    ring
  · simp [integerReturnTestedSource, hx]

theorem MixedIntegerWord.RestoredGridHermiteJets.metricProjectedTests_of_rows
    (restore : D.RestoredGridHermiteJets T R outOrder K demand C L o b cell)
    (opened : IsOpen D.domain) (inside : D.samples ⊆ D.domain)
    (met : S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W) {Mrow Minv : ℝ} :
    let ell : Pos := ⟨Real.sqrt (L.amplitude^D.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    ForcingJet demand ell D.domain D.samples row Mrow →
    ForcingJet demand ell D.domain D.samples (fun x ↦ metricRowRightInverse met (row x)) Minv →
    D.RestoredProjectedGridHermiteJets T R outOrder K demand C L o b cell met row
      (1+(2:ℝ)^demand*Minv*Mrow) := by
  intro ell rowPaid inversePaid
  exact restore.metricProjectedTests opened inside met row
    (ForcingJet.metricKernelProjection_of_rows met row opened inside rowPaid inversePaid)

private theorem exists_weighted_composition_price {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : V → H)
    (N : ℕ) (A Mrow : ℝ) (hA : 0 ≤ A) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (ell : Pos) (Ω Z : Set X) (row : X → V),
    IsOpen Ω → Z ⊆ Ω → ContDiffOn ℝ ∞ row Ω → ContDiffOn ℝ ∞ (f ∘ row) Ω →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, (ell : ℝ)^i * ‖iteratedFDeriv ℝ i row x‖ ≤ Mrow) →
    (∀ x ∈ Z, ContDiffAt ℝ ∞ f (row x) ∧ ∀ i ≤ N, ‖iteratedFDeriv ℝ i f (row x)‖ ≤ A) →
    ForcingJet N ell Ω Z (f ∘ row) fee := by
  classical
  let m₀ := max 1 Mrow
  have one : (1 : ℝ) ≤ m₀ := le_max_left _ _
  have nonneg : 0 ≤ m₀ := zero_le_one.trans one
  let price := ∑ k ∈ Finset.range (N+1), (k.factorial : ℝ)*A*m₀^k
  have debit (k : ℕ) : 0 ≤ (k.factorial : ℝ)*A*m₀^k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) (pow_nonneg nonneg _)
  refine ⟨price,Finset.sum_nonneg (fun k _ ↦ debit k),?_⟩
  intro ell Ω Z row opened inside smoothRow smooth inner operator
  refine ⟨smooth,smooth.of_le (by simp),Finset.sum_nonneg (fun k _ ↦ debit k),?_⟩
  intro k hk x hx
  have inDomain := inside hx
  obtain ⟨regular,outer⟩ := operator x hx
  obtain ⟨nbhd,near,reg⟩ := regular.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O,hO,openO,pointO⟩ := mem_nhds_iff.mp near
  have nearU : Ω ∩ row ⁻¹' O ∈ 𝓝 x := inter_mem (opened.mem_nhds inDomain)
    ((smoothRow.continuousOn.continuousAt (opened.mem_nhds inDomain)).preimage_mem_nhds
      (openO.mem_nhds pointO))
  obtain ⟨U,hU,openU,pointU⟩ := mem_nhds_iff.mp nearU
  have smoothU : ContDiffOn ℝ (k : ℕ∞ω) row U :=
    (smoothRow.mono (fun z hz ↦ (hU hz).1)).of_le (by simp)
  have maps : MapsTo row U O := fun z hz ↦ (hU hz).2
  have chain := norm_iteratedFDerivWithin_comp_le (reg.mono hO)
    smoothU (n := k) le_rfl openO.uniqueDiffOn openU.uniqueDiffOn maps pointU
    (C := A) (D := m₀/(ell:ℝ))
    (fun i hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i openO pointO]
      exact outer i (hi.trans hk))
    (fun i hi hik ↦ by
      rw [iteratedFDerivWithin_of_isOpen i openU pointU,div_pow]
      apply (le_div_iff₀ (pow_pos ell.property i)).2
      rw [mul_comm]
      have power : m₀ ≤ m₀^i := by simpa only [pow_one] using pow_le_pow_right₀ one hi
      exact (inner i hi (hik.trans hk) x hx).trans ((le_max_right 1 Mrow).trans power))
  rw [iteratedFDerivWithin_of_isOpen k openU pointU] at chain
  calc
    _ ≤ (ell:ℝ)^k*((k.factorial:ℝ)*A*(m₀/(ell:ℝ))^k) :=
      mul_le_mul_of_nonneg_left chain (pow_nonneg ell.property.le _)
    _ = (k.factorial:ℝ)*A*m₀^k := by
      rw [div_pow]
      field_simp [ell.property.ne'] <;> ring
    _ ≤ price := Finset.single_le_sum (fun l _ ↦ debit l) (Finset.mem_range.mpr (by omega))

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
  obtain ⟨fee,hfee,pay⟩ := exists_weighted_composition_price (n := n)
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
    ∀ (D : MixedIntegerWord κ ι S F n q) (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ)
      (R : ℝ) (outOrder K : ℕ) (C : ℝ) (L : Site) (o : ι → X) (b : Pos) (cell : Fin n → ℤ)
      (e : OpenPartialHomeomorph M X) (G : M → Y) (μ P₀ P₁ R₀ V₀ F₀ E₀ cG G₀ : ℝ),
    let ell : Pos := ⟨Real.sqrt (L.amplitude^D.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    D.Raw j β u e G μ L.amplitude P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N →
    D.RestoredGridHermiteJets T R outOrder K N C L o b cell →
    ForcingJet N ell D.domain D.samples D.B Mrow →
    D.RestoredProjectedGridHermiteJets T R outOrder K N C L o b cell met D.B projectionFee := by
  classical
  let ρ := (1+max 0 R_B)⁻¹
  have floor : 0 < ρ := inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _))
  obtain ⟨A,hA,operator⟩ := exists_metricKernelProjection_derivative_price
    (W := E q) met positive Mrow ρ floor N
  obtain ⟨fee,hfee,pay⟩ := exists_projection_composition_price
    (H := E q) (n := n) met positive N A Mrow hA
  refine ⟨fee,hfee,?_⟩
  intro D T R outOrder K C L o b cell e G μ P₀ P₁ R₀ V₀ F₀ E₀ cG G₀ ell raw restore row
  apply restore.metricProjectedTests raw.openDomain raw.sample met D.B
  apply pay ell D.domain D.samples D.B raw.openDomain raw.sample raw.surj row.smooth
    (fun i _ hi ↦ row.budget.2.2 i hi)
  intro x hx
  have cap : ‖D.B x‖ ≤ Mrow := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using row.budget.2.2 0 (Nat.zero_le _) x hx
  have rb : 0 ≤ R_B := (norm_nonneg _).trans (raw.inverseValue x hx)
  apply operator (D.B x) cap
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
    ∀ (D : MixedIntegerWord κ ι S F n q) (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ)
      (R : ℝ) (outOrder K : ℕ) (C : ℝ) (L : Site) (o : ι → X) (b : Pos) (cell : Fin n → ℤ)
      (e : OpenPartialHomeomorph M X) (G : M → Y) (μ : ℝ),
    rates.words j β u D e G μ L.amplitude N →
    D.RestoredGridHermiteJets T R outOrder K N C L o b cell →
    (∀ x ∈ D.samples, ‖D.B x‖ ≤ B₀) →
    D.RestoredProjectedGridHermiteJets T R outOrder K N C L o b cell met D.B projectionFee := by
  let Mrow := max 0 B₀ + ‖Coefficients.ReachedShape.assembleShapeRows q j‖*(rates.shapeJet : ℝ)
  obtain ⟨fee,hfee,restore⟩ := exists_raw_metricProjectedTests
    (κ := κ) (ι := ι) (q := q) (M := M) j β u met positive Mrow rates.rightInverse N
  refine ⟨fee,hfee,?_⟩
  intro D T R outOrder K C L o b cell e G μ raw receipt value
  exact restore D T R outOrder K C L o b cell e G μ rates.phase rates.phaseJet rates.shapeJet
    rates.kernel rates.frame rates.strength rates.immersion rates.position raw receipt
    (MixedIntegerWord.Raw.forcingRowJet_of_value raw L.positive rates.shapeJet.2 value)

/-- A smooth, surjective row on the solving domain has a smooth metric
kernel projection there. Positive derivatives of the row and bounded
right inverses at the sampling points pay for the projection's finite jet. -/
theorem exists_metricKernelProjection_field_jet_price {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (R_B Mrow : ℝ) (N : ℕ) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (ell : Pos) (Ω Z : Set X) (row : X → S →L[ℝ] W),
    IsOpen Ω → Z ⊆ Ω → (∀ x ∈ Ω, Surjective (row x)) → ContDiffOn ℝ ∞ row Ω →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (ell : ℝ)^k * ‖iteratedFDeriv ℝ k row x‖ ≤ Mrow) →
    (∀ x ∈ Z, ∃ R : W →L[ℝ] S, (row x).comp R = ContinuousLinearMap.id ℝ W ∧ ‖R‖ ≤ R_B) →
    ForcingJet N ell Ω Z (fun x ↦ metricKernelProjection met (row x)) fee := by
  obtain ⟨A,hA,outer⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
    (W := W) met positive R_B N
  obtain ⟨fee,hfee,pay⟩ := exists_projection_composition_price
    (H := W) (n := n) met positive N A Mrow hA
  refine ⟨fee,hfee,?_⟩
  intro ell Ω Z row opened inside onto smooth inner sections
  apply pay ell Ω Z row opened inside onto smooth inner
  intro x hx
  obtain ⟨R,right,paid⟩ := sections x hx
  exact outer (row x) R right paid

section VaryingMetricProjection
local notation "EndS" => (S →L[ℝ] S)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The jets of the Riesz projection and the actual metric control their joint
reconstruction. The lower bound on the metric is needed only on the samples. -/
theorem exists_varying_metricKernelProjection_jet_price [FiniteDimensional ℝ W]
    (Mproj Mmetric c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (ell : Pos) (Ω Z : Set X)
      (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W),
    IsOpen Ω → Z ⊆ Ω → (∀ x ∈ Ω, ∀ v : S, v ≠ 0 → 0 < met x v v) →
    (∀ x ∈ Ω, Surjective (row x)) → (∀ x ∈ Z, ∀ v : S, c * ‖v‖^2 ≤ met x v v) →
    ForcingJet N ell Ω Z (fun x ↦ metricKernelProjection
      (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (row x)) Mproj →
    ForcingJet N ell Ω Z (fun x ↦ (met x).toContinuousLinearMap) Mmetric →
    ForcingJet N ell Ω Z (fun x ↦ metricKernelProjection (met x) (row x)) fee := by
  classical
  let J₀ := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let lowerMetric : (S →L[ℝ] StrongDual ℝ S) →L[ℝ] EndS :=
    ContinuousLinearMap.compL ℝ S (StrongDual ℝ S) S J₀.symm.toContinuousLinearMap
  let left := ContinuousLinearMap.inl ℝ EndS EndS
  let right := ContinuousLinearMap.inr ℝ EndS EndS
  let ML := ‖lowerMetric‖ * Mmetric
  let Mpair := ‖left‖ * Mproj + ‖right‖ * ML
  let H := fun z : EndS × EndS ↦ z.1.comp (z.2.comp z.1) + (ContinuousLinearMap.id ℝ S - z.1)
  let Fblock := fun z : EndS × EndS ↦ (H z).inverse.comp (z.1.comp z.2)
  obtain ⟨A,hA,outer⟩ := SignedPencils.P03.exists_uniform_inverse_riesz_block_jet_bound
    (V := S) Mproj ML (min c 1)⁻¹ N
  obtain ⟨fee,hfee,pay⟩ := exists_weighted_composition_price (n := n) Fblock N A Mpair hA.le
  refine ⟨fee,hfee,?_⟩
  intro ell Ω Z met row opened inside positive onto coercive projection metric
  let P := fun x ↦ metricKernelProjection J₀ (row x)
  let L := fun x ↦ lowerMetric (met x).toContinuousLinearMap
  let pair := fun x ↦ (P x,L x)
  have lj : ForcingJet N ell Ω Z L ML := ForcingJet.linear opened inside lowerMetric metric
  have paired : ForcingJet N ell Ω Z pair Mpair := by
    apply ForcingJet.congr opened inside (ForcingJet.add opened inside
      (ForcingJet.linear opened inside left projection) (ForcingJet.linear opened inside right lj))
    intro x _
    change (P x,L x) = (P x,0) + (0,L x)
    simp
  have invertible (x : X) (hx : x ∈ Ω) : (H (pair x)).IsInvertible :=
    (SignedPencils.P03.metricKernelProjection_eq_inverse_riesz_block
      (met x) (positive x hx) (row x) (onto x hx)).1
  have smoothP : ContDiff ℝ ∞ (Prod.fst : EndS × EndS → EndS) := contDiff_fst
  have smoothL : ContDiff ℝ ∞ (Prod.snd : EndS × EndS → EndS) := contDiff_snd
  have smoothH : ContDiff ℝ ∞ H :=
    (smoothP.clm_comp (smoothL.clm_comp smoothP)).add (contDiff_const.sub smoothP)
  have regular (x : X) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ Fblock (pair x) :=
    (((invertible x hx).contDiffAt_map_inverse (n := ∞)).comp (pair x) smoothH.contDiffAt).clm_comp
      (smoothP.clm_comp smoothL).contDiffAt
  apply ForcingJet.congr opened inside (f := Fblock ∘ pair)
  · apply pay ell Ω Z pair opened inside paired.smooth
      (fun x hx ↦ ((regular x hx).comp x (paired.smooth.contDiffAt (opened.mem_nhds hx))).contDiffWithinAt)
      (fun k _ hk ↦ paired.budget.2.2 k hk)
    intro x hx
    refine ⟨regular x (inside hx),?_⟩
    intro k hk
    have pbound : ‖P x‖ ≤ Mproj := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        projection.budget.2.2 0 (Nat.zero_le _) x hx
    have lbound : ‖L x‖ ≤ ML := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using lj.budget.2.2 0 (Nat.zero_le _) x hx
    have inv := invertible x (inside hx)
    apply outer k hk (P x) (L x) (H (pair x)).inverse pbound lbound
      (SignedPencils.P03.inverse_riesz_block_norm_bound_of_coercivity
        (met x) hc (coercive x hx) (row x) (onto x (inside hx)))
    · exact ContinuousLinearMap.ext (fun v ↦ inv.self_apply_inverse v)
    · exact ContinuousLinearMap.ext (fun v ↦ inv.inverse_apply_self v)
  · intro x hx
    exact (SignedPencils.P03.metricKernelProjection_eq_inverse_riesz_block
      (met x) (positive x hx) (row x) (onto x hx)).2

/-- Buy the variable-metric projection price before the row and metric fields
are chosen. The row supplies only positive derivative bounds and sampled
right inverses. The metric supplies its own jet and lower quadratic bound. -/
theorem exists_varying_metricKernelProjection_field_jet_price {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (R_B Mrow Mmetric c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (ell : Pos) (Ω Z : Set X)
      (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W),
    IsOpen Ω → Z ⊆ Ω → (∀ x ∈ Ω, ∀ v : S, v ≠ 0 → 0 < met x v v) →
    (∀ x ∈ Ω, Surjective (row x)) → ContDiffOn ℝ ∞ row Ω →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (ell : ℝ)^k * ‖iteratedFDeriv ℝ k row x‖ ≤ Mrow) →
    (∀ x ∈ Z, ∃ R : W →L[ℝ] S, (row x).comp R = ContinuousLinearMap.id ℝ W ∧ ‖R‖ ≤ R_B) →
    (∀ x ∈ Z, ∀ v : S, c * ‖v‖^2 ≤ met x v v) →
    ForcingJet N ell Ω Z (fun x ↦ (met x).toContinuousLinearMap) Mmetric →
    ForcingJet N ell Ω Z (fun x ↦ metricKernelProjection (met x) (row x)) fee := by
  let J₀ := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have jpos (v : S) (hv : v ≠ 0) : 0 < J₀ v v := real_inner_self_pos.mpr hv
  obtain ⟨Mproj,_,price⟩ := exists_metricKernelProjection_field_jet_price
    (W := W) (n := n) J₀ jpos R_B Mrow N
  obtain ⟨fee,hfee,pay⟩ := exists_varying_metricKernelProjection_jet_price
    (S := S) (W := W) (n := n) Mproj Mmetric c hc N
  refine ⟨fee,hfee,?_⟩
  intro ell Ω Z met row opened inside positive onto smooth inner sections coercive metric
  exact pay ell Ω Z met row opened inside positive onto coercive
    (price ell Ω Z row opened inside onto smooth inner sections) metric

end VaryingMetricProjection

/-- Purchase the chosen metric's kernel projection before selecting a word.
The original inverse rates pay for the operator field at its physical width. -/
theorem exists_raw_metricKernelProjection_jet_price
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (rates : MixedInverseRates) (N : ℕ) :
    ∃ projectionFee : ℝ, 0 ≤ projectionFee ∧
    ∀ (D : MixedIntegerWord κ ι S F n q) (e : OpenPartialHomeomorph M X) (G : M → Y)
      (μ h : ℝ) (hpos : 0 < h), rates.words j β u D e G μ h N →
    ForcingJet N ⟨Real.sqrt (h^D.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos hpos _)⟩
      D.domain D.samples (fun x ↦ metricKernelProjection met (D.B x)) projectionFee := by
  let Mrow := ‖Coefficients.ReachedShape.assembleShapeRows q j‖*(rates.shapeJet : ℝ)
  obtain ⟨fee,hfee,pay⟩ := exists_metricKernelProjection_field_jet_price
    (W := E q) (n := n) met positive rates.rightInverse Mrow N
  refine ⟨fee,hfee,?_⟩
  intro D e G μ h hpos raw
  let ell : Pos := ⟨Real.sqrt (h^D.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos hpos _)⟩
  obtain ⟨smooth,inner⟩ := MixedIntegerWord.Raw.positive_row_jets raw rates.shapeJet.2
  apply pay ell D.domain D.samples D.B raw.openDomain raw.sample raw.surj smooth inner
  intro x hx
  let sectionAt := metricRowRightInverse (D.H x) (D.B x)
  refine ⟨sectionAt,?_,raw.inverseValue x hx⟩
  apply ContinuousLinearMap.ext
  intro v
  exact metricRowRightInverse_rightInverse (D.H x) (raw.positive x (raw.sample hx))
    (D.B x) (raw.surj x (raw.sample hx)) v

/-- For a fixed stress metric, the original right-inverse and positive-order
row prices pay for all projected tests before the physical site is selected.
Both real source rows and their restoration receipt belong to this word. -/
theorem exists_raw_metricProjectedTests_of_rates
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (rates : MixedInverseRates) (N : ℕ) :
    ∃ projectionFee : ℝ, 0 ≤ projectionFee ∧
    ∀ (D : MixedIntegerWord κ ι S F n q) (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ)
      (R : ℝ) (outOrder K : ℕ) (C : ℝ) (L : Site) (o : ι → X) (b : Pos) (cell : Fin n → ℤ)
      (e : OpenPartialHomeomorph M X) (G : M → Y) (μ : ℝ),
    rates.words j β u D e G μ L.amplitude N →
    D.RestoredGridHermiteJets T R outOrder K N C L o b cell →
    D.RestoredProjectedGridHermiteJets T R outOrder K N C L o b cell met D.B projectionFee := by
  obtain ⟨fee,hfee,pay⟩ := exists_raw_metricKernelProjection_jet_price
    (κ := κ) (ι := ι) (q := q) (M := M) j β u met positive rates N
  refine ⟨fee,hfee,?_⟩
  intro D T R outOrder K C L o b cell e G μ raw restore
  exact restore.metricProjectedTests raw.openDomain raw.sample met D.B
    (pay D e G μ L.amplitude L.positive raw)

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
      (o : ι → X) (b : Pos) (cell : Fin n → ℤ),
    let W := stage.words a
    W.RestoredGridHermiteJets T R outOrder K N C L o b cell →
    W.RestoredProjectedGridHermiteJets T R outOrder K N C L o b cell met W.B projectionFee := by
  obtain ⟨fee,hfee,buy⟩ := exists_raw_metricProjectedTests_of_rates
    (κ := κ) (ι := ι) (q := q) (M := M) j β u met positive rates N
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
      (o : ι → X) (b : Pos) (cell : Fin n → ℤ),
    let W := stage.words a
    W.RestoredGridHermiteJets T R outOrder K N C L o b cell →
    W.RestoredProjectedGridHermiteJets T R outOrder K N C L o b cell met W.B projectionFee := by
  obtain ⟨fee,hfee,pay⟩ := exists_uniform_stage_metricProjectedTests
    (κ := κ) (ι := ι) (q := q) (M := M) (Cut := Cut) j β u rates met positive N
  exact ⟨fee,hfee,pay L⟩

/-- The two physical rows of this word tested on a projected stress, with
the original observation width and degree in the seed book. -/
def MixedIntegerWord.ProjectedSourcePrice (D : MixedIntegerWord κ ι S F n q)
    (met : S ≃L[ℝ] StrongDual ℝ S) (L : Site) (book : ForcingSeedRate) (τ : ℝ)
    (i : Fin 3) (N : ℕ) (fee : ℝ≥0) : Prop :=
    ∀ v : S,
    let ell : Pos := ⟨Real.sqrt (L.amplitude^D.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    let test := fun x ↦ metricKernelProjection met (D.B x) v
    let source := D.domain.indicator (fun x ↦
      ((D.forcing.1 x (test x) : ℂ) + Complex.I*(D.forcing.2 x (test x) : ℂ))/2)
    let rate := (ForcingSeedRate.fixed fee).times book.positiveRate
    ContDiff ℝ ∞ source ∧ tsupport source ⊆ D.outerBody ∧
      ∀ k ≤ N, ∀ z ∈ tsupport source,
        (∀ d : Pos, (d:ℝ)^k*‖iteratedFDeriv ℝ k source z‖ ≤
          ((d:ℝ)/(ell:ℝ))^k*(‖v‖*((fee:ℝ)*D.seed))) ∧
        (‖v‖ ≤ 1 → rate.Pays L.amplitude L.δ τ i.val ((ell:ℝ)^k*‖iteratedFDeriv ℝ k source z‖))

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
    (κ := κ) (ι := ι) (q := q) (M := M) j β u met positive rates N
  let re : ℝ →L[ℝ] ℂ := (1/2 : ℂ) • Complex.ofRealCLM
  let im : ℝ →L[ℝ] ℂ := (Complex.I/2) • Complex.ofRealCLM
  let fee : ℝ≥0 := (‖re‖₊+‖im‖₊)*(2:ℝ≥0)^N*projectionFee.toNNReal
  have feeEq : (fee:ℝ) = (‖re‖+‖im‖)*(2:ℝ)^N*projectionFee := by
    simp [fee,Real.coe_toNNReal _ hfee]
  refine ⟨fee,?_⟩
  intro s L book base τ grade depth U V Z i cover stage reserve a
  let D := stage.words a
  change D.ProjectedSourcePrice met L book τ i N fee
  intro v ell test source rate
  let raw := MixedIntegerWord.Raw.forcingOrder (stage.geometry a) reserve
  let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S v
  have evBound : ‖ev‖ ≤ ‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro A
    exact (A.le_opNorm v).trans_eq (mul_comm _ _)
  have jp : ForcingJet N ell D.domain D.samples test (‖v‖*projectionFee) :=
    (ForcingJet.linear raw.openDomain raw.sample ev
      (projection D (L.chart D.source) L.G L.slope L.amplitude L.positive raw)).increase
      (mul_le_mul_of_nonneg_right evBound hfee)
  have tested := integerReturnInput_tested_source_jets D.domain D.samples D.outerBody raw.openDomain
    raw.sample raw.compact.isClosed raw.sampledBody ell ell N D.seed raw.seed_pos.le D.forcing raw.input
    test test re im (‖v‖*projectionFee) (‖v‖*projectionFee) jp jp
  have same : integerReturnTestedSource D.domain D.forcing test test re im = source := by
    funext x
    by_cases hx : x ∈ D.domain
    · simp only [integerReturnTestedSource,source,Set.indicator_of_mem hx,re,im,
        ContinuousLinearMap.smul_apply,smul_eq_mul]
      let p : ℂ := D.forcing.1 x (test x)
      let q' : ℂ := D.forcing.2 x (test x)
      change (1/2 : ℂ)*p+(Complex.I/2)*q' = (p+Complex.I*q')/2
      ring
    · simp [integerReturnTestedSource,source,hx]
  obtain ⟨smooth,support,width,_⟩ := tested
  rw [same] at smooth support width
  have old : book.positiveRate.Pays L.amplitude L.δ τ i.val D.seed := by
    refine ⟨raw.seed_pos.le,?_⟩
    simpa only [ForcingSeedRate.value,ForcingSeedRate.stageRates,ForcingSeedRate.positiveRate,neg_mul]
      using stage.seedBound a
  have measured : ‖re‖*((2:ℝ)^N*D.seed*(‖v‖*projectionFee)) +
      ‖im‖*((2:ℝ)^N*D.seed*(‖v‖*projectionFee)) = ‖v‖*((fee:ℝ)*D.seed) := by
    rw [feeEq]
    ring
  refine ⟨smooth,support,?_⟩
  intro k hk z hz
  have bound : (ell:ℝ)^k*‖iteratedFDeriv ℝ k source z‖ ≤ ‖v‖*((fee:ℝ)*D.seed) := by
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
    (κ := κ) (ι := ι) (q := q) (M := M) j β u (fun _ : Unit ↦ Cut) met positive rates N
  exact ⟨fee,pay ()⟩

end ProjectedTests
end HermiteSource

section ReservedMaterialQuartic

open Endpoint.PrimaryGaussianTransport Correction.IntegerCarriers

variable {Θ Vₘ : Type*} [MeasurableSpace Θ] [NormedAddCommGroup Vₘ] [InnerProductSpace ℝ Vₘ]
  [FiniteDimensional ℝ Vₘ] {μ : Measure Θ} {φ : Θ → Vₘ} {N : ℕ}
local notation "Key" => (ℕ ⊕ ℕ)
variable {Index Param : Type*} [Fintype Index] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  (menu : PrimaryChirpedMenu Index Param n) (site : MixedPhysicalSite Key ι n M) (origin : Θ → ι)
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
      let params := pricedGridParameters (κ := Key) (q := q) j β u site.atlas winₘ r top raw bills
      let rates := prepaidGridRates (κ := Key) (ι := ι) (q := q) (M := M)
        j β u r top dₘ buffered atlasFees (nativeGridCountRate ι n) params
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
      ∀ o : ι → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card ι*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) Lₘ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder top dₘ i) (site.amplitude^params.detLoss) (bills.det i) stencil) ∧
      let Cuts := (Finset.univ ×ˢ box : Finset (ι × (Fin n → ℤ)))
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
            ((prepaidGridBook (κ := Key) (ι := ι) (q := q) (M := M) j β u top dₘ buffered
              atlasFees (nativeGridCountRate ι n)).1 i) (params.β+params.η) i demand (fees i)
      let result : Prop := ∃ s : stage 0 U U, MaterialGridReturn j β u site φₘ λₘ r top raw bills box U cover s ∧
        ∃ t : stage 1 (s.output j β u) U, MaterialGridReturn j β u site φₘ λₘ r top raw bills box U cover t ∧
        ∃ v : stage 2 (s.output j β u) (t.output j β u), MaterialGridReturn j β u site φₘ λₘ r top raw bills box U cover v ∧
          paid 0 U U s ∧ paid 1 (s.output j β u) U t ∧ paid 2 (s.output j β u) (t.output j β u) v ∧
          let pack := QuarticPacketFamily.ofWeights ![U.weight,(s.output j β u).weight,(t.output j β u).weight,(v.output j β u).weight]
          pack.field 0 = (rule.weightField (FixedGaussianMaterial.family materialₘ) wₘ).field ∧ pack.mean 2 = 0 ∧
          ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference
            ((Lₘ).chart a) z block m (Real.sqrt site.amplitude) (Lₘ).σ site.amplitude (Lₘ).δ)
      (CommonGridFourthSourceStages (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover → result) ∧
      (CommonGridPrimitiveStages (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover → result) := by
  obtain ⟨K,demand,C,hC,restore⟩ := exists_material_grid_return_restored_jets
    (κ := Key) (ι := ι) (q := q) (M := M) j β u T R hR outOrder
  let cuts := fun box : Finset (Fin n → ℤ) ↦ ↥(Finset.univ ×ˢ box : Finset (ι × (Fin n → ℤ)))
  letI cutEq : ∀ box, DecidableEq (cuts box) := fun box ↦
    inferInstanceAs (DecidableEq ↥(Finset.univ ×ˢ box : Finset (ι × (Fin n → ℤ))))
  choose fees pay using fun i : Fin 3 ↦ exists_prepaid_projected_source_price_before_cuts
    (κ := Key) (ι := ι) (q := q) (M := M) j β u cuts met positive (buffered i) demand
  refine ⟨K,demand,C,fees,hC,?_⟩
  intro top order cutFee shapeFee bills atlasFees params rates K₀ E₀ primary U cover cap width bands block total budget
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
    · intro ell shift ξ' B' e hm he hei c d p' q' Lre Lim P Q jp jq radius' price'
      let f := integerReturnInput_rescaledSchwartz rawWord.openDomain rawWord.sample rawWord.compact rawWord.sampledBody
        rawWord.seed_pos.le rawWord.input Lre Lim jp jq c d
      exact ⟨f.1,f.2,restore shift ξ' B' e hm he hei Lₘ U V Z cover i top dₘ (buffered i) (rates i)
        box s o b geometry a reserved c d p' q' Lre Lim P Q jp jq⟩
    · intro ell shift ξ' B' e hm he hei c d u₀ v₀ Lre Lim radius' price'
      let f := integerReturnInput_fixed_rescaledSchwartz rawWord.openDomain rawWord.sample rawWord.compact
        rawWord.sampledBody rawWord.seed_pos.le rawWord.input u₀ v₀ Lre Lim c d
      exact ⟨f.1,f.2,restore shift ξ' B' e hm he hei Lₘ U V Z cover i top dₘ (buffered i) (rates i)
        box s o b geometry a reserved c d (fun _ ↦ u₀) (fun _ ↦ v₀) Lre Lim ‖u₀‖ ‖v₀‖
        (ForcingJet.const u₀) (ForcingJet.const v₀)⟩
    · let book := prepaidGridBook (κ := Key) (ι := ι) (q := q) (M := M)
        j β u top dₘ buffered atlasFees (nativeGridCountRate ι n)
      exact pay i box Lₘ (book.1 i) (prepaidGridBase r atlasFees (nativeGridCountRate ι n) i)
        (params.β+params.η) (quarticFeedbackBase top dₘ i) dₘ U V Z i cover s reserved a
  have assemble (data : CommonGridFourthSourceStages (q := q) j β u inverse kernel bills site φₘ λₘ r top o b box U cover) :
      result := by
    obtain ⟨s,hs,t,ht,v,hv,gs,gt,gv,first,zero,ss,st,sv,prices⟩ :=
      exists_fixedMoment_selected_quartic_at_reserved_order_with_geometry (q := q)
        (j := j) (β := β) (basis := u) (r := r) (m := m) (demand := demand)
        (rawRates := raw) (o := o) (b := b) (box := box) (base := site) (D := materialₘ) (rule := rule)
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
      let params := pricedGridParameters (κ := Key) (q := q) j β u site.atlas winₘ r top raw bills
      let rates := prepaidGridRates (κ := Key) (ι := ι) (q := q) (M := M)
        j β u r top dₘ buffered atlasFees (nativeGridCountRate ι n) params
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
      ∀ o : ι → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card ι*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) Lₘ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder top dₘ i) (site.amplitude^params.detLoss) (bills.det i) stencil) ∧
      let Cuts := (Finset.univ ×ˢ box : Finset (ι × (Fin n → ℤ)))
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
      let result : Prop := ∃ s : stage 0 U U, MaterialGridReturn j β u site φₘ λₘ r top raw bills box U cover s ∧
        ∃ t : stage 1 (s.output j β u) U, MaterialGridReturn j β u site φₘ λₘ r top raw bills box U cover t ∧
        ∃ v : stage 2 (s.output j β u) (t.output j β u), MaterialGridReturn j β u site φₘ λₘ r top raw bills box U cover v ∧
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
  have withoutProjection {A B C D E P Q H : Prop} :
      A ∧ B ∧ C ∧ D ∧ E ∧ P ∧ Q ∧ H → A ∧ B ∧ C ∧ D ∧ E ∧ P ∧ Q :=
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
      let params := pricedGridParameters (κ := Key) (q := q) j β u site.atlas winₘ r top raw bills
      let rates := prepaidGridRates (κ := Key) (ι := ι) (q := q) (M := M)
        j β u r top dₘ buffered atlasFees (nativeGridCountRate ι n) params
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
      ∀ o : ι → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card ι*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) Lₘ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder top dₘ i) (site.amplitude^params.detLoss) (bills.det i) stencil) ∧
      let Cuts := (Finset.univ ×ˢ box : Finset (ι × (Fin n → ℤ)))
      let stage := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) ↦
        MixedStageInput (Cut := Cuts) (q := q) j β u Lₘ (buffered i) (rates i) (quarticFeedbackBase top dₘ i) dₘ U V Z i cover
      let paid := fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) (s : stage i V Z) ↦
        ∀ a, let W := s.words a; let cut := (s.cut a).val
          W.source = cut.1 ∧ W.outerBody = physicalGridSourceBody site.atlas site.center site.scale o b cut.1 cut.2 ∧
          0 < W.seed ∧ IntegerReturnInput W.domain W.samples W.outerBody (Real.sqrt (site.amplitude^W.exponent))
            demand W.seed W.forcing ∧
          W.seed ≤ ((rates i).seed:ℝ)*site.amplitude^(-(rates i).seedLoss)*(Lₘ).δ^(-3*(i.val:ℝ)/2) ∧
          W.RestoredGridHermiteJets T R outOrder K demand C Lₘ o b cut.2
      let result : Prop := ∃ s : stage 0 U U, MaterialGridReturn j β u site φₘ λₘ r top raw bills box U cover s ∧
        ∃ t : stage 1 (s.output j β u) U, MaterialGridReturn j β u site φₘ λₘ r top raw bills box U cover t ∧
        ∃ v : stage 2 (s.output j β u) (t.output j β u), MaterialGridReturn j β u site φₘ λₘ r top raw bills box U cover v ∧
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
  have variableTest {A B C D E P Q : Prop} :
      A ∧ B ∧ C ∧ D ∧ E ∧ P ∧ Q → A ∧ B ∧ C ∧ D ∧ E ∧ P :=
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


#print axioms exists_metricKernelProjection_derivative_price
#print axioms exists_metricKernelProjection_value_price
#print axioms exists_metricRowRightInverse_transfer_price
#print axioms exists_raw_metricRowRightInverse_value_price
#print axioms exists_row_left_normalization
#print axioms exists_metricKernelProjection_derivative_price_of_rightInverse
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
#print axioms exists_metricKernelProjection_field_jet_price
#print axioms exists_varying_metricKernelProjection_jet_price
#print axioms exists_varying_metricKernelProjection_field_jet_price
#print axioms exists_prepaid_stage_projected_source_price
#print axioms exists_prepaid_projected_source_price_before_cuts
#print axioms PhysicalIterationStandard.exists_common_material_quartic_with_projected_source_prices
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
