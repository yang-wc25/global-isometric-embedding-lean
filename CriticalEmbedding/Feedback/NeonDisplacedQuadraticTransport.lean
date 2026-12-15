import CriticalEmbedding.Feedback.NeonQuadraticStageSolver

/-! # Unconditional Grid Elimination & Smooth-Mean-Shift Transport for Quadratic Stages

Eliminates the physical grid / spacing / collar / overlap / spectrum premises
from `NeonQuadraticStageSolver` under `PhysicalIterationStandard` and
`preChosenPrepaidQuadraticCap`, and proves smooth-mean-shift transport for
`V = U.shiftMean δM hδM` (including `V = U.displaced B C x y`):

1. **Physical Grid Elimination**:
   `canonicalQuadraticGridFraction`, `standardQuadraticGridSpacing`,
   `standardQuadraticGridBox`, `standardQuadraticGridSpectrum`,
   `exists_prepaid_quadratic_physical_grid`,
   `quadratic_solve_of_standard_grid_sources`,
   `quadratic_solve_of_standard_grid_history`.
2. **Velocity-Window Transport (`observedVelocityWindow`)**:
   `observedVelocityWindow_shiftMean`,
   `observedVelocityWindow_shiftMean_of_point_jets`,
   `observedVelocityWindow_shiftMean_of_native`,
   `observedVelocityWindow_displaced`,
   `observedVelocityWindow_displaced_of_point_jets`.
3. **Spectrum Transport & Mixed-Word Invariance**:
   `MixedPhysicalWeight.hasLetterOrder_shiftMean_iff`,
   `MixedPhysicalWeight.occupiedModes_shiftMean`,
   `MixedPhysicalWeight.occupiedLetters_shiftMean`,
   `RegisteredGridSpectrum.shiftMean`,
   `RegisteredGridSpectrum.displaced`,
   `forcing_shiftMean_eq_of_mixed`,
   `foldedIntegerSource_shiftMean_eq_of_mixed`,
   `selectedReturnWordSet_shiftMean_mixed_orbit`,
   `selectedReturnWordSet_shiftMean_all_pure_iff`.
4. **Exact Formal-Mean Shift Identity & `MaterialGridMeanData.shiftMean`**:
   `MixedPrimaryCover.label_ne_zero`,
   `formalMean_shiftMean_eq`,
   `formalMean_shiftMean_eq_of_cover`,
   `formalMean_displaced_eq`,
   `MeanShiftTensorData`, `MeanShiftTensorData.of_zero_summands`,
   `MeanShiftTensorData.add`,
   `MaterialGridMeanData.shiftMean`,
   `MaterialGridMeanData.shiftMean_of_split_budget`,
   `MaterialGridMeanData.displaced`.
-/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open Manifold Bundle Set Filter
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding CriticalEmbedding.Installation CriticalEmbedding.Endpoint
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence.Smoothing
open scoped ContDiff Topology BigOperators NNReal RealInnerProductSpace

namespace CriticalEmbedding.Convergence

private theorem quarticWeight_field_smooth_local {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (W : QuarticWeight n M) :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ W.field := by
  classical
  have hsum : ∀ S : Finset (Fin W.count),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (∑ a ∈ S, W.realField a) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      change ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (fun _ : M ↦ (0 : E (criticalDim n)))
      exact contMDiff_const
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact (W.realSmooth a).add ih
  exact W.meanSmooth.add (hsum Finset.univ)

/-! ## Section 1: Physical Grid & Spectrum Elimination -/

section GridElimination

set_option backward.isDefEq.respectTransparency false

variable {κ «ι» S F M : Type*} {n q : ℕ}
  [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Pos" => {s : ℝ // 0 < s}

/-- Pre-state grid fraction determined strictly before choosing blocks, stages,
or reached states. Combines the atlas collar radius with the common spectral
fraction and determinant price of the three kernel channels. -/
def canonicalQuadraticGridFraction
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ F)
    (atlas : BufferedScalarAtlas «ι» n M)
    (inverse : Fin 3 → MixedInverseRates)
    (kernel : Fin 3 → MaterialGridKernelCosts)
    (cost : NativeGridSeedCosts) : Pos :=
  materialGridFraction n ⟨atlas.radius, atlas.radius_pos⟩
    (commonMaterialSpectralFraction fun k ↦ (kernel k).spectralFraction j β basis (inverse k))
    (commonMaterialDeterminantPrice cost.determinant)

/-- Canonical positive physical grid spacing associated to a reached state
and pre-state fraction. -/
def standardQuadraticGridSpacing
    (p : PhysicalIterationState (n := n) (M := M))
    (ε detLoss : ℝ) (fraction : Pos) : Pos :=
  ⟨physicalGridSpacing p.amplitude p.width ε detLoss fraction, by
    unfold physicalGridSpacing
    exact mul_pos (mul_pos fraction.2 (mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)))
      (Real.rpow_pos_of_pos p.positive _)⟩

/-- Canonical finite integer lattice box covering every chart's cardinal
stencil on the support of `atlas.part`. -/
def standardQuadraticGridBox
    (atlas : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : Pos)
    (o : «ι» → X) (b : Pos) : Finset (Fin n → ℤ) :=
  (exists_gridStencil_truncation atlas c s o b).choose

omit [T2Space M] in
theorem standardQuadraticGridBox_spec
    (atlas : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : Pos)
    (o : «ι» → X) (b : Pos) :
    ∀ a x, x ∈ tsupport (atlas.part a) →
      gridCardinalStencil (nativeChart (atlas.nativeCharts c s a) (o a) b x) ⊆
        standardQuadraticGridBox atlas c s o b :=
  (exists_gridStencil_truncation atlas c s o b).choose_spec

omit [DecidableEq κ] [T2Space M] [CompactSpace M] in
private theorem physicalGridPartition_carries
    (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → X) (b : Pos)
    (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (L.atlas.part a) →
      gridCardinalStencil (nativeChart (L.atlas.nativeCharts L.center L.scale a) (o a) b x) ⊆ box) :
    let part := physicalGridPartition L.atlas L.center L.scale o b box enough
    ∀ t : (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))), ∀ x : M,
      part t x ≠ 0 →
        x ∈ (L.chart t.1.1).source ∧
        L.chart t.1.1 x ∈ physicalGridSourceBody L.atlas L.center L.scale o b t.1.1 t.1.2 := by
  intro part t x hne
  have hspec := physicalGridPartition_spec L.atlas L.center L.scale o b box enough
  have hfun : (part t : M → ℝ) = physicalGridMask L.atlas L.center L.scale o b t.1.1 t.1.2 :=
    hspec.1 t
  have hmem : x ∈ tsupport (physicalGridMask L.atlas L.center L.scale o b t.1.1 t.1.2) := by
    rw [← hfun]
    exact subset_tsupport _ hne
  have hsrc : x ∈ (L.chart t.1.1).source :=
    L.atlas.subordinate t.1.1 (physicalGridMask_tsupport L.atlas L.center L.scale o b t.1.1 t.1.2 hmem)
  exact ⟨hsrc, ⟨x, hmem, rfl⟩⟩

/-- Canonical registered grid spectrum built directly from `physicalGridPartition`
and `RegisteredGridSpectrum.of_occupied_modes`. Eliminates manual construction of
the partition, bodies, carrier-support proofs, and palettes. -/
def standardQuadraticGridSpectrum
    (L : MixedPhysicalSite κ «ι» n M)
    (V : MixedPhysicalWeight κ n M) (first : V.hasLetterOrder 1)
    (o : «ι» → X) (b : Pos) :
    RegisteredGridSpectrum L V V V 0
      (Finset.univ ×ˢ standardQuadraticGridBox L.atlas L.center L.scale o b :
        Finset («ι» × (Fin n → ℤ))) :=
  let box := standardQuadraticGridBox L.atlas L.center L.scale o b
  let enough := standardQuadraticGridBox_spec L.atlas L.center L.scale o b
  RegisteredGridSpectrum.of_occupied_modes L V V V 0 first
    (fun h ↦ by simp at h) (fun h ↦ by simp at h)
    (fun t ↦ t.1.1)
    (fun t ↦ physicalGridSourceBody L.atlas L.center L.scale o b t.1.1 t.1.2)
    (physicalGridPartition L.atlas L.center L.scale o b box enough)
    (physicalGridPartition_carries L o b box enough)

/-- Under `PhysicalIterationStandard`, `exp : (B.block r).ε = blockExponent r / 2048`,
and the pre-state cap `preChosenPrepaidQuadraticCap` at `canonicalQuadraticGridFraction`,
the canonical spacing `b`, truncation box `box`, and registered spectrum `G`
automatically satisfy all spacing, collar, band-fit, determinant-to-radius,
body, mask, overlap, and palette hypotheses of `quadratic_solve_of_carrier_sources`. -/
theorem exists_prepaid_quadratic_physical_grid
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ F)
    (atlas : BufferedScalarAtlas «ι» n M)
    (windows : FeedbackMaterialWindows atlas κ)
    (B : PhysicalTransferBlocks atlas)
    (c : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (r m₀ : ℕ)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (cost : NativeGridSeedCosts)
    (p : PhysicalIterationState (n := n) (M := M))
    (std : PhysicalIterationStandard atlas c s hs B.block g Fstar ((s : ℝ) * μ) r p)
    (exp : (B.block r).ε = blockExponent r / 2048)
    (hamp : p.amplitude ≤ preChosenPrepaidQuadraticCap (κ := κ) (q := q) j β basis
      atlas windows.geometry r m₀
      (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost
      (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost))
    (o : «ι» → X)
    (phase : κ → M → ℝ) (wave : κ → ℝ)
    (V : MixedPhysicalWeight κ n M) (first : V.hasLetterOrder 1) :
    let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
    let fraction := canonicalQuadraticGridFraction j β basis atlas inverse kernel cost
    let pars := pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
    let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
    let live := site.withMaterialPhases phase wave
    let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss fraction
    let G := standardQuadraticGridSpectrum live V first o b
    (b : ℝ) = physicalGridSpacing p.amplitude p.width (B.block r).ε pars.detLoss fraction ∧
    (b : ℝ) ≤ 1 ∧
    2 * materialGridRadius n b ≤ atlas.radius ∧
    (∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r + 2 * pars.β) →
      Real.sqrt (site.amplitude ^ y) ≤ b) ∧
    (∀ Δ : ℝ, site.amplitude ^ pars.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant : ℝ) * Δ →
      materialGridRadius n b ≤ (commonMaterialSpectralFraction
        (fun k ↦ (kernel k).spectralFraction j β basis (inverse k)) : ℝ) * Δ) ∧
    (∀ t, G.origin t = t.1.1) ∧
    (∀ t, G.body t = physicalGridSourceBody site.atlas site.center site.scale o b t.1.1 t.1.2) ∧
    (∀ t, (G.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o b t.1.1 t.1.2) ∧
    (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) ∧
    (∀ t, G.palette t = occupiedFeedbackPalette V V V 0 ((live.chart t.1.1).symm '' G.body t)) := by
  intro rawRates fraction pars site live b G
  let box := standardQuadraticGridBox atlas c s o b
  have hreach := reached_quadratic_cap_discharges (κ := κ) (q := q) j β basis
    atlas B c s hs g Fstar smooth μ hμ hμ₁ r m₀ rawRates cost fraction windows p hamp
  have hlim := pricedGridAmplitudeCap_spec (κ := κ) (q := q) j β basis atlas windows.geometry
    r m₀ rawRates cost fraction
  have hentry : p.amplitude ≤ physicalFeedbackEntryCap r (fraction : ℝ)⁻¹ 1 :=
    hreach.2.2.2.2.2.2.1.trans hlim.2.2.1
  obtain ⟨hb, hle1, hcollar, hfits, hgrid⟩ :=
    std.material_grid_spacing exp pars
      (commonMaterialSpectralFraction fun k ↦ (kernel k).spectralFraction j β basis (inverse k))
      (commonMaterialDeterminantPrice cost.determinant) hentry
  have hbEq : b = ⟨physicalGridSpacing p.amplitude p.width (B.block r).ε pars.detLoss
      (materialGridFraction n ⟨atlas.radius, atlas.radius_pos⟩
        (commonMaterialSpectralFraction fun k ↦ (kernel k).spectralFraction j β basis (inverse k))
        (commonMaterialDeterminantPrice cost.determinant)), hb⟩ :=
    Subtype.ext rfl
  have hpart := physicalGridPartition_spec atlas c s o b box
    (standardQuadraticGridBox_spec atlas c s o b)
  refine ⟨rfl, hle1, ?_, hfits, ?_, fun _ ↦ rfl, fun _ ↦ rfl, hpart.1, hpart.2.2.1, fun _ ↦ rfl⟩
  · rw [hbEq]; exact hcollar
  · intro Δ hΔ; rw [hbEq]; exact hgrid Δ hΔ

/-- End-to-end reached-site quadratic solver on `standardQuadraticGridSpectrum`.
Eliminates all physical grid-spacing, collar, band-fit, determinant-to-radius,
truncation, partition, mask, body, overlap, width, and cap premises simultaneously. -/
theorem quadratic_solve_of_standard_grid_sources
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ F)
    (atlas : BufferedScalarAtlas «ι» n M)
    (windows : FeedbackMaterialWindows atlas κ)
    (B : PhysicalTransferBlocks atlas)
    (c : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (r m₀ : ℕ)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (cost : NativeGridSeedCosts)
    (move : (cost.meanMovement 0 : ℝ) ≤ 3) (last : (cost.meanError 0 : ℝ) ≤ 3)
    (p : PhysicalIterationState (n := n) (M := M))
    (std : PhysicalIterationStandard atlas c s hs B.block g Fstar ((s : ℝ) * μ) r p)
    (exp : (B.block r).ε = blockExponent r / 2048)
    (hamp : p.amplitude ≤ preChosenPrepaidQuadraticCap (κ := κ) (q := q) j β basis
      atlas windows.geometry r m₀
      (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost
      (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost))
    (o : «ι» → X)
    (phase : κ → M → ℝ) (wave : κ → ℝ)
    {V : MixedPhysicalWeight κ n M}
    (cover : MixedPrimaryCover
      ((reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
        (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost)
        p windows).withMaterialPhases phase wave) V)
    (mean : MaterialGridMeanData (q := q) j β basis
      (reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
        (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost)
        p windows)
      phase wave r m₀ (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost V V V 0)
    (harm : QuarticComponentData n «ι»
      (standardQuadraticGridSpectrum
        ((reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
          (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
            (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost)
          p windows).withMaterialPhases phase wave)
        V cover.hasLetterOrder o
        (standardQuadraticGridSpacing p (B.block r).ε
          (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
            (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).detLoss
          (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost))).count)
    (pmode : Fin
      (standardQuadraticGridSpectrum
        ((reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
          (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
            (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost)
          p windows).withMaterialPhases phase wave)
        V cover.hasLetterOrder o
        (standardQuadraticGridSpacing p (B.block r).ε
          (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
            (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).detLoss
          (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost))).count →
      QuarticModeField n M)
    (single :
      let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
      let pars := pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
      let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
      let live := site.withMaterialPhases phase wave
      let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss
        (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost)
      let G := standardQuadraticGridSpectrum live V cover.hasLetterOrder o b
      ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
        G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ
          (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) a (pmode a))
    (one :
      let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
      let pars := pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
      let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
      let live := site.withMaterialPhases phase wave
      let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss
        (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost)
      let G := standardQuadraticGridSpectrum live V cover.hasLetterOrder o b
      quarticModeBill live (0 : Fin 3).succ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) harm
        (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).β +
       (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).η))
    (carry : ∀ u, tsupport (atlas.part u) ⊆ windows.geometry.window u)
    (primary :
      let depth := nativeGridFeedbackDepth n r
      let order := quarticFeedbackSourceOrder m₀ depth 0
      let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let prices := cost.physicalAtlasPrices atlas windows.geometry.window windows.geometry.closed
        windows.geometry.inside r m₀
      let pars := pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
      let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
      let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depth
        rates prices (nativeGridCountRate «ι» n)
      ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r + 2 * pars.β) →
        ∀ a z, z ∈ site.obs a →
          let w : Pos :=
            ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
          (site.withMaterialPhases phase wave).observedVelocityWindow V a order w (book.2 0)
            (pars.β + pars.η) 0 z)
    {high : ℕ} (lower : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3 +
      (nativeGridFeedbackDepth n r - 520) ≤ high) :
    let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
    let fraction := canonicalQuadraticGridFraction j β basis atlas inverse kernel cost
    let pars := pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
    let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
    let live := site.withMaterialPhases phase wave
    let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss fraction
    let box := standardQuadraticGridBox atlas c s o b
    let G := standardQuadraticGridSpectrum live V cover.hasLetterOrder o b
    let key := mixedGridLabel G.labels
    let cut := mixedGridCell G.labels
    let owner := fun a ↦ G.origin (cut a)
    let center := fun a ↦ nativeGridCenter (o (owner a)) b (cut a).1.2
    (∀ a, 2 ≤ (key a).support.card →
      Metric.closedBall (center a) (materialGridRadius n b) ⊆ site.obs (owner a) →
      ∃ x Δ : ℝ, (x = blockExponent r ∨ x = blockExponent r + 2 * pars.β) ∧ Δ ≤ 1 ∧
        site.amplitude ^ pars.detLoss ≤ (cost.det 0 : ℝ) * Δ ∧
        Nonempty (MaterialGridCarrierSource (q := q) live j β basis (inverse 0) (kernel 0) high
          (owner a) (key a) (center a) (materialGridRadius n b) x Δ)) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost V V V 0
        (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))),
      A.spectrum = G ∧ A.mean = mean ∧
      QuarticComponentSolve site.chart site.obs 1 (quarticSecondForcing site.demand V.weight)
        site.reference m₀ (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5
        {A.output.weight} ∧
      A.output.hasLetterOrder 2 ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (pmode a).realField ∪ tsupport (pmode a).imagField ⊆
            closure (RegisteredGridSpectrum.localSourceSet site phase wave G a)) →
        live.uses A.output (live.forcing V V V 0)) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 → ∀ b₀ z, z ∈ site.obs b₀ →
        NativePacketBound (site.chart b₀) z
          (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 2) site.δ
          (pmode a).imagField (harm.packetValue b₀ z a)) →
        Nonempty (A.output.Native site.chart site.obs
          (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 2) site.δ)) := by
  intro rawRates fraction pars site live b box G key cut owner center sources
  have hgrid := exists_prepaid_quadratic_physical_grid (κ := κ) (q := q) j β basis
    atlas windows B c s hs g Fstar smooth μ hμ hμ₁ r m₀ inverse kernel cost p std exp hamp
    o phase wave V cover.hasLetterOrder
  exact quadratic_solve_of_carrier_sources (κ := κ) (q := q) j β basis atlas windows.geometry
    r m₀ inverse kernel cost fraction move last site phase wave rfl rfl hamp
    G mean harm pmode single one cover many loss rfl o b (fun t ↦ t.1.2)
    hgrid.2.2.2.2.2.2.1 hgrid.2.2.2.2.2.2.2.1 carry hgrid.2.2.1 hgrid.2.2.2.2.1
    hgrid.2.1 hgrid.2.2.2.1 primary hgrid.2.2.2.2.2.2.2.2.1 lower sources

/-- End-to-end reached-site quadratic solver wrapping
`quadratic_solve_of_history_complete_split` on `standardQuadraticGridSpectrum`
for `κ = ℕ ⊕ ℕ`. Eliminates all spacing, truncation, mask, body, size,
fine-band-fit, overlap, width, and cap premises. -/
theorem quadratic_solve_of_standard_grid_history
    {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas «ι» n M)
    (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ))
    (B : PhysicalTransferBlocks atlas)
    (c : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (r m₀ : ℕ)
    (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (fraction : Pos) (hfrac1 : (fraction : ℝ) ≤ 1)
    (move : (cost.meanMovement 0 : ℝ) ≤ 3) (last : (cost.meanError 0 : ℝ) ≤ 3)
    (p : PhysicalIterationState (n := n) (M := M))
    (std : PhysicalIterationStandard atlas c s hs B.block g Fstar ((s : ℝ) * μ) r p)
    (exp : (B.block r).ε = blockExponent r / 2048)
    (hamp : p.amplitude ≤ preChosenPrepaidQuadraticCap (κ := ℕ ⊕ ℕ) (q := q) j β basis
      atlas windows.geometry r m₀ rawRates cost fraction)
    (o : «ι» → X)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    {V : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (cover : MixedPrimaryCover
      ((reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
        (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost)
        p windows).withMaterialPhases phase wave) V)
    (mean : MaterialGridMeanData (q := q) j β basis
      (reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
        (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost)
        p windows)
      phase wave r m₀ rawRates cost V V V 0)
    (harm : QuarticComponentData n «ι»
      (standardQuadraticGridSpectrum
        ((reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
          (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost)
          p windows).withMaterialPhases phase wave)
        V cover.hasLetterOrder o
        (standardQuadraticGridSpacing p (B.block r).ε
          (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost).detLoss
          fraction)).count)
    (pmode : Fin
      (standardQuadraticGridSpectrum
        ((reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
          (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost)
          p windows).withMaterialPhases phase wave)
        V cover.hasLetterOrder o
        (standardQuadraticGridSpacing p (B.block r).ε
          (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost).detLoss
          fraction)).count →
      QuarticModeField n M)
    (single :
      let pars := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
      let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
      let live := site.withMaterialPhases phase wave
      let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss fraction
      let G := standardQuadraticGridSpectrum live V cover.hasLetterOrder o b
      ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
        G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ
          (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) a (pmode a))
    (one :
      let pars := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
      let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
      let live := site.withMaterialPhases phase wave
      let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss fraction
      let G := standardQuadraticGridSpectrum live V cover.hasLetterOrder o b
      quarticModeBill live (0 : Fin 3).succ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) harm
        (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost).β +
       (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost).η)) :
    let pars := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
    let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth 0
    let order := quarticFeedbackSourceOrder m₀ depth 0
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let tau := pars.β + pars.η
    let book := prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depth
      rates prices (nativeGridCountRate «ι» n)
    let fine := blockExponent r + 2 * pars.β
    let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss fraction
    let box := standardQuadraticGridBox atlas c s o b
    let G := standardQuadraticGridSpectrum live V cover.hasLetterOrder o b
    let cell := mixedGridCell G.labels
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    let maskAt := fun (a : Fin G.count) (y : X) ↦
      G.partition (cell a) ((live.chart (G.origin (cell a))).symm y)
    ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
      ∃ geometry : (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))) →
          ((ℕ ⊕ ℕ) →₀ ℤ) → MixedIntegerWord (ℕ ⊕ ℕ) «ι» S₀ X n q,
        ∀ a, keep a →
          let W := mixedGridWord live G.labels G.origin geometry a
          (rates 0).words j β basis ({W.blank with seed := 1} : MixedIntegerWord (ℕ ⊕ ℕ) «ι» S₀ X n q)
            (site.chart W.source) site.G site.slope site.amplitude order ∧
          W.domain ∩ tsupport (maskAt a) ⊆ W.outerBody ∧ G.body (cell a) ⊆ W.domain ∧
          (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
          W.exponent = fine ∧ site.amplitude ^ pars.detLoss ≤ (cost.buffered.det 0 : ℝ) * W.determinant ∧
          W.samples = G.body (cell a)) →
    (let v : Pos := ⟨Real.sqrt (site.amplitude ^ fine), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
     ∀ a z, z ∈ site.obs a → live.observedVelocityWindow V a order v (book.2 0) tau 0 z) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost V V V 0
        (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))),
      A.spectrum = G ∧ A.mean = mean ∧
      QuarticComponentSolve site.chart site.obs 1 (quarticSecondForcing site.demand V.weight)
        site.reference m₀ (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5
        {A.output.weight} ∧
      A.output.hasLetterOrder 2 ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (pmode a).realField ∪ tsupport (pmode a).imagField ⊆
            closure (RegisteredGridSpectrum.localSourceSet site phase wave G a)) →
        live.uses A.output (live.forcing V V V 0)) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 → ∀ b₀ z, z ∈ site.obs b₀ →
        NativePacketBound (site.chart b₀) z (grade₀ + 2) site.δ
          (pmode a).imagField (harm.packetValue b₀ z a)) →
        Nonempty (A.output.Native site.chart site.obs (grade₀ + 2) site.δ)) := by
  intro pars site live depth grade₀ order rates prices tau book fine b box G cell keep maskAt
    evidence primaryVel
  have hreach := reached_quadratic_cap_discharges (κ := ℕ ⊕ ℕ) (q := q) j β basis
    atlas B c s hs g Fstar smooth μ hμ hμ₁ r m₀ rawRates cost fraction windows p hamp
  obtain ⟨b', hb'eq, hb'le1, hb'fits, _, _⟩ :=
    exists_priced_grid_spacing (κ := ℕ ⊕ ℕ) (q := q) j β basis windows.geometry
      m₀ rawRates cost fraction hfrac1 p std exp hreach.2.2.2.2.2.2.1 o
  have hbEq : b = b' := Subtype.ext hb'eq.symm
  have hle1 : (b : ℝ) ≤ 1 := by simpa only [hbEq] using hb'le1
  have hfitsFine : Real.sqrt (site.amplitude ^ fine) ≤ (b : ℝ) := by
    rw [hbEq]
    exact hb'fits fine (Or.inr rfl)
  have hpart := physicalGridPartition_spec atlas c s o b box
    (standardQuadraticGridBox_spec atlas c s o b)
  obtain ⟨A, eqA, eqM, hsolve, hord, _, huses, hnat, _, _⟩ :=
    quadratic_solve_of_history_complete_split (q := q) j β basis atlas windows.geometry
      r m₀ rawRates cost fraction move last site phase wave rfl rfl hamp
      G mean harm pmode single one cover many loss rfl hpart.2.2.1
      o b (fun t ↦ t.1.2) (fun _ ↦ rfl) hpart.1 hle1 hfitsFine evidence primaryVel
  exact ⟨A, eqA, eqM, hsolve, hord, huses, hnat⟩

end GridElimination

/-! ## Section 2: Smooth-Mean-Shift Transport for `observedVelocityWindow` -/

section VelocityWindowTransport

variable {κ «ι» M : Type*} {n : ℕ}
  [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Pos" => {s : ℝ // 0 < s}

private theorem forcingJet_mono_open {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {ell : Pos} {O₁ O₂ Z : Set X} {f : X → V} {C : ℝ}
    (hsub : O₁ ⊆ O₂) (h : ForcingJet N ell O₂ Z f C) :
    ForcingJet N ell O₁ Z f C :=
  ⟨h.smooth.mono hsub, h.budget.1.mono hsub, h.budget.2.1, h.budget.2.2⟩

omit [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [CompactSpace M] in
private theorem forcingJet_fderiv_of_point_bounds
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {O : Set X} (hO : IsOpen O) {z : X} (hz : z ∈ O) (hsub : O ⊆ e.target)
    {N : ℕ} {ell : Pos} {δM : M → Y} (hδM : ContMDiff IM IY ∞ δM)
    {fee : ℝ} (hfee : 0 ≤ fee)
    (hbound : ∀ k ≤ N, (ell : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (δM ∘ (e.symm : X → M)) z‖ ≤ fee) :
    ForcingJet N ell O {z} (fderiv ℝ (δM ∘ (e.symm : X → M))) fee := by
  have hsmooth : ContDiffOn ℝ ∞ (δM ∘ (e.symm : X → M)) O :=
    (hδM.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.mono hsub
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ (δM ∘ (e.symm : X → M))) O :=
    hsmooth.fderiv_of_isOpen hO (by simp)
  refine ⟨hfderiv, hfderiv.of_le (by simp), hfee, ?_⟩
  intro k hk y hy
  rcases Set.mem_singleton_iff.mp hy with rfl
  rw [norm_iteratedFDeriv_fderiv]
  exact hbound k hk

omit [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [CompactSpace M] in
private theorem forcingJet_fderiv_of_nativePacketBound
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) {N : ℕ} {ell : Pos} {v P : ℝ} (hv : 0 < v)
    {δM : M → Y} (hδM : ContMDiff IM IY ∞ δM)
    (hnat : NativePacketBound e z N v δM P) :
    ForcingJet N ell e.target {z} (fderiv ℝ (δM ∘ (e.symm : X → M)))
      ((max 1 ((ell : ℝ) / v)) ^ N * P) := by
  have hP0 : 0 ≤ P := (norm_nonneg _).trans hnat.1
  let M₀ : ℝ := max 1 ((ell : ℝ) / v)
  have hM1 : 1 ≤ M₀ := le_max_left 1 _
  have hM0 : 0 ≤ M₀ := zero_le_one.trans hM1
  have hell_le : (ell : ℝ) ≤ M₀ * v := (div_le_iff₀ hv).mp (le_max_right 1 _)
  apply forcingJet_fderiv_of_point_bounds he e.open_target hz subset_rfl hδM
    (mul_nonneg (pow_nonneg hM0 N) hP0)
  intro k hk
  have hpow : (ell : ℝ) ^ k ≤ M₀ ^ N * v ^ k := by
    calc
      (ell : ℝ) ^ k ≤ (M₀ * v) ^ k := pow_le_pow_left₀ ell.2.le hell_le k
      _ = M₀ ^ k * v ^ k := mul_pow M₀ v k
      _ ≤ M₀ ^ N * v ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hk) (pow_nonneg hv.le k)
  have hpt := hnat.2 k hk
  rw [iteratedFDerivWithin_of_isOpen (k + 1) e.open_target hz] at hpt
  calc
    (ell : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (δM ∘ (e.symm : X → M)) z‖
        ≤ (M₀ ^ N * v ^ k) * ‖iteratedFDeriv ℝ (k + 1) (δM ∘ (e.symm : X → M)) z‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = M₀ ^ N * (v ^ k * ‖iteratedFDeriv ℝ (k + 1) (δM ∘ (e.symm : X → M)) z‖) := by ring
    _ ≤ M₀ ^ N * P := mul_le_mul_of_nonneg_left hpt (pow_nonneg hM0 N)

omit [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [CompactSpace M] in
private theorem actualVelocity_zero_apply (x : M) :
    actualVelocity (I := IM) (0 : M → Y) x = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change (tangentSpaceCastModel IY (0 : Y))
    (mfderiv IM IY (fun _ : M ↦ (0 : Y)) x v) = 0
  rw [mfderiv_const]
  simp

omit [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [CompactSpace M] in
private theorem actualVelocity_comp_inverseChartTangent_eq_fderiv
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {F : M → Y} (hF : ContMDiff IM IY ∞ F) {y : X} (hy : y ∈ e.target) :
    (actualVelocity (I := IM) F (e.symm y)).comp (inverseChartTangent e y) =
      fderiv ℝ (F ∘ (e.symm : X → M)) y := by
  apply ContinuousLinearMap.ext
  intro v
  exact (fderiv_chart_repr_apply F e he hy (hF.contMDiffAt.mdifferentiableAt (by simp)) v).symm

omit [T2Space M] [CompactSpace M] in
private theorem fullIntegerVelocityOperators_none_eq
    {W : QuarticWeight n M} (T : WeightCarrierTable W)
    {e : OpenPartialHomeomorph M X} (y : X) :
    fullIntegerVelocityOperators T e y none =
      ((actualVelocity (I := IM) W.mean (e.symm y)).comp (inverseChartTangent e y), 0) := by
  unfold fullIntegerVelocityOperators
  simp only [weightPhaseSlot, weightRealSlot, weightImagSlot, inv_one,
    Complex.one_re, Complex.one_im, one_smul, neg_zero,
    actualVelocity_zero_apply, ContinuousLinearMap.zero_comp]
  apply Prod.ext
  · apply ContinuousLinearMap.ext; intro v; simp
  · apply ContinuousLinearMap.ext; intro v; simp

omit [DecidableEq κ] [T2Space M] [CompactSpace M] in
private theorem fullIntegerVelocityOperators_shiftMean_none_on_target
    {U : MixedPhysicalWeight κ n M} {δM : M → Y} (hδM : ContMDiff IM IY ∞ δM)
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (φ : κ → X → ℝ) (wave : κ → ℝ) {y : X} (hy : y ∈ e.target) :
    let V := U.shiftMean δM hδM
    let TU := WeightCarrierTable.integer U.weight U.label φ wave
    let TV := WeightCarrierTable.integer V.weight V.label φ wave
    (fullIntegerVelocityOperators TV e y none).1 =
      (fullIntegerVelocityOperators TU e y none).1 + fderiv ℝ (δM ∘ (e.symm : X → M)) y ∧
    (fullIntegerVelocityOperators TV e y none).2 = 0 := by
  intro V TU TV
  rw [fullIntegerVelocityOperators_none_eq TV y, fullIntegerVelocityOperators_none_eq TU y]
  refine ⟨?_, rfl⟩
  change (actualVelocity (I := IM) (U.weight.mean + δM) (e.symm y)).comp (inverseChartTangent e y) =
    (actualVelocity (I := IM) U.weight.mean (e.symm y)).comp (inverseChartTangent e y) +
      fderiv ℝ (δM ∘ (e.symm : X → M)) y
  rw [show actualVelocity (I := IM) (U.weight.mean + δM) (e.symm y) =
      actualVelocity (I := IM) U.weight.mean (e.symm y) +
        actualVelocity (I := IM) δM (e.symm y) from
    ambientDerivative_add U.weight.mean δM U.weight.meanSmooth hδM (e.symm y),
    ContinuousLinearMap.add_comp,
    actualVelocity_comp_inverseChartTangent_eq_fderiv he hδM hy]

omit [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- Smooth-mean-shift transport for `MixedPhysicalSite.observedVelocityWindow`.
Because `U.shiftMean δM hδM` leaves every oscillatory slot untouched and shifts
only the `none` velocity operator by `fderiv ℝ (δM ∘ (L.chart i).symm)`, any
`ForcingJet` estimate for `fderiv ℝ (δM ∘ (L.chart i).symm)` paid by `rateδ`
transports `observedVelocityWindow U` directly to `observedVelocityWindow (U.shiftMean δM hδM)`
at sharp additive rate `rateU.plus rateδ`. -/
theorem observedVelocityWindow_shiftMean
    (L : MixedPhysicalSite κ «ι» n M)
    (U : MixedPhysicalWeight κ n M)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (i : «ι») (N : ℕ) (ell : Pos)
    (rateU rateδ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) (prior : ℕ) (z : X)
    (hU : L.observedVelocityWindow U i N ell rateU τ prior z)
    {O₂ : Set X} (hO₂ : IsOpen O₂) (hz₂ : z ∈ O₂)
    {feeδ : ℝ}
    (hjet : ForcingJet N ell O₂ {z} (fderiv ℝ (δM ∘ ((L.chart i).symm : X → M))) feeδ)
    (hpay : rateδ.Pays L.amplitude L.δ τ prior feeδ) :
    L.observedVelocityWindow (U.shiftMean δM hδM) i N ell (rateU.plus rateδ) τ prior z := by
  obtain ⟨O₁, feesU, hO₁, hz₁, hsub₁, htabU, hpayU⟩ := hU
  let V := U.shiftMean δM hδM
  let TU := WeightCarrierTable.integer U.weight U.label (L.phase i) (L.wavelength i)
  let TV := WeightCarrierTable.integer V.weight V.label (L.phase i) (L.wavelength i)
  let O := O₁ ∩ O₂
  have hO : IsOpen O := hO₁.inter hO₂
  have hzO : z ∈ O := ⟨hz₁, hz₂⟩
  have hsubO : O ⊆ (L.chart i).target := Set.inter_subset_left.trans hsub₁
  have he : L.chart i ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale
  let feesV : Option (Fin V.weight.count) → ℝ
    | none => feesU none + feeδ
    | some a => feesU (some a)
  refine ⟨O, feesV, hO, hzO, hsubO, ?_, ?_⟩
  · intro slot
    cases slot with
    | some a =>
      have h1 := forcingJet_mono_open (O₁ := O) Set.inter_subset_left (htabU (some a)).1
      have h2 := forcingJet_mono_open (O₁ := O) Set.inter_subset_left (htabU (some a)).2
      exact ⟨h1, h2⟩
    | none =>
      have hU1 := forcingJet_mono_open (O₁ := O) Set.inter_subset_left (htabU none).1
      have hδ1 := forcingJet_mono_open (O₁ := O) Set.inter_subset_right hjet
      have hsum := ForcingJet.add hO (Set.singleton_subset_iff.mpr hzO) hU1 hδ1
      have hEq1 : Set.EqOn
          (fun y ↦ (fullIntegerVelocityOperators TV (L.chart i) y none).1)
          ((fun y ↦ (fullIntegerVelocityOperators TU (L.chart i) y none).1) +
            fderiv ℝ (δM ∘ ((L.chart i).symm : X → M))) O := fun y hy ↦
        (fullIntegerVelocityOperators_shiftMean_none_on_target hδM he
          (L.phase i) (L.wavelength i) (hsubO hy)).1
      have hEq2 : Set.EqOn
          (fun y ↦ (fullIntegerVelocityOperators TV (L.chart i) y none).2)
          (0 : X → (X →L[ℝ] Y)) O := fun y hy ↦
        (fullIntegerVelocityOperators_shiftMean_none_on_target hδM he
          (L.phase i) (L.wavelength i) (hsubO hy)).2
      have hzero : ForcingJet N ell O {z} (0 : X → (X →L[ℝ] Y)) (feesU none + feeδ) :=
        ForcingJet.zero.increase (add_nonneg hU1.budget.2.1 hpay.nonneg)
      exact ⟨ForcingJet.congr hO (Set.singleton_subset_iff.mpr hzO) hsum hEq1,
        ForcingJet.congr hO (Set.singleton_subset_iff.mpr hzO) hzero hEq2⟩
  · have hsumFees : (∑ a : Option (Fin V.weight.count), feesV a) = (∑ a, feesU a) + feeδ := by
      rw [Fintype.sum_option, Fintype.sum_option]
      change feesU none + feeδ + ∑ a : Fin U.weight.count, feesU (some a) =
        (feesU none + ∑ a : Fin U.weight.count, feesU (some a)) + feeδ
      ring
    rw [hsumFees]
    have hδPos : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    exact ForcingSeedRate.Pays.add L.positive L.small hδPos hτ hpayU hpay

omit [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- Pointwise-jet version of `observedVelocityWindow_shiftMean` on `z ∈ L.obs i`. -/
theorem observedVelocityWindow_shiftMean_of_point_jets
    (L : MixedPhysicalSite κ «ι» n M)
    (U : MixedPhysicalWeight κ n M)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (i : «ι») (N : ℕ) (ell : Pos)
    (rateU rateδ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) (prior : ℕ)
    {z : X} (hz : z ∈ L.obs i)
    (hU : L.observedVelocityWindow U i N ell rateU τ prior z)
    {feeδ : ℝ}
    (hbound : ∀ k ≤ N, (ell : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (δM ∘ ((L.chart i).symm : X → M)) z‖ ≤ feeδ)
    (hpay : rateδ.Pays L.amplitude L.δ τ prior feeδ) :
    L.observedVelocityWindow (U.shiftMean δM hδM) i N ell (rateU.plus rateδ) τ prior z := by
  have he : L.chart i ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale
  have hzt : z ∈ (L.chart i).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff i) (L.center i) L.scale hz
  exact observedVelocityWindow_shiftMean L U δM hδM i N ell rateU rateδ τ hτ prior z hU
    (L.chart i).open_target hzt
    (forcingJet_fderiv_of_point_bounds he (L.chart i).open_target hzt subset_rfl hδM hpay.nonneg hbound)
    hpay

omit [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- `NativePacketBound` version of `observedVelocityWindow_shiftMean` on `z ∈ L.obs i`. -/
theorem observedVelocityWindow_shiftMean_of_native
    (L : MixedPhysicalSite κ «ι» n M)
    (U : MixedPhysicalWeight κ n M)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (i : «ι») (N : ℕ) (ell : Pos)
    (rateU rateδ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) (prior : ℕ)
    {z : X} (hz : z ∈ L.obs i)
    (hU : L.observedVelocityWindow U i N ell rateU τ prior z)
    {v P : ℝ} (hv : 0 < v)
    (hnat : NativePacketBound (L.chart i) z N v δM P)
    (hpay : rateδ.Pays L.amplitude L.δ τ prior ((max 1 ((ell : ℝ) / v)) ^ N * P)) :
    L.observedVelocityWindow (U.shiftMean δM hδM) i N ell (rateU.plus rateδ) τ prior z := by
  have he : L.chart i ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale
  have hzt : z ∈ (L.chart i).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff i) (L.center i) L.scale hz
  exact observedVelocityWindow_shiftMean L U δM hδM i N ell rateU rateδ τ hτ prior z hU
    (L.chart i).open_target hzt
    (forcingJet_fderiv_of_nativePacketBound he hzt hv hδM hnat)
    hpay

omit [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- Smooth-displacement transport for `observedVelocityWindow` on
`V = U.displaced B C x y` with pre-state scalar envelopes `|x| ≤ X₀, |y| ≤ Y₀`.
The resulting rate `rateU.plus ((fixed X₀).times rateB) |>.plus ((fixed Y₀).times rateC)`
is completely independent of `(x, y)` and of the reached state. -/
theorem observedVelocityWindow_displaced
    (L : MixedPhysicalSite κ «ι» n M)
    (U : MixedPhysicalWeight κ n M) (B C : QuarticWeight n M) (x y : ℝ)
    (X₀ Y₀ : ℝ≥0) (hx : |x| ≤ X₀) (hy : |y| ≤ Y₀)
    (i : «ι») (N : ℕ) (ell : Pos)
    (rateU rateB rateC : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) (prior : ℕ) (z : X)
    (hU : L.observedVelocityWindow U i N ell rateU τ prior z)
    {OB OC : Set X} (hOB : IsOpen OB) (hOC : IsOpen OC)
    (hzB : z ∈ OB) (hzC : z ∈ OC)
    (hsubB : OB ⊆ (L.chart i).target)
    {feeB feeC : ℝ}
    (hjetB : ForcingJet N ell OB {z} (fderiv ℝ (B.field ∘ ((L.chart i).symm : X → M))) feeB)
    (hjetC : ForcingJet N ell OC {z} (fderiv ℝ (C.field ∘ ((L.chart i).symm : X → M))) feeC)
    (hpayB : rateB.Pays L.amplitude L.δ τ prior feeB)
    (hpayC : rateC.Pays L.amplitude L.δ τ prior feeC) :
    L.observedVelocityWindow (U.displaced B C x y) i N ell
      (rateU.plus (((ForcingSeedRate.fixed X₀).times rateB).plus
        ((ForcingSeedRate.fixed Y₀).times rateC))) τ prior z := by
  have he : L.chart i ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale
  have hBsm : ContMDiff IM IY ∞ B.field := quarticWeight_field_smooth_local B
  have hCsm : ContMDiff IM IY ∞ C.field := quarticWeight_field_smooth_local C
  let O₂ := OB ∩ OC
  have hO₂ : IsOpen O₂ := hOB.inter hOC
  have hz₂ : z ∈ O₂ := ⟨hzB, hzC⟩
  have hsub₂ : O₂ ⊆ (L.chart i).target := Set.inter_subset_left.trans hsubB
  have hBsc := ForcingJet.scale hO₂ (Set.singleton_subset_iff.mpr hz₂) x
    (forcingJet_mono_open Set.inter_subset_left hjetB)
  have hCsc := ForcingJet.scale hO₂ (Set.singleton_subset_iff.mpr hz₂) y
    (forcingJet_mono_open Set.inter_subset_right hjetC)
  have hsum := ForcingJet.add hO₂ (Set.singleton_subset_iff.mpr hz₂) hBsc hCsc
  have hEq : Set.EqOn
      (fderiv ℝ ((x • B.field + y • C.field) ∘ ((L.chart i).symm : X → M)))
      (x • fderiv ℝ (B.field ∘ ((L.chart i).symm : X → M)) +
        y • fderiv ℝ (C.field ∘ ((L.chart i).symm : X → M))) O₂ := by
    intro w hw
    have hwt : w ∈ (L.chart i).target := hsub₂ hw
    have hdB : DifferentiableAt ℝ (B.field ∘ ((L.chart i).symm : X → M)) w :=
      ((hBsm.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.contDiffAt
        ((L.chart i).open_target.mem_nhds hwt)).differentiableAt (by simp)
    have hdC : DifferentiableAt ℝ (C.field ∘ ((L.chart i).symm : X → M)) w :=
      ((hCsm.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.contDiffAt
        ((L.chart i).open_target.mem_nhds hwt)).differentiableAt (by simp)
    change fderiv ℝ (x • (B.field ∘ ((L.chart i).symm : X → M)) +
      y • (C.field ∘ ((L.chart i).symm : X → M))) w = _
    rw [fderiv_add (hdB.const_smul x) (hdC.const_smul y),
      fderiv_const_smul hdB, fderiv_const_smul hdC]
    rfl
  have hjetδ : ForcingJet N ell O₂ {z}
      (fderiv ℝ ((x • B.field + y • C.field) ∘ ((L.chart i).symm : X → M)))
      (|x| * feeB + |y| * feeC) :=
    ForcingJet.congr hO₂ (Set.singleton_subset_iff.mpr hz₂) hsum hEq
  have hδPos : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have hpayX : ((ForcingSeedRate.fixed X₀).times rateB).Pays L.amplitude L.δ τ prior (|x| * feeB) := by
    simpa only [zero_add] using
      ForcingSeedRate.Pays.mul L.positive hδPos
        (ForcingSeedRate.fixed_pays (abs_nonneg x) hx) hpayB
  have hpayY : ((ForcingSeedRate.fixed Y₀).times rateC).Pays L.amplitude L.δ τ prior (|y| * feeC) := by
    simpa only [zero_add] using
      ForcingSeedRate.Pays.mul L.positive hδPos
        (ForcingSeedRate.fixed_pays (abs_nonneg y) hy) hpayC
  have hpayδ := ForcingSeedRate.Pays.add L.positive L.small hδPos hτ hpayX hpayY
  exact observedVelocityWindow_shiftMean L U (x • B.field + y • C.field)
    ((contMDiff_const_rescale _ hBsm x).add (contMDiff_const_rescale _ hCsm y))
    i N ell rateU _ τ hτ prior z hU hO₂ hz₂ hjetδ hpayδ

omit [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- Pointwise-jet version of `observedVelocityWindow_displaced` on `z ∈ L.obs i`. -/
theorem observedVelocityWindow_displaced_of_point_jets
    (L : MixedPhysicalSite κ «ι» n M)
    (U : MixedPhysicalWeight κ n M) (B C : QuarticWeight n M) (x y : ℝ)
    (X₀ Y₀ : ℝ≥0) (hx : |x| ≤ X₀) (hy : |y| ≤ Y₀)
    (i : «ι») (N : ℕ) (ell : Pos)
    (rateU rateB rateC : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) (prior : ℕ)
    {z : X} (hz : z ∈ L.obs i)
    (hU : L.observedVelocityWindow U i N ell rateU τ prior z)
    {feeB feeC : ℝ}
    (hboundB : ∀ k ≤ N, (ell : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (B.field ∘ ((L.chart i).symm : X → M)) z‖ ≤ feeB)
    (hboundC : ∀ k ≤ N, (ell : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (C.field ∘ ((L.chart i).symm : X → M)) z‖ ≤ feeC)
    (hpayB : rateB.Pays L.amplitude L.δ τ prior feeB)
    (hpayC : rateC.Pays L.amplitude L.δ τ prior feeC) :
    L.observedVelocityWindow (U.displaced B C x y) i N ell
      (rateU.plus (((ForcingSeedRate.fixed X₀).times rateB).plus
        ((ForcingSeedRate.fixed Y₀).times rateC))) τ prior z := by
  have he : L.chart i ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale
  have hzt : z ∈ (L.chart i).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff i) (L.center i) L.scale hz
  exact observedVelocityWindow_displaced L U B C x y X₀ Y₀ hx hy i N ell rateU rateB rateC
    τ hτ prior z hU (L.chart i).open_target (L.chart i).open_target hzt hzt subset_rfl
    (forcingJet_fderiv_of_point_bounds he (L.chart i).open_target hzt subset_rfl
      (quarticWeight_field_smooth_local B) hpayB.nonneg hboundB)
    (forcingJet_fderiv_of_point_bounds he (L.chart i).open_target hzt subset_rfl
      (quarticWeight_field_smooth_local C) hpayC.nonneg hboundC)
    hpayB hpayC

end VelocityWindowTransport

/-! ## Section 3: Smooth-Mean-Shift `RegisteredGridSpectrum` Transport & Mixed-Word Invariance -/

section SpectrumTransport

variable {κ «ι» Cut M : Type*} {n : ℕ}
  [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

omit [T2Space M] [CompactSpace M] in
theorem MixedPhysicalWeight.hasLetterOrder_shiftMean_iff
    (U : MixedPhysicalWeight κ n M) (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM) (k : ℕ) :
    (U.shiftMean δM hδM).hasLetterOrder k ↔ U.hasLetterOrder k :=
  Iff.rfl

omit [DecidableEq κ] [T2Space M] [CompactSpace M] in
theorem MixedPhysicalWeight.occupiedModes_shiftMean
    (U : MixedPhysicalWeight κ n M) (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM) (B : Set M) :
    (U.shiftMean δM hδM).occupiedModes B = U.occupiedModes B :=
  rfl

omit [T2Space M] [CompactSpace M] in
theorem MixedPhysicalWeight.occupiedLetters_shiftMean
    (U : MixedPhysicalWeight κ n M) (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM) (B : Set M) :
    (U.shiftMean δM hδM).occupiedLetters B = U.occupiedLetters B :=
  rfl

private theorem integerPrimaryLetters_mono {P₁ P₂ : Finset κ} (hP : P₁ ⊆ P₂) :
    integerPrimaryLetters P₁ ⊆ integerPrimaryLetters P₂ := by
  intro x hx
  rcases (mem_integerPrimaryLetters P₁ x).mp hx with rfl | ⟨j, hj, h⟩
  · exact (mem_integerPrimaryLetters P₂ 0).mpr (Or.inl rfl)
  · exact (mem_integerPrimaryLetters P₂ x).mpr (Or.inr ⟨j, hP hj, h⟩)

private theorem integerPrimaryWords_mono {P₁ P₂ : Finset κ} (hP : P₁ ⊆ P₂) (k : ℕ) :
    integerPrimaryWords P₁ k ⊆ integerPrimaryWords P₂ k := by
  induction k with
  | zero => intro x hx; exact hx
  | succ k ih =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_integerPrimaryWords_succ P₁ k x).mp hx
    exact (mem_integerPrimaryWords_succ P₂ k _).mpr ⟨a, ih ha, b, integerPrimaryLetters_mono hP hb, rfl⟩

private theorem integerTableOn_mono_palette {P₁ P₂ : Finset κ} {k : ℕ}
    {f : ((κ →₀ ℤ) →₀ ℝ) × ((κ →₀ ℤ) →₀ ℝ)}
    (hP : P₁ ⊆ P₂) (hf : IntegerTableOn P₁ k f) :
    IntegerTableOn P₂ k f :=
  fun x hx ↦ hf x fun hmem ↦ hx (integerPrimaryWords_mono hP k hmem)

/-- Transport a quadratic `RegisteredGridSpectrum` along any smooth mean shift
`V = U.shiftMean δM hδM`, preserving `origin`, `palette`, `body`, and `partition`
identically whenever each cell's palette covers the letters occupied by `U` on
that cell's body (automatic for `RegisteredGridSpectrum.of_occupied_modes`). -/
def RegisteredGridSpectrum.shiftMean
    {L : MixedPhysicalSite κ «ι» n M} {U : MixedPhysicalWeight κ n M}
    (G : RegisteredGridSpectrum L U U U 0 Cut)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (first : U.hasLetterOrder 1)
    (coverPalette : ∀ c, U.occupiedLetters ((L.chart (G.origin c)).symm '' G.body c) ⊆ G.palette c) :
    RegisteredGridSpectrum L (U.shiftMean δM hδM) (U.shiftMean δM hδM) (U.shiftMean δM hδM) 0 Cut where
  origin := G.origin
  palette := G.palette
  body := G.body
  partition := G.partition
  carries := G.carries
  support := fun c y hy u v ↦ by
    let V := U.shiftMean δM hδM
    have hocc := occupied_integer_feedback L V V V 0 first
      (fun h ↦ by simp at h) (fun h ↦ by simp at h)
      ((L.chart (G.origin c)).symm '' G.body c) (G.origin c) y u v ⟨y, hy, rfl⟩
    have hsub : occupiedFeedbackPalette V V V 0 ((L.chart (G.origin c)).symm '' G.body c) ⊆ G.palette c := by
      have h10 : ¬(1 ≤ (0 : ℕ)) := by decide
      have h20 : ¬(2 ≤ (0 : ℕ)) := by decide
      have heq : occupiedFeedbackPalette V V V 0 ((L.chart (G.origin c)).symm '' G.body c) =
          U.occupiedLetters ((L.chart (G.origin c)).symm '' G.body c) := by
        simp only [occupiedFeedbackPalette, Fin.val_zero, h10, h20, ↓reduceIte, Finset.union_empty]
        rfl
      rw [heq]
      exact coverPalette c
    exact integerTableOn_mono_palette hsub hocc

/-- Transport a quadratic `RegisteredGridSpectrum` to `V = U.displaced B C x y`. -/
def RegisteredGridSpectrum.displaced
    {L : MixedPhysicalSite κ «ι» n M} {U : MixedPhysicalWeight κ n M}
    (G : RegisteredGridSpectrum L U U U 0 Cut)
    (B C : QuarticWeight n M) (x y : ℝ)
    (first : U.hasLetterOrder 1)
    (coverPalette : ∀ c, U.occupiedLetters ((L.chart (G.origin c)).symm '' G.body c) ⊆ G.palette c) :
    RegisteredGridSpectrum L (U.displaced B C x y) (U.displaced B C x y) (U.displaced B C x y) 0 Cut :=
  G.shiftMean (x • B.field + y • C.field)
    ((contMDiff_const_rescale _ (quarticWeight_field_smooth_local B) x).add
      (contMDiff_const_rescale _ (quarticWeight_field_smooth_local C) y))
    first coverPalette

omit [DecidableEq κ] in
private theorem support_card_neg_eq (m : κ →₀ ℤ) : (-m).support.card = m.support.card := by
  have hs : (-m).support = m.support := by
    ext k
    simp only [Finsupp.mem_support_iff, Finsupp.neg_apply, neg_ne_zero]
  rw [hs]

omit [T2Space M] [CompactSpace M] in
private theorem hasLetterOrder_one_card_le {U : MixedPhysicalWeight κ n M}
    (first : U.hasLetterOrder 1) (a : Fin U.weight.count) :
    (U.label a).support.card ≤ 1 := by
  obtain ⟨Q, hQ⟩ := first a
  exact integerPrimaryWords_card_support_le hQ

omit [T2Space M] [CompactSpace M] in
private theorem physicalGram_mixed_eq_osc_sum
    (W : MixedPhysicalWeight κ n M) (first : W.hasLetterOrder 1)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (y u v : X)
    {m : κ →₀ ℤ} (hm : 2 ≤ m.support.card) :
    let kW := W.carriers φ wave
    let TW := WeightCarrierTable.integer W.weight W.label φ wave
    (physicalGramCoefficients kW kW e y u v).1 m =
      ∑ a : Fin W.weight.count, ∑ c : Fin W.weight.count,
        (Finsupp.single (W.label a - W.label c)
            ((inner ℝ (realVelocityCoefficients TW e y u (some a)).1
                (realVelocityCoefficients TW e y v (some c)).1 +
              inner ℝ (realVelocityCoefficients TW e y u (some a)).2
                (realVelocityCoefficients TW e y v (some c)).2) / 2) m +
          Finsupp.single (W.label a + W.label c)
            ((inner ℝ (realVelocityCoefficients TW e y u (some a)).1
                (realVelocityCoefficients TW e y v (some c)).1 -
              inner ℝ (realVelocityCoefficients TW e y u (some a)).2
                (realVelocityCoefficients TW e y v (some c)).2) / 2) m) ∧
    (physicalGramCoefficients kW kW e y u v).2 m =
      ∑ a : Fin W.weight.count, ∑ c : Fin W.weight.count,
        (Finsupp.single (W.label a - W.label c)
            ((inner ℝ (realVelocityCoefficients TW e y u (some a)).2
                (realVelocityCoefficients TW e y v (some c)).1 -
              inner ℝ (realVelocityCoefficients TW e y u (some a)).1
                (realVelocityCoefficients TW e y v (some c)).2) / 2) m +
          Finsupp.single (W.label a + W.label c)
            ((inner ℝ (realVelocityCoefficients TW e y u (some a)).2
                (realVelocityCoefficients TW e y v (some c)).1 +
              inner ℝ (realVelocityCoefficients TW e y u (some a)).1
                (realVelocityCoefficients TW e y v (some c)).2) / 2) m) := by
  intro kW TW
  have h0m : (0 : κ →₀ ℤ) ≠ m := fun heq ↦ by
    rw [← heq, Finsupp.support_zero, Finset.card_empty] at hm; omega
  have hpos (a : Fin W.weight.count) : W.label a ≠ m := fun heq ↦ by
    have hcard := hasLetterOrder_one_card_le first a
    rw [heq] at hcard; omega
  have hneg (a : Fin W.weight.count) : -W.label a ≠ m := fun heq ↦ by
    have hcard := hasLetterOrder_one_card_le first a
    rw [← support_card_neg_eq, heq] at hcard; omega
  have hkl (a : Fin W.weight.count) : kW.label a = W.label a := rfl
  constructor
  · unfold physicalGramCoefficients trigGramCoefficients
    simp only [Prod.fst_sum, Finsupp.finsetSum_apply, Finsupp.add_apply]
    simp only [Fintype.sum_sum_type, Fintype.sum_option,
      jointVelocityLabels, jointLeftVelocity, jointRightVelocity,
      Sum.elim_inl, Sum.elim_inr, LiftedWeightCarriers.slotLabel, hkl,
      Prod.fst_zero, Prod.snd_zero, inner_zero_left, inner_zero_right,
      sub_zero, add_zero, zero_sub, zero_add, sub_self, zero_div,
      Finsupp.single_zero, Finsupp.zero_apply, Finset.sum_const_zero]
    simp only [Finsupp.single_apply, h0m, hpos, hneg, ↓reduceIte, add_zero, zero_add,
      Finset.sum_const_zero]
    rfl
  · unfold physicalGramCoefficients trigGramCoefficients
    simp only [Prod.snd_sum, Finsupp.finsetSum_apply, Finsupp.add_apply]
    simp only [Fintype.sum_sum_type, Fintype.sum_option,
      jointVelocityLabels, jointLeftVelocity, jointRightVelocity,
      Sum.elim_inl, Sum.elim_inr, LiftedWeightCarriers.slotLabel, hkl,
      Prod.fst_zero, Prod.snd_zero, inner_zero_left, inner_zero_right,
      sub_zero, add_zero, zero_sub, zero_add, sub_self, zero_div,
      Finsupp.single_zero, Finsupp.zero_apply, Finset.sum_const_zero]
    simp only [Finsupp.single_apply, h0m, hpos, hneg, ↓reduceIte, add_zero, zero_add,
      Finset.sum_const_zero]
    rfl

omit [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- Exact mixed-word invariance of the quadratic forcing table under any smooth
mean shift `V = U.shiftMean δM hδM`: whenever `U.hasLetterOrder 1` and `m` is a
mixed word (`2 ≤ m.support.card`), no `none` (mean) interaction can reach `m`,
so the cosine and sine coefficients of `L.forcing V V V 0` at `m` equal those
of `L.forcing U U U 0` identically. -/
theorem forcing_shiftMean_eq_of_mixed
    (L : MixedPhysicalSite κ «ι» n M)
    (U : MixedPhysicalWeight κ n M) (first : U.hasLetterOrder 1)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (b : «ι») (u v y : X) {m : κ →₀ ℤ} (hm : 2 ≤ m.support.card) :
    let V := U.shiftMean δM hδM
    (L.forcing V V V 0 b u v y).1 m = (L.forcing U U U 0 b u v y).1 m ∧
    (L.forcing V V V 0 b u v y).2 m = (L.forcing U U U 0 b u v y).2 m := by
  intro V
  have hV := physicalGram_mixed_eq_osc_sum V first (L.phase b) (L.wavelength b) (L.chart b) y u v hm
  have hU := physicalGram_mixed_eq_osc_sum U first (L.phase b) (L.wavelength b) (L.chart b) y u v hm
  have h1 : (physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
      (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) y u v).1 m =
      (physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
      (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) y u v).1 m :=
    hV.1.trans hU.1.symm
  have h2 : (physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
      (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) y u v).2 m =
      (physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
      (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) y u v).2 m :=
    hV.2.trans hU.2.symm
  change (-(physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
      (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) y u v)).1 m =
      (-(physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
      (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) y u v)).1 m ∧
    (-(physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
      (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) y u v)).2 m =
      (-(physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
      (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) y u v)).2 m
  simp only [Prod.fst_neg, Prod.snd_neg, Finsupp.neg_apply, h1, h2, and_self]

omit [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- Exact invariance of `foldedIntegerSource` at every mixed word `2 ≤ m.support.card`
under any smooth mean shift `V = U.shiftMean δM hδM`. -/
theorem foldedIntegerSource_shiftMean_eq_of_mixed
    (L : MixedPhysicalSite κ «ι» n M)
    (U : MixedPhysicalWeight κ n M) (first : U.hasLetterOrder 1)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (b : «ι») (u v y : X) {m : κ →₀ ℤ} (hm : 2 ≤ m.support.card) :
    let V := U.shiftMean δM hδM
    foldedIntegerSource (L.forcing V V V 0 b u v y) m =
      foldedIntegerSource (L.forcing U U U 0 b u v y) m := by
  intro V
  have hpos := forcing_shiftMean_eq_of_mixed L U first δM hδM b u v y hm
  have hmNeg : 2 ≤ (-m).support.card := by rw [support_card_neg_eq]; exact hm
  have hneg := forcing_shiftMean_eq_of_mixed L U first δM hδM b u v y hmNeg
  unfold foldedIntegerSource
  rw [hpos.1, hpos.2, hneg.1, hneg.2]

omit [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- Exact sign-orbit correspondence for mixed return words in `selectedReturnWordSet`
under any smooth mean shift `V = U.shiftMean δM hδM`. -/
theorem selectedReturnWordSet_shiftMean_mixed_orbit
    (L : MixedPhysicalSite κ «ι» n M)
    (U : MixedPhysicalWeight κ n M) (first : U.hasLetterOrder 1)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (P : Finset κ) (O : Set X) (b : «ι»)
    (hsuppU : ∀ y ∈ O, ∀ u v, IntegerTableOn P 2 (L.forcing U U U 0 b u v y))
    (hsuppV : ∀ y ∈ O, ∀ u v, IntegerTableOn P 2
      (L.forcing (U.shiftMean δM hδM) (U.shiftMean δM hδM) (U.shiftMean δM hδM) 0 b u v y)) :
    let V := U.shiftMean δM hδM
    (∀ m ∈ selectedReturnWordSet P 2 O (L.forcing V V V 0 b), 2 ≤ m.support.card →
      ∃! a, a ∈ selectedReturnWordSet P 2 O (L.forcing U U U 0 b) ∧ (m = a ∨ m = -a)) ∧
    (∀ m ∈ selectedReturnWordSet P 2 O (L.forcing U U U 0 b), 2 ≤ m.support.card →
      ∃! a, a ∈ selectedReturnWordSet P 2 O (L.forcing V V V 0 b) ∧ (m = a ∨ m = -a)) := by
  intro V
  constructor
  · intro m hm hcard
    obtain ⟨hm0, _, _, y, hy, u, v, hnz⟩ := selectedReturnWordSet_spec hm
    rw [foldedIntegerSource_shiftMean_eq_of_mixed L U first δM hδM b u v y hcard] at hnz
    exact selectedReturnWordSet_complete hsuppU hy u v hm0 hnz
  · intro m hm hcard
    obtain ⟨hm0, _, _, y, hy, u, v, hnz⟩ := selectedReturnWordSet_spec hm
    rw [← foldedIntegerSource_shiftMean_eq_of_mixed L U first δM hδM b u v y hcard] at hnz
    exact selectedReturnWordSet_complete hsuppV hy u v hm0 hnz

omit [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- The all-pure regime (`∀ m ∈ selectedReturnWordSet ..., m.support.card ≤ 1`)
is invariant under any smooth mean shift `V = U.shiftMean δM hδM`. -/
theorem selectedReturnWordSet_shiftMean_all_pure_iff
    (L : MixedPhysicalSite κ «ι» n M)
    (U : MixedPhysicalWeight κ n M) (first : U.hasLetterOrder 1)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (P : Finset κ) (O : Set X) (b : «ι»)
    (hsuppU : ∀ y ∈ O, ∀ u v, IntegerTableOn P 2 (L.forcing U U U 0 b u v y))
    (hsuppV : ∀ y ∈ O, ∀ u v, IntegerTableOn P 2
      (L.forcing (U.shiftMean δM hδM) (U.shiftMean δM hδM) (U.shiftMean δM hδM) 0 b u v y)) :
    let V := U.shiftMean δM hδM
    (∀ m ∈ selectedReturnWordSet P 2 O (L.forcing U U U 0 b), m.support.card ≤ 1) ↔
    (∀ m ∈ selectedReturnWordSet P 2 O (L.forcing V V V 0 b), m.support.card ≤ 1) := by
  intro V
  have horb := selectedReturnWordSet_shiftMean_mixed_orbit L U first δM hδM P O b hsuppU hsuppV
  constructor
  · intro hU m hm
    by_contra hlt
    have hcard : 2 ≤ m.support.card := by omega
    obtain ⟨a, ⟨ha, hsign⟩, _⟩ := horb.1 m hm hcard
    have hle := hU a ha
    rcases hsign with rfl | rfl
    · omega
    · rw [support_card_neg_eq] at hcard; omega
  · intro hV m hm
    by_contra hlt
    have hcard : 2 ≤ m.support.card := by omega
    obtain ⟨a, ⟨ha, hsign⟩, _⟩ := horb.2 m hm hcard
    have hle := hV a ha
    rcases hsign with rfl | rfl
    · omega
    · rw [support_card_neg_eq] at hcard; omega

end SpectrumTransport

/-! ## Section 4: Exact Formal-Mean Shift Identity & `MaterialGridMeanData.shiftMean` -/

section FormalMeanTransport

variable {κ «ι» J S F M : Type*} {n q : ℕ}
  [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

omit [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- Every oscillatory mode of a `MixedPrimaryCover` has nonzero integer label. -/
theorem MixedPrimaryCover.label_ne_zero
    {L : MixedPhysicalSite κ «ι» n M} {U : MixedPhysicalWeight κ n M}
    (cover : MixedPrimaryCover L U) (a : Fin U.weight.count) :
    U.label a ≠ 0 := by
  rcases cover.label a with h | h <;> rw [h] <;> simp

omit [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [CompactSpace M] in
private theorem inducedMetric_chart_inner_eq
    (P : M → Y) (e : OpenPartialHomeomorph M X) (z u v : X) :
    inner ℝ (actualVelocity (I := IM) P (e.symm z) (inverseChartTangent e z u))
      (actualVelocity (I := IM) P (e.symm z) (inverseChartTangent e z v)) =
      quarticPacketComponent e u v (inducedMetric (I := IM) P) z :=
  rfl

omit [T2Space M] [CompactSpace M] in
private theorem formalTrigMean_self_eq_mean_add_osc
    (W : MixedPhysicalWeight κ n M) (hnonzero : ∀ a : Fin W.weight.count, W.label a ≠ 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    let kW := W.carriers φ wave
    let TW := WeightCarrierTable.integer W.weight W.label φ wave
    Installation.formalTrigMean (physicalGramCoefficients kW kW e z u v) =
      quarticPacketComponent e u v (inducedMetric (I := IM) W.weight.mean) z +
      ∑ a : Fin W.weight.count, ∑ c : Fin W.weight.count,
        ((if W.label a = W.label c then
            (inner ℝ (realVelocityCoefficients TW e z u (some a)).1
                (realVelocityCoefficients TW e z v (some c)).1 +
              inner ℝ (realVelocityCoefficients TW e z u (some a)).2
                (realVelocityCoefficients TW e z v (some c)).2) / 2
          else 0) +
         (if W.label a + W.label c = 0 then
            (inner ℝ (realVelocityCoefficients TW e z u (some a)).1
                (realVelocityCoefficients TW e z v (some c)).1 -
              inner ℝ (realVelocityCoefficients TW e z u (some a)).2
                (realVelocityCoefficients TW e z v (some c)).2) / 2
          else 0)) := by
  classical
  intro kW TW
  have hsym (a : Fin W.weight.count) : (0 : κ →₀ ℤ) ≠ W.label a := (hnonzero a).symm
  have hkl (a : Fin W.weight.count) : kW.label a = W.label a := rfl
  rw [physicalGramCoefficients_mean kW kW e z u v]
  simp only [Fintype.sum_sum_type, Fintype.sum_option,
    jointVelocityLabels, jointLeftVelocity, jointRightVelocity,
    Sum.elim_inl, Sum.elim_inr, LiftedWeightCarriers.slotLabel, hkl,
    Prod.fst_zero, Prod.snd_zero, inner_zero_left, inner_zero_right,
    add_zero, zero_add, sub_self, zero_div, ite_self, Finset.sum_const_zero]
  simp only [hnonzero, hsym, ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero]
  congr 1
  have hL : (realVelocityCoefficients TW e z u none).1 =
      actualVelocity (I := IM) W.weight.mean (e.symm z) (inverseChartTangent e z u) := by
    have h := congrArg Prod.fst (fullIntegerVelocityOperators_apply TW e z u none)
    rw [fullIntegerVelocityOperators_none_eq] at h
    exact h.symm
  have hR : (realVelocityCoefficients TW e z v none).1 =
      actualVelocity (I := IM) W.weight.mean (e.symm z) (inverseChartTangent e z v) := by
    have h := congrArg Prod.fst (fullIntegerVelocityOperators_apply TW e z v none)
    rw [fullIntegerVelocityOperators_none_eq] at h
    exact h.symm
  rw [← inducedMetric_chart_inner_eq W.weight.mean e z u v, ← hL, ← hR]
  ring

omit [T2Space M] [CompactSpace M] in
private theorem formalTrigMean_shiftMean_sub
    (U : MixedPhysicalWeight κ n M) (hnonzero : ∀ a : Fin U.weight.count, U.label a ≠ 0)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    let V := U.shiftMean δM hδM
    let kU := U.carriers φ wave
    let kV := V.carriers φ wave
    Installation.formalTrigMean (physicalGramCoefficients kV kV e z u v) -
      Installation.formalTrigMean (physicalGramCoefficients kU kU e z u v) =
      quarticPacketComponent e u v
        (metricCrossTerm (I := IM) U.weight.mean δM + inducedMetric (I := IM) δM) z := by
  intro V kU kV
  have hV := formalTrigMean_self_eq_mean_add_osc V hnonzero φ wave e z u v
  have hU := formalTrigMean_self_eq_mean_add_osc U hnonzero φ wave e z u v
  have hosc :
      (∑ a : Fin V.weight.count, ∑ c : Fin V.weight.count,
        ((if V.label a = V.label c then
            (inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer V.weight V.label φ wave) e z u (some a)).1
                (realVelocityCoefficients (WeightCarrierTable.integer V.weight V.label φ wave) e z v (some c)).1 +
              inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer V.weight V.label φ wave) e z u (some a)).2
                (realVelocityCoefficients (WeightCarrierTable.integer V.weight V.label φ wave) e z v (some c)).2) / 2
          else 0) +
         (if V.label a + V.label c = 0 then
            (inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer V.weight V.label φ wave) e z u (some a)).1
                (realVelocityCoefficients (WeightCarrierTable.integer V.weight V.label φ wave) e z v (some c)).1 -
              inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer V.weight V.label φ wave) e z u (some a)).2
                (realVelocityCoefficients (WeightCarrierTable.integer V.weight V.label φ wave) e z v (some c)).2) / 2
          else 0))) =
      (∑ a : Fin U.weight.count, ∑ c : Fin U.weight.count,
        ((if U.label a = U.label c then
            (inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z u (some a)).1
                (realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z v (some c)).1 +
              inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z u (some a)).2
                (realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z v (some c)).2) / 2
          else 0) +
         (if U.label a + U.label c = 0 then
            (inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z u (some a)).1
                (realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z v (some c)).1 -
              inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z u (some a)).2
                (realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z v (some c)).2) / 2
          else 0))) := rfl
  rw [hV, hU, hosc, add_sub_add_right_eq_sub]
  have hadd := inducedMetric_add U.weight.mean δM U.weight.meanSmooth hδM (e.symm z)
  have heval := congrArg
    (fun t : LinearMap.BilinForm ℝ (TangentSpace IM (e.symm z)) ↦
      t (inverseChartTangent e z u) (inverseChartTangent e z v)) hadd
  change quarticPacketComponent e u v (inducedMetric (I := IM) (U.weight.mean + δM)) z =
    quarticPacketComponent e u v (inducedMetric (I := IM) U.weight.mean) z +
      quarticPacketComponent e u v (metricCrossTerm (I := IM) U.weight.mean δM) z +
      quarticPacketComponent e u v (inducedMetric (I := IM) δM) z at heval
  change quarticPacketComponent e u v (inducedMetric (I := IM) (U.weight.mean + δM)) z -
    quarticPacketComponent e u v (inducedMetric (I := IM) U.weight.mean) z =
    quarticPacketComponent e u v (metricCrossTerm (I := IM) U.weight.mean δM) z +
      quarticPacketComponent e u v (inducedMetric (I := IM) δM) z
  linarith only [heval]

omit [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- Exact formal-mean shift identity: whenever every oscillatory mode of `U`
has nonzero integer label (automatic from `MixedPrimaryCover`), shifting `U.mean`
by any smooth `δM` changes the quadratic formal mean globally and pointwise by
exactly `-(metricCrossTerm U.weight.mean δM + inducedMetric δM)`. -/
theorem formalMean_shiftMean_eq
    (L : MixedPhysicalSite κ «ι» n M)
    (U : MixedPhysicalWeight κ n M) (hnonzero : ∀ a : Fin U.weight.count, U.label a ≠ 0)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (b : «ι») (u v z : X) :
    let V := U.shiftMean δM hδM
    (mixedChartLift L V V V 0).formalMean b (L.chart b) u v z =
      (mixedChartLift L U U U 0).formalMean b (L.chart b) u v z -
        quarticPacketComponent (L.chart b) u v
          (metricCrossTerm (I := IM) U.weight.mean δM + inducedMetric (I := IM) δM) z := by
  intro V
  have hsub := formalTrigMean_shiftMean_sub U hnonzero δM hδM (L.phase b) (L.wavelength b)
    (L.chart b) z u v
  change quarticPacketComponent (L.chart b) u v L.demand.val z -
      Installation.formalTrigMean (physicalGramCoefficients (V.carriers (L.phase b) (L.wavelength b))
        (V.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v) =
    (quarticPacketComponent (L.chart b) u v L.demand.val z -
      Installation.formalTrigMean (physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
        (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v)) -
      quarticPacketComponent (L.chart b) u v
        (metricCrossTerm (I := IM) U.weight.mean δM + inducedMetric (I := IM) δM) z
  linarith only [hsub]

omit [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- `MixedPrimaryCover` corollary of `formalMean_shiftMean_eq`. -/
theorem formalMean_shiftMean_eq_of_cover
    (L : MixedPhysicalSite κ «ι» n M)
    (U : MixedPhysicalWeight κ n M) (cover : MixedPrimaryCover L U)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (b : «ι») (u v z : X) :
    let V := U.shiftMean δM hδM
    (mixedChartLift L V V V 0).formalMean b (L.chart b) u v z =
      (mixedChartLift L U U U 0).formalMean b (L.chart b) u v z -
        quarticPacketComponent (L.chart b) u v
          (metricCrossTerm (I := IM) U.weight.mean δM + inducedMetric (I := IM) δM) z :=
  formalMean_shiftMean_eq L U cover.label_ne_zero δM hδM b u v z

omit [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- Exact formal-mean shift identity for `V = U.displaced B C x y`. -/
theorem formalMean_displaced_eq
    (L : MixedPhysicalSite κ «ι» n M)
    (U : MixedPhysicalWeight κ n M) (cover : MixedPrimaryCover L U)
    (B C : QuarticWeight n M) (x y : ℝ) (b : «ι») (u v z : X) :
    let V := U.displaced B C x y
    let δM := x • B.field + y • C.field
    (mixedChartLift L V V V 0).formalMean b (L.chart b) u v z =
      (mixedChartLift L U U U 0).formalMean b (L.chart b) u v z -
        quarticPacketComponent (L.chart b) u v
          (metricCrossTerm (I := IM) U.weight.mean δM + inducedMetric (I := IM) δM) z :=
  formalMean_shiftMean_eq_of_cover L U cover (x • B.field + y • C.field)
    ((contMDiff_const_rescale _ (quarticWeight_field_smooth_local B) x).add
      (contMDiff_const_rescale _ (quarticWeight_field_smooth_local C) y))
    b u v z

private theorem pair_derivative_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : X → V} {z : X} {k : ℕ}
    (hf : ContDiffAt ℝ k f z) (hg : ContDiffAt ℝ k g z) :
    ‖iteratedFDeriv ℝ k (f + g) z‖ ≤
      ‖iteratedFDeriv ℝ k f z‖ + ‖iteratedFDeriv ℝ k g z‖ := by
  rw [iteratedFDeriv_add_apply hf hg]
  exact norm_add_le _ _

private theorem quarticComponentJet_add {f g : X → ℝ} {z : X} {k : ℕ} {δ c d : ℝ}
    (F₀ : QuarticComponentJet f z k δ c) (G₀ : QuarticComponentJet g z k δ d) (hδ : 0 ≤ δ) :
    Nonempty (QuarticComponentJet (fun y ↦ f y + g y) z k δ (c + d)) := by
  have hf := F₀.reg.contDiffAt (F₀.isOpen.mem_nhds F₀.mem)
  have hg := G₀.reg.contDiffAt (G₀.isOpen.mem_nhds G₀.mem)
  have mem : z ∈ F₀.window ∩ G₀.window := ⟨F₀.mem, G₀.mem⟩
  have op := F₀.isOpen.inter G₀.isOpen
  refine ⟨⟨_, op, mem, (hf.add hg).contDiffWithinAt, ?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k op mem]
  have a := F₀.bound
  have b := G₀.bound
  rw [iteratedFDerivWithin_of_isOpen k F₀.isOpen F₀.mem] at a
  rw [iteratedFDerivWithin_of_isOpen k G₀.isOpen G₀.mem] at b
  refine (mul_le_mul_of_nonneg_left (pair_derivative_add hf hg) (pow_nonneg hδ k)).trans ?_
  linarith only [a, b]

private theorem meanObservationPrice_add_le {f g : X → Y} {z : X} (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    meanObservationPrice (f + g) z m δ ≤
      meanObservationPrice f z m δ + meanObservationPrice g z m δ := by
  unfold meanObservationPrice
  apply max_le
  · rw [Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    simp only [norm_iteratedFDeriv_fderiv]
    have h := pair_derivative_add (k := j.val + 1) (hf.of_le (by simp)) (hg.of_le (by simp))
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hδ j.val)).trans_eq (mul_add _ _ _)

omit [T2Space M] [CompactSpace M] in
private theorem normalMeanReading_mono {G : M → Y} {e : OpenPartialHomeomorph M X}
    {σ : ℝ} {P : QuarticMeanField n M} {O W : Set X} {read : X → X → X → ℝ}
    (live : NormalMeanReading G e σ P O read) (sub : W ⊆ O) :
    NormalMeanReading G e σ P W read := by
  rcases live with ⟨MChart, inside, same, ann⟩ | outside
  · exact NormalMeanReading.active MChart (sub.trans inside) (same.mono sub) (fun z hz ↦ ann z (sub hz))
  · exact NormalMeanReading.inactive fun z hz h ↦ outside z (sub hz) h

omit [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
private theorem smoothMeanChart_local (L : MixedPhysicalSite κ «ι» n M)
    (a : «ι») (z : X) (hz : z ∈ L.obs a) (P : QuarticMeanField n M) :
    ContDiffAt ℝ ∞ (P.field ∘ ((L.chart a).symm : X → M)) z := by
  have target := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff a) (L.center a) L.scale hz
  have inverse := contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (L.atlas.smoothChart a) (L.center a) L.scale) target
  exact (P.smooth.contMDiffAt.comp z inverse).contDiffAt

/-- Stripped normal-mean representation data for an arbitrary smooth tensor
`H : TensorSection (I := IM) (M := M)` on a site `L` at derivative grade `grade`.
Independent of solver rates, seed budgets, and Fourier palettes. -/
structure MeanShiftTensorData (L : MixedPhysicalSite κ «ι» n M)
    (grade : ℕ) (H : TensorSection (I := IM) (M := M)) where
  count : ℕ
  summands : Fin count → QuarticMeanField n M
  value : «ι» → X → ℝ
  error : «ι» → X → ℕ → ℝ
  movement : ∀ a z, z ∈ L.obs a →
    meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘
      ((L.chart a).symm : X → M)) z grade L.δ ≤ value a z
  remaining : ∀ a z, z ∈ L.obs a → ∀ k ≤ grade, ∀ u v : X,
    ∃ (O : Set X) (read : Fin count → X → X → X → ℝ) (continuum : X → ℝ) (left right : ℝ),
      IsOpen O ∧ z ∈ O ∧
      (∀ t ∈ Finset.univ, NormalMeanReading L.G (L.chart a) L.slope (summands t) O (read t)) ∧
      left + right ≤ error a z k * (‖u‖ * ‖v‖) ∧
      Nonempty (QuarticComponentJet
        (fun x ↦ quarticPacketComponent (L.chart a) u v H x - continuum x) z k L.δ left) ∧
      Nonempty (QuarticComponentJet
        (fun x ↦ continuum x - ∑ t, read t u v x) z k L.δ right)

/-- Zero-summand constructor for `MeanShiftTensorData` when `H` itself is absorbed
directly into the remainder budget `error`. -/
def MeanShiftTensorData.of_zero_summands
    {L : MixedPhysicalSite κ «ι» n M} {grade : ℕ} {H : TensorSection (I := IM) (M := M)}
    (error : «ι» → X → ℕ → ℝ)
    (hjet : ∀ a z, z ∈ L.obs a → ∀ k ≤ grade, ∀ u v : X,
      Nonempty (QuarticComponentJet (quarticPacketComponent (L.chart a) u v H)
        z k L.δ (error a z k * (‖u‖ * ‖v‖)))) :
    MeanShiftTensorData L grade H where
  count := 0
  summands := Fin.elim0
  value := fun _ _ ↦ 0
  error := error
  movement := fun a z _ ↦ by
    have hzero : (finiteNormalMean (Finset.univ : Finset (Fin 0))
        (Fin.elim0 : Fin 0 → QuarticMeanField n M)).field ∘
        ((L.chart a).symm : X → M) = 0 := by
      funext x
      change (∑ l ∈ (Finset.univ : Finset (Fin 0)), (Fin.elim0 l : QuarticMeanField n M).field)
        ((L.chart a).symm x) = 0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Pi.zero_apply]
    rw [hzero]
    unfold meanObservationPrice
    apply max_le
    · simp only [Pi.zero_apply, norm_zero, le_rfl]
    · apply Finset.sum_nonpos
      intro j _
      have hf0 : fderiv ℝ (0 : X → Y) = 0 := by
        funext x
        change fderiv ℝ (Function.const X (0 : Y)) x = 0
        rw [fderiv_const]
        rfl
      have h0 : iteratedFDeriv ℝ j.val (0 : X → (X →L[ℝ] Y)) z = 0 := by
        cases h : j.val with
        | zero => ext; simp
        | succ k =>
          rw [show (0 : X → (X →L[ℝ] Y)) = fun _ ↦ 0 from rfl,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
          rfl
      rw [hf0, h0, norm_zero, mul_zero]
  remaining := fun a z hz k hk u v ↦ by
    obtain ⟨J⟩ := hjet a z hz k hk u v
    refine ⟨Set.univ, Fin.elim0, fun _ ↦ 0, error a z k * (‖u‖ * ‖v‖), 0,
      isOpen_univ, Set.mem_univ z, fun t _ ↦ Fin.elim0 t, by linarith, ?_, ?_⟩
    · simpa only [sub_zero] using Nonempty.intro J
    · refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ z, by
        simpa only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using
          (contDiffWithinAt_const (c := (0 : ℝ))), ?_⟩⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (Set.mem_univ z)]
      have h0 : iteratedFDeriv ℝ k (fun _ : X ↦ (0 : ℝ)) z = 0 := by
        cases k with
        | zero => ext; simp
        | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; rfl
      rw [h0, norm_zero, mul_zero]

/-- Combine two `MeanShiftTensorData` packets additively (e.g. for decomposing
a displaced shift `x • B + y • C` into individual tensor components). -/
def MeanShiftTensorData.add
    {L : MixedPhysicalSite κ «ι» n M} {grade : ℕ} {H₁ H₂ : TensorSection (I := IM) (M := M)}
    (D₁ : MeanShiftTensorData L grade H₁) (D₂ : MeanShiftTensorData L grade H₂) :
    MeanShiftTensorData L grade (H₁ + H₂) := by
  classical
  let Idx := Fin D₁.count ⊕ Fin D₂.count
  let pick : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let both : Idx → QuarticMeanField n M := Sum.elim D₁.summands D₂.summands
  let means : Fin (Fintype.card Idx) → QuarticMeanField n M := fun l ↦ both (pick l)
  have hδ : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
  refine ⟨Fintype.card Idx, means, fun a z ↦ D₁.value a z + D₂.value a z,
    fun a z k ↦ D₁.error a z k + D₂.error a z k, ?_, ?_⟩
  · intro a z hz
    let P := finiteNormalMean Finset.univ D₁.summands
    let Q := finiteNormalMean Finset.univ D₂.summands
    have hfields : (finiteNormalMean Finset.univ means).field = P.field + Q.field := by
      change (∑ l, (both (pick l)).field) = _
      rw [pick.sum_comp (fun k ↦ (both k).field)]
      simp only [Idx, Fintype.sum_sum_type, both, Sum.elim_inl, Sum.elim_inr, P, Q, finiteNormalMean]
    rw [hfields]
    exact (meanObservationPrice_add_le grade hδ
      (smoothMeanChart_local L a z hz P) (smoothMeanChart_local L a z hz Q)).trans
      (add_le_add (D₁.movement a z hz) (D₂.movement a z hz))
  · intro a z hz k hk u v
    obtain ⟨O₁, r₁, f₁, c₁, d₁, op₁, mem₁, act₁, pay₁, ⟨left₁⟩, ⟨right₁⟩⟩ := D₁.remaining a z hz k hk u v
    obtain ⟨O₂, r₂, f₂, c₂, d₂, op₂, mem₂, act₂, pay₂, ⟨left₂⟩, ⟨right₂⟩⟩ := D₂.remaining a z hz k hk u v
    let row : Idx → X → X → X → ℝ := Sum.elim r₁ r₂
    let read := fun l s t y ↦ row (pick l) s t y
    let cont := fun y ↦ f₁ y + f₂ y
    refine ⟨O₁ ∩ O₂, read, cont, c₁ + c₂, d₁ + d₂, op₁.inter op₂, ⟨mem₁, mem₂⟩, ?_, ?_, ?_, ?_⟩
    · intro l _
      have live (p : Idx) : NormalMeanReading L.G (L.chart a) L.slope (both p) (O₁ ∩ O₂) (row p) := by
        cases p with
        | inl t => exact normalMeanReading_mono (act₁ t (Finset.mem_univ _)) Set.inter_subset_left
        | inr t => exact normalMeanReading_mono (act₂ t (Finset.mem_univ _)) Set.inter_subset_right
      exact live (pick l)
    · linarith only [pay₁, pay₂]
    · have heq : (fun y ↦ quarticPacketComponent (L.chart a) u v (H₁ + H₂) y - cont y) =
          fun y ↦ (quarticPacketComponent (L.chart a) u v H₁ y - f₁ y) +
            (quarticPacketComponent (L.chart a) u v H₂ y - f₂ y) := by
        funext y
        change (quarticPacketComponent (L.chart a) u v H₁ y +
          quarticPacketComponent (L.chart a) u v H₂ y) - (f₁ y + f₂ y) = _
        ring
      rw [heq]
      exact quarticComponentJet_add left₁ left₂ hδ
    · have heq : (fun y ↦ cont y - ∑ l, read l u v y) =
          fun y ↦ (f₁ y - ∑ l, r₁ l u v y) + (f₂ y - ∑ l, r₂ l u v y) := by
        funext y
        dsimp only [read, cont]
        rw [pick.sum_comp (fun p ↦ row p u v y)]
        simp only [Idx, Fintype.sum_sum_type, row, Sum.elim_inl, Sum.elim_inr]
        ring
      rw [heq]
      exact quarticComponentJet_add right₁ right₂ hδ

/-- Construct `MaterialGridMeanData` for `V = U.shiftMean δM hδM` at `i = 0` by
combining `A : MaterialGridMeanData ... U U U 0` with a `MeanShiftTensorData`
packet for the smooth shift tensor `-(metricCrossTerm U.weight.mean δM + inducedMetric δM)`.
Uses `formalMean_shiftMean_eq` so no oscillatory modes enter the shift correction. -/
def MaterialGridMeanData.shiftMean
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite κ «ι» n M)
    (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    {U : MixedPhysicalWeight κ n M}
    (A : MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw U U U 0)
    (hnonzero : ∀ a : Fin U.weight.count, U.label a ≠ 0)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (corr : MeanShiftTensorData (site.withMaterialPhases phase wave)
      (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0)
      (-(metricCrossTerm (I := IM) U.weight.mean δM + inducedMetric (I := IM) δM)))
    (hPos : let T := site.withMaterialPhases phase wave
      ∀ a z, z ∈ T.obs a →
        (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * (A.value a z + corr.value a z) ≤
          (raw.meanMovement 0 : ℝ) *
            (site.amplitude ^ ((((0 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) *
              T.δ ^ (-3 * ((0 : Fin 3).succ.val : ℝ) / 2)))
    (hErr : let T := site.withMaterialPhases phase wave
      ∀ a z, z ∈ T.obs a → ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0,
        (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * (A.error a z k + corr.error a z k) ≤
          (raw.meanError 0 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ))
    (hJets : let T := site.withMaterialPhases phase wave
      let d := nativeGridFeedbackDepth n r
      let Q := raw.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
      let R := fun t : Fin 3 ↦ (rates t).buffered
      let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
        r m R Q (nativeGridCountRate «ι» n)
      let τ := P.β + P.η
      let grade₀ := quarticFeedbackBase m d 0
      let coarseRadius := Real.sqrt (site.amplitude ^ blockExponent r)
      ∀ a z, z ∈ T.obs a →
        ∃ (feeA : Fin A.count → ℝ) (feeC : Fin corr.count → ℝ),
          (raw.mean 0).Pays site.amplitude T.δ τ 1 ((∑ u, feeA u) + (∑ u, feeC u)) ∧
          (∀ u t, t ≤ grade₀ + 2 →
            coarseRadius ^ t * ‖iteratedFDeriv ℝ (t + 1) ((A.summands u).field ∘ ((T.chart a).symm : X → M)) z‖ ≤
              feeA u) ∧
          (∀ u t, t ≤ grade₀ + 2 →
            coarseRadius ^ t * ‖iteratedFDeriv ℝ (t + 1) ((corr.summands u).field ∘ ((T.chart a).symm : X → M)) z‖ ≤
              feeC u)) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw
      (U.shiftMean δM hδM) (U.shiftMean δM hδM) (U.shiftMean δM hδM) 0 := by
  classical
  let T := site.withMaterialPhases phase wave
  let V := U.shiftMean δM hδM
  let grade₀ := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
  let Idx := Fin A.count ⊕ Fin corr.count
  let pick : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let both : Idx → QuarticMeanField n M := Sum.elim A.summands corr.summands
  let means : Fin (Fintype.card Idx) → QuarticMeanField n M := fun l ↦ both (pick l)
  have hδ : 0 ≤ T.δ := Real.rpow_nonneg T.positive.le _
  refine ⟨Fintype.card Idx, means, fun a z ↦ A.value a z + corr.value a z,
    fun a z k ↦ A.error a z k + corr.error a z k, ?_, ?_, ?_, ?_, ?_⟩
  · intro a z hz
    let P := finiteNormalMean Finset.univ A.summands
    let Q := finiteNormalMean Finset.univ corr.summands
    have hfields : (finiteNormalMean Finset.univ means).field = P.field + Q.field := by
      change (∑ l, (both (pick l)).field) = _
      rw [pick.sum_comp (fun k ↦ (both k).field)]
      simp only [Idx, Fintype.sum_sum_type, both, Sum.elim_inl, Sum.elim_inr, P, Q, finiteNormalMean]
    rw [hfields]
    exact (meanObservationPrice_add_le grade₀ hδ
      (smoothMeanChart_local T a z hz P) (smoothMeanChart_local T a z hz Q)).trans
      (add_le_add (A.movement a z hz) (corr.movement a z hz))
  · intro a z hz k hk u v
    obtain ⟨O₀, r₀, f₀, c₀, d₀, op₀, mem₀, act₀, pay₀, ⟨left₀⟩, ⟨right₀⟩⟩ := A.remaining a z hz k hk u v
    obtain ⟨O₁, r₁, f₁, c₁, d₁, op₁, mem₁, act₁, pay₁, ⟨left₁⟩, ⟨right₁⟩⟩ := corr.remaining a z hz k hk u v
    let row : Idx → X → X → X → ℝ := Sum.elim r₀ r₁
    let read := fun l s t y ↦ row (pick l) s t y
    let cont := fun y ↦ f₀ y + f₁ y
    refine ⟨O₀ ∩ O₁, read, cont, c₀ + c₁, d₀ + d₁, op₀.inter op₁, ⟨mem₀, mem₁⟩, ?_, ?_, ?_, ?_⟩
    · intro l _
      have live (p : Idx) : NormalMeanReading T.G (T.chart a) T.slope (both p) (O₀ ∩ O₁) (row p) := by
        cases p with
        | inl t => exact normalMeanReading_mono (act₀ t (Finset.mem_univ _)) Set.inter_subset_left
        | inr t => exact normalMeanReading_mono (act₁ t (Finset.mem_univ _)) Set.inter_subset_right
      exact live (pick l)
    · linarith only [pay₀, pay₁]
    · have heq : (fun y ↦ (mixedChartLift T V V V 0).formalMean a (T.chart a) u v y - cont y) =
          fun y ↦ ((mixedChartLift T U U U 0).formalMean a (T.chart a) u v y - f₀ y) +
            (quarticPacketComponent (T.chart a) u v
              (-(metricCrossTerm (I := IM) U.weight.mean δM + inducedMetric (I := IM) δM)) y - f₁ y) := by
        funext y
        have hfm := formalMean_shiftMean_eq T U hnonzero δM hδM a u v y
        have hneg : quarticPacketComponent (T.chart a) u v
            (-(metricCrossTerm (I := IM) U.weight.mean δM + inducedMetric (I := IM) δM)) y =
            -quarticPacketComponent (T.chart a) u v
              (metricCrossTerm (I := IM) U.weight.mean δM + inducedMetric (I := IM) δM) y := rfl
        rw [hfm, hneg]
        dsimp only [cont]
        ring
      rw [heq]
      exact quarticComponentJet_add left₀ left₁ hδ
    · have heq : (fun y ↦ cont y - ∑ l, read l u v y) =
          fun y ↦ (f₀ y - ∑ l, r₀ l u v y) + (f₁ y - ∑ l, r₁ l u v y) := by
        funext y
        dsimp only [read, cont]
        rw [pick.sum_comp (fun p ↦ row p u v y)]
        simp only [Idx, Fintype.sum_sum_type, row, Sum.elim_inl, Sum.elim_inr]
        ring
      rw [heq]
      exact quarticComponentJet_add right₀ right₁ hδ
  · intro a z hz
    exact hPos a z hz
  · intro a z hz k hk
    exact hErr a z hz k hk
  · intro l hl a z hz
    have hl0 : l = 0 := Fin.ext (by
      have := congrArg Fin.val hl
      simpa using this)
    subst hl0
    obtain ⟨feeA, feeC, hpay, hA, hC⟩ := hJets a z hz
    let feeBoth : Idx → ℝ := Sum.elim feeA feeC
    refine ⟨fun u ↦ feeBoth (pick u), ?_, ?_⟩
    · rw [pick.sum_comp feeBoth]
      simpa only [Fin.val_zero, zero_add, Idx, Fintype.sum_sum_type, feeBoth, Sum.elim_inl, Sum.elim_inr] using hpay
    · intro u t ht
      change Real.sqrt (site.amplitude ^ blockExponent r) ^ t *
          ‖iteratedFDeriv ℝ (t + 1) ((both (pick u)).field ∘ ((T.chart a).symm : X → M)) z‖ ≤
        feeBoth (pick u)
      cases hpu : pick u with
      | inl i => exact hA i t ht
      | inr i => exact hC i t ht

/-- Split-budget constructor for `MaterialGridMeanData.shiftMean`: whenever the
unperturbed packet `A` and the smooth-shift correction `corr` each pay their
own pre-allocated share of `raw.meanMovement 0`, `raw.meanError 0`, and
`raw.mean 0` (via `ForcingSeedRate.Pays.add`), `MaterialGridMeanData` for
`V = U.shiftMean δM hδM` follows immediately under the **same** `raw : NativeGridSeedCosts`. -/
def MaterialGridMeanData.shiftMean_of_split_budget
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite κ «ι» n M)
    (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    {U : MixedPhysicalWeight κ n M}
    (A : MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw U U U 0)
    (hnonzero : ∀ a : Fin U.weight.count, U.label a ≠ 0)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (corr : MeanShiftTensorData (site.withMaterialPhases phase wave)
      (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0)
      (-(metricCrossTerm (I := IM) U.weight.mean δM + inducedMetric (I := IM) δM)))
    (posA posC errA errC : ℝ≥0)
    (hposSum : (posA : ℝ) + (posC : ℝ) ≤ raw.meanMovement 0)
    (herrSum : (errA : ℝ) + (errC : ℝ) ≤ raw.meanError 0)
    (rateA rateC : ForcingSeedRate)
    (hcoefSum : (rateA.coefficient : ℝ) + (rateC.coefficient : ℝ) ≤ (raw.mean 0).coefficient)
    (hlossMax : max rateA.loss rateC.loss ≤ (raw.mean 0).loss)
    (hPosA : let T := site.withMaterialPhases phase wave
      ∀ a z, z ∈ T.obs a →
        (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * A.value a z ≤
          (posA : ℝ) * (site.amplitude ^ ((((0 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) *
            T.δ ^ (-3 * ((0 : Fin 3).succ.val : ℝ) / 2)))
    (hPosC : let T := site.withMaterialPhases phase wave
      ∀ a z, z ∈ T.obs a →
        (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * corr.value a z ≤
          (posC : ℝ) * (site.amplitude ^ ((((0 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) *
            T.δ ^ (-3 * ((0 : Fin 3).succ.val : ℝ) / 2)))
    (hErrA : let T := site.withMaterialPhases phase wave
      ∀ a z, z ∈ T.obs a → ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0,
        (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * A.error a z k ≤
          (errA : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ))
    (hErrC : let T := site.withMaterialPhases phase wave
      ∀ a z, z ∈ T.obs a → ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0,
        (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * corr.error a z k ≤
          (errC : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ))
    (hJetA : let T := site.withMaterialPhases phase wave
      let d := nativeGridFeedbackDepth n r
      let Q := raw.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
      let R := fun t : Fin 3 ↦ (rates t).buffered
      let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
        r m R Q (nativeGridCountRate «ι» n)
      let τ := P.β + P.η
      let grade₀ := quarticFeedbackBase m d 0
      let coarseRadius := Real.sqrt (site.amplitude ^ blockExponent r)
      ∀ a z, z ∈ T.obs a →
        ∃ feeA : Fin A.count → ℝ,
          rateA.Pays site.amplitude T.δ τ 1 (∑ u, feeA u) ∧
          ∀ u t, t ≤ grade₀ + 2 →
            coarseRadius ^ t * ‖iteratedFDeriv ℝ (t + 1) ((A.summands u).field ∘ ((T.chart a).symm : X → M)) z‖ ≤
              feeA u)
    (hJetC : let T := site.withMaterialPhases phase wave
      let d := nativeGridFeedbackDepth n r
      let Q := raw.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
      let R := fun t : Fin 3 ↦ (rates t).buffered
      let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
        r m R Q (nativeGridCountRate «ι» n)
      let τ := P.β + P.η
      let grade₀ := quarticFeedbackBase m d 0
      let coarseRadius := Real.sqrt (site.amplitude ^ blockExponent r)
      ∀ a z, z ∈ T.obs a →
        ∃ feeC : Fin corr.count → ℝ,
          rateC.Pays site.amplitude T.δ τ 1 (∑ u, feeC u) ∧
          ∀ u t, t ≤ grade₀ + 2 →
            coarseRadius ^ t * ‖iteratedFDeriv ℝ (t + 1) ((corr.summands u).field ∘ ((T.chart a).symm : X → M)) z‖ ≤
              feeC u) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw
      (U.shiftMean δM hδM) (U.shiftMean δM hδM) (U.shiftMean δM hδM) 0 := by
  let T := site.withMaterialPhases phase wave
  let d := nativeGridFeedbackDepth n r
  let Q := raw.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
  let R := fun t : Fin 3 ↦ (rates t).buffered
  let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
    r m R Q (nativeGridCountRate «ι» n)
  let τ := P.β + P.η
  have hτ : 0 ≤ τ := add_nonneg P.beta_pos.le P.eta_pos.le
  have hδPos : 0 < T.δ := Real.rpow_pos_of_pos T.positive _
  refine A.shiftMean j β basis site phase wave r m rates raw hnonzero δM hδM corr ?_ ?_ ?_
  · dsimp only
    intro a z hz
    have hfac : 0 ≤ site.amplitude ^ ((((0 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) *
        T.δ ^ (-3 * ((0 : Fin 3).succ.val : ℝ) / 2) :=
      mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg hδPos.le _)
    calc
      (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * (A.value a z + corr.value a z)
          = (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * A.value a z +
            (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * corr.value a z := by ring
      _ ≤ (posA : ℝ) * (site.amplitude ^ ((((0 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) *
              T.δ ^ (-3 * ((0 : Fin 3).succ.val : ℝ) / 2)) +
            (posC : ℝ) * (site.amplitude ^ ((((0 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) *
              T.δ ^ (-3 * ((0 : Fin 3).succ.val : ℝ) / 2)) :=
            add_le_add (hPosA a z hz) (hPosC a z hz)
      _ = ((posA : ℝ) + (posC : ℝ)) *
            (site.amplitude ^ ((((0 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) *
              T.δ ^ (-3 * ((0 : Fin 3).succ.val : ℝ) / 2)) := by ring
      _ ≤ (raw.meanMovement 0 : ℝ) *
            (site.amplitude ^ ((((0 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) *
              T.δ ^ (-3 * ((0 : Fin 3).succ.val : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hposSum hfac
  · dsimp only
    intro a z hz k hk
    have hfac : 0 ≤ site.amplitude ^ (2 + 1 / 8 : ℝ) := Real.rpow_nonneg site.positive.le _
    calc
      (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * (A.error a z k + corr.error a z k)
          = (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * A.error a z k +
            (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * corr.error a z k := by ring
      _ ≤ (errA : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ) +
            (errC : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ) :=
            add_le_add (hErrA a z hz k hk) (hErrC a z hz k hk)
      _ = ((errA : ℝ) + (errC : ℝ)) * site.amplitude ^ (2 + 1 / 8 : ℝ) := by ring
      _ ≤ (raw.meanError 0 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right herrSum hfac
  · dsimp only
    intro a z hz
    obtain ⟨feeA, hpayA, hA⟩ := hJetA a z hz
    obtain ⟨feeC, hpayC, hC⟩ := hJetC a z hz
    have hplus := ForcingSeedRate.Pays.add site.positive site.small hδPos hτ hpayA hpayC
    have hdom : (rateA.plus rateC).value site.amplitude T.δ τ 1 ≤
        (raw.mean 0).value site.amplitude T.δ τ 1 := by
      unfold ForcingSeedRate.value ForcingSeedRate.plus
      dsimp only
      rw [NNReal.coe_add]
      have hlossR : ((max rateA.loss rateC.loss : ℝ≥0) : ℝ) ≤ ((raw.mean 0).loss : ℝ) := hlossMax
      have hexp : site.amplitude ^ (-((max rateA.loss rateC.loss : ℝ≥0) : ℝ) * τ) ≤
          site.amplitude ^ (-((raw.mean 0).loss : ℝ) * τ) :=
        Real.rpow_le_rpow_of_exponent_ge site.positive site.small
          (by nlinarith [mul_le_mul_of_nonneg_right hlossR hτ])
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hcoefSum hexp (Real.rpow_nonneg site.positive.le _) (raw.mean 0).coefficient.2)
        (Real.rpow_nonneg hδPos.le _)
    exact ⟨feeA, feeC, ⟨hplus.nonneg, hplus.bound.trans hdom⟩, hA, hC⟩

/-- Direct specialization of `MaterialGridMeanData.shiftMean` to smooth
displacements `V = U.displaced B C x y`. -/
def MaterialGridMeanData.displaced
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite κ «ι» n M)
    (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    {U : MixedPhysicalWeight κ n M}
    (A : MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw U U U 0)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (B C : QuarticWeight n M) (x y : ℝ)
    (corr : MeanShiftTensorData (site.withMaterialPhases phase wave)
      (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0)
      (-(metricCrossTerm (I := IM) U.weight.mean (x • B.field + y • C.field) +
        inducedMetric (I := IM) (x • B.field + y • C.field))))
    (hPos : let T := site.withMaterialPhases phase wave
      ∀ a z, z ∈ T.obs a →
        (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * (A.value a z + corr.value a z) ≤
          (raw.meanMovement 0 : ℝ) *
            (site.amplitude ^ ((((0 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) *
              T.δ ^ (-3 * ((0 : Fin 3).succ.val : ℝ) / 2)))
    (hErr : let T := site.withMaterialPhases phase wave
      ∀ a z, z ∈ T.obs a → ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0,
        (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * (A.error a z k + corr.error a z k) ≤
          (raw.meanError 0 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ))
    (hJets : let T := site.withMaterialPhases phase wave
      let d := nativeGridFeedbackDepth n r
      let Q := raw.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
      let R := fun t : Fin 3 ↦ (rates t).buffered
      let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
        r m R Q (nativeGridCountRate «ι» n)
      let τ := P.β + P.η
      let grade₀ := quarticFeedbackBase m d 0
      let coarseRadius := Real.sqrt (site.amplitude ^ blockExponent r)
      ∀ a z, z ∈ T.obs a →
        ∃ (feeA : Fin A.count → ℝ) (feeC : Fin corr.count → ℝ),
          (raw.mean 0).Pays site.amplitude T.δ τ 1 ((∑ u, feeA u) + (∑ u, feeC u)) ∧
          (∀ u t, t ≤ grade₀ + 2 →
            coarseRadius ^ t * ‖iteratedFDeriv ℝ (t + 1) ((A.summands u).field ∘ ((T.chart a).symm : X → M)) z‖ ≤
              feeA u) ∧
          (∀ u t, t ≤ grade₀ + 2 →
            coarseRadius ^ t * ‖iteratedFDeriv ℝ (t + 1) ((corr.summands u).field ∘ ((T.chart a).symm : X → M)) z‖ ≤
              feeC u)) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw
      (U.displaced B C x y) (U.displaced B C x y) (U.displaced B C x y) 0 :=
  A.shiftMean j β basis site phase wave r m rates raw cover.label_ne_zero
    (x • B.field + y • C.field)
    ((contMDiff_const_rescale _ (quarticWeight_field_smooth_local B) x).add
      (contMDiff_const_rescale _ (quarticWeight_field_smooth_local C) y))
    corr hPos hErr hJets

end FormalMeanTransport

end CriticalEmbedding.Convergence
end
