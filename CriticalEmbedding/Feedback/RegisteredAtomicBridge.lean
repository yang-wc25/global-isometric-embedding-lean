import CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure
import CriticalEmbedding.Feedback.RegisteredAtomicBlockPrice
import CriticalEmbedding.Feedback.RegisteredInstalledOwnerVisits
import CriticalEmbedding.Feedback.RegisteredWidePaidRoom

/-! The pre-state menu and independent charge for the measured order are chosen
before the failed state. The output grade of the actual packet is the next
block grade, not the observer order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.RegisteredAtomicBridge

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2SplitFourthTensor
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure
open CriticalEmbedding.Feedback.Neon2MeasuredRootEntrance
open CriticalEmbedding.Feedback.Neon2PrimarySplitGlue
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)
variable {I M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype I] [DecidableEq I]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "X" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Weight" => MixedPhysicalWeight Reg n M

structure RegisteredAtomicTier where
  rawRates : Fin 3 → MixedInverseRates
  kernels : Fin 3 → MaterialGridKernelCosts
  stable : ∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i
  C_prim : ℝ≥0
  C_cnt : ℝ≥0
  L_cnt : ℝ≥0
  C_mean0 : ℝ≥0
  C_P : ℝ≥0
  C_M : ℝ≥0
  freq : ℝ≥0
  K_slow : ℝ≥0
  C_err : ℝ≥0
  rawCost₀ : NativeGridSeedCosts
  γ_err : ℝ
  hγ : 2 ≤ γ_err
  fraction : Pos
  fee : ℝ
  hfee : 1 ≤ fee

variable (atlas : BufferedScalarAtlas I n M) (geo : MixedPriceGeometry atlas)

def atomicSampling (r : ℕ) (offer : RegisteredAtomicTier basis) : PhysicalFeedbackParameters n r :=
  let m₀ := samplingGrade r
  let rawRates := offer.rawRates
  let C_prim := offer.C_prim
  let C_cnt := offer.C_cnt
  let L_cnt := offer.L_cnt
  let C_mean0 := offer.C_mean0
  let C_P := offer.C_P
  let freq := offer.freq
  let K_slow := offer.K_slow
  let fee := offer.fee
  let hfee := offer.hfee
  let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  let depthₛ := nativeGridFeedbackDepth n r
  let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
  let cutsₛ := nativeGridCountRate I n
  let win := geo
  let pricesOf := fun K : NativeGridSeedCosts =>
    K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let bookOf := fun K : NativeGridSeedCosts =>
    prepaidGridBook (κ := Reg) («ι» := I) (q := q) (M := M) j dual basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
  let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
  let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
  let singleCount₀ := historyFineCellRate I n (pricesOf cost₁).primaryCount
  let src₀ := ((bookOf cost₁).1 0).positiveRate
  let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
  let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
  let middle₁ := historyFineReturnBook cost₁ 0 extra₀
  let singleCount₁ := historyFineCellRate I n (pricesOf middle₁).primaryCount
  let src₁ := ((bookOf middle₁).1 1).positiveRate
  let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
  let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
  twoTierSampling (q := q) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P

def atomicLimit (r : ℕ) (offer : RegisteredAtomicTier basis) : Pos :=
  let m₀ := samplingGrade r
  let rawRates := offer.rawRates
  let kernels := offer.kernels
  let C_prim := offer.C_prim
  let C_cnt := offer.C_cnt
  let L_cnt := offer.L_cnt
  let C_mean0 := offer.C_mean0
  let C_P := offer.C_P
  let C_M := offer.C_M
  let freq := offer.freq
  let K_slow := offer.K_slow
  let C_err := offer.C_err
  let rawCost₀ := offer.rawCost₀
  let γ_err := offer.γ_err
  let hγ := offer.hγ
  let fraction := offer.fraction
  let fee := offer.fee
  let hfee := offer.hfee
  let win := geo
  let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  (exists_twoTier_atomic_entry_limit (q := q) j dual basis atlas win r m₀ rawRates
    kernels cost₁ C_P C_M (rawCost₀.meanError 0) freq K_slow C_err γ_err hγ fraction).choose

/- The precise data actually consumed by the two-tier theorem. No extra
claim about a rectified history or a unit slope is assumed. -/
def RealizedAtomicLayers
    (blocks : PhysicalTransferBlocks atlas) (c : I → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Target) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1) (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M))
    (windows : FeedbackMaterialWindows atlas Reg) (offer : RegisteredAtomicTier basis) : Prop :=
  let m₀ := samplingGrade r
  let rawRates := offer.rawRates
  let kernels := offer.kernels
  let C_prim := offer.C_prim
  let C_cnt := offer.C_cnt
  let L_cnt := offer.L_cnt
  let C_mean0 := offer.C_mean0
  let C_P := offer.C_P
  let C_M := offer.C_M
  let freq := offer.freq
  let K_slow := offer.K_slow
  let C_err := offer.C_err
  let rawCost₀ := offer.rawCost₀
  let γ_err := offer.γ_err
  let hγ := offer.hγ
  let fraction := offer.fraction
  let fee := offer.fee
  let hfee := offer.hfee
  let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  let depthₛ := nativeGridFeedbackDepth n r
  let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
  let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
  let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
  let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
  let cutsₛ := nativeGridCountRate I n
  let win := windows.geometry
  let pricesOf := fun K : NativeGridSeedCosts =>
    K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let bookOf := fun K : NativeGridSeedCosts =>
    prepaidGridBook (κ := Reg) («ι» := I) (q := q) (M := M) j dual basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
  let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
  let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
  let singleCount₀ := historyFineCellRate I n (pricesOf cost₁).primaryCount
  let src₀ := ((bookOf cost₁).1 0).positiveRate
  let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
  let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
  let middle₁ := historyFineReturnBook cost₁ 0 extra₀
  let singleCount₁ := historyFineCellRate I n (pricesOf middle₁).primaryCount
  let src₁ := ((bookOf middle₁).1 1).positiveRate
  let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
  let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
  let K₁p := twoTierCost₁Padded (q := q) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let mid₁p := twoTierMiddle₁Padded (q := q) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let K₂f := twoTierCost₂Final (q := q) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let samp := twoTierSampling (q := q) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let τ := samp.β + samp.η
  let e := blockExponent r
  let fine := e + 2 * samp.β
  let L_A := twoTierTightLoss (q := q) j dual basis atlas win r m₀ rawRates cost₁
  let site := reachedMixedPhysicalSite atlas blocks c s hs g Fstar smooth μ hμ unit r samp p windows
  let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
  ∃ (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (origin : I → CriticalEmbedding.E n) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box)
    (U : MixedPhysicalWeight Reg n M)
    (coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U),
    let live := site.withMaterialPhases phase wave
    let Cuts := (Finset.univ ×ˢ box : Finset (I × (Fin n → ℤ)))
    U.weight.mean = 0 ∧
    Neon2TwoScale.HasOnlyLeftLabels U ∧
    (∀ a, ∃ k, coverU.primary a = Sum.inl k) ∧
    (∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z (blocks.block (r + 1)).grade
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) ∧
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₀ meshFine ((bookOf cost₁).2 0) τ 0 z) ∧
    ∃ (CU CP LU LP C L' : ℝ≥0),
      coverU.countRate ≤ C ∧ coverU.loss ≤ L' ∧
      CU + CP ≤ C ∧ LU ≤ L' ∧ LP ≤ L' ∧
      C ≤ C_cnt ∧ (L' : ℝ) ≤ (L_cnt : ℝ) * τ ∧
      (∀ x : M, ∃ PU : Finset Reg,
        (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
        ∀ t : Cuts,
          x ∈ tsupport (physicalGridPartition atlas site.center site.scale origin coarse box enough t) →
          fourierCellPrimaryPalette live U coverU t.val.1
            (nativeGridPaletteWindow live origin coarse t.val.1 t.val.2) ⊆ PU) ∧
      Nonempty (MaterialGridMeanData (q := q) j dual basis site phase wave r m₀ rawRates K₁p U U U 0) ∧
      (∀ (o : I) (idx : Fin n → ℤ),
        let z := nativeGridCenter (origin o) coarse idx
        let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
        let sec := nativeGridPaletteWindow live origin coarse o idx
        let pal := fourierCellPrimaryPalette live U coverU o sec
        closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
        ∀ l ∈ selectedReturnWordSet pal 2 mask (live.forcing U U U 0 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := q) live j dual basis (rawRates 0) (kernels 0)
          order₀ o l z (materialGridRadius n coarse) fine
          (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
      (let G₀ := historyMixedSpectrum live origin coarse box enough U U U 0 coverU
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
       ∃ solves₀ : ∀ a : Fin G₀.count, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
         SingleLetterOwnerSolve (q := q) j dual basis site phase wave G₀ r m₀ rawRates K₁p
           origin coarse (fun t : Cuts => t.val.2) freq K_slow C_err γ_err a,
         ∀ a ha, (solves₀ a ha).room ⊆ closure (localSourceSet site phase wave G₀ a)) ∧
      (∀ (Y_w : MixedPhysicalWeight Reg n M) (husesY : live.uses Y_w (live.forcing U U U 0)),
        (∀ (o : I) (idx : Fin n → ℤ),
          let z := nativeGridCenter (origin o) coarse idx
          let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
          let sec := nativeGridPaletteWindow live origin coarse o idx
          let pal := fourierCellPrimaryPalette live U coverU o sec
          closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
          ∀ l ∈ selectedReturnWordSet pal 3 mask (live.forcing U Y_w U 1 o),
          2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live j dual basis (rawRates 1) (kernels 1)
            order₁ o l z (materialGridRadius n coarse) fine
            (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
        (let G₁ := historyMixedSpectrum live origin coarse box enough U Y_w U 1 coverU
            (fun _ => husesY) (fun h => absurd h (by decide))
         ∃ solves₁ : ∀ a : Fin G₁.count, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
           SingleLetterOwnerSolve (q := q) j dual basis site phase wave G₁ r m₀ rawRates mid₁p
             origin coarse (fun t : Cuts => t.val.2) freq K_slow C_err γ_err a,
           ∀ a ha, (solves₁ a ha).room ⊆ closure (localSourceSet site phase wave G₁ a))) ∧
      (∀ (Y_w Z_w : MixedPhysicalWeight Reg n M)
         (husesY : live.uses Y_w (live.forcing U U U 0))
         (husesZ : live.uses Z_w (live.forcing U Y_w U 1)),
       let T := mixedFourthZeroTensor live U Y_w Z_w
       PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 →
       PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 →
       PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 →
       PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 →
       ∃ (P₀ V₀ Z₀ : MixedPhysicalWeight Reg n M)
         (coverP₀ : MixedPrimaryCover live P₀) (K_P0 L_P0 ε₀ : ℝ),
         0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
         P₀.weight.mean = 0 ∧
         (∀ l, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ (P₀.weight.imagField l)) ∧
         Neon2TwoScale.HasSomeRightLabel P₀ ∧
         (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
         (∀ x : M, ∃ PP : Finset Reg,
           (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
           ∀ t : Cuts,
             x ∈ tsupport (physicalGridPartition atlas site.center site.scale origin coarse box enough t) →
             fourierCellPrimaryPalette live P₀ coverP₀ t.val.1
               (nativeGridPaletteWindow live origin coarse t.val.1 t.val.2) ⊆ PP) ∧
         (∀ a z, z ∈ site.obs a →
           Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (blocks.block (r + 1)).grade
             site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
         (∀ a z, z ∈ site.obs a →
           live.observedVelocityWindow P₀ a order₁ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
         ∃ (mean₀ : MaterialGridMeanData (q := q) j dual basis
             { site with demand := smulSymTensor A_tight⁻¹ T }
             phase wave r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
           (∀ a z, z ∈ live.obs a →
             site.amplitude * mean₀.value a z ≤
               (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
           let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
           let coverP := scalePrimaryCover live coverP₀ (Real.sqrt A_tight)
           (∀ (o : I) (idx : Fin n → ℤ),
             let z := nativeGridCenter (origin o) coarse idx
             let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
             let sec := nativeGridPaletteWindow live origin coarse o idx
             let pal := fourierCellPrimaryPalette live U coverU o sec ∪
               fourierCellPrimaryPalette live P coverP o sec
             closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
             ∀ l ∈ selectedReturnWordSet pal 3 mask (live.forcing U P U 1 o),
             2 ≤ l.support.card →
             Nonempty (MaterialGridCarrierSource (q := q) live j dual basis (rawRates 1) (kernels 1)
               order₁ o l z (materialGridRadius n coarse) fine
               (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
           ∀ (R : MixedPhysicalWeight Reg n M) (husesR : live.uses R (live.forcing U P U 1)),
             (∀ (o : I) (idx : Fin n → ℤ),
               let z := nativeGridCenter (origin o) coarse idx
               let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
               let sec := nativeGridPaletteWindow live origin coarse o idx
               let pal := fourierCellPrimaryPalette live U coverU o sec ∪
                 fourierCellPrimaryPalette live P coverP o sec
               closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
               ∀ l ∈ selectedReturnWordSet pal 4 mask
                 (live.forcing U (appendMixedWeight Y_w P) (appendMixedWeight Z_w R) 2 o),
               2 ≤ l.support.card →
               Nonempty (MaterialGridCarrierSource (q := q) live j dual basis (rawRates 2) (kernels 2)
                 order₂ o l z (materialGridRadius n coarse) fine
                 (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
             (let G₂ := twoScaleStage2Spectrum live origin coarse box enough U Y_w P Z_w R
                coverU coverP husesY husesZ husesR
              Nonempty (∀ a : Fin G₂.count, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
                SingleLetterOwnerSolve (q := q) j dual basis site phase wave G₂ r m₀ rawRates K₂f
                  origin coarse (fun t : Cuts => t.val.2) freq K_slow C_err γ_err a)))

theorem registered_atomic_exclusion
    (blocks : PhysicalTransferBlocks atlas) (c : I → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Target) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1) (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M))
    (windows : FeedbackMaterialWindows atlas Reg) (offer : RegisteredAtomicTier basis)
    (hcarry : ∀ i, tsupport (atlas.part i) ⊆ windows.geometry.window i)
    (collar : MaterialPhaseCollar atlas windows.geometry.window)
    {Tag Test : Type*} [Fintype Tag] [Fintype Test]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
    {k : ℕ} {plan : SpatialGridPriceBook} (tag : Tag)
    (receipt : MenuReceipt (q:=q) j dual basis atlas windows.geometry collar orders loss minimum raw metric
      (registeredAtomicMenu menu tag) required r k plan)
    (ticket : ObservedQuarticBlockPrices blocks (registeredBlockComparison plan) (registeredBlockVelocity plan))
    (limit : p.amplitude ≤ (atomicLimit (q:=q) j dual basis atlas windows.geometry r offer:ℝ))
    (fail : ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s:ℝ)*μ) r
      (atomicSampling (q:=q) j dual basis atlas windows.geometry r offer).β p) :
    ¬ RealizedAtomicLayers (q:=q) j dual basis atlas blocks c s hs g Fstar smooth μ hμ unit r p windows offer := by
  have hp := registered_atomic_block_price (q:=q) j dual basis atlas windows.geometry collar tag receipt ticket
  have nextGrade : (blocks.block (r+1)).grade ≤ samplingGrade r := (ticket.1 (r+1)).1.le
  rintro ⟨phase,wave,origin,box,enough,U,coverU,zero,labels,left,localBill,speed,
    CU,CP,LU,LP,C,L₁,hCU,hLU,hCsum,hLU₂,hLP₂,many,used,localCount,⟨first⟩,carrier,
    single,second,top⟩
  apply fail
  exact physicalQuarticPacketSolve_of_twoTier_atomic_inputs (q:=q) j dual basis atlas blocks
    c s hs g Fstar smooth μ hμ unit r (samplingGrade r) nextGrade p windows hcarry hp
    offer.rawRates offer.kernels offer.stable offer.C_prim offer.C_cnt offer.L_cnt offer.C_mean0
    offer.C_P offer.C_M offer.freq offer.K_slow offer.C_err offer.rawCost₀ offer.γ_err offer.hγ
    offer.fraction offer.hfee phase wave limit origin box enough U coverU zero labels left localBill speed
    CU CP LU LP C L₁ hCU hLU hCsum hLU₂ hLP₂ many used localCount first carrier single second top

#print axioms registered_atomic_exclusion
end CriticalEmbedding.Feedback.RegisteredAtomicBridge
end
