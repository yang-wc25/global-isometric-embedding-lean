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

section AtomicOrder
variable (r m : ℕ)

private def SameSeedLoss (U V : NativeGridSeedCosts) : Prop :=
  U.primary.loss=V.primary.loss ∧ U.primaryCount.loss=V.primaryCount.loss ∧
    ∀ a, (U.mean a).loss=(V.mean a).loss

private theorem SameSeedLoss.add_receipt {U V : NativeGridSeedCosts} (h : SameSeedLoss U V)
    (a : Fin 2) (x y : ℝ≥0) :
    SameSeedLoss (historyFineReturnBook U a x) (historyFineReturnBook V a y) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i
  by_cases e : i=a
  · subst i
    simpa only [historyFineReturnBook,if_pos rfl] using h.2.2 a
  · simpa only [historyFineReturnBook,if_neg e] using h.2.2 i

local notation "d₀" => nativeGridFeedbackDepth n r
local notation "cuts₀" => nativeGridCountRate I n
local notation:max "rates₀" R:arg => (fun i : Fin 3 => (R i).buffered)
local notation:max "prices₀" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K atlas geo.window geo.closed geo.inside r m)
local notation:max "book₀" R:arg K:arg =>
  (prepaidGridBook (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis m d₀ (rates₀ R) (prices₀ K) cuts₀)
local notation:max "loss₀" R:arg K:arg =>
  (nativeGridParameterLoss (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis r m
    (rates₀ R) (prices₀ K) cuts₀)

/-- Return constants vary with the actual shape, but the returned exponent
is the prescribed finite order plus two. No equality of unit inverses. -/
private theorem fixed_return_losses
    (R T : Fin 3 → MixedInverseRates) (U V : NativeGridSeedCosts) (same : SameSeedLoss U V) :
    let a := book₀ R U
    let b := book₀ T V
    (∀ i,(a.1 i).loss=(b.1 i).loss) ∧ ∀ i,(a.2 i).loss=(b.2 i).loss := by
  intro a b
  let wordLoss := fun (S₁ : Fin 3 → MixedInverseRates) (W : NativeGridSeedCosts) (i : Fin 2) =>
    (prepaidGridReturn (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis
      (S₁ i.castSucc).buffered (quarticFeedbackBase m d₀ i.castSucc) d₀
      ((prices₀ W).det i.castSucc)).2.loss
  have ew : ∀ i, wordLoss R U i = wordLoss T V i := by
    intro i
    exact (prepaidGridReturn_spec (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis
      (R i.castSucc).buffered (quarticFeedbackBase m d₀ i.castSucc) d₀
      ((prices₀ U).det i.castSucc)).2.trans
      (prepaidGridReturn_spec (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis
        (T i.castSucc).buffered (quarticFeedbackBase m d₀ i.castSucc) d₀
        ((prices₀ V).det i.castSucc)).2.symm
  let pair := fun p q : ℝ≥0 => (0+0)+max (0+p+q) (0+p+q)
  let mixed := fun p q : ℝ≥0 => max (0+p+q) (0+q+p)
  let twice := fun v : ℝ≥0 => (0+0)+max v v
  let recost := fun (i : ℕ) (c b x w : ℝ≥0) => max b ((0+(i:ℝ≥0)*c)+(0+(x+w)))
  have f₀ : (a.1 0).loss=(b.1 0).loss :=
    congrArg (fun p => pair p p) same.1
  have v₁ : (a.2 1).loss=(b.2 1).loss := by
    change recost 2 U.primaryCount.loss (U.mean 0).loss (a.1 0).loss (wordLoss R U 0) =
      recost 2 V.primaryCount.loss (V.mean 0).loss (b.1 0).loss (wordLoss T V 0)
    rw [same.2.1,same.2.2 0,f₀,ew 0]
  have f₁ : (a.1 1).loss=(b.1 1).loss :=
    congrArg₂ (fun p v => twice (mixed p v)) same.1 v₁
  have v₂ : (a.2 2).loss=(b.2 2).loss := by
    change recost 3 U.primaryCount.loss (U.mean 1).loss (a.1 1).loss (wordLoss R U 1) =
      recost 3 V.primaryCount.loss (V.mean 1).loss (b.1 1).loss (wordLoss T V 1)
    rw [same.2.1,same.2.2 1,f₁,ew 1]
  have f₂ : (a.1 2).loss=(b.1 2).loss := by
    let sum₃ := fun p y z : ℝ≥0 => twice (max (mixed p z) (0+y+y))
    change sum₃ U.primary.loss (a.2 1).loss (a.2 2).loss =
      sum₃ V.primary.loss (b.2 1).loss (b.2 2).loss
    rw [same.1,v₁,v₂]
  exact ⟨by intro i; fin_cases i; exact f₀; exact f₁; exact f₂,
    by intro i; fin_cases i; exact same.1; exact v₁; exact v₂⟩

/-- Both tiers rely on the very same early count loss. The feedback
parameters are equal even when the inverse costs change, since the
geometric input contributes no further loss to the unit prices. -/
private theorem same_double_parameters
    (R T : Fin 3 → MixedInverseRates) (U V : NativeGridSeedCosts) (same : SameSeedLoss U V)
    (X₀ X₁ P Y₀ Y₁ Q : ℝ≥0) :
    twoTierSampling (q:=q) j dual basis atlas geo r m R U X₀ X₁ P =
    twoTierSampling (q:=q) j dual basis atlas geo r m T V Y₀ Y₁ Q := by
  let U₂ := twoTierCost₂ (q:=q) j dual basis atlas geo r m R U X₀ X₁ P
  let V₂ := twoTierCost₂ (q:=q) j dual basis atlas geo r m T V Y₀ Y₁ Q
  have e₂ : SameSeedLoss U₂ V₂ := by
    refine ⟨same.1,same.2.1,?_⟩
    have middle := same.add_receipt 0 X₀ Y₀
    have last := middle.add_receipt 1 X₁ Y₁
    have k₀ := fixed_return_losses (q:=q) j dual basis atlas geo r m R T U V same
    have k₁ := fixed_return_losses (q:=q) j dual basis atlas geo r m R T _ _ middle
    have k₂ := fixed_return_losses (q:=q) j dual basis atlas geo r m R T _ _ last
    intro i
    fin_cases i
    · exact congrArg₂ (max : ℝ≥0 → ℝ≥0 → ℝ≥0) (k₁.2 1)
        (congrArg₂ (fun p z : ℝ≥0 => p+(z/2+1)) same.1 (k₀.1 2))
    · exact congrArg₂ (max : ℝ≥0 → ℝ≥0 → ℝ≥0) (k₂.2 2) (same.2.2 1)
  have equal := fixed_return_losses (q:=q) j dual basis atlas geo r m R T U₂ V₂ e₂
  have fees : loss₀ R U₂ = loss₀ T V₂ := by
    funext i
    exact congrArg₂ (fun c f : ℝ≥0 => ((i.val+2:ℕ):ℝ)*(c:ℝ)+(f:ℝ))
      e₂.2.1 (equal.1 i)
  exact congrArg (fun x : Fin 3 → ℝ =>
    physicalSamplingParameters n r (feedbackLossTotal Finset.univ x)
      (feedbackLossTotal_nonneg Finset.univ x)) fees

/-- Order-only sampling can be locked before the immersion and the
window are priced. This is equality of the complete physical sampler,
not just its beta, and it implies no equality of the entry caps. -/
theorem atomic_sampling_loss_congr
    (U V : RegisteredAtomicTier basis) (same : U.L_cnt=V.L_cnt) :
    atomicSampling (q:=q) j dual basis atlas geo r U =
    atomicSampling (q:=q) j dual basis atlas geo r V := by
  let cost := fun W : RegisteredAtomicTier basis =>
    twoTierBaseCost n r (samplingGrade r) W.C_prim W.C_cnt W.L_cnt W.C_mean0 W.fee W.hfee
  have exactLoss : SameSeedLoss (cost U) (cost V) := by
    refine ⟨congrArg (fun z : ℝ≥0 =>
      z+((quarticFeedbackOrder (samplingGrade r) d₀:ℕ):ℝ≥0)) same,same,?_⟩
    intro i
    fin_cases i <;> rfl
  unfold atomicSampling
  try dsimp only
  exact same_double_parameters (q:=q) j dual basis atlas geo r (samplingGrade r)
    U.rawRates V.rawRates (cost U) (cost V) exactLoss _ _ _ _ _ _

#print axioms atomic_sampling_loss_congr

/-- The count loss is determined by the finite spectral calibration, not
by the number of selected cells or the size of the W1 velocities. -/
def calibratedCountLoss {J : Type*} [Fintype J] (n : ℕ) (dv : J → ℕ) (power : J → Pos) : ℝ≥0 :=
  (samplingGridCountRate n 1 2 dv power).loss+2

def registeredAtomicOffer
    (R : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (L B P H freq : ℝ≥0) (fraction : Pos) (fee : ℝ) (hfee : 1 ≤ fee) :
    RegisteredAtomicTier basis where
  rawRates := fun i => MaterialGridKernelCosts.rates basis (R i)
  kernels := kernels
  stable := fun _ => rfl
  C_prim := max 1 B
  C_cnt := 2
  L_cnt := L
  C_mean0 := 1
  C_P := max 1 P
  C_M := max 1 H
  freq := freq
  K_slow := 1
  C_err := 1
  rawCost₀ := twoTierBaseCost n r (samplingGrade r) (max 1 B) 2 L 1 fee hfee
  γ_err := 2
  hγ := le_rfl
  fraction := fraction
  fee := fee
  hfee := hfee

theorem registered_offer_rates
    {J : Type*} [Fintype J] (dv : J → ℕ) (power : J → Pos)
    (R : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (B P H freq : ℝ≥0) (fraction : Pos) (fee : ℝ) (hfee : 1 ≤ fee) :
    let k := registeredAtomicOffer basis r R kernels (calibratedCountLoss n dv power)
      B P H freq fraction fee hfee
    (∀ i, (k.rawRates i).rightInverse = (R i).rightInverse ∧
      (k.rawRates i).immersion = (R i).immersion) ∧
    1 ≤ k.C_mean0 ∧ 0 < k.C_cnt ∧ 0 < k.C_prim ∧
    (∀ slots, (samplingGridCountRate n slots 2 dv power).loss < k.L_cnt) ∧
    1 ≤ k.rawCost₀.meanMovement 2 ∧ 1 ≤ k.rawCost₀.meanError 2 := by
  intro k
  have enough (slots : ℕ) : (samplingGridCountRate n slots 2 dv power).loss < k.L_cnt := by
    change (samplingGridCountRate n 1 2 dv power).loss <
      (samplingGridCountRate n 1 2 dv power).loss+2
    exact lt_add_of_pos_right _ (by norm_num)
  exact ⟨fun _ => ⟨rfl,rfl⟩,le_rfl,show (0:ℝ≥0)<2 by norm_num,
    zero_lt_one.trans_le (le_max_left _ _),enough,
    show (1:ℝ≥0)≤3 by norm_num,show (1:ℝ≥0)≤3 by norm_num⟩

/-- A pure exponent model. Its amplitudes and absolute prices will
never be charged to a physical site. -/
def registeredOrderModel (L : ℝ≥0) : RegisteredAtomicTier basis :=
  registeredAtomicOffer basis r
    (fun _ => ⟨1,1,1,1,1,1,1,⟨1,one_pos⟩,1⟩)
    (fun _ => ⟨1,1,1⟩) L 1 1 1 1 ⟨1,one_pos⟩ 1 le_rfl

theorem registered_sampling_from_order
    (L : ℝ≥0) (offer : RegisteredAtomicTier basis) (loss : offer.L_cnt = L) :
    atomicSampling (q:=q) j dual basis atlas geo r offer =
      atomicSampling (q:=q) j dual basis atlas geo r (registeredOrderModel basis r L) :=
  atomic_sampling_loss_congr (q:=q) j dual basis atlas geo r offer _ loss

#print axioms registered_offer_rates
#print axioms registered_sampling_from_order

/-- The finite determinant test budget is paid in exactly the count
loss that was used to fix the physical sampler. -/
theorem registered_atomic_sampling_window
    {J : Type*} [Fintype J] (dv : J → ℕ) (power : J → Pos)
    (offer : RegisteredAtomicTier basis)
    (loss : offer.L_cnt=calibratedCountLoss n dv power) :
    let par := atomicSampling (q:=q) j dual basis atlas geo r offer
    par.β < par.η ∧ spatialPrimaryLoss n par.β par.β ≤ 1/40 ∧
    par.β + par.β ≤ 2 * (par.β + par.η) ∧
    par.detLoss < physicalFeedbackMargin r - par.β - par.β ∧
    ∀ i : J, 12*(n:ℝ)*(par.β+par.β+par.β) <
      min (par.η-par.β) ((power i:ℝ)*par.η-2*(dv i:ℝ)*par.β) := by
  let cost := twoTierBaseCost n r (samplingGrade r) offer.C_prim offer.C_cnt
    offer.L_cnt offer.C_mean0 offer.fee offer.hfee
  have enter (x y : ℝ≥0) :
      let par := twoTierSampling (q:=q) j dual basis atlas geo r (samplingGrade r)
        offer.rawRates cost x y offer.C_P
      par.β < par.η ∧ spatialPrimaryLoss n par.β par.β ≤ 1/40 ∧
      par.β + par.β ≤ 2 * (par.β + par.η) ∧
      par.detLoss < physicalFeedbackMargin r - par.β - par.β ∧
      ∀ i : J, 12*(n:ℝ)*(par.β+par.β+par.β) <
        min (par.η-par.β) ((power i:ℝ)*par.η-2*(dv i:ℝ)*par.β) := by
    let K := twoTierCost₂ (q:=q) j dual basis atlas geo r (samplingGrade r)
      offer.rawRates cost x y offer.C_P
    have counted : (samplingGridCountRate n 1 2 dv power).loss ≤ offer.L_cnt :=
      (le_add_of_nonneg_right (show (0 : ℝ≥0)≤2 from bot_le)).trans loss.ge
    exact nativeGridFeedbackParameters_sampling_window (κ:=Reg) («ι»:=I) (q:=q) (M:=M)
      j dual basis r (samplingGrade r) (fun i => (offer.rawRates i).buffered)
      (K.physicalAtlasPrices atlas geo.window geo.closed geo.inside r (samplingGrade r))
      (nativeGridCountRate I n) dv power
      ((samplingGridCountRate_spatial n 1 2 dv power).trans (NNReal.coe_le_coe.mpr counted))
      (fun i => (samplingGridCountRate_spectral n 1 2 dv power i).trans counted)
  unfold atomicSampling
  try dsimp only
  exact enter _ _

#print axioms registered_atomic_sampling_window

end AtomicOrder

end CriticalEmbedding.Feedback.RegisteredAtomicBridge
end
