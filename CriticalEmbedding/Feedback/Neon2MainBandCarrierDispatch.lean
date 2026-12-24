import CriticalEmbedding.Feedback.Neon2StageSupportBridge
import CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierRates

/-!
# Two-Band Carrier Dispatch & Key-Support Propagation (`Neon2MainBandCarrierDispatch`)

Zero-`cbk`, zero-`BandExecution` carrier-dispatch and key-centered-support layer split cleanly from
`Neon2MainBandBridge`:

1. **Section 1 — Rate-Stable Carrier Upgrade & 4-Stage Enlarged-Window Carrier Dispatch**:
   - `materialGridCarrierSource_to_stable_lower_order`
   - `stage0_carrier_of_enlarged_oracle`, `stage1_carrier_of_enlarged_oracle`,
     `cross_carrier_of_enlarged_oracle`, `stage2_carrier_of_enlarged_oracle`
2. **Section 2 — Stage-0/1/2 `KeyCenteredSupport` Cell-Hit Propagation**:
   - `keyCenteredSupport_of_stage_single_multi`
   - `keyCenteredSupport_of_carried_nativeGridPalette`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option profiler true

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainBandBridge

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration

universe uM uL

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Rate-Stable Carrier Upgrade & 4-Stage Enlarged-Window Carrier Dispatch -/

section CarrierDispatch

variable {n q : ℕ} {M : Type uM} {L : Type uL} {BIdx : Type*} {S F₁ : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Upgrades any `MaterialGridCarrierSource` at `rates` and order `N` to the stable rate table
`MaterialGridKernelCosts.rates basis rates` (`hstable`!) and any lower order `N' ≤ N`. -/
def materialGridCarrierSource_to_stable_lower_order
    {site : MixedPhysicalSite Reg L n M}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis BIdx ℝ (StrongDual ℝ X)} {basis : Module.Basis BIdx ℝ F₁}
    {rates : MixedInverseRates} {budget : MaterialGridKernelCosts}
    {N N' : ℕ} (hN : N' ≤ N) {o : L} {m : Reg →₀ ℤ} {c : X} {r exp Δ : ℝ}
    (src : MaterialGridCarrierSource (q := q) site j₀ dual basis rates budget N o m c r exp Δ) :
    MaterialGridCarrierSource (q := q) site j₀ dual basis
      (MaterialGridKernelCosts.rates basis rates) budget N' o m c r exp Δ :=
  materialGridCarrierSource_lower_order hN (materialGridCarrierSource_kernelRates src)

omit [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, X) M] in
/-- Stage-0 (`G₀ = secondPriceGrid`) carrier oracle from the enlarged-window oracle! -/
theorem stage0_carrier_of_enlarged_oracle
    {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    (site : MixedPhysicalSite Reg L n M) (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ X)) (basis : Module.Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts)
    {J_car J₀ : ℕ} (hJ₀ : J₀ ≤ J_car)
    (origin : L → X) (coarse : Pos) (orig : Cut → L) (cellIdx : Cut → Fin n → ℤ)
    (R_hit e Δ : ℝ) (hRhit : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ R_hit)
    {U : Weight} (coverU : MixedPrimaryCover (site.withMaterialPhases φ_L tune_L) U)
    (G₀ : RegisteredGridSpectrum (site.withMaterialPhases φ_L tune_L) U U U 0 Cut)
    (hMask : ∀ c, (G₀.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale origin coarse (orig c) (cellIdx c))
    (hBody : ∀ c, G₀.body c = site.chart (orig c) '' tsupport (G₀.partition c))
    (hPal : ∀ c, G₀.palette c = U.occupiedLetters (tsupport (G₀.partition c)))
    (hLab : ∀ c, G₀.labels c =
      selectedReturnWordSet (G₀.palette c) 2 (G₀.body c)
        ((site.withMaterialPhases φ_L tune_L).forcing U U U 0 (orig c)))
    (hOracle : ∀ (o : L) (idx : Fin n → ℤ),
      (physicalGridSourceBody site.atlas site.center site.scale origin coarse o idx).Nonempty →
      let pal₀ := fourierCellPrimaryPalette (site.withMaterialPhases φ_L tune_L) U coverU o
        (twoPartitionEnlargedWindow site origin coarse o idx R_hit)
      ∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
        Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_L tune_L)
          j₀ dual basis rates budget J_car o m (nativeGridCenter (origin o) coarse idx)
          (materialGridRadius n coarse) e Δ))
    (c : Cut) (l : Reg →₀ ℤ) (hl : l ∈ G₀.labels c) (hCard : 2 ≤ l.support.card) :
    Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_L tune_L)
      j₀ dual basis (MaterialGridKernelCosts.rates basis rates) budget J₀ (orig c) l
      (nativeGridCenter (origin (orig c)) coarse (cellIdx c)) (materialGridRadius n coarse) e Δ) := by
  classical
  rw [hLab c] at hl
  obtain ⟨_, hSupp, hMass, y, hyBody, _, _, _⟩ := selectedReturnWordSet_spec hl
  have hNe : (physicalGridSourceBody site.atlas site.center site.scale origin coarse (orig c) (cellIdx c)).Nonempty := by
    refine ⟨y, ?_⟩
    rw [hBody c, hMask c] at hyBody
    exact hyBody
  have hSubPal : G₀.palette c ⊆ fourierCellPrimaryPalette (site.withMaterialPhases φ_L tune_L) U coverU (orig c)
      (twoPartitionEnlargedWindow site origin coarse (orig c) (cellIdx c) R_hit) := by
    intro key hkey
    rw [hPal c, hMask c] at hkey
    obtain ⟨a, ym, z, rfl, hyM, hzBody, hyEq⟩ := occupiedLetters_mem_primary_body coverU hkey
    have hyG := physicalGridMask_window site.atlas site.center site.scale origin coarse (orig c) (cellIdx c) hyM
    have hyCtr := nativeGridWindow_dist_center_le (site.chart (orig c)) (site.chart (orig c)).source
      (origin (orig c)) coarse (cellIdx c) hyG
    obtain ⟨hWin, hBack⟩ := mem_twoPartitionEnlargedWindow_of_source_ball site origin coarse (orig c) (cellIdx c)
      hyG.1 (hyCtr.trans hRhit)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, site.chart (orig c) ym, hWin, z, hzBody, hyEq.trans hBack.symm⟩, rfl⟩
  have hMass4 : (∑ j ∈ l.support, |(l j : ℝ)|) ≤ 4 := hMass.trans (by norm_num)
  obtain ⟨src⟩ := hOracle (orig c) (cellIdx c) hNe l (hSupp.trans hSubPal) hMass4 hCard
  exact ⟨materialGridCarrierSource_to_stable_lower_order hJ₀ src⟩

omit [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, X) M] in
/-- Stage-1 (`G₁ = thirdPriceGrid`) carrier oracle from the enlarged-window oracle via
`enlarged_stage1_letter_center_ball`! -/
theorem stage1_carrier_of_enlarged_oracle
    {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    (site : MixedPhysicalSite Reg L n M) (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ X)) (basis : Module.Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts)
    {J_car J₁ : ℕ} (hJ₁ : J₁ ≤ J_car)
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (origin : L → X) (coarse : Pos) (orig : Cut → L) (cellIdx : Cut → Fin n → ℤ)
    (R_harm β R_hit e Δ : ℝ) (hR : Real.sqrt (n : ℝ) ≤ R_harm) (hβ : 0 ≤ β)
    (h2Rδ : 2 * (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) ≤ δ_cmp)
    (hRhit : ((2 * A_cmp + 2) * R_harm + Real.sqrt (n : ℝ)) * (coarse : ℝ) * site.amplitude ^ (-β) ≤ R_hit)
    {U Y : Weight} (coverU : MixedPrimaryCover (site.withMaterialPhases φ_L tune_L) U)
    (hYcar :
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale origin coarse (orig c) (cellIdx c))
      let win₀ : Cut → Set M := fun c =>
        { y : M | y ∈ (site.chart (orig c)).source ∧
          site.chart (orig c) y ∈ closedBall (nativeGridCenter (origin (orig c)) coarse (cellIdx c))
            (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) }
      Y.carriedByRooms win₀ (fun c => U.occupiedLetters (room c)))
    (G₁ : RegisteredGridSpectrum (site.withMaterialPhases φ_L tune_L) U Y U 1 Cut)
    (hMask : ∀ c, (G₁.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale origin coarse (orig c) (cellIdx c))
    (hBody : ∀ c, G₁.body c = site.chart (orig c) '' tsupport (G₁.partition c))
    (hPal : ∀ c, G₁.palette c =
      U.occupiedLetters (tsupport (G₁.partition c)) ∪ Y.occupiedLetters (tsupport (G₁.partition c)))
    (hLab : ∀ c, G₁.labels c =
      selectedReturnWordSet (G₁.palette c) 3 (G₁.body c)
        ((site.withMaterialPhases φ_L tune_L).forcing U Y U 1 (orig c)))
    (hOracle : ∀ (o : L) (idx : Fin n → ℤ),
      (physicalGridSourceBody site.atlas site.center site.scale origin coarse o idx).Nonempty →
      let pal₀ := fourierCellPrimaryPalette (site.withMaterialPhases φ_L tune_L) U coverU o
        (twoPartitionEnlargedWindow site origin coarse o idx R_hit)
      ∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
        Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_L tune_L)
          j₀ dual basis rates budget J_car o m (nativeGridCenter (origin o) coarse idx)
          (materialGridRadius n coarse) e Δ))
    (c : Cut) (l : Reg →₀ ℤ) (hl : l ∈ G₁.labels c) (hCard : 2 ≤ l.support.card) :
    Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_L tune_L)
      j₀ dual basis (MaterialGridKernelCosts.rates basis rates) budget J₁ (orig c) l
      (nativeGridCenter (origin (orig c)) coarse (cellIdx c)) (materialGridRadius n coarse) e Δ) := by
  classical
  rw [hLab c] at hl
  obtain ⟨_, hSupp, hMass, y, hyBody, _, _, _⟩ := selectedReturnWordSet_spec hl
  rw [hBody c, hMask c] at hyBody
  obtain ⟨x, hxMask, rfl⟩ := hyBody
  have hNe : (physicalGridSourceBody site.atlas site.center site.scale origin coarse (orig c) (cellIdx c)).Nonempty :=
    ⟨site.chart (orig c) x, x, hxMask, rfl⟩
  have hSubPal : G₁.palette c ⊆ fourierCellPrimaryPalette (site.withMaterialPhases φ_L tune_L) U coverU (orig c)
      (twoPartitionEnlargedWindow site origin coarse (orig c) (cellIdx c) R_hit) := by
    intro key hkey
    rw [hPal c, hMask c] at hkey
    obtain ⟨a, ym, rfl, ⟨z, hzBody, hyEq⟩, hySrc, hyDist⟩ :=
      enlarged_stage1_letter_center_ball site hA hcmp hcarry origin coarse orig cellIdx
        R_harm β hR hβ h2Rδ coverU hYcar c hxMask hkey
    obtain ⟨hWin, hBack⟩ := mem_twoPartitionEnlargedWindow_of_source_ball site origin coarse (orig c) (cellIdx c)
      hySrc (hyDist.trans hRhit)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, site.chart (orig c) ym, hWin, z, hzBody, hyEq.trans hBack.symm⟩, rfl⟩
  have hMass4 : (∑ j ∈ l.support, |(l j : ℝ)|) ≤ 4 := hMass.trans (by norm_num)
  obtain ⟨src⟩ := hOracle (orig c) (cellIdx c) hNe l (hSupp.trans hSubPal) hMass4 hCard
  exact ⟨materialGridCarrierSource_to_stable_lower_order hJ₁ src⟩

omit [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, X) M] in
/-- Cross-stage (`selectedReturnWordSet palCross 3 ...`) carrier oracle from the enlarged-window oracle! -/
theorem cross_carrier_of_enlarged_oracle
    (site : MixedPhysicalSite Reg L n M) (φ_both : Reg → M → ℝ) (tune_both : Reg → ℝ)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ X)) (basis : Module.Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts)
    {J_car J_R : ℕ} (hJR : J_R ≤ J_car)
    (origin : L → X) (coarse : Pos)
    (R_hit e_fine Δ : ℝ) (hRhit : ((n : ℝ) + 1) * (coarse : ℝ) ≤ R_hit)
    {U P : Weight}
    (coverU : MixedPrimaryCover (site.withMaterialPhases φ_both tune_both) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases φ_both tune_both) P)
    (hOracle : ∀ (o : L) (idx : Fin n → ℤ),
      (physicalGridSourceBody site.atlas site.center site.scale origin coarse o idx).Nonempty →
      let pal₀ := fourierCellPrimaryPalette (site.withMaterialPhases φ_both tune_both) U coverU o
        (twoPartitionEnlargedWindow site origin coarse o idx R_hit)
      let pal₁ := fourierCellPrimaryPalette (site.withMaterialPhases φ_both tune_both) P coverP o
        (twoPartitionEnlargedWindow site origin coarse o idx R_hit)
      ∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
        Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_both tune_both)
          j₀ dual basis rates budget J_car o m (nativeGridCenter (origin o) coarse idx)
          (materialGridRadius n coarse) e_fine Δ))
    (o : L) (idx : Fin n → ℤ)
    (l : Reg →₀ ℤ)
    (hl : l ∈ selectedReturnWordSet
      (fourierCellPrimaryPalette (site.withMaterialPhases φ_both tune_both) U coverU o
          (nativeGridPaletteWindow (site.withMaterialPhases φ_both tune_both) origin coarse o idx) ∪
       fourierCellPrimaryPalette (site.withMaterialPhases φ_both tune_both) P coverP o
          (nativeGridPaletteWindow (site.withMaterialPhases φ_both tune_both) origin coarse o idx))
      3 (physicalGridSourceBody site.atlas site.center site.scale origin coarse o idx)
      ((site.withMaterialPhases φ_both tune_both).forcing U P U 1 o))
    (hCard : 2 ≤ l.support.card) :
    Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_both tune_both)
      j₀ dual basis (MaterialGridKernelCosts.rates basis rates) budget J_R o l
      (nativeGridCenter (origin o) coarse idx) (materialGridRadius n coarse) e_fine Δ) := by
  classical
  obtain ⟨_, hSupp, hMass, y, hyBody, _, _, _⟩ := selectedReturnWordSet_spec hl
  have hWinSub : nativeGridPaletteWindow (site.withMaterialPhases φ_both tune_both) origin coarse o idx ⊆
      twoPartitionEnlargedWindow site origin coarse o idx R_hit :=
    nativeGridPaletteWindow_subset_enlarged site origin coarse o idx hRhit
  have hPalSub :
      (fourierCellPrimaryPalette (site.withMaterialPhases φ_both tune_both) U coverU o
          (nativeGridPaletteWindow (site.withMaterialPhases φ_both tune_both) origin coarse o idx) ∪
       fourierCellPrimaryPalette (site.withMaterialPhases φ_both tune_both) P coverP o
          (nativeGridPaletteWindow (site.withMaterialPhases φ_both tune_both) origin coarse o idx)) ⊆
      (fourierCellPrimaryPalette (site.withMaterialPhases φ_both tune_both) U coverU o
          (twoPartitionEnlargedWindow site origin coarse o idx R_hit) ∪
       fourierCellPrimaryPalette (site.withMaterialPhases φ_both tune_both) P coverP o
          (twoPartitionEnlargedWindow site origin coarse o idx R_hit)) :=
    Finset.union_subset_union
      (fourierCellPrimaryPalette_mono _ U coverU o hWinSub)
      (fourierCellPrimaryPalette_mono _ P coverP o hWinSub)
  have hMass4 : (∑ j ∈ l.support, |(l j : ℝ)|) ≤ 4 := hMass.trans (by norm_num)
  obtain ⟨src⟩ := hOracle o idx ⟨y, hyBody⟩ l (hSupp.trans hPalSub) hMass4 hCard
  exact ⟨materialGridCarrierSource_to_stable_lower_order hJR src⟩

omit [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, X) M] in
/-- Stage-2 (`G₂ = fourthPriceGrid`) carrier oracle from the enlarged-window oracle via
`enlarged_stage2_letter_center_ball`! -/
theorem stage2_carrier_of_enlarged_oracle
    {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    (site : MixedPhysicalSite Reg L n M) (φ_both : Reg → M → ℝ) (tune_both : Reg → ℝ)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ X)) (basis : Module.Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts)
    {J_car J₂ : ℕ} (hJ₂ : J₂ ≤ J_car)
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (origin : L → X) (coarse : Pos) (orig : Cut → L) (cellIdx : Cut → Fin n → ℤ)
    (R_harm β R_hit e_fine Δ : ℝ) (hR : Real.sqrt (n : ℝ) ≤ R_harm) (hβ : 0 ≤ β)
    (h2hopδ : 2 * (A_cmp + 1) * (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) ≤ δ_cmp)
    (hRhit0 : ((2 * A_cmp * (A_cmp + 1) + 2) * R_harm + Real.sqrt (n : ℝ)) * (coarse : ℝ) * site.amplitude ^ (-β) ≤ R_hit)
    (hRhit1 : (2 * A_cmp + 3) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ R_hit)
    {U Y P Z R_w : Weight}
    (coverU : MixedPrimaryCover (site.withMaterialPhases φ_both tune_both) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases φ_both tune_both) P)
    (hYcar :
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale origin coarse (orig c) (cellIdx c))
      let win₀ : Cut → Set M := fun c =>
        { y : M | y ∈ (site.chart (orig c)).source ∧
          site.chart (orig c) y ∈ closedBall (nativeGridCenter (origin (orig c)) coarse (cellIdx c))
            (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) }
      Y.carriedByRooms win₀ (fun c => U.occupiedLetters (room c)))
    (hZcar :
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale origin coarse (orig c) (cellIdx c))
      let win₀ : Cut → Set M := fun c =>
        { y : M | y ∈ (site.chart (orig c)).source ∧
          site.chart (orig c) y ∈ closedBall (nativeGridCenter (origin (orig c)) coarse (cellIdx c))
            (R_harm * (coarse : ℝ) * site.amplitude ^ (-β)) }
      Z.carriedByRooms win₀ (fun c => U.occupiedLetters (room c) ∪ Y.occupiedLetters (room c)))
    (hRcar :
      let live := site.withMaterialPhases φ_both tune_both
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale origin coarse (orig c) (cellIdx c))
      R_w.carriedByRooms room (fun c =>
        fourierCellPrimaryPalette live U coverU (orig c) (nativeGridPaletteWindow live origin coarse (orig c) (cellIdx c)) ∪
        fourierCellPrimaryPalette live P coverP (orig c) (nativeGridPaletteWindow live origin coarse (orig c) (cellIdx c))))
    (G₂ : RegisteredGridSpectrum (site.withMaterialPhases φ_both tune_both) U (appendMixedWeight Y P) (appendMixedWeight Z R_w) 2 Cut)
    (hMask : ∀ c, (G₂.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale origin coarse (orig c) (cellIdx c))
    (hBody : ∀ c, G₂.body c = site.chart (orig c) '' tsupport (G₂.partition c))
    (hPal : ∀ c, G₂.palette c =
      occupiedFeedbackPalette U (appendMixedWeight Y P) (appendMixedWeight Z R_w) 2 (tsupport (G₂.partition c)))
    (hLab : ∀ c, G₂.labels c =
      selectedReturnWordSet (G₂.palette c) 4 (G₂.body c)
        ((site.withMaterialPhases φ_both tune_both).forcing U (appendMixedWeight Y P) (appendMixedWeight Z R_w) 2 (orig c)))
    (hOracle : ∀ (o : L) (idx : Fin n → ℤ),
      (physicalGridSourceBody site.atlas site.center site.scale origin coarse o idx).Nonempty →
      let pal₀ := fourierCellPrimaryPalette (site.withMaterialPhases φ_both tune_both) U coverU o
        (twoPartitionEnlargedWindow site origin coarse o idx R_hit)
      let pal₁ := fourierCellPrimaryPalette (site.withMaterialPhases φ_both tune_both) P coverP o
        (twoPartitionEnlargedWindow site origin coarse o idx R_hit)
      ∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
        Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_both tune_both)
          j₀ dual basis rates budget J_car o m (nativeGridCenter (origin o) coarse idx)
          (materialGridRadius n coarse) e_fine Δ))
    (c : Cut) (l : Reg →₀ ℤ) (hl : l ∈ G₂.labels c) (hCard : 2 ≤ l.support.card) :
    Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_both tune_both)
      j₀ dual basis (MaterialGridKernelCosts.rates basis rates) budget J₂ (orig c) l
      (nativeGridCenter (origin (orig c)) coarse (cellIdx c)) (materialGridRadius n coarse) e_fine Δ) := by
  classical
  rw [hLab c] at hl
  obtain ⟨_, hSupp, hMass, y, hyBody, _, _, _⟩ := selectedReturnWordSet_spec hl
  rw [hBody c, hMask c] at hyBody
  obtain ⟨x, hxMask, rfl⟩ := hyBody
  have hNe : (physicalGridSourceBody site.atlas site.center site.scale origin coarse (orig c) (cellIdx c)).Nonempty :=
    ⟨site.chart (orig c) x, x, hxMask, rfl⟩
  have hSubPal : G₂.palette c ⊆
      fourierCellPrimaryPalette (site.withMaterialPhases φ_both tune_both) U coverU (orig c)
        (twoPartitionEnlargedWindow site origin coarse (orig c) (cellIdx c) R_hit) ∪
      fourierCellPrimaryPalette (site.withMaterialPhases φ_both tune_both) P coverP (orig c)
        (twoPartitionEnlargedWindow site origin coarse (orig c) (cellIdx c) R_hit) := by
    intro key hkey
    rw [hPal c, hMask c] at hkey
    rcases enlarged_stage2_letter_center_ball site hA hcmp hcarry origin coarse orig cellIdx
        R_harm β hR hβ h2hopδ coverU coverP hYcar hZcar hRcar c hxMask hkey with
      ⟨a, ym, rfl, ⟨z, hzBody, hyEq⟩, hySrc, hyDist⟩ | ⟨b, ym, rfl, ⟨z, hzBody, hyEq⟩, hySrc, hyDist⟩
    · obtain ⟨hWin, hBack⟩ := mem_twoPartitionEnlargedWindow_of_source_ball site origin coarse (orig c) (cellIdx c)
        hySrc (hyDist.trans hRhit0)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_univ a, site.chart (orig c) ym, hWin, z, hzBody, hyEq.trans hBack.symm⟩, rfl⟩)
    · obtain ⟨hWin, hBack⟩ := mem_twoPartitionEnlargedWindow_of_source_ball site origin coarse (orig c) (cellIdx c)
        hySrc (hyDist.trans hRhit1)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
        ⟨Finset.mem_univ b, site.chart (orig c) ym, hWin, z, hzBody, hyEq.trans hBack.symm⟩, rfl⟩)
  obtain ⟨src⟩ := hOracle (orig c) (cellIdx c) hNe l (hSupp.trans hSubPal) hMass hCard
  exact ⟨materialGridCarrierSource_to_stable_lower_order hJ₂ src⟩

end CarrierDispatch

/-! ## Section 2: Stage-0/1/2 `KeyCenteredSupport` Cell-Hit Propagation -/

section KeySupportPropagation

variable {n : ℕ} {M : Type uM} {L : Type uL} {Cut : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Upgrades single-letter + multi-letter cell-carried support of `W` (e.g. `Y_w` or `Z_w`)
into `KeyCenteredSupport` at radius `R_out` directly from a previous-stage cell hit bound `R_in`! -/
theorem keyCenteredSupport_of_stage_single_multi
    (site : MixedPhysicalSite Reg L n M)
    (origin : L → X) (coarse : Pos) (orig : Cut → L) (cellIdx : Cut → Fin n → ℤ)
    (part : Cut → M → ℝ) (palette : Cut → Finset Reg)
    (hMask : ∀ c, part c = physicalGridMask site.atlas site.center site.scale origin coarse (orig c) (cellIdx c))
    (keyOwner : Reg → L) (keyCenter : Reg → X) (R_in R_out : ℝ)
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hRinTgt : ∀ key, closedBall (keyCenter key) R_in ⊆ (site.chart (keyOwner key)).target)
    (hRinWin : ∀ key, (site.chart (keyOwner key)).symm '' closedBall (keyCenter key) R_in ⊆ site.window (keyOwner key))
    (hRoutTgt : ∀ key, closedBall (keyCenter key) R_out ⊆ (site.chart (keyOwner key)).target)
    (hCollarCell : (site.scale : ℝ) * (2 * materialGridRadius n coarse) ≤ δ_cmp)
    (hCollarOut : (site.scale : ℝ) * (R_in + R_out) ≤ δ_cmp)
    (hRadLe : R_in + 2 * A_cmp * materialGridRadius n coarse ≤ R_out)
    (hHit : ∀ c key, key ∈ palette c →
      ∃ p₀ ∈ tsupport (part c), p₀ ∈ (site.chart (keyOwner key)).symm '' closedBall (keyCenter key) R_in)
    (W : Weight)
    (hSingle : ∀ a : Fin W.weight.count, (W.label a).support.card ≤ 1 → ∀ key ∈ (W.label a).support,
      tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
        (site.chart (keyOwner key)).symm '' closedBall (keyCenter key) R_out)
    (hMulti : ∀ a : Fin W.weight.count, 2 ≤ (W.label a).support.card →
      ∃ c : Cut, (W.label a).support ⊆ palette c ∧
        tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆ tsupport (part c)) :
    KeyCenteredSupport site keyOwner keyCenter R_out W := by
  have hCell (c : Cut) (key : Reg) (hk : key ∈ palette c) :
      tsupport (part c) ⊆ (site.chart (keyOwner key)).symm '' closedBall (keyCenter key) R_out := by
    have hHit' : ∃ p₀ ∈ tsupport (physicalGridMask site.atlas site.center site.scale origin coarse (orig c) (cellIdx c)),
        p₀ ∈ (site.chart (keyOwner key)).symm '' closedBall (keyCenter key) R_in := by
      rw [← hMask c]; exact hHit c key hk
    obtain ⟨hSrc, hBall, _⟩ := cell_hit_support_and_grid_ball site origin coarse (orig c)
      (keyOwner key) (cellIdx c) (keyCenter key) R_in R_out hA hcmp hcarry
      (hRinTgt key) (hRinWin key) (hRoutTgt key) hCollarCell hCollarOut hHit'
    intro y hy
    rw [hMask c] at hy
    have hySrc : y ∈ (site.chart (keyOwner key)).source := hSrc hy
    have hyDist : site.chart (keyOwner key) y ∈ closedBall (keyCenter key) R_out :=
      closedBall_subset_closedBall hRadLe (hBall ⟨y, hy, rfl⟩)
    exact ⟨site.chart (keyOwner key) y, hyDist, (site.chart (keyOwner key)).left_inv hySrc⟩
  simpa only [max_self] using
    keyCenteredSupport_of_single_and_multi site keyOwner keyCenter R_out R_out W part palette hSingle hMulti hCell

omit [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, X) M] in
/-- Derives `KeyCenteredSupport` for cross-response `R_w` carried by `(tsupport ∘ part, pal₀ ∪ pal₁)`
directly from primary cover body containment and `nativeGridPaletteWindow_dist_le`! -/
theorem keyCenteredSupport_of_carried_nativeGridPalette
    (site : MixedPhysicalSite Reg L n M) (φ : Reg → M → ℝ) (tune : Reg → ℝ)
    (origin : L → X) (coarse : Pos) (orig : Cut → L) (cellIdx : Cut → Fin n → ℤ)
    (part : Cut → M → ℝ)
    (hMask : ∀ c, part c = physicalGridMask site.atlas site.center site.scale origin coarse (orig c) (cellIdx c))
    (keyOwner : Reg → L) (keyCenter : Reg → X) (R_in R_out : ℝ)
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hδ0 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp)
    (hRadLe : R_in + 2 * A_cmp * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ R_out)
    {U P R_w : Weight}
    (coverU : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases φ tune) P)
    (hUown : ∀ a, keyOwner (coverU.primary a) = coverU.source a)
    (hUtgt : ∀ a, coverU.body a ⊆ (site.chart (coverU.source a)).target)
    (hUwin : ∀ a, (site.chart (coverU.source a)).symm '' coverU.body a ⊆ site.window (coverU.source a))
    (hUbody : ∀ a, coverU.body a ⊆ closedBall (keyCenter (coverU.primary a)) R_in)
    (hPown : ∀ b, keyOwner (coverP.primary b) = coverP.source b)
    (hPtgt : ∀ b, coverP.body b ⊆ (site.chart (coverP.source b)).target)
    (hPwin : ∀ b, (site.chart (coverP.source b)).symm '' coverP.body b ⊆ site.window (coverP.source b))
    (hPbody : ∀ b, coverP.body b ⊆ closedBall (keyCenter (coverP.primary b)) R_in)
    (hRcar :
      let live := site.withMaterialPhases φ tune
      R_w.carriedByRooms (fun c => tsupport (part c)) (fun c =>
        fourierCellPrimaryPalette live U coverU (orig c) (nativeGridPaletteWindow live origin coarse (orig c) (cellIdx c)) ∪
        fourierCellPrimaryPalette live P coverP (orig c) (nativeGridPaletteWindow live origin coarse (orig c) (cellIdx c)))) :
    KeyCenteredSupport site keyOwner keyCenter R_out R_w := by
  have hAnn : 0 ≤ A_cmp := zero_le_one.trans hA
  have hOne {W : Weight} (cover : MixedPrimaryCover (site.withMaterialPhases φ tune) W)
      (hOwn : ∀ a, keyOwner (cover.primary a) = cover.source a)
      (hTgt : ∀ a, cover.body a ⊆ (site.chart (cover.source a)).target)
      (hWin : ∀ a, (site.chart (cover.source a)).symm '' cover.body a ⊆ site.window (cover.source a))
      (hBody : ∀ a, cover.body a ⊆ closedBall (keyCenter (cover.primary a)) R_in)
      (c : Cut) (key : Reg)
      (hMem : key ∈ fourierCellPrimaryPalette (site.withMaterialPhases φ tune) W cover (orig c)
        (nativeGridPaletteWindow (site.withMaterialPhases φ tune) origin coarse (orig c) (cellIdx c)))
      {x : M} (hx : x ∈ tsupport (part c)) :
      x ∈ (site.chart (keyOwner key)).symm '' closedBall (keyCenter key) R_out := by
    obtain ⟨a, zO, z, rfl, hzO, hzBody, hqEq⟩ := fourierCellPrimaryPalette_mem_primary_body cover hMem
    rw [hMask c] at hx
    have hxG := physicalGridMask_window site.atlas site.center site.scale origin coarse (orig c) (cellIdx c) hx
    have hxWin : x ∈ site.window (orig c) :=
      hcarry (orig c) (physicalGridMask_tsupport site.atlas site.center site.scale origin coarse (orig c) (cellIdx c) hx)
    have hxPal : site.chart (orig c) x ∈
        nativeGridPaletteWindow (site.withMaterialPhases φ tune) origin coarse (orig c) (cellIdx c) := by
      refine ⟨(site.chart (orig c)).map_source hxG.1, ?_⟩
      change (site.chart (orig c)).symm (site.chart (orig c) x) ∈
        nativeGridWindow (site.chart (orig c)) (site.chart (orig c)).source (origin (orig c)) coarse (cellIdx c)
      rwa [(site.chart (orig c)).left_inv hxG.1]
    set q₀ : M := (site.chart (orig c)).symm zO
    have hqSrc0 : q₀ ∈ (site.chart (orig c)).source := (site.chart (orig c)).map_target hzO.1
    have hqChart0 : site.chart (orig c) q₀ = zO := (site.chart (orig c)).right_inv hzO.1
    have hqWinA : q₀ ∈ site.window (cover.source a) := hqEq ▸ hWin a ⟨z, hzBody, rfl⟩
    have hdxq : dist (site.chart (orig c) x) (site.chart (orig c) q₀) ≤ 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) := by
      rw [hqChart0]
      exact nativeGridPaletteWindow_dist_le (site.withMaterialPhases φ tune) origin coarse (orig c) (cellIdx c) hxPal hzO
    have hstep : (site.scale : ℝ) * dist (site.chart (orig c) x) (site.chart (orig c) q₀) ≤ δ_cmp :=
      (mul_le_of_le_one_left dist_nonneg site.smallScale).trans (hdxq.trans hδ0)
    obtain ⟨hxSrcA, hxMove⟩ := hcmp site.center site.scale (orig c) (cover.source a)
      q₀ x x hqWinA hxWin hxG.1 hqSrc0 hstep hstep
    have hqChartA : site.chart (cover.source a) q₀ = z := by
      rw [← hqEq]; exact (site.chart (cover.source a)).right_inv (hTgt a hzBody)
    have hdz : dist (site.chart (cover.source a) q₀) (keyCenter (cover.primary a)) ≤ R_in := by
      rw [hqChartA]; exact mem_closedBall.mp (hBody a hzBody)
    have hDistOut : dist (site.chart (cover.source a) x) (keyCenter (cover.primary a)) ≤ R_out := by
      have htri := dist_triangle (site.chart (cover.source a) x) (site.chart (cover.source a) q₀) (keyCenter (cover.primary a))
      have hmul : A_cmp * dist (site.chart (orig c) x) (site.chart (orig c) q₀) ≤
          2 * A_cmp * Real.sqrt (n : ℝ) * (coarse : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hdxq hAnn
        linarith only [h1]
      linarith only [htri, hxMove, hmul, hdz, hRadLe]
    rw [hOwn a]
    exact ⟨site.chart (cover.source a) x, mem_closedBall.mpr hDistOut, (site.chart (cover.source a)).left_inv hxSrcA⟩
  intro a key hk x hx
  obtain ⟨c, hpal, hsupp⟩ := hRcar a
  rcases Finset.mem_union.mp (hpal hk) with hInU | hInP
  · exact hOne coverU hUown hUtgt hUwin hUbody c key hInU (hsupp hx)
  · exact hOne coverP hPown hPtgt hPwin hPbody c key hInP (hsupp hx)

end KeySupportPropagation

end CriticalEmbedding.Feedback.Neon2MainBandBridge
