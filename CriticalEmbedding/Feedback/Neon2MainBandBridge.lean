import CriticalEmbedding.Feedback.Neon2MainBandExecution
import CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlueCore
import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
import CriticalEmbedding.Feedback.Neon2MainStageGlue
import CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierRates

/-!
# Two-Band Carrier, Key-Support & Single-Band Transport Adapter (`Neon2MainBandBridge`)

Modular, low-heartbeat (`400000` HB) integration bridge connecting `Neon2MainBandExecution`,
`Neon2MainSubBallJointElection`, `Neon2TwoBandPaletteAssembly`, and `Neon2KeySupportGeometry`
into `Neon2MainTwoBandAssembly` (ZERO `cbk`/`bank` boilerplate!):

1. **Section 1 — Rate-Stable Carrier Upgrade & 4-Stage Enlarged-Window Carrier Dispatch**:
   - `materialGridCarrierSource_to_stable_lower_order`: upgrades `MaterialGridCarrierSource`
     from `rates` to `MaterialGridKernelCosts.rates basis rates` (`hstable`!) and lowers
     order `N' ≤ N`.
   - `stage0_carrier_of_enlarged_oracle`, `stage1_carrier_of_enlarged_oracle`,
     `cross_carrier_of_enlarged_oracle`, `stage2_carrier_of_enlarged_oracle`: turns ONE
     enlarged-window carrier oracle (from `build_twoBand_enlarged_covers_and_rim_carriers`)
     directly into all four `MaterialGridCarrierSource` oracles of
     `physicalQuarticPacketSolve_of_twoBand_attenuated_driven`!
2. **Section 2 — Stage-0/1/2 `KeyCenteredSupport` Cell-Hit Propagation**:
   - `keyCenteredSupport_of_stage_single_multi`: upgrades single/multi support of `Y_w` or `Z_w`
     + a previous-stage hit bound into `KeyCenteredSupport` via `cell_hit_support_and_grid_ball`.
   - `keyCenteredSupport_of_carried_nativeGridPalette`: derives `KeyCenteredSupport` for `R_w`
     carried by `(tsupport ∘ part, pal₀ ∪ pal₁)` via `nativeGridPaletteWindow_dist_le`.
3. **Section 3 — Single-Band Transport Execution Adapter (`run_band_transport_with_elected_rules`)**:
   - Wraps `smallMaterialBump_partition_and_guard_prices` + `transport_pointwise_occ_bound` +
     `rimAffineOfMat_eqOn_open_of_window` + `execute_transport_band_on_partition` once for
     EITHER Band 0 (`Sum.inl`) or Band 1 (`Sum.inr`), returning `(W_tr, cover_tr, md, emb)`
     with exact `KeyCenteredSupport`, compact body containment, `QuarticWeightPrices`,
     `Stage0MarginPrices`, `meanRate₀_hi`, and `LetterAttenuatedVelocityWindow`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option profiler true

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainBandBridge

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
open CriticalEmbedding.Feedback.Neon2MainBandExecution
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierRates

universe uM uL

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

private abbrev bridgeMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev bridgeMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] bridgeMapNorm bridgeMapSpace

private abbrev bridgeFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev bridgeFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] bridgeFormNorm bridgeFormSpace

private abbrev bridgeStressReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2400] bridgeStressReaderNorm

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

/-! ## Section 3: Single-Band Transport Execution Adapter (`run_band_transport_with_elected_rules`) -/

section SingleBandAdapter

variable {n q : ℕ} {M : Type uM} {L : Type uL} {J_grid : Type*} {S_grid F_sp : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [decL : DecidableEq L] [Fintype J_grid] [DecidableEq J_grid]
  [NormedAddCommGroup S_grid] [InnerProductSpace ℝ S_grid] [FiniteDimensional ℝ S_grid]
  [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- **Single-Band Elected-Rule Transport Runner**:
Runs `execute_transport_band_on_partition` on ONE reached partition `E₀` (`Band 0` with `tag = Sum.inl`
OR `Band 1` with `tag = Sum.inr`), automatically discharging:
- `hKeyInj`, `hPhaseWave` (via `rimAffineOfMat_eqOn_open_of_window`!),
- `hOcc` (via `transport_pointwise_occ_bound`!),
- the injective layout embedding `emb : Fin W.weight.count → Fin layoutCount` compatible with
  `build_twoBand_enlarged_covers_and_rim_carriers`, `transport_stage0/1/2_roomPaletteBound`,
  AND `transport_nativeGridPalette_band0/1_card_le`,
- `KeyCenteredSupport` and universal compact body containment `body ⊆ closedBall R.center (4 * w) ∩ closedBall ctr reach`,
- plus all `QuarticWeightPrices`, `Stage0MarginPrices`, `meanRate₀_hi`, and `LetterAttenuatedVelocityWindow`! -/
theorem run_band_transport_with_elected_rules
    (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X)
    (j_grid : S_grid ≃ₗ[ℝ] SymmetricSquare X)
    (β_grid : Module.Basis J_grid ℝ (StrongDual ℝ X)) (basis_grid : Module.Basis J_grid ℝ F_sp)
    (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r_stage m_grade : ℕ) (par : PhysicalFeedbackParameters n r_stage)
    (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (T_dem : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (V_aux Z_aux : Weight)
    {own : M → L} {a_scale : ℝ}
    {Hh : L → Type*}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
      (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : Hh (own xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own xm)) k => nativeSamplingUnitBall k)) a_scale xm)
    (E₀ : ReachedGaussianPartition (H := Hh) (owner := own)
      (law := fun i => nativeRadialLaws (fun (_ : Hh i) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun i => nativeRadialBodies (fun (_ : Hh i) k => nativeSamplingUnitBall k)) R)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (hShape : ∀ i : ↥E₀.labels, (R i.val).packet.arity = fun j => arity i j + 1)
    (sheetsCap slots : ℕ) (hslots : 0 < slots)
    (hCntPos : ∀ i : ↥E₀.labels, 0 < (R i.val).packet.count)
    (hCntLe : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheetsCap)
    -- Scales, partition widths, orders & cutoff
    (w d r_step w_big : Pos) (ν : ℝ) (hν : 0 ≤ ν)
    (hStepEq : (r_step : ℝ) = (d : ℝ) * site.amplitude ^ par.β)
    (hw1 : (w : ℝ) ≤ 1) (hdw : (d : ℝ) ≤ (w : ℝ)) (hrd : (r_step : ℝ) ≤ (d : ℝ))
    (hd1 : (d : ℝ) ≤ 1) (hwwbig : (w : ℝ) ≤ (w_big : ℝ))
    (hBand : site.δ ≤ (d : ℝ) ^ 2)
    (hδw : (site.withMaterialPhases phase wave).δ ≤ (w : ℝ))
    (hδd : (site.withMaterialPhases phase wave).δ ≤ (d : ℝ))
    (hWider : Real.sqrt site.δ ≤ (w : ℝ)) (hδ1 : site.δ ≤ 1)
    (hCoarseW : Real.sqrt (site.amplitude ^ blockExponent r_stage) ≤ (w : ℝ))
    (hwInvLe : (w : ℝ)⁻¹ ≤ (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ))
    (hBumps : E₀.PhysicalBumps R w)
    (hWidthLe : ∀ x, E₀.width x ≤ 16 * (w : ℝ))
    (hWidthGe : ∀ i : ↥E₀.labels, 4 * (w : ℝ) ≤ E₀.width i.val)
    (K J_obs J_neu N_Y m_prim S_ord Q_ord P_quad N_quad k_tail N_cut : ℕ)
    (hK : 1 ≤ K) (hObsLeNeu : J_obs ≤ J_neu)
    (hObsOrd : quarticFeedbackBase m_grade (nativeGridFeedbackDepth n r_stage) 0 + 2 ≤ J_obs)
    (hNY : N_Y ≤ J_obs)
    (hQuadLeNeu : max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1) ≤ J_neu + 1)
    (hQord : max (J_obs + 1) (m_prim + 3) ≤ Q_ord)
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (R_χ : ℝ) (hRχ : 0 ≤ R_χ) (hχSupp : tsupport χ ⊆ closedBall (0 : X) R_χ)
    (hCutReach : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ 2 * Real.sqrt (n : ℝ) * (d : ℝ) * site.amplitude ^ (-par.β))
    -- Small-bump partition & guard
    (partSq : ↥E₀.labels → M → ℝ) (guard : ↥E₀.labels → X → ℝ)
    (B_p B_g : ℝ) (hBp0 : 0 ≤ B_p) (hBg0 : 0 ≤ B_g)
    (hPartSpec :
      let O (i : ↥E₀.labels) : Set X := ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))
      let Q_cut (i : ↥E₀.labels) : Set X := closedBall (R i.val).center (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ))
      (∀ x : M, ∑ i : ↥E₀.labels, partSq i x = 1) ∧
      (∀ i x, 0 ≤ partSq i x ∧ partSq i x ≤ 1) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun x => partSq i ((site.chart (own i.val)).symm x)) (O i)) ∧
      (∀ i, ∀ x ∈ O i, partSq i ((site.chart (own i.val)).symm x) ≠ 0 → guard i x = 1) ∧
      (∀ i (y : M), y ∉ (site.chart (own i.val)).symm '' tsupport (guard i) → partSq i y = 0) ∧
      (∀ i, WeightedJetBound (J_neu + K + 1) w (O i) (fun x => partSq i ((site.chart (own i.val)).symm x)) B_p) ∧
      (∀ i, ContDiff ℝ ∞ (guard i)) ∧
      (∀ i, tsupport (guard i) ⊆ O i) ∧
      (∀ i, tsupport (guard i) ⊆ closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) ∧
      (∀ i, closure ((site.chart (own i.val)).symm '' tsupport (guard i)) ⊆ site.window (own i.val)) ∧
      (∀ i, WeightedJetBound (J_neu + K + 1) w (O i) (guard i) B_g) ∧
      (∀ i, closure ((site.chart (own i.val)).symm '' Q_cut i) ⊆ site.window (own i.val)) ∧
      (∀ x : M,
        (Finset.univ.filter (fun i : ↥E₀.labels =>
          x ∈ closure ((site.chart (own i.val)).symm '' (Q_cut i ∪ tsupport (guard i))))).card ≤
          physicalMaterialOverlap (n := n) M L) ∧
      (∀ x : M,
        (Finset.univ.filter (fun i : ↥E₀.labels =>
          x ∈ (site.chart (own i.val)).symm '' tsupport (guard i))).card ≤
          physicalMaterialOverlap (n := n) M L))
    (hBall8Win : ∀ i : ↥E₀.labels, ball (R i.val).center (8 * (w : ℝ)) ⊆ (R i.val).packet.window)
    (hWinObs : ∀ i : ↥E₀.labels, (R i.val).packet.window ⊆ site.obs (own i.val))
    (hObsWin : ∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    -- Base row bounds & `G` bounds
    (t_row B_row I_row cG G₀ E_syn : ℝ) (hwLe : (w : ℝ) ≤ 2 * t_row)
    (hBrow0 : 0 ≤ B_row) (hIrow0 : 0 ≤ I_row) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hEsyn0 : 0 ≤ E_syn)
    (N_geo : ℕ) (hJneuNgeo : J_neu + 1 ≤ N_geo)
    (hPaidRow : ∀ i : ↥E₀.labels,
      PurchasedNormalRowBounds (R i.val).normal (registeredStressCoordinateMetric n) N_geo
        (R i.val).packet.window t_row B_row I_row)
    (hGram : ∀ o : L, ∀ z ∈ site.obs o, ∀ v : X,
      cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M)) z v‖ ^ 2)
    (hPosG : ∀ o : L, ∀ m ≤ N_geo, ∀ z ∈ site.obs o,
      (w : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) (site.G ∘ ((site.chart o).symm : X → M)) z‖ ≤ G₀)
    (hSynPrice :
      let R₀ := (∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row
      ∀ (o : L) («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.G (site.chart o) site.slope),
        «D».stress = j₀ → ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω → Ω ⊆ «D».domain →
          PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart o).symm : X → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) Ω Z w w N_geo cG G₀ R₀ (1 + I_row) 2 1 →
          (∀ x ∈ Z, ‖«D».row x‖ ≤ B_row) →
          ForcingJet N_geo w Ω Z (normalSynthesisMap j₀ site.slope (site.G ∘ ((site.chart o).symm : X → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E_syn)
    -- Sub-ball centers, Stage-A prices, and smallness bounds
    (t₀ : ∀ i : ↥E₀.labels, radialMomentAmbient (arity i))
    (ρ_sub gap : ℝ) (hρPos : 0 < ρ_sub) (hgap : 0 < gap)
    (m_mass M_mass M₀_raw γ_cone slowFee₂ B_raw_col A_quad E_quad M_H_mat c_pd M_ξ
      C_hist M_c_box M_room C_tr R_pad P_prof_B B_σ_cap : ℝ)
    (E_str : ℝ≥0) (C_env C_att_B : ℕ → ℕ → ℝ)
    (C_wt C_gram C_off C_resp C_scale B_demand C_ov C_sqrt : ℝ)
    (hAquad0 : 0 ≤ A_quad) (hEquad0 : 0 ≤ E_quad)
    (hc : 0 < c_pd) (hMξ : 0 ≤ M_ξ) (hChist1 : 1 ≤ C_hist) (hMroom0 : 0 ≤ M_room)
    (hCtr0 : 0 ≤ C_tr) (hPprofPos : 0 < P_prof_B)
    (hCenv0 : ∀ N ≤ Q_ord, ∀ P_mom : ℕ, 0 ≤ C_env N P_mom)
    (hCattPos : ∀ N_att P_mom : ℕ, 0 < C_att_B N_att P_mom)
    (hCwt0 : 0 ≤ C_wt) (hCgram0 : 0 ≤ C_gram) (hCoff0 : 0 ≤ C_off) (hCresp0 : 0 ≤ C_resp)
    (hCscale0 : 0 ≤ C_scale) (hBdem0 : 0 ≤ B_demand) (hCov0 : 0 ≤ C_ov) (hCsqrt0 : 0 ≤ C_sqrt)
    (hCutAnn : (site.amplitude ^ ν) ^ N_cut ≤ ((d : ℝ) / (w : ℝ)) ^ S_ord)
    (hPad : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ (1 / 2 : ℝ) * (w : ℝ))
    (hPadBig : (d : ℝ) / site.amplitude ^ ν * R_pad ≤ (9 / 2 : ℝ) * (w : ℝ))
    (hTailEnv1 : (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) ≤ 1)
    (hBσCap :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      C_scale * C_wt + 2 * C_S * (B_demand + C_R * θ_eff * (C_scale * C_wt)) ≤ B_σ_cap)
    -- Pre-computed room pack, quadrature, profile & mean prices
    (hRoomPack :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      let θ_tr : ℝ := ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹)
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      ∀ i : ↥E₀.labels,
        let μ := samplingProbability (radialMomentHaar (arity i))
        let a_ang := (radialMomentCoordEquiv (arity i)).symm (t₀ i)
        let K_ang := contractedAngularBody (radialMomentCoordinate (arity i)) a_ang ρ_sub
        let key : ↥(radialMomentBody (arity i)) → (EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))) := fun θ => a_ang + ρ_sub • angularVector (radialMomentCoordinate (arity i)) θ
        let m₀ : Fin n → ℤ := fun j => ⌊-((R i.val).center j / (r_step : ℝ))⌋
        let c₀ : X := physicalLatticeSite (r_step : ℝ) m₀
        ∃ (raw_sub : X → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) (R i.val).packet.count n)
          (q_path : Fin (R i.val).packet.count → ℝ → (EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))) → X → MarkParam Slot n),
          ContDiffOn ℝ ∞ raw_sub (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) ∧
          (∀ z ∈ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))), ‖raw_sub z‖ ≤ max (M₀_raw / m_mass + 1) M₀_raw) ∧
          (∀ z ∈ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))), ∀ u : X, ‖u‖ = 1 → ∃ j : Fin (R i.val).packet.count, γ_cone / (4 * M_mass) ≤ inner ℝ (roomVec (raw_sub z) j) u) ∧
          (∀ k' : ℕ, 1 ≤ k' → k' ≤ J_neu + K + 1 → ∀ z ∈ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))), (w : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' raw_sub z‖ ≤ max B_raw_col slowFee₂) ∧
          (∀ z ∈ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))), ∀ w' : StrongDual ℝ (StressCoordinateModel n), (raw_sub z).2 w' = 0 →
            ∀ q' ∈ ((R i.val).normal.row z).ker, w' q' = 0) ∧
          (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))))) × X => q_path a p.1.1 p.1.2 p.2)) ∧
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : (EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))), ∀ z : X,
            q_path a s p z ∈ U.parameters ∧
            (markParamToPolynomialMark (q_path a s p z)).width = s * (d : ℝ) ∧
            (markParamToPolynomialMark (q_path a s p z)).weight = 1) ∧
          (∀ a, ∀ (σ_s : X → ℝ), ContDiffOn ℝ ∞ σ_s (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) → WeightedJetBound Q_quad w (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) σ_s B_σ_cap →
            ∀ p ∈ K_ang, ∀ u : X, c₀ + (w : ℝ) • u ∈ tsupport (guard i) → ∀ y : X, ∀ q' ≤ Q_quad,
              let F_unit : (((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))) × X) × X) → ChartForm X := fun trip =>
                guardedSqExt (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (guard i) σ_s (c₀ + (w : ℝ) • trip.1.2) •
                  cutSlotChartForm (U.mark (q_path a 1 trip.1.1 (c₀ + (w : ℝ) • trip.1.2)))
                    χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (site.amplitude ^ ν) trip.2
              ‖iteratedFDeriv ℝ q' F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) ∧
          (∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
            (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (w : ℝ)) ^ S_ord →
            ∀ a : Fin (R i.val).packet.count, ∀ p ∈ K_ang, ∀ z ∈ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))),
            closedBall z ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ ball (R i.val).center (8 * (w : ℝ)) →
            ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ (site.chart (own i.val)).target,
            ∀ window : (site.chart (own i.val)).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ site.window (own i.val),
            let B := U.material site (own i.val) (q_path a 1 p z) z d cut target window
            let buffer_eff : Pos := ⟨(w : ℝ) / (1 + gap⁻¹), div_pos w.property (add_pos zero_lt_one (inv_pos.mpr hgap))⟩
            ∃ B_outer : FixedGaussianMaterial site,
              B_outer.source = own i.val ∧ B_outer.center = z ∧ B_outer.width = d ∧
              B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
              (∀ x ∈ B_outer.body, ∀ u v : X,
                ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
                  ForcingJet m_prim obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                    (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
              (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : X,
                ForcingJet N oneWidth univ {y}
                  (fun w' => GaussianPrimary.envelope w' • B_outer.realShape w' - GaussianPrimary.envelope w' • B.realShape w')
                  (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
                ForcingJet N oneWidth univ {y}
                  (fun w' => GaussianPrimary.envelope w' • B_outer.imagShape w' - GaussianPrimary.envelope w' • B.imagShape w')
                  (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))) ∧
          (let F_sheet : Fin (R i.val).packet.count → (((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))) × X) × X) → ChartForm X := fun a trip =>
              cutSlotChartForm (U.mark (q_path a 1 trip.1.1 trip.1.2)) χ frozenCoordinate
                (nativeSlotPowers (J := Uidx) cap Q_ord) (site.amplitude ^ ν) trip.2
            let Φ_cut_chart : (Fin (R i.val).packet.count → X → ℝ) → X → ChartForm X := fun s_i x =>
              ∑ a : Fin (R i.val).packet.count, angularSiteContinuum μ key (guardedSqExt (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (guard i) (s_i a)) (F_sheet a) (d : ℝ) x
            let Φ₀_chart : (Fin (R i.val).packet.count → X → ℝ) → X → ChartForm X := fun s_i x =>
              (guard i x ^ 2) • ∑ a : Fin (R i.val).packet.count, s_i a x • normalMeanStressReader (R i.val).normal.stress ((raw_sub x).1 a)
            (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
            (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) →
              ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
            (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
            (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
            (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) →
              tsupport (Φ_cut_chart s_i) ⊆ closedBall (R i.val).center (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ))) ∧
            (∀ j ≤ J_neu + K + 1, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) →
              (∀ a, WeightedJetBound (j + 1) w (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (s_i a) B_s) →
              WeightedJetBound j w univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
                (((R i.val).packet.count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) *
                  C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + site.amplitude ^ ((k_tail : ℝ) * ν)) * B_s))) ∧
          (∀ (a : Fin (R i.val).packet.count) (θ t_sub : radialMomentBody (arity i)),
            t_sub.val = t₀ i + ρ_sub • θ.val → ∀ z ∈ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))),
            (U.mark (q_path a 1 (key θ) z)).frequency =
              ((R i.val).packet.original a).frequency
                (z, ((R i.val).packet.original a).offset z +
                  (R i.val).packet.samplingRadius •
                    ((R i.val).packet.key a (radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity
                      (arity i) (hShape i) t_sub)).val)))
    (hQuadSpec :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ (i : ↥E₀.labels),
        let μ := samplingProbability (radialMomentHaar (arity i))
        let coords := radialMomentCoordinate (arity i)
        let a_ang := (radialMomentCoordEquiv (arity i)).symm (t₀ i)
        ∀ (σ_tot amp : Fin (R i.val).packet.count → X → ℝ),
          (∀ a, ContDiffOn ℝ ∞ (σ_tot a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) →
          (∀ a, ∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)), (1 / 2 : ℝ) ≤ σ_tot a x) →
          (∀ a, ∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)), amp a x ^ 2 = guard i x ^ 2 * σ_tot a x) →
          (∀ a x, guard i x = 0 → amp a x = 0) →
        ∀ (q_ang : Fin (R i.val).packet.count → EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) → X → MarkParam Slot n),
          (∀ a, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) × X => q_ang a p.1 p.2)) →
          (∀ a p z, (markParamToPolynomialMark (q_ang a p z)).width = (d : ℝ) ∧
            (markParamToPolynomialMark (q_ang a p z)).weight = 1) →
          let ρ_cut : Pos := ⟨site.amplitude ^ ν, Real.rpow_pos_of_pos site.positive ν⟩
          let F_sheet : Fin (R i.val).packet.count → ((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) × X) × X) →
              ChartForm X := fun a trip =>
            cutSlotChartForm (U.mark (q_ang a trip.1.1 trip.1.2)) χ frozenCoordinate
              (nativeSlotPowers (J := Uidx) cap Q_ord) (ρ_cut : ℝ) trip.2
          (∀ a, ∀ p ∈ contractedAngularBody coords a_ang ρ_sub, ∀ u : X,
            let m₀ : Fin n → ℤ := fun j => ⌊-((R i.val).center j / (r_step : ℝ))⌋
            let c₀ : X := physicalLatticeSite (r_step : ℝ) m₀
            c₀ + (w : ℝ) • u ∈ tsupport (guard i) →
            ∀ y : X, ∀ q' ≤ max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1),
            let F_unit : ((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) × X) × X) →
                ChartForm X := fun trip =>
              guardedSqExt (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (guard i) (σ_tot a) (c₀ + (w : ℝ) • trip.1.2) •
                F_sheet a ((trip.1.1, c₀ + (w : ℝ) • trip.1.2), trip.2)
            ‖iteratedFDeriv ℝ q' F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) →
          let sites := physicalLatticeSites (tsupport (guard i))
            ((isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
              (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)) r_step
          ∀ (L_at : ℕ)
            (R_m : ∀ (_a : Fin (R i.val).packet.count) (_m : ↥sites), PositiveMomentRule μ
              (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) P_quad) coords) L_at)
            (_R_def : PositiveMomentRule μ
              (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) P_quad) coords) L_at)
            (fit : ∀ (a : Fin (R i.val).packet.count) (m : ↥sites) (l : Fin L_at),
              primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (physicalLatticeSite (r_step : ℝ) m.val) d ⊆
                (site.chart (own i.val)).target)
            (win : ∀ (a : Fin (R i.val).packet.count) (m : ↥sites) (l : Fin L_at),
              (site.chart (own i.val)).symm '' primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y))
                (physicalLatticeSite (r_step : ℝ) m.val) d ⊆ site.window (own i.val)),
            let key := fun θ => a_ang + ρ_sub • angularVector coords θ
            let B_mat := fun (a : Fin (R i.val).packet.count) (m : ↥sites) (l : Fin L_at) =>
              U.material site (own i.val) (q_ang a (key ((R_m a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val))
                (physicalLatticeSite (r_step : ℝ) m.val) d ρ_cut (fit a m l) (win a m l)
            let mag := fun (a : Fin (R i.val).packet.count) (m : ↥sites) (l : Fin L_at) =>
              Real.sqrt (((r_step : ℝ) / (d : ℝ)) ^ n * (R_m a m).weight l) *
                amp a (physicalLatticeSite (r_step : ℝ) m.val)
            let H_room : TensorSection (I := 𝓘(ℝ, X)) (M := M) :=
              ∑ a : Fin (R i.val).packet.count, ∑ m : ↥sites, ∑ l : Fin L_at, scaledGaussianHermitianTensor (B_mat a m l) (mag a m l)
            let Φ_cut_room : X → ChartForm X := fun x =>
              ∑ a : Fin (R i.val).packet.count, angularSiteContinuum μ key
                (guardedSqExt (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (guard i) (σ_tot a)) (F_sheet a) (d : ℝ) x
            (ContDiffOn ℝ ∞ (chartTensorField (site.chart (own i.val)) H_room) (site.chart (own i.val)).target) ∧
            WeightedJetBound J_obs d (site.chart (own i.val)).target
              (fun x => Φ_cut_room x - chartTensorField (site.chart (own i.val)) H_room x)
              (((R i.val).packet.count : ℝ) * (A_quad * M_room * ρ_sub ^ (P_quad + 1) + E_quad * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N_quad)))
    (hProfB :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ (s : L) (m : MarkParam Slot n), m ∈ U.parameters →
        ∀ (center : X) (ρ_cut : Pos), (ρ_cut : ℝ) ≤ 1 → ∀ target window,
        let B := U.material site s m center d ρ_cut target window
        ForcingJet (max (J_obs + 1) (m_prim + 3)) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B.realShape y) P_prof_B ∧
        ForcingJet (max (J_obs + 1) (m_prim + 3)) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B.imagShape y) P_prof_B ∧
        ∀ (N_att P_mom : ℕ) (y : X),
          ForcingJet (N_att + 1) oneWidth univ {y} (fun u => GaussianPrimary.envelope u • B.realShape u)
            (C_att_B N_att P_mom / (1 + ‖y‖) ^ P_mom) ∧
          ForcingJet (N_att + 1) oneWidth univ {y} (fun u => GaussianPrimary.envelope u • B.imagShape u)
            (C_att_B N_att P_mom / (1 + ‖y‖) ^ P_mom))
    (hMeanRoomPrice :
      ∀ (count : ℕ), 0 < count → count ≤ sheetsCap →
      ∀ (O : Set X), IsOpen O →
      ∀ raw : X → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) count n,
        ContDiffOn ℝ ∞ raw O →
        (∀ x ∈ O, ‖raw x‖ ≤ max (M₀_raw / m_mass + 1) M₀_raw) →
        (∀ x ∈ O, ∀ u : X, ‖u‖ = 1 → ∃ j : Fin count, γ_cone / (4 * M_mass) ≤ inner ℝ (roomVec (raw x) j) u) →
        (∀ j' : ℕ, 1 ≤ j' → j' ≤ J_neu + K + 1 → ∀ x ∈ O, (w : ℝ) ^ j' * ‖iteratedFDeriv ℝ j' raw x‖ ≤ max B_raw_col slowFee₂) →
        (∀ j : Fin count, ContDiffOn ℝ ∞ (fun x => roomPosWeight (raw x) j) O ∧
          WeightedJetBound (J_neu + K + 1) w O (fun x => roomPosWeight (raw x) j) C_wt) ∧
        (∀ j : Fin count, ContDiffOn ℝ ∞ (fun x => roomGramMap (raw x) j) O ∧
          WeightedJetBound (J_neu + K + 1) w O (fun x => roomGramMap (raw x) j) C_gram) ∧
        (ContDiffOn ℝ ∞ (fun x => roomOffsetMean (raw x)) O ∧
          WeightedJetBound (J_neu + K + 1) w O (fun x => roomOffsetMean (raw x)) C_off) ∧
        (ContDiffOn ℝ ∞ (fun x => roomRespMean (raw x)) O ∧
          WeightedJetBound (J_neu + K + 1) w O (fun x => roomRespMean (raw x)) C_resp) ∧
        (∀ x ∈ O, (raw x).2 (roomOffsetMean (raw x)) = 0 ∧ ∀ H, (raw x).2 (roomRespMean (raw x) H) = 0) ∧
        (∀ (m_sq : ℝ), 0 ≤ m_sq → m_sq ≤ 1 → ∀ x ∈ O, ∀ j : Fin count, ∀ H : StrongDual ℝ (StressCoordinateModel n),
          ‖H‖ ≤ ‖integerFeedbackStressRead j₀‖ * B_demand →
          1 ≤ C_scale * roomPosWeight (raw x) j + m_sq * roomGramMap (raw x) j H))
    (hDemandSm : ∀ b : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart b) T_dem.val) (site.chart b).target)
    (hDemandJet : ∀ b : L, WeightedJetBound (J_neu + K) w (site.obs b)
      (chartTensorField (site.chart b) T_dem.val) B_demand)
    (hOverlapPrice_j : ∀ j ≤ J_neu + K, ∀ (s b : L) (T : TensorSection (I := 𝓘(ℝ, X)) (M := M)),
      ContDiffOn ℝ ∞ (chartTensorField (site.chart s) T) (site.chart s).target →
      closure {x : M | T x ≠ 0} ⊆ site.window s →
      ∀ (δ : Pos), (δ : ℝ) ≤ 1 → ∀ (L' : ℝ),
        WeightedJetBound j δ (site.chart s).target (chartTensorField (site.chart s) T) L' →
        WeightedJetBound j δ (site.obs b) (chartTensorField (site.chart b) T) (C_ov * L'))
    (hContr :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      C_R * C_S * θ_eff ≤ 1 / 2)
    (hPosCap :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      let B_base := C_scale * C_wt
      C_R * C_S * θ_eff * (B_base + 2 * C_S * (B_demand + C_R * θ_eff * B_base)) ≤ 1 / 2)
    (hSqrtPrice :
      ∀ i : ↥E₀.labels, ∀ σ : X → ℝ,
        ContDiffOn ℝ ∞ σ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) →
        WeightedJetBound (J_neu + 1) w (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) σ B_σ_cap →
        (∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)), (1 / 2 : ℝ) ≤ σ x) →
        ContDiffOn ℝ ∞ (fun x => Real.sqrt (σ x)) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) ∧
        WeightedJetBound (J_neu + 1) w (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (fun x => Real.sqrt (σ x)) C_sqrt)
    -- Elected sub-ball packets, nodes, and registered `src` / `(phase, wave, keyOwner, keyCenter, keyScale)`
    (node_all : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i r_step), Fin slots → radialMomentBody (arity v.1))
    (pack_all : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i r_step),
      RadialFixedMomentPacket (arity v.1) P_quad slots)
    (hNodePull : ∀ v l, (node_all v l).val = t₀ v.1 + ρ_sub • ((pack_all v).rule.node l).val)
    (pack_def : ∀ i : ↥E₀.labels, RadialFixedMomentPacket (arity i) P_quad slots)
    (tag : ℕ → Reg) (hTagInj : Injective tag)
    (src : Fin (Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i r_step))),
        Fin 1 × Fin slots)) → FixedGaussianMaterial site)
    (keyOwner : Reg → L) (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (hSrcMatch :
      let lay := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i r_step))), Fin 1 × Fin slots
      let index := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R i r_step)).symm
      let roomOf := fun u : Fin (Fintype.card lay) => ((Fintype.equivFin lay).symm u).1.1
      let pickOf := fun u : Fin (Fintype.card lay) => index (roomOf u) ((Fintype.equivFin lay).symm u).1.2
      let slotOf := fun u : Fin (Fintype.card lay) => ((Fintype.equivFin lay).symm u).2.2
      ∀ u : Fin (Fintype.card lay),
        (src u).source = own (roomOf u).val ∧
        (src u).center = physicalLatticeSite (r_step : ℝ) (pickOf u).2.val ∧
        (src u).frequency =
          ((R (roomOf u).val).packet.original (pickOf u).1).frequency
            (physicalLatticeSite (r_step : ℝ) (pickOf u).2.val,
             ((R (roomOf u).val).packet.original (pickOf u).1).offset (physicalLatticeSite (r_step : ℝ) (pickOf u).2.val) +
               (R (roomOf u).val).packet.samplingRadius •
                 ((R (roomOf u).val).packet.key (pickOf u).1
                   (radialMomentCommonRead (R (roomOf u).val).packet.sheet (R (roomOf u).val).packet.arity
                     (arity (roomOf u)) (hShape (roomOf u)) (node_all ⟨roomOf u, pickOf u⟩ (slotOf u)))).val) ∧
        keyOwner (tag u.val) = own (roomOf u).val ∧
        keyCenter (tag u.val) = physicalLatticeSite (r_step : ℝ) (pickOf u).2.val ∧
        keyScale (tag u.val) = d ∧
        wave (tag u.val) = (d : ℝ) ^ 2 ∧
        phase (tag u.val) = rimAffineOfMat rim (src u))
    -- Remaining absorption budgets
    (hRatio :
      let buffer_eff : Pos := ⟨(w : ℝ) / (1 + gap⁻¹), div_pos w.property (add_pos zero_lt_one (inv_pos.mpr hgap))⟩
      (d : ℝ) ^ 2 * ((d : ℝ) / (buffer_eff : ℝ)) ^ S_ord ≤ site.amplitude ^ (2 : ℝ))
    (B_pos : ℝ) (hBpos : 0 ≤ B_pos)
    (hBposLe :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ_eff * B_base
      let B_force_base := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off)
      let B_force_step := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * ‖integerFeedbackStressRead j₀‖)
      let B_force_max := max B_force_base (B_force_step * B₀)
      let α_src : ℝ := ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹
      let R_row_sum : ℝ := ∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖ * B_row
      2 ^ (J_neu + 1) * (2 ^ (J_neu + 1) * 2 * 1) *
        halfCoefficientJetBudget (J_neu + 1) α_src (‖bilinearEntries n‖ * R_row_sum) (‖bilinearEntries n‖ * B_force_max) ≤ B_pos)
    (B_mean_hi : ℝ≥0) (τ : ℝ)
    (hPaidPos :
      let overlap := (K + 1) * physicalMaterialOverlap (n := n) M L
      let B_room := (normalMeanChartPrice site J_neu : ℝ) * B_pos
      let B_tot := (overlap : ℝ) * B_room
      site.amplitude * (((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n r_stage) 0 + 3 : ℕ) : ℝ) * B_tot * (w : ℝ)⁻¹) ≤
        (rawCost.meanMovement 0 : ℝ) * (site.amplitude ^ ((1 : ℝ) - 1 / 40) *
          (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ)))
    (hPaidErr :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ_eff * B_base
      let q_n := C_R * C_S * θ_eff
      let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
      let E_diff_h : ℝ := C_env (J_obs + 1) 0 * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1)
      let err_diff : ℝ := (sheetsCap : ℝ) * (2 * R_χ + 3) ^ n * ((site.amplitude ^ ν)⁻¹) ^ n * M_mag ^ 2 *
        ((n : ℝ) ^ 2 * ((2 : ℝ) ^ J_obs * (1 + M_ξ) ^ 2 * (2 * P_prof_B + E_diff_h) * E_diff_h))
      let err_quad : ℝ := (sheetsCap : ℝ) * (A_quad * M_room * ρ_sub ^ (P_quad + 1) + E_quad * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N_quad)
      site.amplitude * ((physicalMaterialOverlap (n := n) M L : ℝ) * (C_ov * (err_quad + err_diff)) + q_n ^ K * B₀) ≤
        (rawCost.meanError 0 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ))
    (hMeanCoeff :
      (((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((normalMeanChartPrice site J_neu : ℝ) * B_pos) ≤
        ((rawCost.mean 0).coefficient : ℝ))
    (hBoughtHi :
      (((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * (normalMeanChartPrice site J_neu : ℝ) * B_pos ≤
        (B_mean_hi : ℝ))
    (hVelAbsorb :
      let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside (m_prim + 2)
      let P_prof_tot : ℝ := P_prof_B + C_env (m_prim + 3) 0
      let P_tr := packetTransitionPrice T (m_prim + 2) * spatialPrimaryNativePrice (m_prim + 2) M_ξ P_prof_tot
      let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
      ((transportOccCountCoeff (n := n) M L sheetsCap slots : ℝ) * M_mag * P_tr) * site.amplitude ^ (1 / 100 : ℝ) ≤ 1)
    (hErrAbsorb :
      let Q_str := (gaussianProjectionFactor site.atlas site.window site.closed site.inside m_prim : ℝ) * (E_str : ℝ)
      let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
      ((transportOccCountCoeff (n := n) M L sheetsCap slots : ℝ) * M_mag * Q_str) * site.amplitude ^ (1 / 4 : ℝ) ≤ 1) :
    let live := site.withMaterialPhases phase wave
    let meanRate₀_hi : ForcingSeedRate := ⟨B_mean_hi, 0⟩
    let countRate : ℝ≥0 := transportOccCountCoeff (n := n) M L sheetsCap slots
    let loss_cov : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
    let C_att_tot (N_att P_mom : ℕ) : ℝ := C_att_B N_att P_mom + C_env (N_att + 1) P_mom
    let lay := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i r_step))), Fin 1 × Fin slots
    let index := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R i r_step)).symm
    let roomOf := fun u : Fin (Fintype.card lay) => ((Fintype.equivFin lay).symm u).1.1
    let pickOf := fun u : Fin (Fintype.card lay) => index (roomOf u) ((Fintype.equivFin lay).symm u).1.2
    ∃ (W : Weight) (cover : MixedPrimaryCover live W)
      (md : MaterialGridMeanData (q := q) j_grid β_grid basis_grid ({ site with demand := T_dem }) phase wave r_stage m_grade
        rawRates rawCost W V_aux Z_aux 0)
      (emb : Fin W.weight.count → Fin (Fintype.card lay)),
      Injective emb ∧
      W.weight.mean = 0 ∧
      (∀ u, ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, E (criticalDim n)) ∞ (W.weight.imagField u)) ∧
      (∀ u, W.label u = Finsupp.single (tag (emb u).val) 1 ∧
        cover.primary u = tag (emb u).val ∧
        cover.source u = own (roomOf (emb u)).val ∧
        cover.body u ⊆ (site.chart (cover.source u)).target ∧
        (site.chart (cover.source u)).symm '' cover.body u ⊆ site.window (cover.source u) ∧
        cover.body u ⊆ closedBall (R (roomOf (emb u)).val).center (4 * (w : ℝ)) ∩
          closedBall (src (emb u)).center (Real.sqrt (n : ℝ) * ((d : ℝ) * (2 / site.amplitude ^ par.β)))) ∧
      cover.countRate = countRate ∧ cover.loss = loss_cov ∧
      KeyCenteredSupport site keyOwner keyCenter (2 * Real.sqrt (n : ℝ) * (d : ℝ) * site.amplitude ^ (-par.β)) W ∧
      (∀ b z, z ∈ site.obs b →
        Nonempty (QuarticWeightPrices 0 (0 : TensorSection (I := 𝓘(ℝ, X)) (M := M)) W.weight site.reference
          (site.chart b) z m_prim (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) ∧
      (∀ b z, z ∈ site.obs b →
        Nonempty (Stage0MarginPrices W.weight site.reference (site.chart b) z m_prim
          site.σ site.amplitude site.δ 1 1 (1 / 80 : ℝ))) ∧
      (∀ b z, md.value b z =
        ((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n r_stage) 0 + 3 : ℕ) : ℝ) *
          ((((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((normalMeanChartPrice site J_neu : ℝ) * B_pos)) * (w : ℝ)⁻¹) ∧
      (∀ b z, z ∈ site.obs b → ∃ mf : ℝ, meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf ∧
        ∀ k ≤ N_Y, (w : ℝ) ^ k *
          ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ md.summands).field ∘
            ((live.chart b).symm : X → M)) z‖ ≤ mf) ∧
      (∀ (N_att P_mom : ℕ), N_att + 1 ≤ Q_ord → ∀ (rate_target : ForcingSeedRate) (C_att : ℝ),
        let chart := returnedVelocityChartPrice
          (site.atlas.returnedVelocityTransition site.window site.closed site.inside N_att) N_att
        let unitVal := M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ)
        (countRate : ℝ) * ((chart : ℝ) * unitVal) ≤ (rate_target.coefficient : ℝ) →
        (loss_cov : ℝ) ≤ (rate_target.loss : ℝ) * τ →
        (chart : ℝ) * unitVal ≤ C_att * (rate_target.coefficient : ℝ) →
        ∀ (key : Reg) (b : L) (z : X), z ∈ site.obs b →
          LetterAttenuatedVelocityWindow live W b N_att P_mom d rate_target τ 0
            keyOwner keyCenter keyScale key C_att z) := by
  intro live meanRate₀_hi countRate loss_cov M_mag C_att_tot lay index roomOf pickOf
  classical
  have hgComp (i : ↥E₀.labels) : HasCompactSupport (guard i) :=
    (isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
      (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)
  let Idx := Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)), Fin slots
  -- Embed every guard lattice point into `E₀.chargedGridIndex R i r_step` (since `7/2 * w ≤ E₀.width i`).
  have hSiteInGrid (i : ↥E₀.labels) (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)) :
      m.val ∈ physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) r_step := by
    have hm := (mem_physicalLatticeSites _ (hgComp i) r_step m.val).mp m.property
    rw [mem_physicalLatticeSites]
    exact closedBall_subset_closedBall (by linarith only [hWidthGe i, w.property])
      (hPartSpec.2.2.2.2.2.2.2.2.1 i hm)
  let toGrid (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)) :
      E₀.chargedGridIndex R i r_step :=
    (a, ⟨m.val, hSiteInGrid i m⟩)
  let embIdx (idx : Idx) : Fin (Fintype.card lay) :=
    Fintype.equivFin lay
      ⟨⟨idx.1, Fintype.equivFin (E₀.chargedGridIndex R idx.1 r_step) (toGrid idx.1 idx.2.1 idx.2.2.1)⟩,
       0, idx.2.2.2⟩
  have hEmbIdxInj : Injective embIdx := by
    intro x y hxy
    have h1 := (Fintype.equivFin lay).injective hxy
    rcases x with ⟨i₁, a₁, m₁, l₁⟩
    rcases y with ⟨i₂, a₂, m₂, l₂⟩
    have h2 : i₁ = i₂ := congrArg (fun q : lay => q.1.1) h1
    subst h2
    have hSlot : l₁ = l₂ := by
      have h' := congrArg (fun q : lay => q.2.2) h1
      simpa using h'
    have hGridEq : Fintype.equivFin (E₀.chargedGridIndex R i₁ r_step) (toGrid i₁ a₁ m₁) =
        Fintype.equivFin (E₀.chargedGridIndex R i₁ r_step) (toGrid i₁ a₂ m₂) := by
      have h' := congrArg (fun q : lay => q.1.2) h1
      simpa using h'
    have hPair := (Fintype.equivFin (E₀.chargedGridIndex R i₁ r_step)).injective hGridEq
    have ha : a₁ = a₂ := congrArg Prod.fst hPair
    have hm : m₁ = m₂ := Subtype.ext (congrArg (fun p : E₀.chargedGridIndex R i₁ r_step => p.2.val) hPair)
    subst ha; subst hm; subst hSlot; rfl
  have hEmbRoom (idx : Idx) : roomOf (embIdx idx) = idx.1 := by
    simp only [roomOf, embIdx, Equiv.symm_apply_apply]
  have hEmbPick (idx : Idx) :
      HEq (pickOf (embIdx idx)) (toGrid idx.1 idx.2.1 idx.2.2.1) := by
    simp only [pickOf, index, roomOf, embIdx, Equiv.symm_apply_apply]
    exact HEq.rfl
  -- Direct non-dependent equalities for `roomOf (embIdx idx)` and `pickOf (embIdx idx)`
  have hPickPos (idx : Idx) :
      physicalLatticeSite (r_step : ℝ) (pickOf (embIdx idx)).2.val =
        physicalLatticeSite (r_step : ℝ) idx.2.2.1.val := by
    simp only [pickOf, index, roomOf, embIdx, Equiv.symm_apply_apply, toGrid]
  have hSlotOf (idx : Idx) : ((Fintype.equivFin lay).symm (embIdx idx)).2.2 = idx.2.2.2 := by
    simp only [embIdx, Equiv.symm_apply_apply]
  -- Extract rules and sub-ball nodes directly from `pack_all` and `node_all`
  let rule (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)) :=
    (pack_all ⟨i, toGrid i a m⟩).rule
  let rule_def (i : ↥E₀.labels) := (pack_def i).rule
  let node_sub (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)) (l : Fin slots) :=
    node_all ⟨i, toGrid i a m⟩ l
  let keyOf (idx : Idx) : Reg := tag (embIdx idx).val
  have hKeyInj : Injective keyOf := fun x y hxy =>
    hEmbIdxInj (Fin.ext (hTagInj hxy))
  have hBodyInBall (idx : Idx) :
      primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d ⊆
        closedBall (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) (R_χ * ((d : ℝ) / site.amplitude ^ ν)) := by
    intro y hy
    rw [primaryCutoffBody_offset] at hy
    have hρPos : 0 < site.amplitude ^ ν := Real.rpow_pos_of_pos site.positive ν
    have hSub : tsupport (fun u : X => χ (site.amplitude ^ ν • u)) ⊆ closedBall (0 : X) (R_χ / site.amplitude ^ ν) := by
      refine closure_minimal ?_ isClosed_closedBall
      intro u hu
      have hIn := hχSupp (subset_tsupport χ (Function.mem_support.mp hu))
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hρPos.le] at hIn
      rw [mem_closedBall, dist_zero_right]
      exact (le_div_iff₀ hρPos).mpr (by rw [mul_comm]; exact hIn)
    have hyBall := hSub hy
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr d.property.le)] at hyBall
    rw [mem_closedBall, dist_eq_norm]
    have h1 := mul_le_mul_of_nonneg_left hyBall d.property.le
    rw [← mul_assoc, mul_inv_cancel₀ d.property.ne', one_mul] at h1
    exact h1.trans_eq (by ring)
  have hBodyIn4w (idx : Idx) :
      primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d ⊆
        closedBall (R idx.1.val).center (4 * (w : ℝ)) := by
    intro y hy
    have h1 := mem_closedBall.mp (hBodyInBall idx hy)
    have h2 : dist (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) (R idx.1.val).center ≤ (7 / 2 : ℝ) * (w : ℝ) :=
      mem_closedBall.mp (hPartSpec.2.2.2.2.2.2.2.2.1 idx.1
        ((mem_physicalLatticeSites _ (hgComp idx.1) r_step _).mp idx.2.2.1.property))
    exact mem_closedBall.mpr (by linarith only [dist_triangle y (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) (R idx.1.val).center, h1, h2, hPad])
  have hBodyTgtWin (idx : Idx) :
      let body := primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d
      body ⊆ (site.chart (own idx.1.val)).target ∧
      (site.chart (own idx.1.val)).symm '' body ⊆ site.window (own idx.1.val) := by
    intro body
    have hSub8 : body ⊆ ball (R idx.1.val).center (8 * (w : ℝ)) :=
      (hBodyIn4w idx).trans (closedBall_subset_ball (by linarith only [w.property]))
    have hSubObs : body ⊆ site.obs (own idx.1.val) := hSub8.trans ((hBall8Win idx.1).trans (hWinObs idx.1))
    refine ⟨hSubObs.trans (fun z hz => nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff (own idx.1.val)) _ _ hz), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hObsWin (own idx.1.val) z (hSubObs hz)
  have hPhaseWave (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)) (l : Fin slots) :
      let idx : Idx := ⟨i, a, m, l⟩
      let pos := physicalLatticeSite (r_step : ℝ) m.val
      let ξ_exp := ((R i.val).packet.original a).frequency
        (pos, ((R i.val).packet.original a).offset pos +
          (R i.val).packet.samplingRadius •
            ((R i.val).packet.key a (radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity
              (arity i) (hShape i) (node_sub i a m l))).val)
      let body := primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) pos d
      keyOwner (keyOf idx) = own i.val ∧
      keyCenter (keyOf idx) = pos ∧
      keyScale (keyOf idx) = d ∧
      wave (keyOf idx) = (d : ℝ) ^ 2 ∧
      ∃ Ω : Set X, IsOpen Ω ∧ body ⊆ Ω ∧ Ω ⊆ (site.chart (own i.val)).target ∧
        EqOn (phase (keyOf idx) ∘ ((site.chart (own i.val)).symm : X → M))
          (GaussianPrimary.phase ξ_exp pos) Ω := by
    intro idx pos ξ_exp body
    let u := embIdx idx
    have hM := hSrcMatch u
    have hRoomEq : roomOf u = i := hEmbRoom idx
    have hPosEq : physicalLatticeSite (r_step : ℝ) (pickOf u).2.val = pos := hPickPos idx
    have hSrcEq : (src u).source = own i.val := by rw [hM.1, hRoomEq]
    have hCtrEq : (src u).center = pos := by rw [hM.2.1, hPosEq]
    have hFreqEq : (src u).frequency = ξ_exp := by
      have hF := hM.2.2.1
      simp only [u, roomOf, pickOf, index, embIdx, Equiv.symm_apply_apply, toGrid] at hF
      exact hF
    refine ⟨by rw [hM.2.2.2.1, hRoomEq], by rw [hM.2.2.2.2.1, hPosEq], hM.2.2.2.2.2.1, hM.2.2.2.2.2.2.1, ?_⟩
    obtain ⟨hBtgt, hBwin⟩ := hBodyTgtWin idx
    obtain ⟨Ω, opΩ, hBΩ, hΩtgt, hEqΩ⟩ :=
      rimAffineOfMat_eqOn_open_of_window rim (src u) (B := body)
        (by rw [hSrcEq]; exact hBtgt) (by rw [hSrcEq]; exact hBwin)
    refine ⟨Ω, opΩ, hBΩ, by rw [← hSrcEq]; exact hΩtgt, ?_⟩
    rw [hM.2.2.2.2.2.2.2]
    intro z hz
    have h1 := hEqΩ hz
    rw [hSrcEq, hFreqEq, hCtrEq] at h1
    exact h1
  -- Discharge `hOcc` via `transport_pointwise_occ_bound` (using dummy degree-0 `OriginalAngularAtoms` of cardinality `slots`).
  let atomsDummy (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i r_step))) :
      OriginalAngularAtoms (E₀.gaussian R 0 i).law₀ :=
    E₀.radialSiteMomentAtoms R 0 i (arity i) (hShape i) (pack_all ⟨i, index i l⟩)
  have hOcc (b : L) (z : X) (_hz : z ∈ site.obs b) :
      let occ := Finset.univ.filter (fun idx : Idx =>
        let body := primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
          (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d
        (site.chart b).symm z ∈ (site.chart (own idx.1.val)).symm '' body)
      (occ.card : ℝ) ≤ (countRate : ℝ) * site.amplitude ^ (-(2 * (n : ℝ) * par.β)) := by
    let reach : ℝ := R_χ * ((d : ℝ) / site.amplitude ^ ν)
    have hReach0 : 0 ≤ reach := by
      dsimp only [reach]
      exact mul_nonneg hRχ (div_nonneg d.property.le (Real.rpow_nonneg site.positive.le _))
    have hReachW : reach ≤ (w : ℝ) := hPad.trans (by linarith only [w.property])
    have hMain := transport_pointwise_occ_bound E₀ 0 r_stage par (w : ℝ) hBumps hWidthLe
      sheetsCap slots hCntLe d r_step hStepEq atomsDummy (fun _ _ => le_rfl)
      (fun idx : Idx => own idx.1.val)
      (fun idx : Idx => physicalLatticeSite (r_step : ℝ) idx.2.2.1.val)
      (fun idx : Idx => primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
        (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d)
      (fun idx => (hBodyTgtWin idx).1) hReach0 hReachW hCutReach hBodyInBall
      embIdx hEmbIdxInj (fun idx => by rw [hEmbRoom idx]) (fun idx => (hPickPos idx).symm) b z
    exact hMain
  have hStepRatio : (r_step : ℝ) / (d : ℝ) ≤ site.amplitude ^ par.β := by
    rw [hStepEq, mul_div_cancel_left₀ _ d.property.ne']
  obtain ⟨W, cover, md, eW, hMean0, hImagSm, hModeMeta, hCovCnt, hCovLoss,
      hQuartic, hMargin, hMdVal, hMeanHi, hAtt⟩ :=
    execute_transport_band_on_partition (decL := decL) (q := q) j₀ j_grid β_grid basis_grid site phase wave
      r_stage m_grade par rawRates rawCost T_dem V_aux Z_aux R E₀ arity hShape sheetsCap hCntPos hCntLe
      w d r_step w_big ν hν hw1 hdw hrd hd1 hwwbig hBand hδw hδd hWider hδ1 hCoarseW hwInvLe
      K J_obs J_neu N_Y m_prim S_ord Q_ord P_quad N_quad k_tail N_cut
      hK hObsLeNeu hObsOrd hNY hQuadLeNeu hQord χ compactχ smoothχ R_χ hRχ hχSupp
      partSq guard B_p B_g hBp0 hBg0 hPartSpec hBall8Win hWinObs
      t_row B_row I_row cG G₀ E_syn hwLe hBrow0 hIrow0 hcG hG₀ hEsyn0 N_geo hJneuNgeo
      hPaidRow hGram hPosG hSynPrice
      t₀ ρ_sub gap hρPos hgap m_mass M_mass M₀_raw γ_cone slowFee₂ B_raw_col A_quad E_quad
      M_H_mat c_pd M_ξ C_hist M_c_box M_room C_tr R_pad P_prof_B B_σ_cap E_str C_env C_att_B
      C_wt C_gram C_off C_resp C_scale B_demand C_ov C_sqrt
      hAquad0 hEquad0 hc hMξ hChist1 hMroom0 hCtr0 hPprofPos hCenv0 hCattPos
      hCwt0 hCgram0 hCoff0 hCresp0 hCscale0 hBdem0 hCov0 hCsqrt0
      hCutAnn hPad hPadBig hTailEnv1 hBσCap hRoomPack hQuadSpec hProfB hMeanRoomPrice
      hDemandSm hDemandJet hOverlapPrice_j hContr hPosCap hSqrtPrice
      slots rule rule_def node_sub (fun i a m l => hNodePull ⟨i, toGrid i a m⟩ l)
      keyOf hKeyInj keyOwner keyCenter keyScale hPhaseWave countRate hOcc hStepRatio hRatio
      B_pos hBpos hBposLe B_mean_hi τ hPaidPos hPaidErr hMeanCoeff hBoughtHi hVelAbsorb hErrAbsorb
  let emb : Fin W.weight.count → Fin (Fintype.card lay) := fun u => embIdx (eW u)
  have hEmbInj : Injective emb := hEmbIdxInj.comp eW.injective
  have hPowDivEq : 2 * Real.sqrt (n : ℝ) * (d : ℝ) * site.amplitude ^ (-par.β) =
      Real.sqrt (n : ℝ) * ((d : ℝ) * (2 / site.amplitude ^ par.β)) := by
    rw [Real.rpow_neg site.positive.le]; ring
  have hMetaOut (u : Fin W.weight.count) :
      W.label u = Finsupp.single (tag (emb u).val) 1 ∧
      cover.primary u = tag (emb u).val ∧
      cover.source u = own (roomOf (emb u)).val ∧
      cover.body u ⊆ (site.chart (cover.source u)).target ∧
      (site.chart (cover.source u)).symm '' cover.body u ⊆ site.window (cover.source u) ∧
      cover.body u ⊆ closedBall (R (roomOf (emb u)).val).center (4 * (w : ℝ)) ∩
        closedBall (src (emb u)).center (Real.sqrt (n : ℝ) * ((d : ℝ) * (2 / site.amplitude ^ par.β))) := by
    obtain ⟨hLabU, hPrimU, hSrcU, hBodyU⟩ := hModeMeta u
    have hR := hEmbRoom (eW u)
    have hP := hPickPos (eW u)
    have hSrcCtr : (src (emb u)).center = physicalLatticeSite (r_step : ℝ) (eW u).2.2.1.val := by
      rw [(hSrcMatch (emb u)).2.1, hP]
    obtain ⟨hTgt, hWin⟩ := hBodyTgtWin (eW u)
    refine ⟨hLabU, hPrimU, by rw [hSrcU, hR], by rw [hSrcU, hBodyU]; exact hTgt,
      by rw [hSrcU, hBodyU]; exact hWin, ?_⟩
    rw [hBodyU, hR, hSrcCtr]
    refine subset_inter (hBodyIn4w (eW u)) ((hBodyInBall (eW u)).trans (closedBall_subset_closedBall ?_))
    rw [← hPowDivEq]; exact hCutReach
  have hKeySupp : KeyCenteredSupport site keyOwner keyCenter
      (2 * Real.sqrt (n : ℝ) * (d : ℝ) * site.amplitude ^ (-par.β)) W := by
    refine keyCenteredSupport_of_primaryCover site phase wave W cover keyOwner keyCenter _ ?_ ?_
    · intro u
      rw [(hMetaOut u).2.1, (hMetaOut u).2.2.1]
      exact (hSrcMatch (emb u)).2.2.2.1
    · intro u
      rw [(hMetaOut u).2.1, (hSrcMatch (emb u)).2.2.2.2.1, ← (hSrcMatch (emb u)).2.1, hPowDivEq]
      exact ((hMetaOut u).2.2.2.2.2).trans inter_subset_right
  exact ⟨W, cover, md, emb, hEmbInj, hMean0, hImagSm, hMetaOut, hCovCnt, hCovLoss,
    hKeySupp, hQuartic, hMargin, hMdVal, hMeanHi, hAtt⟩

end SingleBandAdapter


end CriticalEmbedding.Feedback.Neon2MainBandBridge
