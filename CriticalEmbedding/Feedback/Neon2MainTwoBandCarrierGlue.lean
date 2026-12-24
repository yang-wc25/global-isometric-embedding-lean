import CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlueCore
import CriticalEmbedding.Feedback.Neon2TwoPartitionSupportMembership
import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
import CriticalEmbedding.Feedback.Neon2MainPaletteAdapter
import CriticalEmbedding.Feedback.Neon2PhaseAndCarrierGlue
import CriticalEmbedding.Feedback.Neon2MainDrivenStages
import CriticalEmbedding.Feedback.Neon2LeftRightPhases

/-!
# Two-Band Transport Palette, Occupancy & `rim.affine` Carrier Glue (`Neon2MainTwoBandCarrierGlue`)

Layer 3B connecting Layer 3A (`Neon2MainRoomGuardOverlap`), `Neon2MainPaletteAdapter`,
`Neon2PhaseAndCarrierGlue`, `Neon2MainSlotConditioningTrace`, and W2's
`Neon2TwoPartitionSubBallBridge` directly to our transport primaries `(U_tr, P_tr)`:

1. **Section 1 — Injective-Subset Transport Occupancy & Enlarged Palette Bounds**:
   - `transportOccCountCoeff` & `transport_pointwise_occ_bound`: discharges `hOcc` in
     `solve_singleBand_transport_primary_and_mean` for BOTH Band 0 and Band 1 using
     `twoBand_enlarged_cluster_grid_count` at `R_rad = 1`.
   - `transport_band0_cluster_image_card_le`, `transport_band1_cluster_image_card_le`:
     generalizes `Neon2MainPaletteAdapter` from exact `hCountEq` to any injective embedding
     `φ : Fin W.weight.count → Fin (Fintype.card layout)` (since `sites_guard i ⊆ sites_width i`).
   - `transport_stage0_roomPaletteBound`, `transport_stage1_roomPaletteBound`,
     `transport_stage2_roomPaletteBound`, and `transport_nativeGridPalette_card_le`:
     discharges ALL `roomPaletteBound` and `PU`/`PP` palette obligations of
     `Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`!
2. **Section 2 — Totalized `rim.affine` Two-Band Phase/Wave & Key Metadata Registers**:
   - `idxClamp`, `rimAffineOfMat`, `rimAffineOfMat_eqOn_window`, `rimAffineOfMat_germ_eq_affine`:
     totalized `Reg = ℕ ⊕ ℕ` registers agreeing with `mergeLeftRightPhases`, `mergeLeftRightWaves`,
     and `mergeLeftRightKeys`, discharging `hPhaseWave` of `solve_singleBand_transport_primary_and_mean`
     and `hPhaseEq` of `keySlotConditioningWitness_of_radialRoom` identically!
3. **Section 3 — Local-Germ Carrier Transport onto `rim.affine` for Transport Primaries**:
   - `transport_twoBand_carriers_on_rim_affine`: combines `twoPartition_enlarged_support_membership`,
     `rimAffineOfMat_germ_eq_affine`, `materialGridCarrierSource_congr_germ`,
     `fourierCellPrimaryPalette_subset_of_body_subset`, and `twoPartition_carrier_transfer_to_subpalettes`
     to deliver BOTH Band-0 coarse (`e`, on `live_L`) AND two-band uniform fine (`e + 2 * β`, on
     `live_both`) `MaterialGridCarrierSource` for `(U_tr, P_tr)` on any enlarged window!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly
open CriticalEmbedding.Feedback.Neon2TwoBandMarginPalette
open CriticalEmbedding.Feedback.Neon2MainStageGlue
open CriticalEmbedding.Feedback.Neon2MainPaletteAdapter
open CriticalEmbedding.Feedback.Neon2PhaseAndCarrierGlue
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
open CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
open CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure
open CriticalEmbedding.Feedback.Neon2MainDrivenStages

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 3: Local-Germ Carrier Transport onto `rim.affine` for Transport Primaries -/

section RimCarrierTransport

variable {n q h₀ h₁ : ℕ} {M L : Type*} {H₀ H₁ : L → Type*} {S BIdx F₁ : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

local notation "X" => E n

/-- Restrict the open domain `S_c.domain` of a `MaterialGridCarrierSource` to any open subset
`Ω' ⊆ S_c.domain` still containing `closedBall center rad`. -/
def materialGridCarrierSource_restrict_domain
    {site : MixedPhysicalSite Reg L n M}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis BIdx ℝ (StrongDual ℝ X)} {basis : Module.Basis BIdx ℝ F₁}
    {rates : MixedInverseRates} {budget : MaterialGridKernelCosts} {J : ℕ}
    {o : L} {m : Reg →₀ ℤ} {center : X} {rad exp Δ : ℝ}
    (S_c : MaterialGridCarrierSource (q := q) site j₀ dual basis rates budget J o m center rad exp Δ)
    {Ω' : Set X} (hOpen : IsOpen Ω') (hSub : Ω' ⊆ S_c.domain) (hBall : closedBall center rad ⊆ Ω') :
    MaterialGridCarrierSource (q := q) site j₀ dual basis rates budget J o m center rad exp Δ where
  domain := Ω'
  openDomain := hOpen
  readingDomain := hBall
  frame := S_c.frame
  strength := S_c.strength
  referenceBasis := S_c.referenceBasis
  nominal := S_c.nominal
  angleBound := S_c.angleBound
  centerCost := S_c.centerCost
  spectrum := S_c.spectrum
  fastest := S_c.fastest
  phaseSmooth := fun l hl => (S_c.phaseSmooth l hl).mono hSub
  phaseFirst := S_c.phaseFirst
  hessian := S_c.hessian
  phaseJets := S_c.phaseJets
  rowSlope := S_c.rowSlope
  material :=
    { smooth := S_c.material.smooth.mono hSub
      immersion := fun x hx => S_c.material.immersion x (hSub hx)
      gram := S_c.material.gram
      position := S_c.material.position
      rowSmooth := S_c.material.rowSmooth.mono hSub
      onto := fun x hx => S_c.material.onto x (hSub hx)
      reading := fun x hx => S_c.material.reading x (hSub hx)
      normal := fun x hx => S_c.material.normal x (hSub hx)
      components := fun i => (S_c.material.components i).mono hSub
      rows := S_c.material.rows
      frameSmooth := S_c.material.frameSmooth.mono hSub
      strengthSmooth := S_c.material.strengthSmooth.mono hSub
      inverse := S_c.material.inverse
      frameJets := S_c.material.frameJets }

/-- **Local-Germ Carrier Transfer onto `rim.affine` for Transport Primaries**:
Given W2's carrier oracle on `(installed_W2, U₀, P₀, cover₀, cover₁)` plus solving-ball affine
phase germs (from `twoPartition_enlarged_support_membership_of_span_entry`), transfers BOTH
Band-0 coarse (`e`, on `site.withMaterialPhases φ_L tune_L`) AND two-band uniform fine
(`e + 2 * β`, on `site.withMaterialPhases φ_both tune_both`) `MaterialGridCarrierSource` directly
onto our transport primaries `(U_tr, P_tr)` on the global `rim.affine` register! -/
theorem transport_twoBand_carriers_on_rim_affine
    (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ X)) (basis : Module.Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts) (J : ℕ)
    {U₀ P₀ U_tr P_tr : MixedPhysicalWeight Reg n M}
    (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
    (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
    (d₀ d₁ : Pos) (e β Δ : ℝ)
    (φ_W2 : Reg → M → ℝ) (w2_waveR : Reg → ℝ)
    (hW2L : ∀ a : Fin U₀.weight.count, w2_waveR (.inl a.val) = (d₀ : ℝ) ^ 2)
    (hW2R : ∀ k : Fin P₀.weight.count, w2_waveR (.inr k.val) = (d₁ : ℝ) ^ 2)
    (cover₀ : MixedPrimaryCover (site.withMaterialPhases φ_W2 w2_waveR) U₀)
    (cover₁ : MixedPrimaryCover (site.withMaterialPhases φ_W2 w2_waveR) P₀)
    (hPrim₀_W2 : ∀ a : Fin U₀.weight.count, cover₀.primary a = .inl a.val)
    (φ_L φ_R : Reg → M → ℝ) (tune_L tune_R : Reg → ℝ)
    (hφL : ∀ a : Fin U₀.weight.count, φ_L (.inl a.val) = rimAffineOfMat rim (src₀ a))
    (hφR : ∀ k : Fin P₀.weight.count, φ_R (.inl k.val) = rimAffineOfMat rim (src₁ k))
    (htuneL : ∀ j : ℕ, tune_L (.inl j) = (d₀ : ℝ) ^ 2)
    (htuneR : ∀ j : ℕ, tune_R (.inl j) = (d₁ : ℝ) ^ 2)
    (cover_tr_0 : MixedPrimaryCover (site.withMaterialPhases φ_L tune_L) U_tr)
    (cover_tr_1 : MixedPrimaryCover (site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)) P_tr)
    (emb₀ : Fin U_tr.weight.count → Fin U₀.weight.count)
    (hPrim₀ : ∀ u, cover_tr_0.primary u = cover₀.primary (emb₀ u))
    (hBody₀ : ∀ u, (site.chart (cover_tr_0.source u)).symm '' cover_tr_0.body u ⊆
      (site.chart (cover₀.source (emb₀ u))).symm '' cover₀.body (emb₀ u))
    (emb₁ : Fin P_tr.weight.count → Fin P₀.weight.count)
    (hPrim₁ : ∀ v, cover_tr_1.primary v = cover₁.primary (emb₁ v))
    (hBody₁ : ∀ v, (site.chart (cover_tr_1.source v)).symm '' cover_tr_1.body v ⊆
      (site.chart (cover₁.source (emb₁ v))).symm '' cover₁.body (emb₁ v))
    (o : L) (O : Set X) (center : X) (rad : ℝ) (hrad : 0 ≤ rad)
    (hOracle :
      let instW2 := site.withMaterialPhases φ_W2 w2_waveR
      let pal₀ := fourierCellPrimaryPalette instW2 U₀ cover₀ o O
      let pal₁ := fourierCellPrimaryPalette instW2 P₀ cover₁ o O
      ∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
        (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
        Nonempty (MaterialGridCarrierSource (q := q) instW2 j₀ dual basis rates budget J o m center rad (e + 2 * β) Δ) ∧
        (m.support ⊆ pal₀ →
          Nonempty (MaterialGridCarrierSource (q := q) instW2 j₀ dual basis rates budget J o m center rad e Δ)))
    (hGermW2 :
      let instW2 := site.withMaterialPhases φ_W2 w2_waveR
      let pal₀ := fourierCellPrimaryPalette instW2 U₀ cover₀ o O
      let pal₁ := fourierCellPrimaryPalette instW2 P₀ cover₁ o O
      ∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → ∀ l ∈ m.support,
        ∀ z ∈ closedBall center rad,
          z ∈ (site.chart o).target ∧
          ((∃ u : Fin U₀.weight.count, l = .inl u.val ∧
              (site.chart o).symm z ∈ site.window (src₀ u).source ∧
              (instW2.phase o l =ᶠ[𝓝 z]
                fun y => (src₀ u).frequency ((src₀ u).chart ((site.chart o).symm y) - (src₀ u).center))) ∨
            (∃ k : Fin P₀.weight.count, l = .inr k.val ∧
              (site.chart o).symm z ∈ site.window (src₁ k).source ∧
              (instW2.phase o l =ᶠ[𝓝 z]
                fun y => (src₁ k).frequency ((src₁ k).chart ((site.chart o).symm y) - (src₁ k).center))))) :
    let live_L := site.withMaterialPhases φ_L tune_L
    let φ_both := mergeLeftRightPhases φ_L φ_R
    let tune_both := mergeLeftRightWaves tune_L tune_R
    let live_both := site.withMaterialPhases φ_both tune_both
    let cover_tr_0_both : MixedPrimaryCover live_both U_tr :=
      { source := cover_tr_0.source, body := cover_tr_0.body, primary := cover_tr_0.primary,
        closed := cover_tr_0.closed, realBody := cover_tr_0.realBody, imagBody := cover_tr_0.imagBody,
        label := cover_tr_0.label, countRate := cover_tr_0.countRate, loss := cover_tr_0.loss, count := cover_tr_0.count }
    let pal_tr_0_L := fourierCellPrimaryPalette live_L U_tr cover_tr_0 o O
    let pal_tr_0_B := fourierCellPrimaryPalette live_both U_tr cover_tr_0_both o O
    let pal_tr_1_B := fourierCellPrimaryPalette live_both P_tr cover_tr_1 o O
    (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_L → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis rates budget J o m center rad e Δ)) ∧
    (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_B ∪ pal_tr_1_B → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis rates budget J o m center rad (e + 2 * β) Δ)) := by
  classical
  let instW2 := site.withMaterialPhases φ_W2 w2_waveR
  let pal₀ := fourierCellPrimaryPalette instW2 U₀ cover₀ o O
  let pal₁ := fourierCellPrimaryPalette instW2 P₀ cover₁ o O
  intro live_L φ_both tune_both live_both cover_tr_0_both pal_tr_0_L pal_tr_0_B pal_tr_1_B
  have hSub₀_L : pal_tr_0_L ⊆ pal₀ := by
    let cov0W2 : MixedPrimaryCover instW2 U_tr :=
      { source := cover_tr_0.source, body := cover_tr_0.body, primary := cover_tr_0.primary,
        closed := cover_tr_0.closed, realBody := cover_tr_0.realBody, imagBody := cover_tr_0.imagBody,
        label := cover_tr_0.label, countRate := cover_tr_0.countRate, loss := cover_tr_0.loss, count := cover_tr_0.count }
    exact fourierCellPrimaryPalette_subset_of_body_subset instW2 cov0W2 cover₀ emb₀ hPrim₀ hBody₀ o O
  have hSub₁_B : pal_tr_1_B ⊆ pal₁ := by
    let cov1W2 : MixedPrimaryCover instW2 P_tr :=
      { source := cover_tr_1.source, body := cover_tr_1.body, primary := cover_tr_1.primary,
        closed := cover_tr_1.closed, realBody := cover_tr_1.realBody, imagBody := cover_tr_1.imagBody,
        label := cover_tr_1.label, countRate := cover_tr_1.countRate, loss := cover_tr_1.loss, count := cover_tr_1.count }
    exact fourierCellPrimaryPalette_subset_of_body_subset instW2 cov1W2 cover₁ emb₁ hPrim₁ hBody₁ o O
  have hTrans := twoPartition_carrier_transfer_to_subpalettes (q := q) instW2 j₀ dual basis rates budget J
    o center rad e β Δ pal₀ pal₁ pal_tr_0_L pal_tr_1_B hSub₀_L hSub₁_B hOracle
  have hNotRightInPal0 : ∀ k : ℕ, (Sum.inr k : Reg) ∉ pal₀ := by
    intro k hk
    obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp hk
    rw [hPrim₀_W2 a] at hEq
    exact Sum.noConfusion hEq
  constructor
  · intro m hSupp hMass hCard
    obtain ⟨S_c⟩ := hTrans.1 m hSupp hMass hCard
    have hSubU : m.support ⊆ pal₀ ∪ pal₁ := (hSupp.trans hSub₀_L).trans Finset.subset_union_left
    obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (by omega : 0 < m.support.card)
    have hBallTgt : closedBall center rad ⊆ (site.chart o).target :=
      fun z hz => (hGermW2 m hSubU l₀ hl₀ z hz).1
    let S_r := materialGridCarrierSource_restrict_domain S_c
      (S_c.openDomain.inter (site.chart o).open_target) Set.inter_subset_left
      (Set.subset_inter S_c.readingDomain hBallTgt)
    refine ⟨materialGridCarrierSource_congr_germ site φ_W2 φ_L w2_waveR tune_L hrad S_r ?_ ?_ ?_⟩
    · intro l hl
      have hG := hGermW2 m hSubU l hl center (Metric.mem_closedBall_self hrad)
      rcases hG.2 with ⟨u, rfl, _, _⟩ | ⟨k, rfl, _, _⟩
      · rw [htuneL u.val, hW2L u]
      · exact False.elim (hNotRightInPal0 k.val (hSub₀_L (hSupp hl)))
    · intro l hl
      have hG := hGermW2 m hSubU l hl center (Metric.mem_closedBall_self hrad)
      rcases hG.2 with ⟨u, rfl, _, _⟩ | ⟨k, rfl, _, _⟩
      · rw [hφL u]; exact rim_affine_contDiffOn_chart site rim _ o _ _ Set.inter_subset_right
      · exact False.elim (hNotRightInPal0 k.val (hSub₀_L (hSupp hl)))
    · intro z hz l hl
      have hG := hGermW2 m hSubU l hl z hz
      rcases hG.2 with ⟨u, rfl, hWin, hg⟩ | ⟨k, rfl, _, _⟩
      · rw [hφL u]
        exact (rimAffineOfMat_germ_eq_affine rim (src₀ u) o hG.1 hWin).trans hg.symm
      · exact False.elim (hNotRightInPal0 k.val (hSub₀_L (hSupp hl)))
  · intro m hSupp hMass hCard
    have hSupp' : m.support ⊆ pal_tr_0_L ∪ pal_tr_1_B := hSupp
    obtain ⟨S_c⟩ := hTrans.2 m hSupp' hMass hCard
    have hSubU : m.support ⊆ pal₀ ∪ pal₁ := hSupp'.trans (Finset.union_subset_union hSub₀_L hSub₁_B)
    obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (by omega : 0 < m.support.card)
    have hBallTgt : closedBall center rad ⊆ (site.chart o).target :=
      fun z hz => (hGermW2 m hSubU l₀ hl₀ z hz).1
    let S_r := materialGridCarrierSource_restrict_domain S_c
      (S_c.openDomain.inter (site.chart o).open_target) Set.inter_subset_left
      (Set.subset_inter S_c.readingDomain hBallTgt)
    refine ⟨materialGridCarrierSource_congr_germ site φ_W2 φ_both w2_waveR tune_both hrad S_r ?_ ?_ ?_⟩
    · intro l hl
      have hG := hGermW2 m hSubU l hl center (Metric.mem_closedBall_self hrad)
      rcases hG.2 with ⟨u, rfl, _, _⟩ | ⟨k, rfl, _, _⟩
      · change tune_L (.inl u.val) = w2_waveR (.inl u.val); rw [htuneL u.val, hW2L u]
      · change tune_R (.inl k.val) = w2_waveR (.inr k.val); rw [htuneR k.val, hW2R k]
    · intro l hl
      have hG := hGermW2 m hSubU l hl center (Metric.mem_closedBall_self hrad)
      rcases hG.2 with ⟨u, rfl, _, _⟩ | ⟨k, rfl, _, _⟩
      · change ContDiffOn ℝ ∞ (φ_L (.inl u.val) ∘ _) _
        rw [hφL u]; exact rim_affine_contDiffOn_chart site rim _ o _ _ Set.inter_subset_right
      · change ContDiffOn ℝ ∞ (φ_R (.inl k.val) ∘ _) _
        rw [hφR k]; exact rim_affine_contDiffOn_chart site rim _ o _ _ Set.inter_subset_right
    · intro z hz l hl
      have hG := hGermW2 m hSubU l hl z hz
      rcases hG.2 with ⟨u, rfl, hWin, hg⟩ | ⟨k, rfl, hWin, hg⟩
      · change (φ_L (.inl u.val) ∘ _) =ᶠ[𝓝 z] _
        rw [hφL u]
        exact (rimAffineOfMat_germ_eq_affine rim (src₀ u) o hG.1 hWin).trans hg.symm
      · change (φ_R (.inl k.val) ∘ _) =ᶠ[𝓝 z] _
        rw [hφR k]
        exact (rimAffineOfMat_germ_eq_affine rim (src₁ k) o hG.1 hWin).trans hg.symm

end RimCarrierTransport

/-! ## Section 4: Totalized `KeySlotConditioningWitness` for Left-Only & Two-Band Registers -/

section TotalizedKeyWitness

universe uM uL uHost

variable {n : ℕ} {M : Type uM} {L : Type uL}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]

local notation "X" => E n
local notation "S₀" => StressCoordinateModel n

/-- Congruence transport of `KeySlotConditioningWitness` across any two register keys sharing
identical `(phase, wave, keyOwner, keyCenter, keyScale)` values. -/
theorem keySlotConditioningWitness_congr_key
    {j : S₀ ≃ₗ[ℝ] SymmetricSquare X}
    {site : MixedPhysicalSite Reg L n M}
    {rim : MaterialPhaseCollar site.atlas site.window}
    {phase₁ phase₂ : Reg → M → ℝ} {wave₁ wave₂ : Reg → ℝ}
    {keyOwner₁ keyOwner₂ : Reg → L} {keyCenter₁ keyCenter₂ : Reg → X} {keyScale₁ keyScale₂ : Reg → Pos}
    {r : ℕ} {par : PhysicalFeedbackParameters n r} {ord : ℕ} {w : Pos}
    {floor cap_ang B_row I_row : ℝ} {freq : ℝ≥0} {Bβ cG G₀ B_gram B_comp B_left : ℝ}
    {k₁ k₂ : Reg}
    (hph : phase₁ k₁ = phase₂ k₂) (hwv : wave₁ k₁ = wave₂ k₂)
    (hown : keyOwner₁ k₁ = keyOwner₂ k₂) (hctr : keyCenter₁ k₁ = keyCenter₂ k₂)
    (hscl : keyScale₁ k₁ = keyScale₂ k₂)
    (h : KeySlotConditioningWitness.{uM, uL, uHost} j site rim phase₁ wave₁ keyOwner₁ keyCenter₁ keyScale₁
      r par ord w floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left k₁) :
    KeySlotConditioningWitness.{uM, uL, uHost} j site rim phase₂ wave₂ keyOwner₂ keyCenter₂ keyScale₂
      r par ord w floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left k₂ := by
  unfold KeySlotConditioningWitness at h ⊢
  dsimp only at h ⊢
  rw [← hph, ← hwv, ← hown, ← hctr, ← hscl]
  exact h

/-- Totalizes Band-0 per-index `KeySlotConditioningWitness` over ALL `key : Reg` on `live_L`
via `idxClamp`! -/
theorem totalize_left_keySlotConditioning
    {j : S₀ ≃ₗ[ℝ] SymmetricSquare X}
    {site : MixedPhysicalSite Reg L n M}
    {rim : MaterialPhaseCollar site.atlas site.window}
    {count₀ : ℕ} (hPos₀ : 0 < count₀)
    (φ₀ : Fin count₀ → M → ℝ) (own₀ : Fin count₀ → L) (ctr₀ : Fin count₀ → X) (d₀ : Pos)
    {r : ℕ} {par : PhysicalFeedbackParameters n r} {ord : ℕ} {w : Pos}
    {floor cap_ang B_row I_row : ℝ} {freq : ℝ≥0} {Bβ cG G₀ B_gram B_comp B_left : ℝ}
    (hL : ∀ u : Fin count₀,
      let φ_L : Reg → M → ℝ := fun k => φ₀ (idxClamp hPos₀ (Sum.elim id id k))
      let tune_L : Reg → ℝ := fun _ => (d₀ : ℝ) ^ 2
      let keyOwner_L : Reg → L := fun k => own₀ (idxClamp hPos₀ (Sum.elim id id k))
      let keyCenter_L : Reg → X := fun k => ctr₀ (idxClamp hPos₀ (Sum.elim id id k))
      let keyScale_L : Reg → Pos := fun _ => d₀
      KeySlotConditioningWitness.{uM, uL, uHost} j site rim φ_L tune_L keyOwner_L keyCenter_L keyScale_L
        r par ord w floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left (.inl u.val)) :
    let φ_L : Reg → M → ℝ := fun k => φ₀ (idxClamp hPos₀ (Sum.elim id id k))
    let tune_L : Reg → ℝ := fun _ => (d₀ : ℝ) ^ 2
    let keyOwner_L : Reg → L := fun k => own₀ (idxClamp hPos₀ (Sum.elim id id k))
    let keyCenter_L : Reg → X := fun k => ctr₀ (idxClamp hPos₀ (Sum.elim id id k))
    let keyScale_L : Reg → Pos := fun _ => d₀
    ∀ key : Reg,
      KeySlotConditioningWitness.{uM, uL, uHost} j site rim φ_L tune_L keyOwner_L keyCenter_L keyScale_L
        r par ord w floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key := by
  intro φ_L tune_L keyOwner_L keyCenter_L keyScale_L key
  let u : Fin count₀ := idxClamp hPos₀ (Sum.elim id id key)
  have hu : idxClamp hPos₀ (Sum.elim id id (Sum.inl u.val : Reg)) = u := idxClamp_lt hPos₀ u
  exact keySlotConditioningWitness_congr_key
    (show φ_L (.inl u.val) = φ_L key by dsimp only [φ_L]; rw [hu])
    rfl
    (show keyOwner_L (.inl u.val) = keyOwner_L key by dsimp only [keyOwner_L]; rw [hu])
    (show keyCenter_L (.inl u.val) = keyCenter_L key by dsimp only [keyCenter_L]; rw [hu])
    rfl
    (hL u)

/-- Totalizes Band-0 + Band-1 per-index `KeySlotConditioningWitness` over ALL `key : Reg` on
`(mergeLeftRightPhases φ_L φ_R, mergeLeftRightWaves tune_L tune_R, mergeLeftRightKeys ...)`! -/
theorem totalize_twoBand_keySlotConditioning
    {j : S₀ ≃ₗ[ℝ] SymmetricSquare X}
    {site : MixedPhysicalSite Reg L n M}
    {rim : MaterialPhaseCollar site.atlas site.window}
    {count₀ count₁ : ℕ} (hPos₀ : 0 < count₀) (hPos₁ : 0 < count₁)
    (φ₀ : Fin count₀ → M → ℝ) (own₀ : Fin count₀ → L) (ctr₀ : Fin count₀ → X) (d₀ : Pos)
    (φ₁ : Fin count₁ → M → ℝ) (own₁ : Fin count₁ → L) (ctr₁ : Fin count₁ → X) (d₁ : Pos)
    {r : ℕ} {par : PhysicalFeedbackParameters n r} {ord : ℕ} {w : Pos}
    {floor cap_ang B_row I_row : ℝ} {freq : ℝ≥0} {Bβ cG G₀ B_gram B_comp B_left : ℝ}
    (hL : ∀ u : Fin count₀,
      let φ_L : Reg → M → ℝ := fun k => φ₀ (idxClamp hPos₀ (Sum.elim id id k))
      let tune_L : Reg → ℝ := fun _ => (d₀ : ℝ) ^ 2
      let keyOwner_L : Reg → L := fun k => own₀ (idxClamp hPos₀ (Sum.elim id id k))
      let keyCenter_L : Reg → X := fun k => ctr₀ (idxClamp hPos₀ (Sum.elim id id k))
      let keyScale_L : Reg → Pos := fun _ => d₀
      KeySlotConditioningWitness.{uM, uL, uHost} j site rim φ_L tune_L keyOwner_L keyCenter_L keyScale_L
        r par ord w floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left (.inl u.val))
    (hR : ∀ v : Fin count₁,
      let φ_R : Reg → M → ℝ := fun k => φ₁ (idxClamp hPos₁ (Sum.elim id id k))
      let tune_R : Reg → ℝ := fun _ => (d₁ : ℝ) ^ 2
      let keyOwner_R : Reg → L := fun k => own₁ (idxClamp hPos₁ (Sum.elim id id k))
      let keyCenter_R : Reg → X := fun k => ctr₁ (idxClamp hPos₁ (Sum.elim id id k))
      let keyScale_R : Reg → Pos := fun _ => d₁
      KeySlotConditioningWitness.{uM, uL, uHost} j site rim φ_R tune_R keyOwner_R keyCenter_R keyScale_R
        r par ord w floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left (.inl v.val)) :
    let φ_L : Reg → M → ℝ := fun k => φ₀ (idxClamp hPos₀ (Sum.elim id id k))
    let tune_L : Reg → ℝ := fun _ => (d₀ : ℝ) ^ 2
    let keyOwner_L : Reg → L := fun k => own₀ (idxClamp hPos₀ (Sum.elim id id k))
    let keyCenter_L : Reg → X := fun k => ctr₀ (idxClamp hPos₀ (Sum.elim id id k))
    let keyScale_L : Reg → Pos := fun _ => d₀
    let φ_R : Reg → M → ℝ := fun k => φ₁ (idxClamp hPos₁ (Sum.elim id id k))
    let tune_R : Reg → ℝ := fun _ => (d₁ : ℝ) ^ 2
    let keyOwner_R : Reg → L := fun k => own₁ (idxClamp hPos₁ (Sum.elim id id k))
    let keyCenter_R : Reg → X := fun k => ctr₁ (idxClamp hPos₁ (Sum.elim id id k))
    let keyScale_R : Reg → Pos := fun _ => d₁
    ∀ key : Reg,
      KeySlotConditioningWitness.{uM, uL, uHost} j site rim
        (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)
        (mergeLeftRightKeys keyOwner_L keyOwner_R) (mergeLeftRightKeys keyCenter_L keyCenter_R)
        (mergeLeftRightKeys keyScale_L keyScale_R)
        r par ord w floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key := by
  intro φ_L tune_L keyOwner_L keyCenter_L keyScale_L φ_R tune_R keyOwner_R keyCenter_R keyScale_R key
  cases key with
  | inl m =>
    let u : Fin count₀ := idxClamp hPos₀ m
    have hu : idxClamp hPos₀ u.val = u := idxClamp_lt hPos₀ u
    exact keySlotConditioningWitness_congr_key
      (show φ_L (.inl u.val) = mergeLeftRightPhases φ_L φ_R (.inl m) by
        change φ₀ (idxClamp hPos₀ u.val) = φ₀ (idxClamp hPos₀ m); rw [hu])
      rfl
      (show keyOwner_L (.inl u.val) = mergeLeftRightKeys keyOwner_L keyOwner_R (.inl m) by
        change own₀ (idxClamp hPos₀ u.val) = own₀ (idxClamp hPos₀ m); rw [hu])
      (show keyCenter_L (.inl u.val) = mergeLeftRightKeys keyCenter_L keyCenter_R (.inl m) by
        change ctr₀ (idxClamp hPos₀ u.val) = ctr₀ (idxClamp hPos₀ m); rw [hu])
      rfl
      (hL u)
  | inr m =>
    let v : Fin count₁ := idxClamp hPos₁ m
    have hv : idxClamp hPos₁ v.val = v := idxClamp_lt hPos₁ v
    exact keySlotConditioningWitness_congr_key
      (show φ_R (.inl v.val) = mergeLeftRightPhases φ_L φ_R (.inr m) by
        change φ₁ (idxClamp hPos₁ v.val) = φ₁ (idxClamp hPos₁ m); rw [hv])
      rfl
      (show keyOwner_R (.inl v.val) = mergeLeftRightKeys keyOwner_L keyOwner_R (.inr m) by
        change own₁ (idxClamp hPos₁ v.val) = own₁ (idxClamp hPos₁ m); rw [hv])
      (show keyCenter_R (.inl v.val) = mergeLeftRightKeys keyCenter_L keyCenter_R (.inr m) by
        change ctr₁ (idxClamp hPos₁ v.val) = ctr₁ (idxClamp hPos₁ m); rw [hv])
      rfl
      (hR v)

end TotalizedKeyWitness


end CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
