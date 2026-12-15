import CriticalEmbedding.Feedback.HistoryMixedSpectrum
import CriticalEmbedding.Feedback.Neon2SplitFourthTensorBridge
import CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly
import CriticalEmbedding.Feedback.Neon2UnifiedBudgetBridge
import CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse
import CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget

/-!
# End-to-End Unified Two-Tier Budget ↔ Same-State Fourth-Order Packet Closure

This module is the **real downstream integration** connecting ALL FIVE verified `neon2`
bridges directly into the official endpoint consumer
`CriticalEmbedding.Endpoint.PhysicalQuarticPacketSolve`:

1. **Single-sampling two-tier pre-state budget (`Neon2TwoTierUnifiedBudget` +
   `Neon2UnifiedBudgetBridge`)**:
   All five books `(cost₁Padded, middle₁Padded, last₁Padded, cost₂, cost₂Final)` share ONE
   literally identical `sampling := twoTierSampling ...` and ONE pre-state amplitude entry
   threshold `exists_twoTier_full_entry_limit`, while `cost₁Padded` / `middle₁Padded` preserve
   all early stages `(X, Y)` verbatim and `twoTier_zeroMean_stage1_unpadded_velocity` recovers
   `Z`'s velocity window at the unpadded `(book last₁).2 2` rate at the SAME `twoTierSampling`.

2. **Same-state unit-priced tight fourth-order tensor (`twoTier_fourth_zero_tensor_tight_unit_priced`)**:
   Feeds `(X, A_Y, A_Z)` at `twoTierSampling` directly into `mixedFourthZeroTensor live X Y Z`
   normalized by `A_tight = δ^(-3) * h^(-2 * L_A * τ)`, yielding **unit** (`C = 1`)
   `PhysicalBand.Priced` certificates for `± A_tight⁻¹ • mixedFourthZeroTensor live X Y Z`
   at BOTH `coarse = √(h^e)` and `meshFine = √(h^(e + 2β))` — at the SAME `twoTierSampling`.

3. **Right-register auxiliary layer promotion (`P = √A_tight • P₀`, `M_fine = A_tight • M₀`)**:
   Promotes any unit-scale right-register primary `(P₀, M₀)` solving `A_tight⁻¹ • E_40`
   (with `Stage0MarginPrices` at `ε₀ ≤ 1/80` and `MaterialGridMeanData ... 0`):
   - `P` enters `(book cost₂).2 1` and `Y + P` enters `(book cost₂Final).2 1` (`prior = 1`),
   - `M_fine` enters `MaterialGridMeanData ... cost₂Final X (Y + P) (Z + R) 2` while keeping
     `cost₂Final.meanMovement 2 = 3` and `cost₂Final.meanError 2 = 3` fixed for arbitrary
     pre-state constants `(C_M, E₀)`.

4. **Two-scale cross-response `R` & Stage-2 `U_4` completion at the SAME `twoTierSampling`**:
   - Calls `Neon2TwoScaleCrossResponse.exists_twoScale_cross_response_stage` on `cost₂` to build
     `A_R` solving `-2 G(dX, dP)` with `R.weight.mean = 0`, `HasSomeRightLabel R`, and
     `observedVelocityWindow (Z + R)` at `(book cost₂Final).2 2`.
   - Builds `twoScaleStage2Spectrum` (union palette `paletteX ∪ paletteP`, order 4) and calls
     `history_complete_split` (via `Or.inr roomPaletteBound`) on `cost₂Final` to produce
     `A_{U_4} : RegisteredSplitStage ... cost₂Final X (Y + P) (Z + R) 2 Cuts`.

5. **Real downstream consumer (`physicalQuarticPacketSolve_of_twoTier_unified_closure`)**:
   Assembles `![X, Y + P, Z + R, U_4]` via `RegisteredSplitStage.solve` and
   `Neon2TwoScale.physicalQuarticPacketSolve_of_twoScaleWeights` directly into
   `PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r samp.β p`
   inside the standard `16`-book (`1, 5 + K_P0 ≤ 16, 5 + 5 = 10 ≤ 16, 5 ≤ 16`).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure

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

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Scaled Primary Cover, Left-Register Inheritance, and Stage-2 Union Spectrum -/

section TwoTierSpectrumAndCover

variable {«ι» M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => CriticalEmbedding.E n
local notation "Weight" => MixedPhysicalWeight Reg n M
local notation "Site" => MixedPhysicalSite Reg «ι» n M

private lemma integerPrimaryWords_succ_sub {κ : Type*} [DecidableEq κ]
    (P : Finset κ) {k : ℕ} {x : κ →₀ ℤ} (hx : x ∈ integerPrimaryWords P k) :
    x ∈ integerPrimaryWords P (k + 1) :=
  (mem_integerPrimaryWords_succ P k x).2
    ⟨x, hx, 0, (mem_integerPrimaryLetters P 0).2 (Or.inl rfl), (add_zero x).symm⟩

/-- Rescaling a primary weight `P₀` by `c : ℝ` preserves its `MixedPrimaryCover`
with literally identical `source`, `body`, `primary`, `countRate`, `loss`, and cell palettes. -/
def scalePrimaryCover (L : Site) {P₀ : Weight} (cover : MixedPrimaryCover L P₀) (c : ℝ) :
    MixedPrimaryCover L (scaleMixedWeight P₀ c) where
  source := cover.source
  body := cover.body
  primary := cover.primary
  closed := cover.closed
  realBody := fun a =>
    (tsupport_smul_subset_right (fun _ : M => c) (P₀.weight.realField a)).trans (cover.realBody a)
  imagBody := fun a =>
    (tsupport_smul_subset_right (fun _ : M => c) (P₀.weight.imagField a)).trans (cover.imagBody a)
  label := cover.label
  countRate := cover.countRate
  loss := cover.loss
  count := cover.count

omit [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»] in
@[simp] theorem fourierCellPrimaryPalette_scalePrimaryCover
    (L : Site) {P₀ : Weight} (cover : MixedPrimaryCover L P₀) (c : ℝ) (o : «ι») (sec : Set X) :
    fourierCellPrimaryPalette L (scaleMixedWeight P₀ c) (scalePrimaryCover L cover c) o sec =
      fourierCellPrimaryPalette L P₀ cover o sec := rfl

omit [CompactSpace M] in
/-- Any weight whose spectrum palette on every cell contains only left-register (`Sum.inl`) keys
has strictly left-register labels (`Neon2TwoScale.HasOnlyLeftLabels`). -/
theorem hasOnlyLeftLabels_of_left_palette
    {Cut : Type*} [Fintype Cut] {S : Type} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (site : Site) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {U V Z : Weight} {i : Fin 3}
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut)
    (hpalLeft : ∀ c, ∀ x ∈ A₀.spectrum.palette c, ∃ m, x = Sum.inl m) :
    Neon2TwoScale.HasOnlyLeftLabels A₀.output := by
  intro a k
  have hsel : mixedGridLabel A₀.spectrum.labels a ∈
      A₀.spectrum.labels (mixedGridCell A₀.spectrum.labels a) :=
    (mixedGridIndex A₀.spectrum.labels a).2.property
  unfold RegisteredGridSpectrum.labels at hsel
  obtain ⟨_, hsub, _, _, _, _, _, _⟩ := selectedReturnWordSet_spec hsel
  by_contra hne
  have hmem : Sum.inr k ∈ (mixedGridLabel A₀.spectrum.labels a).support :=
    Finsupp.mem_support_iff.mpr hne
  have hpal : Sum.inr k ∈ A₀.spectrum.palette (mixedGridCell A₀.spectrum.labels a) := hsub hmem
  obtain ⟨m, hm⟩ := hpalLeft (mixedGridCell A₀.spectrum.labels a) (Sum.inr k) hpal
  exact Sum.inl_ne_inr hm.symm

/-- Any weight whose labels lie in `selectedReturnWordSet` of a strictly left-register palette
has strictly left-register labels (`Neon2TwoScale.HasOnlyLeftLabels`). -/
theorem hasOnlyLeftLabels_of_stage0_history_spectrum
    {S : Type} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : Site) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
    (U : Weight) (coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hleftU : ∀ a, ∃ k, coverU.primary a = Sum.inl k)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost
      U U U 0 (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))))
    (hspec : A₀.spectrum = historyMixedSpectrum (site.withMaterialPhases phase wave)
      origin mesh box enough U U U 0 coverU (fun h => absurd h (by decide)) (fun h => absurd h (by decide))) :
    Neon2TwoScale.HasOnlyLeftLabels A₀.output := by
  refine hasOnlyLeftLabels_of_left_palette (q := q) j β basis site phase wave r m₀ rawRates cost A₀ ?_
  intro c x hx
  rw [hspec] at hx
  dsimp only [historyMixedSpectrum, fourierCellPrimaryPalette] at hx
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
  obtain ⟨m, hm⟩ := hleftU u
  exact ⟨m, hu.symm.trans hm⟩

/-- Registered grid spectrum for the stage-2 two-scale forcing
`L.forcing U (Y + P) (Z + R) 2` using the union palette `palette(U) ∪ palette(P)`
on each native grid cell. Needs ONLY the ancestry of `Y` (from `U`), `Z` (from `U, Y`),
and `R` (from `U, P`) — no `L.uses (Y + P) (L.forcing U U U 0)` is needed! -/
def twoScaleStage2Spectrum
    (L : Site) (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (origin i) mesh x) ⊆ box)
    (U Y P Z R : Weight)
    (coverU : MixedPrimaryCover L U) (coverP : MixedPrimaryCover L P)
    (husesY : L.uses Y (L.forcing U U U 0))
    (husesZ : L.uses Z (L.forcing U Y U 1))
    (husesR : L.uses R (L.forcing U P U 1)) :
    RegisteredGridSpectrum L U (appendMixedWeight Y P) (appendMixedWeight Z R) 2
      (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))) where
  origin := fun c => c.val.1
  palette := fun c =>
    let o := c.val.1
    let sec := nativeGridPaletteWindow L origin mesh o c.val.2
    fourierCellPrimaryPalette L U coverU o sec ∪ fourierCellPrimaryPalette L P coverP o sec
  body := fun c =>
    physicalGridSourceBody L.atlas L.center L.scale origin mesh c.val.1 c.val.2
  partition := physicalGridPartition L.atlas L.center L.scale origin mesh box enough
  support := by
    intro c y hy u v
    let o := c.val.1
    let sec := nativeGridPaletteWindow L origin mesh o c.val.2
    let palU := fourierCellPrimaryPalette L U coverU o sec
    let palP := fourierCellPrimaryPalette L P coverP o sec
    let pal := palU ∪ palP
    have hwin := nativeGridPaletteWindow_spec L origin mesh o c.val.2
    have hopen : IsOpen sec := hwin.1
    have htar : sec ⊆ (L.chart o).target := hwin.2.1
    have hySec : y ∈ sec := hwin.2.2 hy
    have hU : ∀ z ∈ sec, ∀ a,
        (L.chart o).symm z ∈ tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) →
        U.label a ∈ integerPrimaryWords pal 1 := by
      intro z hz a hact
      have hbody : (L.chart o).symm z ∈ (L.chart (coverU.source a)).symm '' coverU.body a :=
        hact.elim (fun h => coverU.realBody a h) (fun h => coverU.imagBody a h)
      have hmem : coverU.primary a ∈ palU :=
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, hbody⟩, rfl⟩
      exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters pal _).2
        (Or.inr ⟨coverU.primary a, Finset.mem_union_left palP hmem, coverU.label a⟩))
    have hP : ∀ z ∈ sec, ∀ a,
        (L.chart o).symm z ∈ tsupport (P.weight.realField a) ∪ tsupport (P.weight.imagField a) →
        P.label a ∈ integerPrimaryWords pal 1 := by
      intro z hz a hact
      have hbody : (L.chart o).symm z ∈ (L.chart (coverP.source a)).symm '' coverP.body a :=
        hact.elim (fun h => coverP.realBody a h) (fun h => coverP.imagBody a h)
      have hmem : coverP.primary a ∈ palP :=
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, hbody⟩, rfl⟩
      exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters pal _).2
        (Or.inr ⟨coverP.primary a, Finset.mem_union_right palU hmem, coverP.label a⟩))
    have hY : ∀ z ∈ sec, ∀ a,
        (L.chart o).symm z ∈ tsupport (Y.weight.realField a) ∪ tsupport (Y.weight.imagField a) →
        Y.label a ∈ integerPrimaryWords pal 2 := by
      intro z hz a hact
      exact grid_returned_label L Y U U U 0 pal o sec (husesY o sec hopen htar)
        (fun w hw => grid_velocities L U pal 1 o w (hU w hw))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) z hz a hact
    have hYP : ∀ a,
        (L.chart o).symm y ∈ tsupport ((appendMixedWeight Y P).weight.realField a) ∪
          tsupport ((appendMixedWeight Y P).weight.imagField a) →
        (appendMixedWeight Y P).label a ∈ integerPrimaryWords pal 2 := by
      intro a hact
      dsimp only [appendMixedWeight, appendQuarticWeight] at hact ⊢
      cases hs : finSumFinEquiv.symm a with
      | inl b =>
        simp only [hs, Sum.elim_inl] at hact ⊢
        exact hY y hySec b hact
      | inr b =>
        simp only [hs, Sum.elim_inr] at hact ⊢
        exact integerPrimaryWords_succ_sub pal (hP y hySec b hact)
    have hZ : ∀ a,
        (L.chart o).symm y ∈ tsupport (Z.weight.realField a) ∪ tsupport (Z.weight.imagField a) →
        Z.label a ∈ integerPrimaryWords pal 3 := by
      intro a hact
      exact grid_returned_label L Z U Y U 1 pal o sec (husesZ o sec hopen htar)
        (fun w hw => grid_velocities L U pal 1 o w (hU w hw))
        (fun _ w hw => grid_velocities L Y pal 2 o w (hY w hw))
        (fun h => absurd h (by decide)) y hySec a hact
    have hR : ∀ a,
        (L.chart o).symm y ∈ tsupport (R.weight.realField a) ∪ tsupport (R.weight.imagField a) →
        R.label a ∈ integerPrimaryWords pal 3 := by
      intro a hact
      exact grid_returned_label L R U P U 1 pal o sec (husesR o sec hopen htar)
        (fun w hw => grid_velocities L U pal 1 o w (hU w hw))
        (fun _ w hw => grid_velocities L P pal 2 o w
          (fun b hb => integerPrimaryWords_succ_sub pal (hP w hw b hb)))
        (fun h => absurd h (by decide)) y hySec a hact
    have hZR : ∀ a,
        (L.chart o).symm y ∈ tsupport ((appendMixedWeight Z R).weight.realField a) ∪
          tsupport ((appendMixedWeight Z R).weight.imagField a) →
        (appendMixedWeight Z R).label a ∈ integerPrimaryWords pal 3 := by
      intro a hact
      dsimp only [appendMixedWeight, appendQuarticWeight] at hact ⊢
      cases hs : finSumFinEquiv.symm a with
      | inl b =>
        simp only [hs, Sum.elim_inl] at hact ⊢
        exact hZ b hact
      | inr b =>
        simp only [hs, Sum.elim_inr] at hact ⊢
        exact hR b hact
    let kU := U.carriers (L.phase o) (L.wavelength o)
    let kYP := (appendMixedWeight Y P).carriers (L.phase o) (L.wavelength o)
    let kZR := (appendMixedWeight Z R).carriers (L.phase o) (L.wavelength o)
    have velU := fun d => grid_velocities L U pal 1 o y (hU y hySec) d
    have velYP := fun d => grid_velocities L (appendMixedWeight Y P) pal 2 o y hYP d
    have velZR := fun d => grid_velocities L (appendMixedWeight Z R) pal 3 o y hZR d
    have h13 := physicalGram_integerTableOn kU kZR pal 1 3 (L.chart o) y u v (velU u) (velZR v)
    have h31 := physicalGram_integerTableOn kZR kU pal 3 1 (L.chart o) y u v (velZR u) (velU v)
    have h22 := physicalGram_integerTableOn kYP kYP pal 2 2 (L.chart o) y u v (velYP u) (velYP v)
    have hsum : IntegerTableOn pal 4
        (-((physicalGramCoefficients kU kZR (L.chart o) y u v +
            physicalGramCoefficients kZR kU (L.chart o) y u v) +
          physicalGramCoefficients kYP kYP (L.chart o) y u v)) :=
      ((h13.add h31).add h22).neg
    exact hsum
  carries := by
    intro c x hx
    have hlive : x ∈ tsupport (physicalGridMask L.atlas L.center L.scale origin mesh c.val.1 c.val.2) :=
      subset_tsupport _ hx
    exact ⟨L.atlas.subordinate c.val.1
      (physicalGridMask_tsupport L.atlas L.center L.scale origin mesh _ _ hlive), x, hlive, rfl⟩

theorem twoScaleStage2Spectrum_spec
    (L : Site) (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (origin i) mesh x) ⊆ box)
    (U Y P Z R : Weight)
    (coverU : MixedPrimaryCover L U) (coverP : MixedPrimaryCover L P)
    (husesY : L.uses Y (L.forcing U U U 0))
    (husesZ : L.uses Z (L.forcing U Y U 1))
    (husesR : L.uses R (L.forcing U P U 1)) :
    let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let G := twoScaleStage2Spectrum L origin mesh box enough U Y P Z R coverU coverP husesY husesZ husesR
    Injective (fun c : Cuts => (G.origin c, c.val.2)) ∧
    (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) ∧
    ∀ c, G.body c = L.chart (G.origin c) '' tsupport (G.partition c) ∧
      G.body c = physicalGridSourceBody L.atlas L.center L.scale origin mesh (G.origin c) c.val.2 ∧
      (G.partition c : M → ℝ) =
        physicalGridMask L.atlas L.center L.scale origin mesh (G.origin c) c.val.2 ∧
      G.labels c = selectedReturnWordSet (G.palette c) 4 (G.body c)
        (L.forcing U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 (G.origin c)) := by
  intro Cuts G
  exact ⟨fun _ _ h => Subtype.ext h,
    (physicalGridPartition_spec L.atlas L.center L.scale origin mesh box enough).2.2.1,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

theorem twoScaleStage2_roomPaletteBound
    (site : Site) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (site.atlas.part i) →
      gridCardinalStencil (nativeChart (site.chart i) (origin i) mesh x) ⊆ box)
    (U Y P Z R : Weight)
    (coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases phase wave) P)
    (husesY : (site.withMaterialPhases phase wave).uses Y ((site.withMaterialPhases phase wave).forcing U U U 0))
    (husesZ : (site.withMaterialPhases phase wave).uses Z ((site.withMaterialPhases phase wave).forcing U Y U 1))
    (husesR : (site.withMaterialPhases phase wave).uses R ((site.withMaterialPhases phase wave).forcing U P U 1))
    (CU CP LU LP : ℝ≥0)
    (hroomU : ∀ x : M, ∃ PU : Finset Reg,
      (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
      ∀ t : ↥(Finset.univ ×ˢ box),
        x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin mesh box enough t) →
        fourierCellPrimaryPalette (site.withMaterialPhases phase wave) U coverU t.val.1
          (nativeGridPaletteWindow (site.withMaterialPhases phase wave) origin mesh t.val.1 t.val.2) ⊆ PU)
    (hroomP : ∀ x : M, ∃ PP : Finset Reg,
      (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
      ∀ t : ↥(Finset.univ ×ˢ box),
        x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin mesh box enough t) →
        fourierCellPrimaryPalette (site.withMaterialPhases phase wave) P coverP t.val.1
          (nativeGridPaletteWindow (site.withMaterialPhases phase wave) origin mesh t.val.1 t.val.2) ⊆ PP)
    {C L' : ℝ≥0} (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hCsum : CU + CP ≤ C) (hLU' : LU ≤ L') (hLP' : LP ≤ L') :
    roomPaletteBound site phase wave
      (twoScaleStage2Spectrum (site.withMaterialPhases phase wave) origin mesh box enough
        U Y P Z R coverU coverP husesY husesZ husesR)
      (enlargePrimaryCover (site.withMaterialPhases phase wave) coverU C L' hCU hLU) := by
  exact twoScaleCross_roomPaletteBound site phase wave origin mesh box enough U P coverU coverP
    CU CP LU LP hroomU hroomP hCU hLU hCsum hLU' hLP'

end TwoTierSpectrumAndCover

/-! ## Section 2: Same-State Tight Fourth-Order Tensor at the Unified `twoTierSampling` -/

section TwoTierFourthTensor

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "Weight" => MixedPhysicalWeight Reg n M
local notation "live" => site.withMaterialPhases phase wave
local notation "winₛ" => (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "order₂" => quarticFeedbackSourceOrder m₀ depthₛ 2
local notation "ratesₛ" => (fun t : Fin 3 => (rawRates t).buffered)
local notation "cutsₛ" => nativeGridCountRate «ι» n
local notation:max "pricesₛ" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K site.atlas site.window site.closed site.inside r m₀)
local notation:max "bookₛ" K:arg =>
  (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesₛ K) cutsₛ)

private lemma tight_scale_inv_mul_rate {h δ τ loss coeff : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) :
    |(δ ^ (-3 : ℝ) * h ^ (-2 * (loss / 2 + 1) * τ))⁻¹| *
      (coeff * h ^ (-loss * τ) * δ ^ (-3 * (2 : ℝ) / 2)) =
    coeff * h ^ (2 * τ) := by
  have hpos : 0 < δ ^ (-3 : ℝ) * h ^ (-2 * (loss / 2 + 1) * τ) :=
    mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hh _)
  rw [abs_of_pos (inv_pos.mpr hpos)]
  have hδ1 : (δ ^ (-3 : ℝ))⁻¹ * δ ^ (-3 * (2 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_neg hδ.le, ← Real.rpow_add hδ]
    have h0 : -(-3 : ℝ) + -3 * (2 : ℝ) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero]
  have hh1 : (h ^ (-2 * (loss / 2 + 1) * τ))⁻¹ * h ^ (-loss * τ) = h ^ (2 * τ) := by
    rw [← Real.rpow_neg hh.le, ← Real.rpow_add hh]
    congr 1
    ring
  calc
    (δ ^ (-3 : ℝ) * h ^ (-2 * (loss / 2 + 1) * τ))⁻¹ *
        (coeff * h ^ (-loss * τ) * δ ^ (-3 * (2 : ℝ) / 2))
        = coeff * (((h ^ (-2 * (loss / 2 + 1) * τ))⁻¹ * h ^ (-loss * τ)) *
            ((δ ^ (-3 : ℝ))⁻¹ * δ ^ (-3 * (2 : ℝ) / 2))) := by
              rw [mul_inv]; ring
    _ = coeff * (h ^ (2 * τ) * 1) := by rw [hh1, hδ1]
    _ = coeff * h ^ (2 * τ) := by ring

private lemma max_one_coarse_div_fine_local {h e b : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hb : 0 ≤ b) :
    max (1 : ℝ) (Real.sqrt (h ^ e) / Real.sqrt (h ^ (e + 2 * b))) = h ^ (-b) := by
  have hdiv : Real.sqrt (h ^ e) / Real.sqrt (h ^ (e + 2 * b)) = h ^ (-b) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le, ← Real.rpow_mul hh.le,
      ← Real.rpow_sub hh]
    congr 1
    ring
  rw [hdiv]
  exact max_eq_right (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh h1 (neg_nonpos.mpr hb))

private lemma fourth_rate_loss_eq_book_stage2 (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ : ℝ≥0) :
    let last₁ := historyFineReturnBook (historyFineReturnBook cost₁ 0 extra₀) 1 extra₁
    (quarticGramSeedRate order₂ ((bookₛ last₁).2 0) ((bookₛ last₁).2 1) ((bookₛ last₁).2 2) 2).loss =
      ((bookₛ cost₁).1 2).loss := by
  intro last₁
  have h1 := (splitFourthGramRate_loss_eq (q := q) j β basis site.atlas winₛ r m₀ rawRates
    cost₁ extra₀ extra₁).2
  have hst := prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
    j β basis m₀ depthₛ ratesₛ (pricesₛ cost₁) cutsₛ 2
  have hmask : ((pricesₛ cost₁).mask 2).loss = 0 := rfl
  have hfold : ((bookₛ cost₁).1 2).loss =
      (quarticGramSeedRate order₂ ((bookₛ cost₁).2 0) ((bookₛ cost₁).2 1) ((bookₛ cost₁).2 2) 2).loss := by
    rw [hst]
    change (0 + ((pricesₛ cost₁).mask 2).loss) +
      max (quarticGramSeedRate order₂ ((bookₛ cost₁).2 0) ((bookₛ cost₁).2 1) ((bookₛ cost₁).2 2) 2).loss
        (quarticGramSeedRate order₂ ((bookₛ cost₁).2 0) ((bookₛ cost₁).2 1) ((bookₛ cost₁).2 2) 2).loss = _
    rw [hmask, zero_add, zero_add, max_self]
  exact h1.trans hfold.symm

/-- **Same-state unit-priced (`C = 1`) tight fourth-order zero-frequency tensor at `twoTierSampling`**:
Given fine-width velocity windows of `(U, V, Z)` at the unpadded `last₁` rates `(0, 1, 2)` and the
ONE unified `samp = twoTierSampling`, plus the pre-state contraction `(fourthRate.coefficient : ℝ) * h^τ ≤ 1`
(from `exists_twoTier_unified_cap`), yields `PhysicalBand.Priced ... 1` for BOTH signs
`± A_tight⁻¹ • mixedFourthZeroTensor live U V Z` at BOTH `coarse` and `meshFine`! -/
theorem twoTier_fourth_zero_tensor_tight_unit_priced
    (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0)
    (U V Z : Weight) :
    let last₁ := historyFineReturnBook (historyFineReturnBook cost₁ 0 extra₀) 1 extra₁
    let samp := twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let fourthRate := quarticGramSeedRate order₂ ((bookₛ last₁).2 0) ((bookₛ last₁).2 1) ((bookₛ last₁).2 2) 2
    let L_A := twoTierTightLoss (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let T := mixedFourthZeroTensor (live) U V Z
    (fourthRate.coefficient : ℝ) * site.amplitude ^ τ ≤ 1 →
    (∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂ meshFine ((bookₛ last₁).2 0) τ 0 z) →
    (∀ a z, z ∈ site.obs a → (live).observedVelocityWindow V a order₂ meshFine ((bookₛ last₁).2 1) τ 1 z) →
    (∀ a z, z ∈ site.obs a → (live).observedVelocityWindow Z a order₂ meshFine ((bookₛ last₁).2 2) τ 2 z) →
    PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 ∧
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 ∧
    PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 ∧
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 := by
  intro last₁ samp τ e coarse meshFine fourthRate L_A A_tight T hunit velU velV velZ
  have hτnn : 0 ≤ τ := add_nonneg samp.beta_pos.le samp.eta_pos.le
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hres := twoTier_tightAmplitude_reserves (q := q) j β basis site.atlas winₛ
    r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hordβ : ((order₂ : ℕ) : ℝ) * samp.β ≤ samp.η := hres.2.2.2.1
  have hlossEq : fourthRate.loss = ((bookₛ cost₁).1 2).loss :=
    fourth_rate_loss_eq_book_stage2 (q := q) j β basis site r m₀ rawRates cost₁ extra₀ extra₁
  have hLAcoe : (L_A : ℝ) = (fourthRate.loss : ℝ) / 2 + 1 := by
    rw [hlossEq]
    dsimp only [L_A, twoTierTightLoss]
    push_cast
    rfl
  -- Pointwise raw fine jet with fee `fourthRate.coefficient * h ^ (2 * τ)`
  have hraw : ∀ a z, z ∈ site.obs a →
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
        ForcingJet order₂ meshFine O {z}
          (A_tight⁻¹ • chartTensorField ((live).chart a) T.val)
          ((fourthRate.coefficient : ℝ) * site.amplitude ^ (2 * τ)) := by
    intro a z hz
    obtain ⟨O₁, f₁, op₁, in₁, target₁, j₁, p₁⟩ := velU a z hz
    obtain ⟨O₂, f₂, op₂, in₂, _, j₂, p₂⟩ := velV a z hz
    obtain ⟨O₃, f₃, op₃, in₃, _, j₃, p₃⟩ := velZ a z hz
    let O := (O₁ ∩ O₂) ∩ O₃
    have opened : IsOpen O := (op₁.inter op₂).inter op₃
    have inside : z ∈ O := ⟨⟨in₁, in₂⟩, in₃⟩
    have hzO : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.2 inside
    have sub₁ : O ⊆ O₁ := fun _ hy => hy.1.1
    have sub₂ : O ⊆ O₂ := fun _ hy => hy.1.2
    have sub₃ : O ⊆ O₃ := fun _ hy => hy.2
    have target : O ⊆ ((live).chart a).target := sub₁.trans target₁
    have jet := (quarticIntegerBinary_jet
      (U.carriers ((live).phase a) ((live).wavelength a))
      (V.carriers ((live).phase a) ((live).wavelength a))
      (Z.carriers ((live).phase a) ((live).wavelength a))
      ((live).chart a) order₂ meshFine O {z} opened hzO f₁ f₂ f₃ 0 2
      (fullVelocityJetTable_restrict_domain j₁ sub₁)
      (fun _ => fullVelocityJetTable_restrict_domain j₂ sub₂)
      (fun _ => fullVelocityJetTable_restrict_domain j₃ sub₃)).1
    have hpaid := quarticSourcePrice_pays
      (U.carriers ((live).phase a) ((live).wavelength a))
      (V.carriers ((live).phase a) ((live).wavelength a))
      (Z.carriers ((live).phase a) ((live).wavelength a))
      order₂ 2 0 f₁ f₂ f₃ site.positive site.small hδpos hτnn
      ⟨fun l => (j₁ l).1.budget.2.1, p₁⟩
      (fun _ => ⟨fun l => (j₂ l).1.budget.2.1, p₂⟩)
      (fun _ => ⟨fun l => (j₃ l).1.budget.2.1, p₃⟩)
    have hscaled := ForcingJet.scale opened hzO A_tight⁻¹ (jet.increase hpaid.bound)
    have hfee : |A_tight⁻¹| * fourthRate.value site.amplitude site.δ τ 2 =
        (fourthRate.coefficient : ℝ) * site.amplitude ^ (2 * τ) := by
      change |A_tight⁻¹| * ((fourthRate.coefficient : ℝ) * site.amplitude ^ (-(fourthRate.loss : ℝ) * τ) *
        site.δ ^ (-3 * ((2 : ℕ) : ℝ) / 2)) = _
      dsimp only [A_tight]
      rw [hLAcoe]
      simpa only [Nat.cast_ofNat] using
        tight_scale_inv_mul_rate (τ := τ) (loss := (fourthRate.loss : ℝ))
          (coeff := (fourthRate.coefficient : ℝ)) site.positive hδpos
    refine ⟨O, opened, inside, target, ForcingJet.congr opened hzO (hscaled.increase (le_of_eq hfee)) ?_⟩
    intro y hy
    change A_tight⁻¹ • chartTensorField ((live).chart a) T.val y =
      A_tight⁻¹ • mixedFourthZeroForm (live) U V Z a y
    exact congrArg (A_tight⁻¹ • ·) (mixed_fourth_zero_tensor_chart site phase wave U V Z a y (target hy))
  -- Global smooth regularity of `A_tight⁻¹ • T`
  have hreg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (A_tight⁻¹ • chartTensorField ob T.val) ob.target := by
    refine mixed_fourth_zero_tensor_regular (live) U V Z A_tight⁻¹ ?_
    intro a z hz
    obtain ⟨O, op, hit, _, jet⟩ := hraw a z hz
    exact ⟨O, op, hit, jet.smooth⟩
  -- Helper lifting pointwise `ForcingJet ... 1` to both signs of `PhysicalBand.Priced ... 1`
  have liftPriced : ∀ (w : Pos),
      (∀ a z, z ∈ site.obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
        ForcingJet order₂ w O {z} (A_tight⁻¹ • chartTensorField ((live).chart a) T.val) 1) →
      PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ w 1 ∧
      PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ w 1 := by
    intro w hp
    have hpos : PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ w 1 := by
      intro a
      change ForcingJet order₂ w (site.chart a).target (site.obs a)
        (chartTensorField (site.chart a) (A_tight⁻¹ • T.val)) 1
      rw [chartTensorField_smul]
      have hsmooth : ContDiffOn ℝ ∞ (A_tight⁻¹ • chartTensorField (site.chart a) T.val) (site.chart a).target :=
        hreg (site.chart a) (nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale)
      refine ⟨hsmooth, hsmooth.of_le (by simp), zero_le_one, ?_⟩
      intro k hk z hz
      obtain ⟨O, _, _, _, jet⟩ := hp a z hz
      exact jet.budget.2.2 k hk z (Set.mem_singleton z)
    refine ⟨hpos, ?_⟩
    intro a
    have hsub : site.obs a ⊆ (site.chart a).target := fun _ hx =>
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hx
    have hjet := ForcingJet.neg (site.chart a).open_target hsub (hpos a)
    change ForcingJet order₂ w (site.chart a).target (site.obs a)
      (chartTensorField (site.chart a) (-(PhysicalBand.renormalize T A_tight).val)) 1
    have hneg : chartTensorField (site.chart a) (-(PhysicalBand.renormalize T A_tight).val) =
        -chartTensorField (site.chart a) (PhysicalBand.renormalize T A_tight).val := by
      rw [← neg_one_smul ℝ (PhysicalBand.renormalize T A_tight).val, chartTensorField_smul]
      funext y
      ext u v
      exact neg_one_mul (chartTensorField (site.chart a)
        (PhysicalBand.renormalize T A_tight).val y u v)
    rw [hneg]
    exact hjet
  -- Coarse width bound: `h^(-order₂ * β) * (coeff * h^(2 * τ)) ≤ coeff * h^τ ≤ 1`
  have hcoarsePts : ∀ a z, z ∈ site.obs a →
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
        ForcingJet order₂ coarse O {z} (A_tight⁻¹ • chartTensorField ((live).chart a) T.val) 1 := by
    intro a z hz
    obtain ⟨O, op, hit, tar, raw⟩ := hraw a z hz
    have lifted := raw.change_width (v := coarse) le_rfl Subset.rfl Subset.rfl
    refine ⟨O, op, hit, tar, lifted.increase ?_⟩
    have hmax : max (1 : ℝ) ((coarse : ℝ) / (meshFine : ℝ)) = site.amplitude ^ (-samp.β) :=
      max_one_coarse_div_fine_local site.positive site.small samp.beta_pos.le
    rw [hmax]
    have hpow : (site.amplitude ^ (-samp.β)) ^ order₂ * site.amplitude ^ (2 * τ) ≤ site.amplitude ^ τ := by
      rw [← Real.rpow_natCast (site.amplitude ^ (-samp.β)) order₂,
        ← Real.rpow_mul site.positive.le, ← Real.rpow_add site.positive]
      apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      dsimp only [τ]
      linarith [hordβ, samp.beta_pos]
    calc
      (site.amplitude ^ (-samp.β)) ^ order₂ * ((fourthRate.coefficient : ℝ) * site.amplitude ^ (2 * τ))
          = (fourthRate.coefficient : ℝ) * ((site.amplitude ^ (-samp.β)) ^ order₂ * site.amplitude ^ (2 * τ)) := by ring
      _ ≤ (fourthRate.coefficient : ℝ) * site.amplitude ^ τ :=
          mul_le_mul_of_nonneg_left hpow fourthRate.coefficient.property
      _ ≤ 1 := hunit
  -- Fine width bound: `coeff * h^(2 * τ) ≤ coeff * h^τ ≤ 1`
  have hfinePts : ∀ a z, z ∈ site.obs a →
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
        ForcingJet order₂ meshFine O {z} (A_tight⁻¹ • chartTensorField ((live).chart a) T.val) 1 := by
    intro a z hz
    obtain ⟨O, op, hit, tar, raw⟩ := hraw a z hz
    refine ⟨O, op, hit, tar, raw.increase ?_⟩
    have hpow : site.amplitude ^ (2 * τ) ≤ site.amplitude ^ τ :=
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith)
    exact (mul_le_mul_of_nonneg_left hpow fourthRate.coefficient.property).trans hunit
  exact ⟨(liftPriced coarse hcoarsePts).1, (liftPriced coarse hcoarsePts).2,
    (liftPriced meshFine hfinePts).1, (liftPriced meshFine hfinePts).2⟩

set_option linter.constructorNameAsVariable false in
/-- Opaque-book helper recovering stage-0 (`A₀.output`) velocity window at `(book middle₁).2 1`
and `samp` without unfolding `twoTierCost₁Padded` / `twoTierSampling`. -/
private theorem stage0_velocity_of_book_match
    {Cut₀ : Type*} [DecidableEq Cut₀] [Fintype Cut₀]
    (K_actual K_unpad : NativeGridSeedCosts)
    (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas winₛ r m₀ rawRates K_actual = samp)
    (hsrc0Eq : (bookₛ K_actual).1 0 = (bookₛ K_unpad).1 0)
    (hpcEq : K_actual.primaryCount = K_unpad.primaryCount)
    (hchP : (pricesₛ K_actual).chart 0 = (pricesₛ K_unpad).chart 0)
    (hzeroA : (K_actual.mean 0).loss = 0)
    (hinitA : K_actual.primary.loss = K_actual.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (hresA : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (K_actual.mean 1).loss)
    (fixed₀ growth₀ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hbook1Eq :
      let singleCount₀ := historyFineCellRate «ι» n (pricesₛ K_unpad).primaryCount
      let src₀ := ((bookₛ K_unpad).1 0).positiveRate
      let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀
      let extra₀ := (pricesₛ K_unpad).chart 0 * (singleCount₀.times rate₀).coefficient
      (bookₛ (historyFineReturnBook K_actual 0 extra₀)).2 1 =
        (bookₛ (historyFineReturnBook K_unpad 0 extra₀)).2 1)
    {U : Weight}
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U U U 0 Cut₀)
    (hfine₀ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A₀)
    (cover : MixedPrimaryCover (live) U)
    (hrooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
    (hov₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (hmany : cover.countRate ≤ K_unpad.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_unpad.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (origin : «ι» → X) (mesh : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
    (hinj₀ : Injective (fun c => (A₀.spectrum.origin c, idx₀ c)))
    (hbody₀ : ∀ c, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (hharm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates
      K_actual A₀ origin mesh idx₀ fixed₀ growth₀) :
    let singleCount₀ := historyFineCellRate «ι» n (pricesₛ K_unpad).primaryCount
    let src₀ := ((bookₛ K_unpad).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀
    let extra₀ := (pricesₛ K_unpad).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook K_unpad 0 extra₀
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₀.output a order₂ meshFine ((bookₛ middle₁).2 1) (samp.β + samp.η) 1 z := by
  subst hparEq
  intro singleCount₀ src₀ rate₀ extra₀ middle₁ meshFine a z hz
  have hpcP : (pricesₛ K_actual).primaryCount = (pricesₛ K_unpad).primaryCount := by
    change K_actual.primaryCount = K_unpad.primaryCount
    exact hpcEq
  have hread₀ := history_fine_return_read (q := q) (t := (0 : Fin 2)) j β basis site phase wave
    r m₀ rawRates K_actual A₀ hfine₀ cover hrooms₀ hov₀
    (by change cover.countRate ≤ K_actual.primaryCount.coefficient; rw [hpcEq]; exact hmany)
    (by change (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * _; rw [hpcEq]; exact hloss)
    origin mesh idx₀ hinj₀ hbody₀ hwidth fixed₀ growth₀ hharm₀
  have hscA : historyFineCellRate «ι» n (pricesₛ K_actual).primaryCount = singleCount₀ := by
    dsimp only [singleCount₀]; rw [hpcP]
  have hsrcPos : ((bookₛ K_actual).1 0).positiveRate = src₀ := by
    dsimp only [src₀]; rw [hsrc0Eq]
  have hrtA : historyFineSingleRate ((bookₛ K_actual).1 0).positiveRate
      (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀ = rate₀ := by
    dsimp only [rate₀]; rw [hsrcPos]
  have hbookUp₀ := history_fine_return_book (q := q) j β basis site.atlas winₛ r m₀ rawRates
    K_actual 0 singleCount₀ rate₀
  have hloss₀ : (singleCount₀.times rate₀).loss ≤
      max (K_actual.mean 0).loss
        (mixedActiveSeedRate 2 (pricesₛ K_actual).primaryCount (ForcingSeedRate.fixed cutsₛ)
          (((bookₛ K_actual).1 0).positiveRate.times
            (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ 0)
              (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesₛ K_actual).det 0)).2)).loss := by
    have hraw₀ := history_fine_return_loss (q := q) j β basis site.atlas winₛ r m₀ rawRates K_actual
      hzeroA hinitA hresA 0 (s := 2 * depthₛ + 2) le_rfl
    have hcnt : singleCount₀.loss = (pricesₛ K_actual).primaryCount.loss := by
      rw [← hscA]; change 0 + (pricesₛ K_actual).primaryCount.loss = _; exact zero_add _
    have hrt : rate₀.loss = ((bookₛ K_actual).1 0).positiveRate.loss + growth₀ := by
      rw [← hrtA]; rfl
    have hprod : (singleCount₀.times rate₀).loss =
        (pricesₛ K_actual).primaryCount.loss + (((bookₛ K_actual).1 0).positiveRate.loss + growth₀) := by
      change singleCount₀.loss + rate₀.loss = _; rw [hcnt, hrt]
    rw [hprod]
    exact (add_le_add le_rfl (add_le_add le_rfl hgrowth₀)).trans hraw₀
  have hfeeActual :
      (bookₛ (historyFineReturnBook K_actual 0 extra₀)).2 1 =
      (K_actual.mean 0).plus ((ForcingSeedRate.fixed ((pricesₛ K_actual).chart 0)).times
        ((singleCount₀.times rate₀).plus
          (mixedActiveSeedRate 2 (pricesₛ K_actual).primaryCount (ForcingSeedRate.fixed cutsₛ)
            (((bookₛ K_actual).1 0).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ 0)
                (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesₛ K_actual).det 0)).2)))) := by
    have h := hbookUp₀.2.2.2 hloss₀
    rwa [hchP] at h
  have hfeeSame : (bookₛ middle₁).2 1 =
      (K_actual.mean 0).plus ((ForcingSeedRate.fixed ((pricesₛ K_actual).chart 0)).times
        (((historyFineCellRate «ι» n (pricesₛ K_actual).primaryCount).times
          (historyFineSingleRate ((bookₛ K_actual).1 0).positiveRate
            (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀)).plus
          (mixedActiveSeedRate 2 (pricesₛ K_actual).primaryCount (ForcingSeedRate.fixed cutsₛ)
            (((bookₛ K_actual).1 0).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ 0)
                (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesₛ K_actual).det 0)).2)))) := by
    rw [hscA, hrtA, ← hfeeActual]
    exact hbook1Eq.symm
  have hw := hread₀ 2 (by decide) a z hz
  rw [hfeeSame]
  exact hw

set_option linter.constructorNameAsVariable false in
/-- **Direct `RegisteredSplitStage` (`A_Y, A_Z`) → `Y`/`Z` velocity windows AND unit-priced
tight fourth-order tensor at the ONE unified `twoTierSampling`**:
- `A_Y` runs on `K₁p` at `twoTierSampling`, producing `Y`'s velocity window at `(book middle₁).2 1 = (book last₁).2 1`;
- `A_Z` runs on `mid₁p` at `twoTierSampling` with `A_Z.mean.count = 0`, producing `Z`'s velocity window
  at the unpadded `(book last₁).2 2` via `twoTier_zeroMean_stage1_unpadded_velocity`;
- Together with `X`'s velocity window, yields **unit (`C = 1`) `PhysicalBand.Priced`** for
  `± A_tight⁻¹ • mixedFourthZeroTensor live X Y Z` at BOTH `coarse` and `meshFine`! -/
theorem twoTier_fourth_zero_tensor_tight_unit_priced_of_stages
    {Cut₀ Cut₁ : Type*} [DecidableEq Cut₀] [Fintype Cut₀] [DecidableEq Cut₁] [Fintype Cut₁]
    (cost₁ : NativeGridSeedCosts)
    (hzero : (cost₁.mean 0).loss = 0)
    (hinit : cost₁.primary.loss = cost₁.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (hreserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost₁.mean 1).loss)
    (fixed₀ growth₀ fixed₁ growth₁ C_P : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (U : Weight) :
    let singleCount₀ := historyFineCellRate «ι» n (pricesₛ cost₁).primaryCount
    let src₀ := ((bookₛ cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀
    let extra₀ := (pricesₛ cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let singleCount₁ := historyFineCellRate «ι» n (pricesₛ middle₁).primaryCount
    let src₁ := ((bookₛ middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ growth₁
    let extra₁ := (pricesₛ middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
    let last₁ := historyFineReturnBook middle₁ 1 extra₁
    let K₁p := twoTierCost₁Padded (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let fourthRate := quarticGramSeedRate order₂ ((bookₛ last₁).2 0) ((bookₛ last₁).2 1) ((bookₛ last₁).2 2) 2
    let L_A := twoTierTightLoss (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    ∀ (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0 Cut₀)
      (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates mid₁p U A₀.output U 1 Cut₁),
      A₁.mean.count = 0 →
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K₁p A₀ →
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates mid₁p A₁ →
      ∀ (cover : MixedPrimaryCover (live) U),
        roomPaletteBound site phase wave A₀.spectrum cover →
        roomPaletteBound site phase wave A₁.spectrum cover →
        (∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) →
        (∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) →
        cover.countRate ≤ cost₁.primaryCount.coefficient →
        (cover.loss : ℝ) ≤ (cost₁.primaryCount.loss : ℝ) * τ →
        ∀ (origin : «ι» → X) (mesh : Pos)
          (idx₀ : Cut₀ → Fin n → ℤ) (idx₁ : Cut₁ → Fin n → ℤ),
          Injective (fun c => (A₀.spectrum.origin c, idx₀ c)) →
          Injective (fun c => (A₁.spectrum.origin c, idx₁ c)) →
          (∀ c, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c)) →
          (∀ c, A₁.spectrum.body c = site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c)) →
          site.exponent = e + 2 * samp.β →
          HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates
            K₁p A₀ origin mesh idx₀ fixed₀ growth₀ →
          HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave r m₀ rawRates
            mid₁p A₁ origin mesh idx₁ fixed₁ growth₁ →
          (fourthRate.coefficient : ℝ) * site.amplitude ^ τ ≤ 1 →
          (∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂ meshFine ((bookₛ cost₁).2 0) τ 0 z) →
          let T := mixedFourthZeroTensor (live) U A₀.output A₁.output
          (∀ a z, z ∈ site.obs a →
            (live).observedVelocityWindow A₀.output a order₂ meshFine ((bookₛ middle₁).2 1) τ 1 z) ∧
          (∀ a z, z ∈ site.obs a →
            (live).observedVelocityWindow A₁.output a order₂ meshFine ((bookₛ last₁).2 2) τ 2 z) ∧
          PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 ∧
          PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 ∧
          PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 ∧
          PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 := by
  intro singleCount₀ src₀ rate₀ extra₀ middle₁ singleCount₁ src₁ rate₁ extra₁ last₁
    K₁p mid₁p samp τ e coarse meshFine fourthRate L_A A_tight
    A₀ A₁ hcount₁ hfine₀ hfine₁ cover hrooms₀ hrooms₁ hov₀ hov₁ hmany hloss
    origin mesh idx₀ idx₁ hinj₀ hinj₁ hbody₀ hbody₁ hwidth hharm₀ hharm₁ hunit hvelU T
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis site.atlas winₛ
    r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hearly := twoTier_padded_preserves_early_stages (q := q) j β basis site.atlas winₛ
    r m₀ rawRates cost₁ extra₀ extra₁ C_P
  -- 1. `A₀.output` (`Y`) velocity window at `(book middle₁).2 1` and `samp` via opaque-book helper
  have hvelY : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₀.output a order₂ meshFine ((bookₛ middle₁).2 1) τ 1 z :=
    stage0_velocity_of_book_match (q := q) j β basis site phase wave r m₀ rawRates
      K₁p cost₁ samp hparEq.1 hearly.2.1 rfl rfl
      (hearly.2.2.2.2.2.2.2.2.1 hzero)
      (hearly.2.2.2.2.2.2.2.2.2.1 hinit)
      (hearly.2.2.2.2.2.2.2.2.2.2 hreserve)
      fixed₀ growth₀ hgrowth₀ hearly.2.2.2.2.2.1
      A₀ hfine₀ cover hrooms₀ hov₀ hmany hloss origin mesh idx₀ hinj₀ hbody₀ hwidth hharm₀
  -- 2. `A₁.output` (`Z`) unpadded velocity window at `(book last₁).2 2` and `samp`
  have hvelZ : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₁.output a order₂ meshFine ((bookₛ last₁).2 2) τ 2 z :=
    twoTier_zeroMean_stage1_unpadded_velocity (q := q) j β basis site phase wave r m₀ rawRates
      cost₁ hzero hinit hreserve extra₀ fixed₁ growth₁ C_P hgrowth₁ A₁ hcount₁ hfine₁
      cover hrooms₁ hov₁ hmany hloss origin mesh idx₁ hinj₁ hbody₁ hwidth hharm₁
  -- 3. Align `(book last₁).2 0 = (book cost₁).2 0` and `(book last₁).2 1 = (book middle₁).2 1`
  have hprior0 := history_fine_return_prior (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ 0 extra₀
  have hprior1 := history_fine_return_prior (q := q) j β basis site.atlas winₛ r m₀ rawRates middle₁ 1 extra₁
  have hlast0 : (bookₛ last₁).2 0 = (bookₛ cost₁).2 0 :=
    (hprior1.1 0 (by decide)).trans (hprior0.1 0 (by decide))
  have hlast1 : (bookₛ last₁).2 1 = (bookₛ middle₁).2 1 := hprior1.1 1 (by decide)
  have hpriced := twoTier_fourth_zero_tensor_tight_unit_priced (q := q) j β basis site phase wave
    r m₀ rawRates cost₁ extra₀ extra₁ C_P U A₀.output A₁.output hunit
    (fun a z hz => hlast0.symm ▸ hvelU a z hz)
    (fun a z hz => hlast1.symm ▸ hvelY a z hz)
    hvelZ
  exact ⟨hvelY, hvelZ, hpriced.1, hpriced.2.1, hpriced.2.2.1, hpriced.2.2.2⟩

/-- Consume the selected old fourth-order spectrum from its exact left receipts.
The two earlier stages keep their own native meshes, and all three velocity
windows use the same measured fine reference. No right field is required. -/
set_option maxHeartbeats 2200000 in
theorem retained_nonzero_of_left_stage_receipts
    {Cut₀ Cut₁ Cut₂ : Type*} [DecidableEq Cut₀] [Fintype Cut₀] [DecidableEq Cut₁] [Fintype Cut₁]
    [DecidableEq Cut₂] [Fintype Cut₂]
    (cost₁ : NativeGridSeedCosts)
    (hzero : (cost₁.mean 0).loss = 0)
    (hinit : cost₁.primary.loss = cost₁.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (hreserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost₁.mean 1).loss)
    (fixed₀ growth₀ fixed₁ growth₁ C_P : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (U : Weight) :
    let singleCount₀ := historyFineCellRate «ι» n (pricesₛ cost₁).primaryCount
    let src₀ := ((bookₛ cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀
    let extra₀ := (pricesₛ cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let singleCount₁ := historyFineCellRate «ι» n (pricesₛ middle₁).primaryCount
    let src₁ := ((bookₛ middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ growth₁
    let extra₁ := (pricesₛ middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
    let last₁ := historyFineReturnBook middle₁ 1 extra₁
    let K₁p := twoTierCost₁Padded (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let K₂f := twoTierCost₂Final (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    ∀ (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0 Cut₀)
      (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates mid₁p U A₀.output U 1 Cut₁),
      A₁.mean.count = 0 →
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K₁p A₀ →
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates mid₁p A₁ →
      ∀ (cover : MixedPrimaryCover (live) U),
        roomPaletteBound site phase wave A₀.spectrum cover →
        roomPaletteBound site phase wave A₁.spectrum cover →
        (∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) →
        (∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) →
        cover.countRate ≤ cost₁.primaryCount.coefficient →
        (cover.loss : ℝ) ≤ (cost₁.primaryCount.loss : ℝ) * τ →
        ∀ (origin : «ι» → X) (mesh₀ mesh₁ : Pos)
          (idx₀ : Cut₀ → Fin n → ℤ) (idx₁ : Cut₁ → Fin n → ℤ),
          Injective (fun c => (A₀.spectrum.origin c, idx₀ c)) →
          Injective (fun c => (A₁.spectrum.origin c, idx₁ c)) →
          (∀ c, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c)) →
          (∀ c, A₁.spectrum.body c = site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c)) →
          site.exponent = e + 2 * samp.β →
          HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates
            K₁p A₀ origin mesh₀ idx₀ fixed₀ growth₀ →
          HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave r m₀ rawRates
            mid₁p A₁ origin mesh₁ idx₁ fixed₁ growth₁ →
          (∀ a z, z ∈ site.obs a →
            (live).observedVelocityWindow U a order₂ meshFine ((bookₛ cost₁).2 0) τ 0 z) →
          ∀ (G₂ : RegisteredGridSpectrum (live) U A₀.output A₁.output 2 Cut₂)
            (harm : QuarticComponentData n «ι» G₂.count) (p : Fin G₂.count → QuarticModeField n M),
          (∀ a, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
            G₂.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ m₀ a (p a)) →
          quarticModeBill (live) 3 m₀ harm (fun a => (mixedGridLabel G₂.labels a).support.card ≤ 1) →
          roomPaletteBound site phase wave G₂ cover →
          (K₂f.meanMovement 2 : ℝ) ≤ 3 → (K₂f.meanError 2 : ℝ) ≤ 3 →
          ∀ (cap : ℝ),
          (∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1) →
          historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates K₂f ≤ cap →
          ∀ (fraction : Pos),
          site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
            winₛ r m₀ rawRates K₂f fraction →
          (∀ x, (G₂.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) →
          ∀ (mesh₂ : Pos) (idx₂ : Cut₂ → Fin n → ℤ),
          (∀ c, G₂.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh₂ (G₂.origin c) (idx₂ c)) →
          (∀ c, (G₂.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh₂ (G₂.origin c) (idx₂ c)) →
          (mesh₂ : ℝ) ≤ 1 → (meshFine : ℝ) ≤ mesh₂ →
          ((∀ a, (mixedGridLabel G₂.labels a).support.card ≤ 1) ∨
            ∃ geometry : Cut₂ → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a,
              2 ≤ (mixedGridLabel G₂.labels a).support.card →
              let W := mixedGridWord (live) G₂.labels G₂.origin geometry a
              let c := mixedGridCell G₂.labels a
              let maskAt := fun y : X => G₂.partition c (((live).chart (G₂.origin c)).symm y)
              (ratesₛ 2).words j β basis ({W.blank with seed := 1} : MixedIntegerWord Reg «ι» S X n q)
                (site.chart W.source) site.G site.slope site.amplitude order₂ ∧
              W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
              G₂.body c ⊆ W.domain ∧
              (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
              W.exponent = e + 2 * samp.β ∧
              site.amplitude ^ samp.detLoss ≤ (K₂f.buffered.det 2 : ℝ) * W.determinant ∧
              W.samples = G₂.body c) →
          ∃ (data : QuarticComponentData n «ι» G₂.count) (modes : Fin G₂.count → QuarticModeField n M),
            (∀ a, G₂.reads data a) ∧
            (∀ a, data.ModeReady site.chart site.obs site.reference site.σ site.δ m₀ a (modes a)) ∧
            quarticModeBill (live) 3 m₀ data (fun a => (mixedGridLabel G₂.labels a).support.card ≤ 1) ∧
            quarticModeBill (live) 3 m₀ data (fun a => 2 ≤ (mixedGridLabel G₂.labels a).support.card) := by
  intro singleCount₀ src₀ rate₀ extra₀ middle₁ singleCount₁ src₁ rate₁ extra₁ last₁
    K₁p mid₁p samp τ e meshFine K₂f
    A₀ A₁ hcount₁ hfine₀ hfine₁ cover hrooms₀ hrooms₁ hov₀ hov₁ hmany hloss
    origin mesh₀ mesh₁ idx₀ idx₁ hinj₀ hinj₁ hbody₀ hbody₁ hwidth hharm₀ hharm₁ hvelU
    G₂ harm p hsingle hbill hrooms₂ hmove herr cap hGate hQuote fraction small hov₂
    mesh₂ idx₂ hcells hmasks meshSize fitsFine hblanks
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis site.atlas winₛ
    r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hearly := twoTier_padded_preserves_early_stages (q := q) j β basis site.atlas winₛ
    r m₀ rawRates cost₁ extra₀ extra₁ C_P
  -- 1. `A₀.output` (`Y`) velocity window at `(book middle₁).2 1` and `samp` via opaque-book helper
  have hvelY : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₀.output a order₂ meshFine ((bookₛ middle₁).2 1) τ 1 z :=
    stage0_velocity_of_book_match (q := q) j β basis site phase wave r m₀ rawRates
      K₁p cost₁ samp hparEq.1 hearly.2.1 rfl rfl
      (hearly.2.2.2.2.2.2.2.2.1 hzero)
      (hearly.2.2.2.2.2.2.2.2.2.1 hinit)
      (hearly.2.2.2.2.2.2.2.2.2.2 hreserve)
      fixed₀ growth₀ hgrowth₀ hearly.2.2.2.2.2.1
      A₀ hfine₀ cover hrooms₀ hov₀ hmany hloss origin mesh₀ idx₀ hinj₀ hbody₀ hwidth hharm₀
  -- 2. `A₁.output` (`Z`) unpadded velocity window at `(book last₁).2 2` and `samp`
  have hvelZ : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₁.output a order₂ meshFine ((bookₛ last₁).2 2) τ 2 z :=
    twoTier_zeroMean_stage1_unpadded_velocity (q := q) j β basis site phase wave r m₀ rawRates
      cost₁ hzero hinit hreserve extra₀ fixed₁ growth₁ C_P hgrowth₁ A₁ hcount₁ hfine₁
      cover hrooms₁ hov₁ hmany hloss origin mesh₁ idx₁ hinj₁ hbody₁ hwidth hharm₁
  obtain ⟨_,uEq,yEq,_,_,yCoef,yLoss,_,_,_,_,zrCoef,zrLoss⟩ :=
    twoTier_slot1_and_slot2_dominance (q:=q) j β basis site.atlas winₛ r m₀ rawRates
      cost₁ extra₀ extra₁ C_P
  have nn : 0 ≤ τ := add_nonneg samp.beta_pos.le samp.eta_pos.le
  have hU : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂ meshFine
      ((bookₛ K₂f).2 0) τ 0 z := by
    rw [uEq]
    exact hvelU
  have hY : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow A₀.output a order₂ meshFine
      ((bookₛ K₂f).2 1) τ 1 z := by
    intro a z hz
    rw [yEq]
    exact observedVelocityWindow_mono_rate yCoef yLoss nn (hvelY a z hz)
  let zRate := (bookₛ last₁).2 2
  let rRate := (bookₛ (twoTierCost₂ (q:=q) j β basis site.atlas winₛ r m₀ rawRates
    cost₁ extra₀ extra₁ C_P)).2 2
  have hzCoef : zRate.coefficient ≤ ((bookₛ K₂f).2 2).coefficient :=
    (show zRate.coefficient ≤ (zRate.plus rRate).coefficient from le_self_add).trans zrCoef
  have hzLoss : zRate.loss ≤ ((bookₛ K₂f).2 2).loss :=
    (show zRate.loss ≤ (zRate.plus rRate).loss from le_max_left _ _).trans zrLoss
  have hZ : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow A₁.output a order₂ meshFine
      ((bookₛ K₂f).2 2) τ 2 z :=
    fun a z hz => observedVelocityWindow_mono_rate hzCoef hzLoss nn (hvelZ a z hz)
  have same := hparEq.2.2.2.2
  exact history_nonzero_split (q:=q) j β basis site phase wave G₂ r m₀ rawRates K₂f
    hmove herr harm p hsingle hbill cover (Or.inr hrooms₂) hmany
    (by simpa only [same] using hloss) (cap:=cap) (u:=1) le_rfl hGate hQuote
    (by simpa only [same] using hwidth) fraction small hov₂ origin mesh₂ idx₂
    hcells hmasks meshSize (by simpa only [same] using fitsFine)
    (by simpa only [same] using hblanks) (by simpa only [same] using hU)
    (fun _ => by simpa only [same] using hY) (fun _ => by simpa only [same] using hZ)

#print axioms retained_nonzero_of_left_stage_receipts

end TwoTierFourthTensor

/-! ## Section 3: Right-Register Auxiliary Promotion `(P, M_fine)` and Cross-Response `R` -/

section TwoTierAuxAndCross

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)

local notation "X" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Weight" => MixedPhysicalWeight Reg n M
local notation "live" => site.withMaterialPhases phase wave
local notation "winₛ" => (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "ratesₛ" => (fun t : Fin 3 => (rawRates t).buffered)
local notation "cutsₛ" => nativeGridCountRate «ι» n
local notation:max "pricesₛ" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K site.atlas site.window site.closed site.inside r m₀)
local notation:max "bookₛ" K:arg =>
  (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesₛ K) cutsₛ)

/-- All tight-scale arithmetic identities and sharp inequalities at `samp = twoTierSampling`.
In particular:
- `c_scale = √A_tight = (⟨1, L_A⟩ : ForcingSeedRate).value h δ τ 1`,
- `ε₀ + L_A * τ ≤ 1 / 40` whenever `ε₀ ≤ 1 / 80`,
- `√h * |c_scale| ≤ 1`,
- `h * A_tight ≤ h ^ (1 / 2 : ℝ)`, and
- `A_tight = (h ^ (1 / 40 - 2 * L_A * τ)) * h ^ (-(1 / 40 : ℝ)) * δ ^ (-3 : ℝ)`. -/
theorem twoTier_tightScale_bounds
    (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0)
    (hwidth : site.exponent = blockExponent r +
      2 * (twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P).β) :
    let samp := twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let L_A := twoTierTightLoss (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let c_scale := Real.sqrt A_tight
    0 < A_tight ∧
    0 < c_scale ∧
    |c_scale| = (⟨1, L_A⟩ : ForcingSeedRate).value site.amplitude site.δ τ 1 ∧
    |c_scale| ≤ 1 * site.amplitude ^ (-((L_A : ℝ) * τ)) * site.δ ^ (-3 / 2 : ℝ) ∧
    (∀ ε₀ : ℝ, ε₀ ≤ 1 / 80 → ε₀ + (L_A : ℝ) * τ ≤ 1 / 40) ∧
    Real.sqrt site.amplitude * |c_scale| ≤ 1 ∧
    site.amplitude * A_tight ≤ site.amplitude ^ (1 / 2 : ℝ) ∧
    A_tight = site.amplitude ^ (1 / 40 - ((2 * L_A : ℝ≥0) : ℝ) * τ) *
      site.amplitude ^ (-(1 / 40 : ℝ)) * site.δ ^ (-3 : ℝ) := by
  intro samp τ L_A A_tight c_scale
  have hh : 0 < site.amplitude := site.positive
  have h1 : site.amplitude ≤ 1 := site.small
  have hδ : 0 < site.δ := Real.rpow_pos_of_pos hh _
  have hres := twoTier_tightAmplitude_reserves (q := q) j β basis site.atlas winₛ
    r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hApos : 0 < A_tight := mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hh _)
  have hcpos : 0 < c_scale := Real.sqrt_pos.mpr hApos
  have hcsqrt : c_scale = site.amplitude ^ (-(L_A : ℝ) * τ) * site.δ ^ (-3 / 2 : ℝ) := by
    have h := splitFourthTightScale_sqrt hh hδ (L_A : ℝ) (τ := τ)
    dsimp only [c_scale, A_tight]
    rw [h]
    ring
  have hval : |c_scale| = (⟨1, L_A⟩ : ForcingSeedRate).value site.amplitude site.δ τ 1 := by
    rw [abs_of_pos hcpos, hcsqrt]
    unfold ForcingSeedRate.value
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, mul_one]
  have hcvel : |c_scale| ≤ 1 * site.amplitude ^ (-((L_A : ℝ) * τ)) * site.δ ^ (-3 / 2 : ℝ) := by
    rw [abs_of_pos hcpos, hcsqrt, one_mul, neg_mul]
  have h2LA_coe : ((2 * L_A : ℝ≥0) : ℝ) = 2 * (L_A : ℝ) := by push_cast; ring
  have hLA160 : 2 * (L_A : ℝ) * τ ≤ 1 / 160 := by
    have h := hres.1
    rw [h2LA_coe] at h
    exact h
  have hmargin : ∀ ε₀ : ℝ, ε₀ ≤ 1 / 80 → ε₀ + (L_A : ℝ) * τ ≤ 1 / 40 := by
    intro ε₀ hε; linarith
  have heLe : blockExponent r ≤ 1 / 32768 := blockExponent_le r
  have hβLe : 2 * samp.β ≤ blockExponent r / 4096 := samp.fine_width
  have hδEq : site.δ = site.amplitude ^ (blockExponent r + 2 * samp.β) := by
    unfold MixedPhysicalSite.δ; rw [hwidth]
  have hsqrtErr : Real.sqrt site.amplitude * |c_scale| ≤ 1 := by
    rw [abs_of_pos hcpos, hcsqrt, hδEq, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hh.le, ← Real.rpow_add hh, ← Real.rpow_add hh]
    apply Real.rpow_le_one hh.le h1
    linarith [heLe, hβLe, hLA160, blockExponent_pos r]
  have hAerr : site.amplitude * A_tight ≤ site.amplitude ^ (1 / 2 : ℝ) := by
    dsimp only [A_tight]
    rw [hδEq, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
    have h1pow : site.amplitude * site.amplitude ^ ((blockExponent r + 2 * samp.β) * -3 + -2 * (L_A : ℝ) * τ) =
        site.amplitude ^ (1 + ((blockExponent r + 2 * samp.β) * -3 + -2 * (L_A : ℝ) * τ)) := by
      symm
      rw [Real.rpow_add hh, Real.rpow_one]
    rw [h1pow]
    apply Real.rpow_le_rpow_of_exponent_ge hh h1
    linarith [heLe, hβLe, hLA160, blockExponent_pos r]
  have hAsplit : A_tight = site.amplitude ^ (1 / 40 - ((2 * L_A : ℝ≥0) : ℝ) * τ) *
      site.amplitude ^ (-(1 / 40 : ℝ)) * site.δ ^ (-3 : ℝ) := by
    dsimp only [A_tight]
    rw [← Real.rpow_add hh, h2LA_coe]
    have hexp : 1 / 40 - 2 * (L_A : ℝ) * τ + -(1 / 40 : ℝ) = -2 * (L_A : ℝ) * τ := by ring
    rw [hexp, mul_comm]
  exact ⟨hApos, hcpos, hval, hcvel, hmargin, hsqrtErr, hAerr, hAsplit⟩

/-- Promote `P₀`'s stage-0 velocity window (at `⟨C_P, cost₁.primary.loss⟩`) to
`P := scaleMixedWeight P₀ (√A_tight)` at `(book cost₂).2 1` (`prior = 1`) at `twoTierSampling`! -/
theorem twoTier_rescaled_P_velocity
    (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0)
    (hwidth : site.exponent = blockExponent r +
      2 * (twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P).β)
    (P₀ : Weight)
    (hP₀imag : ∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l))
    (N : ℕ) :
    let K₂ := twoTierCost₂ (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let L_A := twoTierTightLoss (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow P₀ a N meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) →
    ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow P a N meshFine ((bookₛ K₂).2 1) τ 1 z := by
  intro K₂ samp τ meshFine L_A A_tight P hvelP₀ a z hz
  have hτnn : 0 ≤ τ := add_nonneg samp.beta_pos.le samp.eta_pos.le
  have hsc := twoTier_tightScale_bounds (q := q) j β basis site r m₀ rawRates cost₁ extra₀ extra₁ C_P hwidth
  have hdom := twoTier_slot1_and_slot2_dominance (q := q) j β basis site.atlas winₛ
    r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let pRate : ForcingSeedRate := ⟨C_P, twoTierAuxPrimaryLoss (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁⟩
  have hrateEq : (⟨C_P, cost₁.primary.loss⟩ : ForcingSeedRate).times ⟨1, L_A⟩ = pRate := by
    unfold ForcingSeedRate.times
    simp [pRate, twoTierAuxPrimaryLoss, L_A]
  have h := observedVelocityWindow_scale_promote (live) P₀ hP₀imag a N meshFine
    ⟨C_P, cost₁.primary.loss⟩ ⟨1, L_A⟩ τ (Real.sqrt A_tight) z (le_of_eq hsc.2.2.1) (hvelP₀ a z hz)
  rw [hrateEq] at h
  exact observedVelocityWindow_mono_rate hdom.2.2.2.2.2.2.2.1 hdom.2.2.2.2.2.2.2.2.1 hτnn h

/-- Promote `P₀`'s stage-0 velocity window (at `⟨C_P, cost₁.primary.loss⟩`) to:
- `P := scaleMixedWeight P₀ (√A_tight)` at `(book cost₂).2 1` (`prior = 1`), and
- `Y + P := appendMixedWeight Y P` at `(book cost₂Final).2 1` (`prior = 1`),
ALL at the unified `twoTierSampling`! -/
theorem twoTier_rescaled_P_and_YP_velocity
    (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0)
    (hwidth : site.exponent = blockExponent r +
      2 * (twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P).β)
    (Y P₀ : Weight)
    (hP₀mean : P₀.weight.mean = 0)
    (hP₀imag : ∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l))
    (N : ℕ) :
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let K₂ := twoTierCost₂ (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let L_A := twoTierTightLoss (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow Y a N meshFine ((bookₛ middle₁).2 1) τ 1 z) →
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow P₀ a N meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) →
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow P a N meshFine ((bookₛ K₂).2 1) τ 1 z) ∧
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow (appendMixedWeight Y P) a N meshFine ((bookₛ K₂f).2 1) τ 1 z) := by
  intro middle₁ K₂ K₂f samp τ meshFine L_A A_tight P hvelY hvelP₀
  have hτnn : 0 ≤ τ := add_nonneg samp.beta_pos.le samp.eta_pos.le
  have hsc := twoTier_tightScale_bounds (q := q) j β basis site r m₀ rawRates cost₁ extra₀ extra₁ C_P hwidth
  have hdom := twoTier_slot1_and_slot2_dominance (q := q) j β basis site.atlas winₛ
    r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let pRate : ForcingSeedRate := ⟨C_P, twoTierAuxPrimaryLoss (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁⟩
  have hrateEq : (⟨C_P, cost₁.primary.loss⟩ : ForcingSeedRate).times ⟨1, L_A⟩ = pRate := by
    unfold ForcingSeedRate.times
    simp [pRate, twoTierAuxPrimaryLoss, L_A]
  have hvelP_raw : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow P a N meshFine pRate τ 1 z := by
    intro a z hz
    have h := observedVelocityWindow_scale_promote (live) P₀ hP₀imag a N meshFine
      ⟨C_P, cost₁.primary.loss⟩ ⟨1, L_A⟩ τ (Real.sqrt A_tight) z (le_of_eq hsc.2.2.1) (hvelP₀ a z hz)
    rwa [hrateEq] at h
  have hvelP : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow P a N meshFine ((bookₛ K₂).2 1) τ 1 z := by
    intro a z hz
    exact observedVelocityWindow_mono_rate hdom.2.2.2.2.2.2.2.1 hdom.2.2.2.2.2.2.2.2.1 hτnn
      (hvelP_raw a z hz)
  have hvelYP : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow (appendMixedWeight Y P) a N meshFine ((bookₛ K₂f).2 1) τ 1 z := by
    intro a z hz
    have hPmean : P.weight.mean = 0 := scaleMixedWeight_mean_zero P₀ (Real.sqrt A_tight) hP₀mean
    have happ := observedVelocityWindow_append (live) Y P hPmean a N meshFine
      ((bookₛ middle₁).2 1) pRate hτnn 1 z (hvelY a z hz) (hvelP_raw a z hz)
    have hK2 := observedVelocityWindow_mono_rate hdom.2.2.2.1 hdom.2.2.2.2.1 hτnn happ
    rw [hdom.2.2.1]
    exact hK2
  exact ⟨hvelP, hvelYP⟩

/-- Promote an auxiliary stage-0 `MaterialGridMeanData` `M₀` solving `A_tight⁻¹ • E_40` directly
to `MaterialGridMeanData ... cost₂Final U (Y + P) (Z + R) 2` at `twoTierSampling`, preserving
`cost₂Final.meanMovement 2 = cost₁.meanMovement 2 = 3` and `cost₂Final.meanError 2 = cost₁.meanError 2 = 3`
for ARBITRARY pre-state `(C_M, rawCost₀)`! -/
def twoTier_stage2_meanData_of_aux
    (cost₁ rawCost₀ : NativeGridSeedCosts) (extra₀ extra₁ C_P C_M : ℝ≥0)
    (hmove3 : (3 : ℝ) ≤ (cost₁.meanMovement 2 : ℝ))
    (herr3 : (3 : ℝ) ≤ (cost₁.meanError 2 : ℝ))
    (hwidth : site.exponent = blockExponent r +
      2 * (twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P).β)
    (U Y P₀ Z R V₀ Z₀ : Weight)
    (hU : Neon2TwoScale.HasOnlyLeftLabels U) (hY : Neon2TwoScale.HasOnlyLeftLabels Y)
    (hP₀ : Neon2TwoScale.HasSomeRightLabel P₀) (hP₀mean : P₀.weight.mean = 0)
    (hP₀imag : ∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l))
    (hR : Neon2TwoScale.HasSomeRightLabel R) (hRmean : R.weight.mean = 0)
    (hCMcap : (C_M : ℝ) * site.amplitude ^ (1 / 40 -
      ((2 * twoTierTightLoss (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ : ℝ≥0) : ℝ) *
      ((twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P).β +
       (twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P).η)) ≤ 3)
    (hE0cap : (rawCost₀.meanError 0 : ℝ) * site.amplitude ^ (1 / 2 : ℝ) ≤ 3)
    (mean₀ : MaterialGridMeanData (q := q) j β basis
      ({ site with demand := (smulSymTensor
          (site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 *
            (twoTierTightLoss (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ : ℝ) *
            ((twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P).β +
             (twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P).η)))⁻¹
          (mixedFourthZeroTensor (live) U Y Z)) })
      phase wave r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0)
    (hval₀ : ∀ a z, z ∈ (live).obs a →
      site.amplitude * mean₀.value a z ≤ (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) :
    let K₂f := twoTierCost₂Final (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let L_A := twoTierTightLoss (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * (samp.β + samp.η))
    MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K₂f
      U (appendMixedWeight Y (scaleMixedWeight P₀ (Real.sqrt A_tight))) (appendMixedWeight Z R) 2 := by
  let K₂f := twoTierCost₂Final (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let samp := twoTierSampling (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let τ := samp.β + samp.η
  let L_A := twoTierTightLoss (q := q) j β basis site.atlas winₛ r m₀ rawRates cost₁
  let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
  have hsc := twoTier_tightScale_bounds (q := q) j β basis site r m₀ rawRates cost₁ extra₀ extra₁ C_P hwidth
  have hK2fMove : (3 : ℝ) ≤ (K₂f.meanMovement 2 : ℝ) := hmove3
  have hK2fErr : (3 : ℝ) ≤ (K₂f.meanError 2 : ℝ) := herr3
  exact materialGridMeanData_stage2_of_aux_stage0_data (q := q) j β basis site phase wave
    r m₀ rawRates K₂f rawCost₀ U Y P₀ Z R V₀ Z₀ hU hY hP₀ hP₀mean hP₀imag hR hRmean
    (A₀ := A_tight)
    (B_A := site.amplitude ^ (1 / 40 - ((2 * L_A : ℝ≥0) : ℝ) * τ))
    (loss_A := 1 / 40)
    (B_err := site.amplitude ^ (1 / 2 : ℝ))
    (C₀ := (C_M : ℝ)) (ε_m := 0)
    hsc.1 (Real.rpow_nonneg site.positive.le _) C_M.property
    (le_of_eq hsc.2.2.2.2.2.2.2) hsc.2.2.2.2.2.2.1 (by norm_num)
    (by rw [mul_comm]; exact hCMcap.trans hK2fMove)
    (by rw [mul_comm]; exact hE0cap.trans hK2fErr)
    mean₀ hval₀

end TwoTierAuxAndCross

/-! ## Section 4: Unified Pre-State Entry Limit, Stage-2 `U_4`, and End-to-End `PhysicalQuarticPacketSolve` -/

section UnifiedEntryAndPacketClosure

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "X" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- **ONE SINGLE pre-state entry limit** for the entire two-scale fourth-order scheme
`(cost₁Padded, middle₁Padded, last₁Padded, cost₂, cost₂Final)` at `twoTierSampling`,
simultaneously funding:
- all 5 `pricedGridAmplitudeCap` bounds + unified `historyFineWeightQuote` contraction,
- the tight fourth-order unit contraction `(fourthRate.coefficient : ℝ) * h ^ τ ≤ 1`,
- the Stage-2 `M_fine` movement contraction `(C_M : ℝ) * h ^ (1 / 40 - 2 * L_A * τ) ≤ 3`,
- the Stage-2 `M_fine` error contraction `(E₀ : ℝ) * h ^ (1 / 2 : ℝ) ≤ 3`, AND
- `history_mixed_mesh` sizing at `twoTierSampling` for BOTH the full 3-stage kernel family
  `kernels` AND the cross-stage single kernel `(fun _ => kernels 1)`! -/
theorem exists_twoTier_full_entry_limit
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0)
    (fraction : Pos) (C_M E₀ : ℝ≥0) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ
        (K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀) cutsₛ
    let K₁p := twoTierCost₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let last₁p := twoTierLast₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂ := twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let L_A := twoTierTightLoss (q := q) j β basis atlas win r m₀ rawRates cost₁
    let last₁ := historyFineReturnBook (historyFineReturnBook cost₁ 0 extra₀) 1 extra₁
    let fourthRate := quarticGramSeedRate (quarticFeedbackSourceOrder m₀ depthₛ 2)
      ((bookOf last₁).2 0) ((bookOf last₁).2 1) ((bookOf last₁).2 2) 2
    let amount := historyFineWeightQuote (q := q) j β basis atlas win r m₀ rawRates
    let entry := fun K => pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis atlas win r m₀ rawRates K fraction
    let cap := max 1 (max (amount K₁p) (max (amount mid₁p) (max (amount last₁p) (max (amount K₂) (amount K₂f)))))
    ∃ limit : Pos,
      (limit : ℝ) ≤ entry K₁p ∧ (limit : ℝ) ≤ entry mid₁p ∧ (limit : ℝ) ≤ entry last₁p ∧
      (limit : ℝ) ≤ entry K₂ ∧ (limit : ℝ) ≤ entry K₂f ∧
      amount K₁p ≤ cap ∧ amount mid₁p ≤ cap ∧ amount last₁p ≤ cap ∧
      amount K₂ ≤ cap ∧ amount K₂f ≤ cap ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * h ^ gain ≤ 1) ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        (fourthRate.coefficient : ℝ) * h ^ τ ≤ 1) ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        (C_M : ℝ) * h ^ (1 / 40 - ((2 * L_A : ℝ≥0) : ℝ) * τ) ≤ 3) ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        (E₀ : ℝ) * h ^ (1 / 2 : ℝ) ≤ 3) ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        ∀ mesh : Pos, (mesh : ℝ) = Real.sqrt (h ^ blockExponent r) →
          (mesh : ℝ) ≤ 1 ∧
          2 * materialGridRadius n mesh ≤ atlas.radius ∧
          (∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r + 2 * samp.β →
            Real.sqrt (h ^ x) ≤ (mesh : ℝ)) ∧
          (∀ Δ : ℝ, h ^ samp.detLoss ≤ (commonMaterialDeterminantPrice cost₁.determinant : ℝ) * Δ →
            materialGridRadius n mesh ≤
              (commonMaterialSpectralFraction
                (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ) ∧
          (∀ Δ : ℝ, h ^ samp.detLoss ≤ (commonMaterialDeterminantPrice cost₁.determinant : ℝ) * Δ →
            materialGridRadius n mesh ≤
              (commonMaterialSpectralFraction
                (fun _ : Fin 3 => (kernels 1).spectralFraction j β basis (rawRates 1)) : ℝ) * Δ)) := by
  intro depthₛ ratesₛ cutsₛ bookOf K₁p mid₁p last₁p K₂ K₂f samp τ L_A last₁ fourthRate amount entry cap
  obtain ⟨limCap, hE1, hE2, hE3, hE4, hE5, hA1, hA2, hA3, hA4, hA5, hGate, hFourth, hCM⟩ :=
    exists_twoTier_unified_cap (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P fraction C_M
  let charge : Pos := commonMaterialDeterminantPrice cost₁.determinant
  let fracAll : Pos := commonMaterialSpectralFraction
    (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k))
  let fracCross : Pos := commonMaterialSpectralFraction
    (fun _ : Fin 3 => (kernels 1).spectralFraction j β basis (rawRates 1))
  obtain ⟨limM1, hM1⟩ := history_mixed_mesh samp ⟨atlas.radius, atlas.radius_pos⟩ fracAll charge
  obtain ⟨limM2, hM2⟩ := history_mixed_mesh samp ⟨atlas.radius, atlas.radius_pos⟩ fracCross charge
  let B_E : ℝ := max 1 (E₀ : ℝ)
  have hBE : 0 < B_E := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let capE : ℝ := (3 / B_E) ^ (2 : ℝ)
  have hcapE : 0 < capE := Real.rpow_pos_of_pos (div_pos (by norm_num) hBE) _
  let lim : Pos := ⟨min (min (limCap : ℝ) capE) (min (limM1 : ℝ) (limM2 : ℝ)),
    lt_min (lt_min limCap.property hcapE) (lt_min limM1.property limM2.property)⟩
  have hleCap : (lim : ℝ) ≤ (limCap : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
  have hleE : (lim : ℝ) ≤ capE := (min_le_left _ _).trans (min_le_right _ _)
  have hleM1 : (lim : ℝ) ≤ (limM1 : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hleM2 : (lim : ℝ) ≤ (limM2 : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨lim, hleCap.trans hE1, hleCap.trans hE2, hleCap.trans hE3, hleCap.trans hE4, hleCap.trans hE5,
    hA1, hA2, hA3, hA4, hA5,
    fun h hp hle => hGate h hp (hle.trans hleCap),
    fun h hp hle => hFourth h hp (hle.trans hleCap),
    fun h hp hle => hCM h hp (hle.trans hleCap),
    ?_, ?_⟩
  · intro h hp hle
    have hpow : h ^ (1 / 2 : ℝ) ≤ 3 / B_E := by
      have hb := Real.rpow_le_rpow hp.le (hle.trans hleE) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      dsimp only [capE] at hb
      rw [← Real.rpow_mul (div_pos (by norm_num) hBE).le,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hb
      exact hb
    calc
      (E₀ : ℝ) * h ^ (1 / 2 : ℝ) ≤ B_E * h ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)
      _ ≤ B_E * (3 / B_E) := mul_le_mul_of_nonneg_left hpow hBE.le
      _ = 3 := by field_simp [hBE.ne']
  · intro h hp hle mesh hmesh
    have r1 := hM1 h hp (hle.trans hleM1) mesh hmesh
    have r2 := hM2 h hp (hle.trans hleM2) mesh hmesh
    exact ⟨r1.1, r1.2.1, r1.2.2.1, r1.2.2.2, r2.2.2.2⟩

/-- Helper converting a `RegisteredSplitStage` at order `m₀ ≥ m_exit` directly into pointwise
`QuarticWeightPrices` at order `m_exit` with price `(5, 5)`. -/
private theorem quarticWeightPrices_of_registeredSplitStage
    {Cut : Type*} [Fintype Cut]
    {site : MixedPhysicalSite Reg «ι» n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {r m₀ m_exit : ℕ} (hm : m_exit ≤ m₀)
    {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U V Z : Weight} {i : Fin 3}
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut) :
    ∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices i.succ
        (mixedLowerForcing site.demand U.weight V.weight Z.weight i)
        A.output.weight site.reference (site.chart a) z m_exit
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5) := by
  obtain ⟨W, hW, hprice⟩ := QuarticComponentSolve.exists_weight A.solve
  have hWeq : W = A.output.weight := hW
  subst hWeq
  intro a z hz
  exact ⟨(hprice a z hz).some.lower_order hm⟩

set_option linter.constructorNameAsVariable false in
/-- Opaque-spectrum helper constructing stage-2 mixed-blank geometry from the pointwise
`MaterialGridCarrierSource` oracle without unfolding `twoScaleStage2Spectrum`. -/
private lemma stage2_blanks_of_carrier_opaque
    {Cut : Type*} [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r : ℕ) (rawRates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (stable2 : MaterialGridKernelCosts.rates basis (rawRates 2) = rawRates 2)
    (cost : NativeGridSeedCosts) (par : PhysicalFeedbackParameters n r) (N : ℕ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    {U V Z : Weight}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)
    (hcells : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hmasks : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hcollar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (hdetRadius : ∀ Δ : ℝ,
      site.amplitude ^ par.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant : ℝ) * Δ →
      materialGridRadius n mesh ≤
        (commonMaterialSpectralFraction
          (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdetCharge : 2 * fee ≤ (cost.det 2 : ℝ))
    {high : ℕ} (hOrder : N ≤ high)
    (hcarrier : ∀ c : Cut,
      let z := nativeGridCenter (origin (G.origin c)) mesh (idx c)
      closedBall z (materialGridRadius n mesh) ⊆ site.obs (G.origin c) →
      ∀ l ∈ G.labels c, 2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases phase wave)
        j β basis (rawRates 2) (kernels 2) high (G.origin c) l z
        (materialGridRadius n mesh) (blockExponent r + 2 * par.β)
        (materialCenterReserve site.amplitude par.detLoss fee))) :
    let live := site.withMaterialPhases phase wave
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
    ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
      let W := mixedGridWord live G.labels G.origin geometry a
      let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
        ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
      (rawRates 2).buffered.words j β basis ({W.blank with seed := 1})
        (site.chart W.source) site.G site.slope site.amplitude N ∧
      W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
      G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
      (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
      W.exponent = blockExponent r + 2 * par.β ∧
      site.amplitude ^ par.detLoss ≤ (cost.buffered.det 2 : ℝ) * W.determinant ∧
      W.samples = G.body (mixedGridCell G.labels a) := by
  intro live keep
  have hwords := history_fine_words (q := q) G j β basis
    rawRates kernels cost par origin mesh idx hcells hmasks
    hcarry hcollar hdetRadius hOrder
  have hres := materialCenterReserve_spec site.positive site.small
    (show 0 ≤ par.detLoss from add_nonneg par.eta_pos.le
      (mul_nonneg (by positivity) par.beta_pos.le)) hfee
  have hfloor : site.amplitude ^ par.detLoss ≤
      (cost.det 2 : ℝ) * materialCenterReserve site.amplitude par.detLoss fee :=
    hres.2.2.1.le.trans (mul_le_mul_of_nonneg_right hdetCharge hres.1.le)
  have hraw := hwords (by
    intro a ha hseen
    have hsel : mixedGridLabel G.labels a ∈ G.labels (mixedGridCell G.labels a) :=
      (mixedGridIndex G.labels a).2.property
    refine ⟨materialCenterReserve site.amplitude par.detLoss fee, hres.2.1, hfloor, ?_⟩
    exact hcarrier (mixedGridCell G.labels a) hseen (mixedGridLabel G.labels a) hsel ha)
  rcases hraw with hpure | ⟨shape, hshape⟩
  · exact Or.inl hpure
  · refine Or.inr ⟨shape, fun a ha => ?_⟩
    have hrow := hshape a ha
    refine ⟨?_, hrow.2⟩
    have h1 := hrow.1
    rw [stable2] at h1
    exact h1

/-- A bound on h bought before installation, not at a realized cell. -/
private theorem retained_aperture_power_le {h a p : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hp : 0 < p) (small : h ≤ a ^ p⁻¹) :
    h ^ p ≤ a := by
  have power := Real.rpow_le_rpow hh.le small hp.le
  rwa [← Real.rpow_mul ha.le, inv_mul_cancel₀ hp.ne', Real.rpow_one] at power

/-- The actual old mesh can be widened while retaining the original spectral
reference and determinant floor. Both coefficient margins use the same
physical sampling denominator and the bought pre-state K. -/
theorem retained_aperture_mesh_of_calibrated_sampling (n r B : ℕ)
    (K : ℝ) (hK : 0 ≤ K) (paidB : (B:ℝ) + 1 ≤ K)
    (paidWords : 12*(n:ℝ)+1+4*(n:ℝ)*(B:ℝ) ≤ K)
    (radius rate share : Pos) :
    let par := physicalSamplingParameters n r K hK
    let γ := ((B:ℝ)+1)*par.β
    128*γ ≤ par.η ∧
    128*(12*(n:ℝ)+1+4*(n:ℝ)*(B:ℝ))*par.β ≤ par.η ∧
    ∃ gate : Pos, (gate:ℝ) ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ (gate:ℝ) →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ γ →
      ∀ b : Pos, (b:ℝ) = Real.sqrt (h^blockExponent r) / h^ρ →
      (b:ℝ) ≤ 1 ∧ 2*materialGridRadius n b ≤ (radius:ℝ) ∧
      Real.sqrt (h^(blockExponent r+2*par.β)) ≤ (b:ℝ) ∧
      ∀ Δ : ℝ, h^par.detLoss ≤ (rate:ℝ)*Δ →
        materialGridRadius n b ≤ (share:ℝ)*Δ := by
  intro par γ
  have buy (x : ℝ) (xx : 0 ≤ x) (xK : x ≤ K) : 128*x*par.β ≤ par.η := by
    rw [show par.η = feedbackSamplingDenominator n K*par.β from
      physicalSamplingParameters_balance n r K hK]
    apply mul_le_mul_of_nonneg_right _ par.beta_pos.le
    unfold feedbackSamplingDenominator
    have xOne : x ≤ 1+K := xK.trans (le_add_of_nonneg_left zero_le_one)
    exact mul_le_mul (by linarith only [Nat.cast_nonneg (α:=ℝ) n]) xOne xx (by positivity)
  have pitch : 128*γ ≤ par.η := by
    dsimp only [γ]
    rw [← mul_assoc]
    exact buy _ (by positivity) paidB
  have full := buy (12*(n:ℝ)+1+4*(n:ℝ)*(B:ℝ)) (by positivity) paidWords
  have etaCap : par.η ≤ blockExponent r/8192 := (feedbackSamplingEta_spec n r hK).2.1
  have gammaCap : γ ≤ blockExponent r/8192 := by
    have nn : 0 ≤ γ := mul_nonneg (by positivity) par.beta_pos.le
    linarith only [pitch,etaCap,nn]
  have lossCap : par.detLoss ≤ ((32 / 10000:ℝ) * blockExponent r)/4 :=
    par.determinant_loss
  have lossNN : 0 ≤ par.detLoss := add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le)
  let p := blockExponent r/2-γ
  let gap := p-par.detLoss
  have gapPos : 0 < gap := by
    dsimp only [gap,p]
    linarith only [gammaCap,lossCap,blockExponent_pos r]
  have pPos : 0 < p := by dsimp only [gap] at gapPos; linarith only [gapPos,lossNN]
  let D := Real.sqrt (n:ℝ)+1
  have Dpos : 0 < D := by dsimp only [D]; positivity
  let collar := (radius:ℝ)/(2*D)
  let release := (share:ℝ)/(D*(rate:ℝ))
  have dp : 0 < 2*D := mul_pos (by norm_num) Dpos
  have rp : 0 < D*(rate:ℝ) := mul_pos Dpos rate.property
  have cp : 0 < collar := div_pos radius.property dp
  have fp : 0 < release := div_pos share.property rp
  let t : Pos := ⟨min 1 (min (collar^p⁻¹) (release^gap⁻¹)),
    lt_min one_pos (lt_min (Real.rpow_pos_of_pos cp _) (Real.rpow_pos_of_pos fp _))⟩
  refine ⟨pitch,full,t,min_le_left _ _,?_⟩
  intro h hp entry ρ nnρ leρ b same
  have small : h ≤ 1 := entry.trans (min_le_left _ _)
  have paidCollar := retained_aperture_power_le hp cp pPos
    (entry.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have paidRelease := retained_aperture_power_le hp fp gapPos
    (entry.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have beq : (b:ℝ) = h^(blockExponent r/2-ρ) := by
    rw [same,Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,←Real.rpow_sub hp]
    congr 1 <;> ring
  have upper : (b:ℝ) ≤ h^p := by
    rw [beq]
    exact Real.rpow_le_rpow_of_exponent_ge hp small (sub_le_sub_left leρ _)
  have upRadius : materialGridRadius n b ≤ D*h^p := mul_le_mul_of_nonneg_left upper Dpos.le
  have inCollar : 2*materialGridRadius n b ≤ (radius:ℝ) := by
    change 2*(D*(b:ℝ)) ≤ _
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (upper.trans paidCollar) dp.le).trans_eq
      (by dsimp only [collar]; field_simp [Dpos.ne'] <;> ring)
  have fine : Real.sqrt (h^(blockExponent r+2*par.β)) ≤ (b:ℝ) := by
    rw [beq,Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [nnρ,par.beta_pos])
  refine ⟨upper.trans (Real.rpow_le_one hp.le small pPos.le),inCollar,fine,?_⟩
  intro Δ hΔ
  have split : h^p = h^gap*h^par.detLoss := by
    rw [← Real.rpow_add hp]
    congr 1
    dsimp only [gap]
    ring
  have noLoss : D*(rate:ℝ)*h^gap ≤ (share:ℝ) :=
    (mul_le_mul_of_nonneg_left paidRelease rp.le).trans_eq (by dsimp only [release]; field_simp [rp.ne'] <;> ring)
  apply (mul_le_mul_right₀ rate.property).mp
  calc
    materialGridRadius n b*(rate:ℝ) ≤ (D*h^p)*(rate:ℝ) :=
      mul_le_mul_of_nonneg_right upRadius rate.property.le
    _ = (D*(rate:ℝ)*h^gap)*h^par.detLoss := by rw [split]; ring
    _ ≤ (share:ℝ)*h^par.detLoss := mul_le_mul_of_nonneg_right noLoss (Real.rpow_nonneg hp.le _)
    _ ≤ (share:ℝ)*((rate:ℝ)*Δ) := mul_le_mul_of_nonneg_left hΔ share.property.le
    _ = ((share:ℝ)*Δ)*(rate:ℝ) := by ring

/-- Use the same installed inverse rates and exact selected word on the actual
wide old mesh. Geometry is bought before the physical state; no carrier or pair
test is inferred from the amplitude threshold. -/
set_option maxHeartbeats 2200000 in
theorem retained_stage2_blanks_on_calibrated_mesh
    (atlas : BufferedScalarAtlas «ι» n M) (r B : ℕ)
    (K : ℝ) (hK : 0 ≤ K) (paidB : (B:ℝ)+1 ≤ K)
    (paidWords : 12*(n:ℝ)+1+4*(n:ℝ)*(B:ℝ) ≤ K)
    (rawRates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (stable2 : MaterialGridKernelCosts.rates basis (rawRates 2) = rawRates 2)
    (cost : NativeGridSeedCosts) (N : ℕ) :
    let par := physicalSamplingParameters n r K hK
    ∃ gate : Pos, (gate:ℝ) ≤ 1 ∧
    ∀ (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ),
      site.atlas = atlas → site.amplitude ≤ (gate:ℝ) →
    ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ ((B:ℝ)+1)*par.β →
    ∀ {Cut : Type*} [Fintype Cut],
    ∀ (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ),
      (mesh:ℝ) = Real.sqrt (site.amplitude^blockExponent r) / site.amplitude^ρ →
    ∀ {U V Z : Weight}
        (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)
        (hcells : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
        (hmasks : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
        (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
        {fee : ℝ} (hfee : 1 ≤ fee) (hdetCharge : 2 * fee ≤ (cost.det 2 : ℝ))
        {high : ℕ} (hOrder : N ≤ high)
        (hcarrier : ∀ c : Cut,
          let z := nativeGridCenter (origin (G.origin c)) mesh (idx c)
          closedBall z (materialGridRadius n mesh) ⊆ site.obs (G.origin c) →
          ∀ l ∈ G.labels c, 2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases phase wave)
            j β basis (rawRates 2) (kernels 2) high (G.origin c) l z
            (materialGridRadius n mesh) (blockExponent r + 2 * par.β)
            (materialCenterReserve site.amplitude par.detLoss fee))),
    (mesh:ℝ) ≤ 1 ∧ Real.sqrt (site.amplitude^(blockExponent r+2*par.β)) ≤ (mesh:ℝ) ∧
    (let live := site.withMaterialPhases phase wave
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
    ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
      let W := mixedGridWord live G.labels G.origin geometry a
      let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
        ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
      (rawRates 2).buffered.words j β basis ({W.blank with seed := 1})
        (site.chart W.source) site.G site.slope site.amplitude N ∧
      W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
      G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
      (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
      W.exponent = blockExponent r + 2 * par.β ∧
      site.amplitude ^ par.detLoss ≤ (cost.buffered.det 2 : ℝ) * W.determinant ∧
      W.samples = G.body (mixedGridCell G.labels a)) := by
  intro par
  obtain ⟨_,_,gate,unit,bought⟩ :=
    retained_aperture_mesh_of_calibrated_sampling n r B K hK paidB paidWords
      ⟨atlas.radius,atlas.radius_pos⟩ (commonMaterialDeterminantPrice cost.determinant)
      (commonMaterialSpectralFraction
        (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)))
  refine ⟨gate,unit,?_⟩
  intro site phase wave same early ρ nn wide Cut _ origin mesh idx meshEq U V Z G
    cells masks carry fee one charges high order carrier
  obtain ⟨size,collar,fits,spectral⟩ := bought site.amplitude site.positive early ρ nn wide mesh meshEq
  have inCollar : 2 * materialGridRadius n mesh ≤ site.atlas.radius := by
    rw [same]
    exact collar
  exact ⟨size,fits,stage2_blanks_of_carrier_opaque (q:=q) j β basis site phase wave r rawRates
    kernels stable2 cost par N origin mesh idx G cells masks carry inCollar spectral one charges order carrier⟩

#print axioms retained_aperture_mesh_of_calibrated_sampling
#print axioms retained_stage2_blanks_on_calibrated_mesh

set_option linter.constructorNameAsVariable false in
/-- Opaque-book wrapper around `history_complete_split` at `i = 2`, eliminating `samp` via
`subst hparEq` so `isDefEq` never unfolds `twoTierCost₂Final` / `twoTierSampling`. -/
private theorem stage2_complete_split_of_par_eq
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    {U V Z : Weight}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)
    (mean₂ : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K_actual U V Z 2)
    (hmove : (K_actual.meanMovement 2 : ℝ) ≤ 3) (herr : (K_actual.meanError 2 : ℝ) ≤ 3)
    (harm₂ : QuarticComponentData n «ι» G.count) (pm₂ : Fin G.count → QuarticModeField n M)
    (hsingle : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm₂ a ∧ harm₂.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 2) a (pm₂ a))
    (hone : quarticModeBill (site.withMaterialPhases phase wave) 3
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 2) harm₂
      (fun a => (mixedGridLabel G.labels a).support.card ≤ 1))
    (coverXP : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hrooms : roomPaletteBound site phase wave G coverXP)
    (hmany : coverXP.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (coverXP.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hQuote : historyFineWeightQuote (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual fraction)
    (hoverlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (hcells : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hmasks : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hmeshSize : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (mesh : ℝ))
    (hblanks :
      let live := site.withMaterialPhases phase wave
      let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
      (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord live G.labels G.origin geometry a
        let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
          ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
        (rawRates 2).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n r) 2) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (K_actual.buffered.det 2 : ℝ) * W.determinant ∧
        W.samples = G.body (mixedGridCell G.labels a)) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ
      (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀) cutsₛ
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := samp.β + samp.η
    let live := site.withMaterialPhases phase wave
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₂ meshFine (book.2 0) τ 0 z) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow V a order₂ meshFine (book.2 1) τ 1 z) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow Z a order₂ meshFine (book.2 2) τ 2 z) →
    Nonempty (RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U V Z 2 Cut) := by
  subst hparEq
  intro depthₛ order₂ ratesₛ cutsₛ book meshFine τ live hvelU hvelV hvelZ
  obtain ⟨A_U4, _⟩ :=
    history_complete_split (q := q) j β basis site phase wave G r m₀ rawRates K_actual
      mean₂ hmove herr harm₂ pm₂ hsingle hone coverXP (Or.inr hrooms)
      hmany hloss (cap := cap) (u := 1) le_rfl hGate hQuote hwidth fraction hsmall
      hoverlap origin mesh idx hcells hmasks hmeshSize hfitsFine hblanks
      hvelU (fun _ => hvelV) (fun _ => hvelZ)
  exact ⟨A_U4⟩

set_option linter.constructorNameAsVariable false in
/-- **MASTER END-TO-END REAL-DOWNSTREAM-CALLER CLOSURE**:
Connects the unified two-tier pre-state budget (`twoTierSampling`, `exists_twoTier_full_entry_limit`)
and the same-state tight fourth-order estimate (`A_tight = δ^(-3) * h^(-2 * L_A * τ)`) directly into
**`CriticalEmbedding.Endpoint.PhysicalQuarticPacketSolve`** inside the standard `16`-book!

Every single stage (`X`, `A_Y` on `K₁p`, `A_Z` on `mid₁p`, unit fourth-order tensor `± A_tight⁻¹ • E_40`,
right-register `(P₀, M₀) → (P, M_fine)`, cross-response `A_R` on `K₂`, stage-2 `A_{U_4}` on `K₂f`)
executes at the **ONE identical reached state `(r, p)`** and the **ONE identical sampling parameter
`samp = twoTierSampling`**! -/
theorem physicalQuarticPacketSolve_of_twoTier_unified_closure
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (centers : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Target) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r m₀ : ℕ)
    (hm : (B.block (r + 1)).grade ≤ m₀)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A Reg)
    (hcarry : ∀ a, tsupport (A.part a) ⊆ windows.geometry.window a)
    (hbook16 : 4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice)
    (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable1 : MaterialGridKernelCosts.rates basis (rawRates 1) = rawRates 1)
    (hstable2 : MaterialGridKernelCosts.rates basis (rawRates 2) = rawRates 2)
    (cost₁ rawCost₀ : NativeGridSeedCosts)
    (hzero : (cost₁.mean 0).loss = 0)
    (hinit : cost₁.primary.loss = cost₁.primaryCount.loss +
      ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0))
    (hreserve : ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (cost₁.mean 1).loss)
    (hmove1 : (cost₁.meanMovement 1 : ℝ) ≤ 3) (herr1 : (cost₁.meanError 1 : ℝ) ≤ 3)
    (hmove2 : (cost₁.meanMovement 2 : ℝ) = 3) (herr2 : (cost₁.meanError 2 : ℝ) = 3)
    (fixed₀ growth₀ fixed₁ growth₁ C_P C_M : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0))
    (fraction : Pos) {fee : ℝ} (hfee : 1 ≤ fee)
    (hdet1 : 2 * fee ≤ (cost₁.det 1 : ℝ)) (hdet2 : 2 * fee ≤ (cost₁.det 2 : ℝ))
    (phase : Reg → M → ℝ) (wave : Reg → ℝ) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let win := windows.geometry
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices A win.window win.closed win.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let singleCount₀ := historyFineCellRate «ι» n (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀
    let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let singleCount₁ := historyFineCellRate «ι» n (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ growth₁
    let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂ := twoTierCost₂ (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let fine := e + 2 * samp.β
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r samp p windows
    let live := site.withMaterialPhases phase wave
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let L_A := twoTierTightLoss (q := q) j β basis A win r m₀ rawRates cost₁
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let limit : Pos := (exists_twoTier_full_entry_limit (q := q) j β basis A win r m₀ rawRates
      kernels cost₁ extra₀ extra₁ C_P fraction C_M (rawCost₀.meanError 0)).choose
    p.amplitude ≤ (limit : ℝ) →
    ∀ (origin : «ι» → X) (box : Finset (Fin n → ℤ))
      (enough : ∀ a x, x ∈ tsupport (A.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box)
      (U : Weight) (coverU : MixedPrimaryCover live U),
      U.weight.mean = 0 →
      Neon2TwoScale.HasOnlyLeftLabels U →
      (∀ a, ∃ k, coverU.primary a = Sum.inl k) →
      (∀ a z, z ∈ site.obs a →
        Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z (B.block (r + 1)).grade
          (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) →
      (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₂ meshFine ((bookOf cost₁).2 0) τ 0 z) →
      (∀ a z, z ∈ site.obs a →
        live.observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 1)
          meshFine ((bookOf K₂).2 0) τ 0 z) →
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      ∀ (CU CP LU LP C L' : ℝ≥0),
        coverU.countRate ≤ C → coverU.loss ≤ L' →
        CU + CP ≤ C → LU ≤ L' → LP ≤ L' →
        C ≤ cost₁.primaryCount.coefficient →
        (L' : ℝ) ≤ (cost₁.primaryCount.loss : ℝ) * τ →
        (∀ x : M, ∃ PU : Finset Reg,
          (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
          ∀ t : Cuts,
            x ∈ tsupport (physicalGridPartition A site.center site.scale origin coarse box enough t) →
            fourierCellPrimaryPalette live U coverU t.val.1
              (nativeGridPaletteWindow live origin coarse t.val.1 t.val.2) ⊆ PU) →
      ∀ (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0 Cuts)
        (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates mid₁p U A₀.output U 1 Cuts),
        A₀.spectrum = historyMixedSpectrum live origin coarse box enough U U U 0 coverU
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) →
        A₁.mean.count = 0 →
        ∀ (husesY : live.uses A₀.output (live.forcing U U U 0))
          (husesZ : live.uses A₁.output (live.forcing U A₀.output U 1)),
        HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K₁p A₀ →
        HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates mid₁p A₁ →
        roomPaletteBound site phase wave A₀.spectrum coverU →
        roomPaletteBound site phase wave A₁.spectrum coverU →
        (∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) →
        (∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) →
        (∀ c, A₁.spectrum.body c = site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c)) →
        Injective (fun c : Cuts => (A₁.spectrum.origin c, c.val.2)) →
        HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates
          K₁p A₀ origin coarse (fun c : Cuts => c.val.2) fixed₀ growth₀ →
        HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave r m₀ rawRates
          mid₁p A₁ origin coarse (fun c : Cuts => c.val.2) fixed₁ growth₁ →
      -- Auxiliary right-register primary `(P₀, M₀)` consuming the unit-priced `± A_tight⁻¹ • E_40`!
      (let T := mixedFourthZeroTensor live U A₀.output A₁.output
       PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 →
       PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 →
       PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 →
       PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 →
       ∃ (P₀ V₀ Z₀ : Weight) (coverP₀ : MixedPrimaryCover live P₀) (K_P0 L_P0 ε₀ : ℝ),
         0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
         P₀.weight.mean = 0 ∧
         (∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l)) ∧
         Neon2TwoScale.HasSomeRightLabel P₀ ∧
         (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
         (∀ x : M, ∃ PP : Finset Reg,
           (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
           ∀ t : Cuts,
             x ∈ tsupport (physicalGridPartition A site.center site.scale origin coarse box enough t) →
             fourierCellPrimaryPalette live P₀ coverP₀ t.val.1
               (nativeGridPaletteWindow live origin coarse t.val.1 t.val.2) ⊆ PP) ∧
         (∀ a z, z ∈ site.obs a →
           Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (B.block (r + 1)).grade
             site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
         (∀ a z, z ∈ site.obs a →
           live.observedVelocityWindow P₀ a (quarticFeedbackSourceOrder m₀ depthₛ 1)
             meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
         (∀ a z, z ∈ site.obs a →
           live.observedVelocityWindow P₀ a order₂ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
         ∃ (mean₀ : MaterialGridMeanData (q := q) j β basis
             { site with demand := smulSymTensor A_tight⁻¹ T }
             phase wave r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
           (∀ a z, z ∈ live.obs a →
             site.amplitude * mean₀.value a z ≤
               (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
           let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
           let coverP := scalePrimaryCover live coverP₀ (Real.sqrt A_tight)
           -- Pointwise carrier oracle for cross-stage `R` on `twoScaleCrossSpectrum`
           (∀ (o : «ι») (idx : Fin n → ℤ),
             let z := nativeGridCenter (origin o) coarse idx
             let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
             let sec := nativeGridPaletteWindow live origin coarse o idx
             let pal := fourierCellPrimaryPalette live U coverU o sec ∪
               fourierCellPrimaryPalette live P coverP o sec
             closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
             ∀ l ∈ selectedReturnWordSet pal 3 mask (live.forcing U P U 1 o),
             2 ≤ l.support.card →
             Nonempty (MaterialGridCarrierSource (q := q) live j β basis (rawRates 1) (kernels 1)
               (quarticFeedbackSourceOrder m₀ depthₛ 1) o l z (materialGridRadius n coarse) fine
               (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
           -- Stage-2 carrier oracle + single-letter harmonics for `U_4` on `twoScaleStage2Spectrum`
           ∀ (R : Weight) (husesR : live.uses R (live.forcing U P U 1)),
             (∀ (o : «ι») (idx : Fin n → ℤ),
               let z := nativeGridCenter (origin o) coarse idx
               let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
               let sec := nativeGridPaletteWindow live origin coarse o idx
               let pal := fourierCellPrimaryPalette live U coverU o sec ∪
                 fourierCellPrimaryPalette live P coverP o sec
               closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
               ∀ l ∈ selectedReturnWordSet pal 4 mask
                 (live.forcing U (appendMixedWeight A₀.output P) (appendMixedWeight A₁.output R) 2 o),
               2 ≤ l.support.card →
               Nonempty (MaterialGridCarrierSource (q := q) live j β basis (rawRates 2) (kernels 2)
                 order₂ o l z (materialGridRadius n coarse) fine
                 (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
             (let G₂ := twoScaleStage2Spectrum live origin coarse box enough U A₀.output P A₁.output R
                coverU coverP husesY husesZ husesR
              ∃ (harm₂ : QuarticComponentData n «ι» G₂.count) (pm₂ : Fin G₂.count → QuarticModeField n M),
                (∀ a, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
                  G₂.reads harm₂ a ∧ harm₂.ModeReady site.chart site.obs site.reference site.σ site.δ
                    (quarticFeedbackBase m₀ depthₛ 2) a (pm₂ a)) ∧
                quarticModeBill live 3 (quarticFeedbackBase m₀ depthₛ 2) harm₂
                  (fun a => (mixedGridLabel G₂.labels a).support.card ≤ 1))) →
      PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r samp.β p := by
  intro depthₛ order₂ ratesₛ cutsₛ win pricesOf bookOf
    singleCount₀ src₀ rate₀ extra₀ middle₁ singleCount₁ src₁ rate₁ extra₁
    K₁p mid₁p K₂ K₂f samp τ e fine site live coarse meshFine L_A A_tight limit hamp
    origin box enough U coverU hzeroU hleftLabelsU hleftU hpriceU hvelU₂ hvelU₁
    Cuts CU CP LU LP C L' hCU hLU hCsum hLU' hLP' hmany hloss hroomU
    A₀ A₁ hA₀spec hA₁cnt husesY husesZ hfine₀ hfine₁ hrooms₀ hrooms₁ hov₀ hov₁ hbody₁ hinj₁ hharm₀ hharm₁
    haux
  -- Step 1: Unpack the ONE unified pre-state entry limit
  have hlimSpec := (exists_twoTier_full_entry_limit (q := q) j β basis A win r m₀ rawRates
    kernels cost₁ extra₀ extra₁ C_P fraction C_M (rawCost₀.meanError 0)).choose_spec
  obtain ⟨hEK1p, hEmid1p, _, hEK2, hEK2f, _, _, _, hAK2, hAK2f,
    hGate, hFourthUnit, hCMcap, hE0cap, hMeshAll⟩ := hlimSpec
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hdom := twoTier_slot1_and_slot2_dominance (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hsiteAmp : site.amplitude ≤ (limit : ℝ) := hamp
  have hmeshPack := hMeshAll site.amplitude site.positive hsiteAmp coarse rfl
  have hmeshSize : (coarse : ℝ) ≤ 1 := hmeshPack.1
  have hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius := hmeshPack.2.1
  have hfitsFine : Real.sqrt (site.amplitude ^ fine) ≤ (coarse : ℝ) :=
    hmeshPack.2.2.1 fine (Or.inr rfl)
  have hdetAll := hmeshPack.2.2.2.1
  have hdetCross := hmeshPack.2.2.2.2
  -- Step 2: Same-state `Y` & `Z` velocity windows + UNIT (`C = 1`) tight fourth-order tensor at `twoTierSampling`!
  have hA₀spec_facts := history_mixed_spectrum live origin coarse box enough U U U 0 coverU
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hbody₀ : ∀ c : Cuts, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c) := by
    rw [hA₀spec]; exact fun c => (hA₀spec_facts.2.2 c).1
  have hinj₀ : Injective (fun c : Cuts => (A₀.spectrum.origin c, c.val.2)) := by
    rw [hA₀spec]; exact hA₀spec_facts.1
  have hstage1_and_fourth := twoTier_fourth_zero_tensor_tight_unit_priced_of_stages (q := q)
    j β basis site phase wave r m₀ rawRates cost₁ hzero hinit hreserve
    fixed₀ growth₀ fixed₁ growth₁ C_P hgrowth₀ hgrowth₁ U A₀ A₁ hA₁cnt hfine₀ hfine₁
    coverU hrooms₀ hrooms₁ hov₀ hov₁
    (hCU.trans hmany)
    ((show (coverU.loss : ℝ) ≤ (L' : ℝ) by exact_mod_cast hLU).trans hloss)
    origin coarse (fun c : Cuts => c.val.2) (fun c : Cuts => c.val.2)
    hinj₀ hinj₁ hbody₀ hbody₁ rfl hharm₀ hharm₁
    (hFourthUnit site.amplitude site.positive hsiteAmp)
    hvelU₂
  obtain ⟨hvelY₂, hvelZ₂, hPricedCP, hPricedCN, hPricedFP, hPricedFN⟩ := hstage1_and_fourth
  -- Step 3: Consume the unit-priced fourth tensor to get right-register `(P₀, M₀)`
  obtain ⟨P₀, V₀, Z₀, coverP₀, K_P0, L_P0, ε₀, hKP0, hKP0_11, hLP0, hLP0_11, hε₀,
    hP₀mean, hP₀imag, hP₀right, hrightP₀, hroomP₀, hMarginP₀, hvelP₀_1, hvelP₀_2,
    mean₀, hval₀, hcarrierR, hstage2Oracles⟩ := haux hPricedCP hPricedCN hPricedFP hPricedFN
  let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
  let coverP := scalePrimaryCover live coverP₀ (Real.sqrt A_tight)
  have hPmean : P.weight.mean = 0 := scaleMixedWeight_mean_zero P₀ (Real.sqrt A_tight) hP₀mean
  -- Step 4: Promote `P` into `(book K₂).2 1` at `order 1` (for `R`) and `Y + P` into `(book K₂f).2 1` at `order 2` (for `U_4`)
  have hvelP_1 : ∀ a z, z ∈ site.obs a →
      live.observedVelocityWindow P a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        meshFine ((bookOf K₂).2 1) τ 1 z :=
    twoTier_rescaled_P_velocity (q := q) j β basis site phase wave r m₀ rawRates
      cost₁ extra₀ extra₁ C_P rfl P₀ hP₀imag (quarticFeedbackSourceOrder m₀ depthₛ 1) hvelP₀_1
  have hvelYP_2 : ∀ a z, z ∈ site.obs a →
      live.observedVelocityWindow (appendMixedWeight A₀.output P) a order₂
        meshFine ((bookOf K₂f).2 1) τ 1 z :=
    (twoTier_rescaled_P_and_YP_velocity (q := q) j β basis site phase wave r m₀ rawRates
      cost₁ extra₀ extra₁ C_P rfl A₀.output P₀ hP₀mean hP₀imag order₂ hvelY₂ hvelP₀_2).2
  -- Step 5: Construct the two-scale cross-response `A_R` on `K₂` at the SAME `twoTierSampling`,
  -- and combine `Z + R` into `(book K₂f).2 2`!
  have hK2carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a := hcarry
  have hK2move1 : (K₂.meanMovement 1 : ℝ) ≤ 3 := hmove1
  have hK2err1 : (K₂.meanError 1 : ℝ) ≤ 3 := herr1
  have hK2det1 : 2 * fee ≤ (K₂.det 1 : ℝ) := hdet1
  have hK2many : C ≤ K₂.primaryCount.coefficient := hmany
  have hK2loss : (L' : ℝ) ≤ (K₂.primaryCount.loss : ℝ) * τ := hloss
  have hdetCrossK2 : ∀ Δ : ℝ,
      site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice K₂.determinant : ℝ) * Δ →
      materialGridRadius n coarse ≤
        (commonMaterialSpectralFraction
          (fun _ : Fin 3 => (kernels 1).spectralFraction j β basis (rawRates 1)) : ℝ) * Δ := hdetCross
  obtain ⟨A_R, _, hRmean, hRrightCross, _, _, hRuses, _, hvelR_2⟩ :=
    exists_twoScale_cross_response_stage (q := q) j β basis site phase wave r m₀ rawRates K₂
      (kernels 1) hstable1 hK2move1 hK2err1 origin coarse box enough U P coverU coverP
      hzeroU hPmean hleftU hrightP₀ CU CP LU LP C L' hroomU hroomP₀ hCU hLU hCsum hLU' hLP'
      hK2many fraction (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteAmp coeff gain hc hg)
      hK2carry hmeshSize hcollar hfee hK2det1 le_rfl
      hK2loss hAK2 (hsiteAmp.trans hEK2) rfl hfitsFine hdetCrossK2 hcarrierR hvelU₁ hvelP_1
  have hRright : Neon2TwoScale.HasSomeRightLabel A_R.output := hRrightCross
  have hτnn : 0 ≤ τ := add_nonneg samp.beta_pos.le samp.eta_pos.le
  have hvelZR_2 : ∀ a z, z ∈ site.obs a →
      live.observedVelocityWindow (appendMixedWeight A₁.output A_R.output) a order₂
        meshFine ((bookOf K₂f).2 2) τ 2 z := by
    intro a z hz
    have happ := observedVelocityWindow_append live A₁.output A_R.output hRmean a order₂ meshFine
      ((bookOf (historyFineReturnBook middle₁ 1 extra₁)).2 2) ((bookOf K₂).2 2) hτnn 2 z
      (hvelZ₂ a z hz) (hvelR_2 a z hz)
    exact observedVelocityWindow_mono_rate hdom.2.2.2.2.2.2.2.2.2.2.2.1 hdom.2.2.2.2.2.2.2.2.2.2.2.2 hτnn happ
  -- Step 6: Build `mean₂` (`M_fine = A_tight • M₀`) on `K₂f` and run Stage-2 `history_complete_split` for `U_4`!
  have hleftY : Neon2TwoScale.HasOnlyLeftLabels A₀.output :=
    hasOnlyLeftLabels_of_stage0_history_spectrum (q := q) j β basis site phase wave r m₀ rawRates K₁p
      origin coarse box enough U coverU hleftU A₀ hA₀spec
  let mean₂ : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K₂f
      U (appendMixedWeight A₀.output P) (appendMixedWeight A₁.output A_R.output) 2 :=
    twoTier_stage2_meanData_of_aux (q := q) j β basis site phase wave r m₀ rawRates
      cost₁ rawCost₀ extra₀ extra₁ C_P C_M
      (le_of_eq hmove2.symm) (le_of_eq herr2.symm) rfl
      U A₀.output P₀ A₁.output A_R.output V₀ Z₀
      hleftLabelsU hleftY hP₀right hP₀mean hP₀imag hRright hRmean
      (hCMcap site.amplitude site.positive hsiteAmp)
      (hE0cap site.amplitude site.positive hsiteAmp)
      mean₀ hval₀
  obtain ⟨hcarrierU4, harm₂, pm₂, hsingle₂, hone₂⟩ := hstage2Oracles A_R.output hRuses
  let G₂ := twoScaleStage2Spectrum live origin coarse box enough U A₀.output P A₁.output A_R.output
    coverU coverP husesY husesZ hRuses
  have hG₂spec := twoScaleStage2Spectrum_spec live origin coarse box enough U A₀.output P A₁.output A_R.output
    coverU coverP husesY husesZ hRuses
  let coverXP := enlargePrimaryCover live coverU C L' hCU hLU
  have hrooms₂ : roomPaletteBound site phase wave G₂ coverXP :=
    twoScaleStage2_roomPaletteBound site phase wave origin coarse box enough U A₀.output P A₁.output A_R.output
      coverU coverP husesY husesZ hRuses CU CP LU LP hroomU hroomP₀ hCU hLU hCsum hLU' hLP'
  have hparK2f : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K₂f = samp := hparEq.2.2.2.2
  have hblanks₂ := stage2_blanks_of_carrier_opaque (q := q) j β basis site phase wave r rawRates
    kernels hstable2 K₂f samp order₂ origin coarse (fun c : Cuts => c.val.2) G₂
    (fun c => (hG₂spec.2.2 c).2.1) (fun c => (hG₂spec.2.2 c).2.2.1)
    hK2carry hcollar hdetAll hfee hdet2 le_rfl (fun c hseen l hl ha =>
      hcarrierU4 c.val.1 c.val.2 hseen l ((hG₂spec.2.2 c).2.2.2 ▸ hl) ha)
  have hvelU₂_K2f : ∀ a z, z ∈ site.obs a →
      live.observedVelocityWindow U a order₂ meshFine ((bookOf K₂f).2 0) τ 0 z := by
    rw [hdom.2.1]; exact hvelU₂
  obtain ⟨A_U4⟩ :=
    stage2_complete_split_of_par_eq (q := q) j β basis site phase wave r m₀ rawRates K₂f samp hparK2f
      G₂ mean₂ (le_of_eq hmove2) (le_of_eq herr2) harm₂ pm₂ hsingle₂ hone₂ coverXP hrooms₂
      hmany hloss
      (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteAmp coeff gain hc hg)
      hAK2f rfl fraction (hsiteAmp.trans hEK2f) hG₂spec.2.1 origin coarse (fun c : Cuts => c.val.2)
      (fun c => (hG₂spec.2.2 c).2.1) (fun c => (hG₂spec.2.2 c).2.2.1)
      hmeshSize hfitsFine hblanks₂ hvelU₂_K2f hvelYP_2 hvelZR_2
  -- Step 7: Assemble `![U, Y + P, Z + R, U_4]` directly into `PhysicalQuarticPacketSolve` inside the `16`-book!
  have hsc := twoTier_tightScale_bounds (q := q) j β basis site r m₀ rawRates cost₁ extra₀ extra₁ C_P rfl
  have hpriceY := quarticWeightPrices_of_registeredSplitStage (q := q) j β basis hm A₀
  have hpriceZ := quarticWeightPrices_of_registeredSplitStage (q := q) j β basis hm A₁
  have hpriceR := quarticWeightPrices_of_registeredSplitStage (q := q) j β basis hm A_R
  have hpriceU4 := quarticWeightPrices_of_registeredSplitStage (q := q) j β basis hm A_U4
  exact physicalQuarticPacketSolve_of_twoScaleWeights A B centers s hs g Fstar smooth μ hμ hμ₁ r
    samp p windows U.weight A₀.output.weight P₀.weight A₁.output.weight A_R.output.weight A_U4.output.weight
    hP₀imag
    (c_scale := Real.sqrt A_tight)
    (K_X := 1) (L_X := 1) (K_Y := 5) (L_Y := 5)
    (K_P0 := K_P0) (L_P0 := L_P0) (ε₀ := ε₀)
    (B_vel := 1) (loss_c := (L_A : ℝ) * τ) (B_err := 1)
    (K_Z := 5) (L_Z := 5) (K_R := 5) (L_R := 5) (K_U := 5) (L_U := 5)
    (K_tot := 16) (E_tot := 16)
    hKP0 hLP0 zero_le_one
    hsc.2.2.2.1
    (hsc.2.2.2.2.1 ε₀ hε₀)
    hsc.2.2.2.2.2.1
    (by norm_num)
    ⟨by norm_num, by linarith, by norm_num, by norm_num⟩
    ⟨by norm_num, by linarith, by norm_num, by norm_num⟩
    hbook16
    hpriceU hpriceY hMarginP₀ hpriceZ hpriceR hpriceU4

end UnifiedEntryAndPacketClosure

#print axioms scalePrimaryCover
#print axioms hasOnlyLeftLabels_of_stage0_history_spectrum
#print axioms twoScaleStage2Spectrum
#print axioms twoScaleStage2_roomPaletteBound
#print axioms twoTier_fourth_zero_tensor_tight_unit_priced
#print axioms twoTier_fourth_zero_tensor_tight_unit_priced_of_stages
#print axioms twoTier_tightScale_bounds
#print axioms twoTier_rescaled_P_velocity
#print axioms twoTier_rescaled_P_and_YP_velocity
#print axioms twoTier_stage2_meanData_of_aux
#print axioms exists_twoTier_full_entry_limit
#print axioms physicalQuarticPacketSolve_of_twoTier_unified_closure

end CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure
