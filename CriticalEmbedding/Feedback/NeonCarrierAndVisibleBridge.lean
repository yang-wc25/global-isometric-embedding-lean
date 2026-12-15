import CriticalEmbedding.Feedback.NeonDisplacedQuadraticTransport
import CriticalEmbedding.Feedback.HistoryVisibleCarrier
import CriticalEmbedding.Feedback.HistoryPaletteBound
import CriticalEmbedding.Feedback.PhysicalGridGeometry

/-! # Mixed-Word Carrier Sign-Orbit Transport, Visible Carrier Oracle & `roomPaletteBound` Bridge

Three modular, parameter-stripped layers connecting the reached-site physical
geometry directly to the mixed-word carrier and room-palette interfaces:

1. **Part A — `MaterialGridCarrierSource` Sign-Orbit Transport & Displaced Carrier Solver**:
   - `MaterialGridCarrierSource.neg`, `MaterialGridCarrierSource.of_sign_orbit`,
     `MaterialGridCarrierSource.nonempty_of_sign_orbit`
   - `displaced_mixed_carrier_sources_of_base`,
     `displaced_mixed_carrier_sources_of_standard_grid`
   - `displaced_quadratic_solve_of_base_sources`,
     `displaced_quadratic_solve_of_base_sources_BC`
2. **Part B — Discharging Geometric Premises & Wiring `history_visible_carrier`**:
   - `exists_atlas_window_transition_lipschitz` (pure `(atlas, win)` transition Lipschitz bound)
   - `reached_site_carrier_map_prices` (pre-state threshold discharging immersion & `site.G` jets)
   - `exists_visible_carrier_oracle_at_reached_site` (pre-state `(rates, kernel, stable, det, limit)`
     returning `MaterialGridCarrierSource` for all `i : Fin 3` and all mixed words `2 ≤ l.support.card`)
3. **Part C — `HistoryPaletteBound` → `roomPaletteBound` Bridge**:
   - `roomPaletteBound_of_palette_subset`,
     `occupiedFeedbackPalette_subset_fourierCellPrimaryPalette`
   - `historyMixedSpectrum_roomPaletteBound_at_reached_site`
   - `standardQuadraticGridSpectrum_roomPaletteBound`,
     `standardQuadraticGridSpectrum_roomPaletteBound_shiftMean`,
     `standardQuadraticGridSpectrum_roomPaletteBound_displaced`
-/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open Manifold Bundle Set Filter Metric Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Installation CriticalEmbedding.Endpoint
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped ContDiff Topology BigOperators NNReal RealInnerProductSpace

namespace CriticalEmbedding.Convergence

/-! ## Part A: `MaterialGridCarrierSource` Sign-Orbit Transport & Displaced Carrier Solver -/

section SignOrbitCarrier

set_option backward.isDefEq.respectTransparency false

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
local notation "Pos" => {s : ℝ // 0 < s}

omit [DecidableEq κ] in
private theorem support_neg_eq_local (l : κ →₀ ℤ) : (-l).support = l.support := by
  ext a
  simp only [Finsupp.mem_support_iff, Finsupp.neg_apply, neg_ne_zero]

omit [Fintype J] [DecidableEq J] in
private theorem materialGridCenterMatrix_neg
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (B : S →L[ℝ] E q) (e : B.ker ≃ₗᵢ[ℝ] F) (ξ : StrongDual ℝ X) :
    materialGridCenterMatrix j β u B e (-ξ) = -(materialGridCenterMatrix j β u B e ξ) := by
  ext k l
  simp only [materialGridCenterMatrix, Matrix.neg_apply, coordinatePencilOperator_apply,
    mixedStressCovector_apply, ContinuousLinearMap.comp_apply, neg_apply,
    Complex.ofRealCLM_apply, map_neg, Complex.reCLM_apply]

private theorem abs_det_neg_local (A : Matrix J J ℝ) : |(-A).det| = |A.det| := by
  rw [Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private theorem materialGridCenterCarrier_neg
    (L : MixedPhysicalSite κ «ι» n M) (i : «ι») (l : κ →₀ ℤ) (x : ℝ) {z : X}
    (fast : ∀ a ∈ l.support, L.amplitude ^ x ≤ L.wavelength i a)
    (reg : ∀ a ∈ l.support, ContDiffAt ℝ 2 (L.phase i a) z) :
    materialGridCenterCarrier L i (-l) x z = -(materialGridCenterCarrier L i l x z) := by
  have hfastNeg : ∀ a ∈ (-l).support, L.amplitude ^ x ≤ L.wavelength i a := fun a ha ↦
    fast a (by rwa [support_neg_eq_local] at ha)
  have hregNeg : ∀ a ∈ (-l).support, ContDiffAt ℝ 2 (L.phase i a) z := fun a ha ↦
    reg a (by rwa [support_neg_eq_local] at ha)
  rw [materialGridCenterCarrier_eq L i (-l) x z hfastNeg hregNeg,
    materialGridCenterCarrier_eq L i l x z fast reg, support_neg_eq_local]
  have hsum :
      (∑ a ∈ l.support, (((-l) a : ℝ) * (L.amplitude ^ x / L.wavelength i a)) • fderiv ℝ (L.phase i a) z) =
      -(∑ a ∈ l.support, ((l a : ℝ) * (L.amplitude ^ x / L.wavelength i a)) • fderiv ℝ (L.phase i a) z) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finsupp.neg_apply, Int.cast_neg, neg_mul, neg_smul]
  rw [hsum, ContinuousLinearMap.comp_neg]

/-- Exact sign-flip transport for `MaterialGridCarrierSource`: negating both the
integer frequency word `label ↦ -label` and the nominal center covector
`nominal ↦ -nominal` preserves every field of `MaterialGridCarrierSource`
unconditionally for every nonnegative ball radius `0 ≤ r`. -/
def MaterialGridCarrierSource.neg
    {L : MixedPhysicalSite κ «ι» n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {β : Module.Basis J ℝ (StrongDual ℝ X)} {u : Module.Basis J ℝ F}
    {R : MixedInverseRates} {C : MaterialGridKernelCosts} {N : ℕ}
    {i : «ι»} {label : κ →₀ ℤ} {center : X} {r exponent Δ : ℝ}
    (src : MaterialGridCarrierSource (q := q) L j β u R C N i label center r exponent Δ)
    (hr : 0 ≤ r) :
    MaterialGridCarrierSource (q := q) L j β u R C N i (-label) center r exponent Δ where
  domain := src.domain
  openDomain := src.openDomain
  readingDomain := src.readingDomain
  frame := src.frame
  strength := src.strength
  referenceBasis := src.referenceBasis
  nominal := -src.nominal
  angleBound := by
    rw [ContinuousLinearMap.comp_neg, norm_neg]
    exact src.angleBound
  centerCost := by
    have hcenter : center ∈ src.domain := src.readingDomain (Metric.mem_closedBall_self hr)
    have hreg : ∀ a ∈ label.support, ContDiffAt ℝ 2 (L.phase i a) center := fun a ha ↦
      ((src.phaseSmooth a ha).contDiffAt (src.openDomain.mem_nhds hcenter)).of_le (by simp)
    rw [materialGridCenterCarrier_neg L i label exponent src.fastest hreg,
      ContinuousLinearMap.comp_neg, dist_neg_neg]
    exact src.centerCost
  spectrum := by
    rw [materialGridCenterMatrix_neg, abs_det_neg_local]
    exact src.spectrum
  fastest := fun a ha ↦ src.fastest a (by rwa [support_neg_eq_local] at ha)
  phaseSmooth := fun a ha ↦ src.phaseSmooth a (by rwa [support_neg_eq_local] at ha)
  phaseFirst := fun z hz a ha ↦ src.phaseFirst z hz a (by rwa [support_neg_eq_local] at ha)
  hessian := fun z hz a ha ↦ src.hessian z hz a (by rwa [support_neg_eq_local] at ha)
  phaseJets := fun k hk1 hkN z hz a ha ↦
    src.phaseJets k hk1 hkN z hz a (by rwa [support_neg_eq_local] at ha)
  rowSlope := src.rowSlope
  material := src.material

/-- Transport `MaterialGridCarrierSource` across an integer sign orbit
`label = a ∨ label = -a`. -/
def MaterialGridCarrierSource.of_sign_orbit
    {L : MixedPhysicalSite κ «ι» n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {β : Module.Basis J ℝ (StrongDual ℝ X)} {u : Module.Basis J ℝ F}
    {R : MixedInverseRates} {C : MaterialGridKernelCosts} {N : ℕ}
    {i : «ι»} {a label : κ →₀ ℤ} {center : X} {r exponent Δ : ℝ}
    (src : MaterialGridCarrierSource (q := q) L j β u R C N i a center r exponent Δ)
    (hr : 0 ≤ r) (hsign : label = a ∨ label = -a) :
    MaterialGridCarrierSource (q := q) L j β u R C N i label center r exponent Δ := by
  classical
  by_cases h : label = a
  · exact h ▸ src
  · have hneg : label = -a := hsign.resolve_left h
    exact hneg ▸ src.neg hr

/-- `Nonempty` sign-orbit transport for `MaterialGridCarrierSource`. -/
theorem MaterialGridCarrierSource.nonempty_of_sign_orbit
    {L : MixedPhysicalSite κ «ι» n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {β : Module.Basis J ℝ (StrongDual ℝ X)} {u : Module.Basis J ℝ F}
    {R : MixedInverseRates} {C : MaterialGridKernelCosts} {N : ℕ}
    {i : «ι»} {a label : κ →₀ ℤ} {center : X} {r exponent Δ : ℝ}
    (src : Nonempty (MaterialGridCarrierSource (q := q) L j β u R C N i a center r exponent Δ))
    (hr : 0 ≤ r) (hsign : label = a ∨ label = -a) :
    Nonempty (MaterialGridCarrierSource (q := q) L j β u R C N i label center r exponent Δ) :=
  src.map fun s ↦ s.of_sign_orbit hr hsign

omit [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
private theorem support_card_of_sign_orbit {a l : κ →₀ ℤ} (hsign : l = a ∨ l = -a) :
    a.support.card = l.support.card := by
  rcases hsign with rfl | rfl
  · rfl
  · rw [support_neg_eq_local]

/-- Transport any mixed-word `MaterialGridCarrierSource` oracle from `U` to any
smooth mean shift `V = U.shiftMean δM hδM` on `G.shiftMean`. Combines
`selectedReturnWordSet_shiftMean_mixed_orbit` with `MaterialGridCarrierSource.nonempty_of_sign_orbit`. -/
theorem displaced_mixed_carrier_sources_of_base
    {Cut : Type*}
    (L : MixedPhysicalSite κ «ι» n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N : ℕ)
    (U : MixedPhysicalWeight κ n M) (first : U.hasLetterOrder 1)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (G : RegisteredGridSpectrum L U U U 0 Cut)
    (coverPalette : ∀ c, U.occupiedLetters ((L.chart (G.origin c)).symm '' G.body c) ⊆ G.palette c)
    (c : Cut) (center : X) (r : ℝ) (hr : 0 ≤ r)
    (P : ℝ → ℝ → Prop)
    (baseOracle : ∀ a ∈ G.labels c, 2 ≤ a.support.card →
      ∃ x Δ : ℝ, P x Δ ∧
        Nonempty (MaterialGridCarrierSource (q := q) L j β u R C N (G.origin c) a center r x Δ)) :
    let G_V := G.shiftMean δM hδM first coverPalette
    ∀ l ∈ G_V.labels c, 2 ≤ l.support.card →
      ∃ x Δ : ℝ, P x Δ ∧
        Nonempty (MaterialGridCarrierSource (q := q) L j β u R C N (G_V.origin c) l center r x Δ) := by
  intro G_V l hl hcard
  have horb := (selectedReturnWordSet_shiftMean_mixed_orbit L U first δM hδM
    (G.palette c) (G.body c) (G.origin c) (G.support c) (G_V.support c)).1 l hl hcard
  obtain ⟨a, ⟨ha, hsign⟩, _⟩ := horb
  have hacard : 2 ≤ a.support.card := by
    rw [support_card_of_sign_orbit hsign]; exact hcard
  obtain ⟨x, Δ, hP, hsrc⟩ := baseOracle a ha hacard
  exact ⟨x, Δ, hP, MaterialGridCarrierSource.nonempty_of_sign_orbit hsrc hr hsign⟩

/-- Direct specialization of `displaced_mixed_carrier_sources_of_base` to
`standardQuadraticGridSpectrum`: because `standardQuadraticGridSpectrum` for
`V = U.shiftMean δM hδM` has identical `origin`, `palette`, `body`, and
`partition` to `U`, any mixed-word `MaterialGridCarrierSource` oracle on `U`'s
standard grid transports automatically to `V`'s standard grid. -/
theorem displaced_mixed_carrier_sources_of_standard_grid
    (L : MixedPhysicalSite κ «ι» n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N : ℕ)
    (U : MixedPhysicalWeight κ n M) (first : U.hasLetterOrder 1)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (o : «ι» → X) (b : Pos) (P : ℝ → ℝ → Prop)
    (baseOracle :
      let G_U := standardQuadraticGridSpectrum L U first o b
      ∀ a : Fin G_U.count, 2 ≤ (mixedGridLabel G_U.labels a).support.card →
        let c := mixedGridCell G_U.labels a
        let center := nativeGridCenter (o (G_U.origin c)) b c.1.2
        Metric.closedBall center (materialGridRadius n b) ⊆ L.obs (G_U.origin c) →
        ∃ x Δ : ℝ, P x Δ ∧
          Nonempty (MaterialGridCarrierSource (q := q) L j β u R C N
            (G_U.origin c) (mixedGridLabel G_U.labels a) center (materialGridRadius n b) x Δ)) :
    let V := U.shiftMean δM hδM
    let G_V := standardQuadraticGridSpectrum L V first o b
    ∀ a : Fin G_V.count, 2 ≤ (mixedGridLabel G_V.labels a).support.card →
      let c := mixedGridCell G_V.labels a
      let center := nativeGridCenter (o (G_V.origin c)) b c.1.2
      Metric.closedBall center (materialGridRadius n b) ⊆ L.obs (G_V.origin c) →
      ∃ x Δ : ℝ, P x Δ ∧
        Nonempty (MaterialGridCarrierSource (q := q) L j β u R C N
          (G_V.origin c) (mixedGridLabel G_V.labels a) center (materialGridRadius n b) x Δ) := by
  intro V G_V a hcard c center hobs
  let G_U := standardQuadraticGridSpectrum L U first o b
  let l := mixedGridLabel G_V.labels a
  have hl_mem : l ∈ G_V.labels c := (mixedGridIndex G_V.labels a).2.2
  have horigEq : G_V.origin c = G_U.origin c := rfl
  have horb := (selectedReturnWordSet_shiftMean_mixed_orbit L U first δM hδM
    (G_U.palette c) (G_U.body c) (G_U.origin c) (G_U.support c) (G_V.support c)).1 l hl_mem hcard
  obtain ⟨k, ⟨hk, hsign⟩, _⟩ := horb
  have hkcard : 2 ≤ k.support.card := by
    rw [support_card_of_sign_orbit hsign]; exact hcard
  let entryU : MixedGridEntries G_U.labels := ⟨c, ⟨k, hk⟩⟩
  let idxU : Fin G_U.count := (mixedGridIndex G_U.labels).symm entryU
  have hcellU : mixedGridCell G_U.labels idxU = c := by
    unfold mixedGridCell
    simp only [idxU, Equiv.apply_symm_apply, entryU]
  have hlblU : mixedGridLabel G_U.labels idxU = k :=
    congrArg (fun p : MixedGridEntries G_U.labels ↦ p.2.val)
      ((mixedGridIndex G_U.labels).apply_symm_apply entryU)
  have hobsU : Metric.closedBall (nativeGridCenter (o (G_U.origin (mixedGridCell G_U.labels idxU))) b
      (mixedGridCell G_U.labels idxU).1.2) (materialGridRadius n b) ⊆
      L.obs (G_U.origin (mixedGridCell G_U.labels idxU)) := by
    rw [hcellU]
    exact hobs
  obtain ⟨x, Δ, hP, hsrc⟩ := baseOracle idxU (by rw [hlblU]; exact hkcard) hobsU
  have hsrc' : Nonempty (MaterialGridCarrierSource (q := q) L j β u R C N
      (G_V.origin c) k center (materialGridRadius n b) x Δ) := by
    rw [hcellU, hlblU] at hsrc
    exact hsrc
  exact ⟨x, Δ, hP, MaterialGridCarrierSource.nonempty_of_sign_orbit hsrc' (materialGridRadius_pos n b).le hsign⟩

/-- Unified displaced quadratic solver: given mixed-word `MaterialGridCarrierSource`
data ONLY for the unperturbed base weight `U`, automatically transports the
primary cover, physical grid, spectrum, and mixed-word carrier sources to ANY
smooth mean shift `V = U.shiftMean δM hδM`, returning both
`RegisteredSplitStage ... V V V 0` and
`QuarticComponentSolve ... 1 (quarticSecondForcing site.demand V.weight) ... 5 5 {A.output.weight}`
with `hasLetterOrder 2`, `uses`, and `Native`. -/
theorem displaced_quadratic_solve_of_base_sources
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
    {U : MixedPhysicalWeight κ n M}
    (coverU : MixedPrimaryCover
      ((reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
        (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost)
        p windows).withMaterialPhases phase wave) U)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (meanV : MaterialGridMeanData (q := q) j β basis
      (reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
        (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost)
        p windows)
      phase wave r m₀ (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost
      (U.shiftMean δM hδM) (U.shiftMean δM hδM) (U.shiftMean δM hδM) 0)
    (harmV : QuarticComponentData n «ι»
      (standardQuadraticGridSpectrum
        ((reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
          (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
            (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost)
          p windows).withMaterialPhases phase wave)
        (U.shiftMean δM hδM) coverU.hasLetterOrder o
        (standardQuadraticGridSpacing p (B.block r).ε
          (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
            (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).detLoss
          (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost))).count)
    (pmodeV : Fin
      (standardQuadraticGridSpectrum
        ((reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
          (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
            (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost)
          p windows).withMaterialPhases phase wave)
        (U.shiftMean δM hδM) coverU.hasLetterOrder o
        (standardQuadraticGridSpacing p (B.block r).ε
          (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
            (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).detLoss
          (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost))).count →
      QuarticModeField n M)
    (singleV :
      let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
      let pars := pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
      let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
      let live := site.withMaterialPhases phase wave
      let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss
        (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost)
      let G := standardQuadraticGridSpectrum live (U.shiftMean δM hδM) coverU.hasLetterOrder o b
      ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
        G.reads harmV a ∧ harmV.ModeReady site.chart site.obs site.reference site.σ site.δ
          (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) a (pmodeV a))
    (oneV :
      let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
      let pars := pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
      let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
      let live := site.withMaterialPhases phase wave
      let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss
        (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost)
      let G := standardQuadraticGridSpectrum live (U.shiftMean δM hδM) coverU.hasLetterOrder o b
      quarticModeBill live (0 : Fin 3).succ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) harmV
        (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (many : coverU.countRate ≤ cost.primaryCount.coefficient)
    (loss : (coverU.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).β +
       (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).η))
    (carry : ∀ u, tsupport (atlas.part u) ⊆ windows.geometry.window u)
    (primaryV :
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
          (site.withMaterialPhases phase wave).observedVelocityWindow (U.shiftMean δM hδM) a order w
            (book.2 0) (pars.β + pars.η) 0 z)
    {high : ℕ} (lower : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3 +
      (nativeGridFeedbackDepth n r - 520) ≤ high) :
    let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
    let fraction := canonicalQuadraticGridFraction j β basis atlas inverse kernel cost
    let pars := pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
    let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
    let live := site.withMaterialPhases phase wave
    let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss fraction
    let box := standardQuadraticGridBox atlas c s o b
    let V := U.shiftMean δM hδM
    let G_U := standardQuadraticGridSpectrum live U coverU.hasLetterOrder o b
    let G_V := standardQuadraticGridSpectrum live V coverU.hasLetterOrder o b
    (∀ a : Fin G_U.count, 2 ≤ (mixedGridLabel G_U.labels a).support.card →
      let cutU := mixedGridCell G_U.labels a
      let centerU := nativeGridCenter (o (G_U.origin cutU)) b cutU.1.2
      Metric.closedBall centerU (materialGridRadius n b) ⊆ site.obs (G_U.origin cutU) →
      ∃ x Δ : ℝ, (x = blockExponent r ∨ x = blockExponent r + 2 * pars.β) ∧ Δ ≤ 1 ∧
        site.amplitude ^ pars.detLoss ≤ (cost.det 0 : ℝ) * Δ ∧
        Nonempty (MaterialGridCarrierSource (q := q) live j β basis (inverse 0) (kernel 0) high
          (G_U.origin cutU) (mixedGridLabel G_U.labels a) centerU (materialGridRadius n b) x Δ)) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost V V V 0
        (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))),
      A.spectrum = G_V ∧ A.mean = meanV ∧
      QuarticComponentSolve site.chart site.obs 1 (quarticSecondForcing site.demand V.weight)
        site.reference m₀ (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5
        {A.output.weight} ∧
      A.output.hasLetterOrder 2 ∧
      ((∀ a, (mixedGridLabel G_V.labels a).support.card ≤ 1 →
          tsupport (pmodeV a).realField ∪ tsupport (pmodeV a).imagField ⊆
            closure (RegisteredGridSpectrum.localSourceSet site phase wave G_V a)) →
        live.uses A.output (live.forcing V V V 0)) ∧
      ((∀ a, (mixedGridLabel G_V.labels a).support.card ≤ 1 → ∀ b₀ z, z ∈ site.obs b₀ →
        NativePacketBound (site.chart b₀) z
          (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 2) site.δ
          (pmodeV a).imagField (harmV.packetValue b₀ z a)) →
        Nonempty (A.output.Native site.chart site.obs
          (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 2) site.δ)) := by
  intro rawRates fraction pars site live b box V G_U G_V baseSources
  have hV_sources := displaced_mixed_carrier_sources_of_standard_grid (q := q) live j β basis
    (inverse 0) (kernel 0) high U coverU.hasLetterOrder δM hδM o b
    (fun x Δ ↦ (x = blockExponent r ∨ x = blockExponent r + 2 * pars.β) ∧ Δ ≤ 1 ∧
      site.amplitude ^ pars.detLoss ≤ (cost.det 0 : ℝ) * Δ)
    (fun a ha hobs ↦ by
      obtain ⟨x, Δ, hx, hΔ, hdet, hsrc⟩ := baseSources a ha hobs
      exact ⟨x, Δ, ⟨hx, hΔ, hdet⟩, hsrc⟩)
  exact quadratic_solve_of_standard_grid_sources (κ := κ) (q := q) j β basis atlas windows
    B c s hs g Fstar smooth μ hμ hμ₁ r m₀ inverse kernel cost move last p std exp hamp o
    phase wave (coverU.shiftMean δM hδM) meanV harmV pmodeV singleV oneV many loss carry
    primaryV lower (fun a ha hobs ↦ by
      obtain ⟨x, Δ, ⟨hx, hΔ, hdet⟩, hsrc⟩ := hV_sources a ha hobs
      exact ⟨x, Δ, hx, hΔ, hdet, hsrc⟩)

omit [T2Space M] [CompactSpace M] in
private theorem quarticWeight_field_smooth_aux (W : QuarticWeight n M) :
    ContMDiff IM IY ∞ W.field := by
  classical
  have hsum : ∀ S : Finset (Fin W.count), ContMDiff IM IY ∞ (∑ a ∈ S, W.realField a) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      change ContMDiff IM IY ∞ (fun _ : M ↦ (0 : Y))
      exact contMDiff_const
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact (W.realSmooth a).add ih
  exact W.meanSmooth.add (hsum Finset.univ)

/-- Direct specialization of `displaced_quadratic_solve_of_base_sources` to
`V = U.displaced Bw Cw x y`. -/
theorem displaced_quadratic_solve_of_base_sources_BC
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
    {U : MixedPhysicalWeight κ n M}
    (coverU : MixedPrimaryCover
      ((reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
        (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost)
        p windows).withMaterialPhases phase wave) U)
    (Bw Cw : QuarticWeight n M) (x y : ℝ)
    (meanV : MaterialGridMeanData (q := q) j β basis
      (reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
        (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost)
        p windows)
      phase wave r m₀ (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost
      (U.displaced Bw Cw x y) (U.displaced Bw Cw x y) (U.displaced Bw Cw x y) 0)
    (harmV : QuarticComponentData n «ι»
      (standardQuadraticGridSpectrum
        ((reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
          (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
            (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost)
          p windows).withMaterialPhases phase wave)
        (U.displaced Bw Cw x y) coverU.hasLetterOrder o
        (standardQuadraticGridSpacing p (B.block r).ε
          (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
            (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).detLoss
          (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost))).count)
    (pmodeV : Fin
      (standardQuadraticGridSpectrum
        ((reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r
          (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
            (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost)
          p windows).withMaterialPhases phase wave)
        (U.displaced Bw Cw x y) coverU.hasLetterOrder o
        (standardQuadraticGridSpacing p (B.block r).ε
          (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
            (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).detLoss
          (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost))).count →
      QuarticModeField n M)
    (singleV :
      let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
      let pars := pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
      let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
      let live := site.withMaterialPhases phase wave
      let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss
        (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost)
      let G := standardQuadraticGridSpectrum live (U.displaced Bw Cw x y) coverU.hasLetterOrder o b
      ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
        G.reads harmV a ∧ harmV.ModeReady site.chart site.obs site.reference site.σ site.δ
          (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) a (pmodeV a))
    (oneV :
      let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
      let pars := pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
      let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
      let live := site.withMaterialPhases phase wave
      let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss
        (canonicalQuadraticGridFraction j β basis atlas inverse kernel cost)
      let G := standardQuadraticGridSpectrum live (U.displaced Bw Cw x y) coverU.hasLetterOrder o b
      quarticModeBill live (0 : Fin 3).succ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) harmV
        (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (many : coverU.countRate ≤ cost.primaryCount.coefficient)
    (loss : (coverU.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).β +
       (pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).η))
    (carry : ∀ u, tsupport (atlas.part u) ⊆ windows.geometry.window u)
    (primaryV :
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
      ∀ y₀ : ℝ, (y₀ = blockExponent r ∨ y₀ = blockExponent r + 2 * pars.β) →
        ∀ a z, z ∈ site.obs a →
          let w : Pos :=
            ⟨Real.sqrt (site.amplitude ^ y₀), Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
          (site.withMaterialPhases phase wave).observedVelocityWindow (U.displaced Bw Cw x y) a order w
            (book.2 0) (pars.β + pars.η) 0 z)
    {high : ℕ} (lower : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3 +
      (nativeGridFeedbackDepth n r - 520) ≤ high) :
    let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
    let fraction := canonicalQuadraticGridFraction j β basis atlas inverse kernel cost
    let pars := pricedGridParameters (κ := κ) (q := q) j β basis atlas windows.geometry r m₀ rawRates cost
    let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
    let live := site.withMaterialPhases phase wave
    let b := standardQuadraticGridSpacing p (B.block r).ε pars.detLoss fraction
    let box := standardQuadraticGridBox atlas c s o b
    let V := U.displaced Bw Cw x y
    let G_U := standardQuadraticGridSpectrum live U coverU.hasLetterOrder o b
    let G_V := standardQuadraticGridSpectrum live V coverU.hasLetterOrder o b
    (∀ a : Fin G_U.count, 2 ≤ (mixedGridLabel G_U.labels a).support.card →
      let cutU := mixedGridCell G_U.labels a
      let centerU := nativeGridCenter (o (G_U.origin cutU)) b cutU.1.2
      Metric.closedBall centerU (materialGridRadius n b) ⊆ site.obs (G_U.origin cutU) →
      ∃ x₀ Δ : ℝ, (x₀ = blockExponent r ∨ x₀ = blockExponent r + 2 * pars.β) ∧ Δ ≤ 1 ∧
        site.amplitude ^ pars.detLoss ≤ (cost.det 0 : ℝ) * Δ ∧
        Nonempty (MaterialGridCarrierSource (q := q) live j β basis (inverse 0) (kernel 0) high
          (G_U.origin cutU) (mixedGridLabel G_U.labels a) centerU (materialGridRadius n b) x₀ Δ)) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost V V V 0
        (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))),
      A.spectrum = G_V ∧ A.mean = meanV ∧
      QuarticComponentSolve site.chart site.obs 1 (quarticSecondForcing site.demand V.weight)
        site.reference m₀ (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5
        {A.output.weight} ∧
      A.output.hasLetterOrder 2 ∧
      ((∀ a, (mixedGridLabel G_V.labels a).support.card ≤ 1 →
          tsupport (pmodeV a).realField ∪ tsupport (pmodeV a).imagField ⊆
            closure (RegisteredGridSpectrum.localSourceSet site phase wave G_V a)) →
        live.uses A.output (live.forcing V V V 0)) ∧
      ((∀ a, (mixedGridLabel G_V.labels a).support.card ≤ 1 → ∀ b₀ z, z ∈ site.obs b₀ →
        NativePacketBound (site.chart b₀) z
          (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 2) site.δ
          (pmodeV a).imagField (harmV.packetValue b₀ z a)) →
        Nonempty (A.output.Native site.chart site.obs
          (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 2) site.δ)) :=
  displaced_quadratic_solve_of_base_sources (κ := κ) (q := q) j β basis atlas windows
    B c s hs g Fstar smooth μ hμ hμ₁ r m₀ inverse kernel cost move last p std exp hamp o
    phase wave coverU (x • Bw.field + y • Cw.field)
    ((contMDiff_const_rescale _ (quarticWeight_field_smooth_aux Bw) x).add
      (contMDiff_const_rescale _ (quarticWeight_field_smooth_aux Cw) y))
    meanV harmV pmodeV singleV oneV many loss carry primaryV lower

end SignOrbitCarrier

/-! ## Part B: Discharging Geometric Premises & Wiring `history_visible_carrier` -/

section VisibleCarrierOracle

set_option backward.isDefEq.respectTransparency false

variable {n k stage levels : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X
local notation "Reg" => (ℕ ⊕ ℕ)

omit [Fintype L] [DecidableEq L] [IsManifold IM ∞ M] [T2Space M] in
private theorem single_chart_pair_transition_lipschitz
    (e₁ e₂ : OpenPartialHomeomorph M X)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas IM ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas IM ∞ M)
    (W₁ W₂ : Set M) (hW₁c : IsClosed W₁) (hW₂c : IsClosed W₂)
    (hW₁in : W₁ ⊆ e₁.source) (hW₂in : W₂ ⊆ e₂.source) :
    ∃ M₀ δ : ℝ, 0 ≤ M₀ ∧ 0 < δ ∧
      ∀ p y : M, p ∈ W₁ → p ∈ W₂ → y ∈ e₁.source →
        dist (e₁ y) (e₁ p) ≤ δ →
        y ∈ e₂.source ∧ dist (e₂ y) (e₂ p) ≤ M₀ * dist (e₁ y) (e₁ p) := by
  by_cases hne : (W₁ ∩ W₂).Nonempty
  · have hK_M : IsCompact (W₁ ∩ W₂) := (hW₁c.inter hW₂c).isCompact
    let K : Set X := e₁ '' (W₁ ∩ W₂)
    have hK : IsCompact K :=
      hK_M.image_of_continuousOn (e₁.continuousOn.mono (Set.inter_subset_left.trans hW₁in))
    let U : Set X := e₁.target ∩ e₁.symm ⁻¹' e₂.source
    have hU : IsOpen U := e₁.isOpen_inter_preimage_symm e₂.open_source
    have hKU : K ⊆ U := by
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      refine ⟨e₁.map_source (hW₁in hp1), ?_⟩
      change e₁.symm (e₁ p) ∈ e₂.source
      rw [e₁.left_inv (hW₁in hp1)]
      exact hW₂in hp2
    obtain ⟨δ, hδpos, hthick⟩ := hK.exists_cthickening_subset_open hU hKU
    let W : Set X := Metric.cthickening δ K
    have hW_compact : IsCompact W := by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : X)
      have hsub : W ⊆ Metric.closedBall (0 : X) (R + δ + 1) := by
        intro w hw
        have hth : w ∈ Metric.thickening (δ + 1) K :=
          Metric.cthickening_subset_thickening' (by linarith : 0 < δ + 1) (by linarith : δ < δ + 1) K hw
        obtain ⟨k₀, hk₀, hdk⟩ := Metric.mem_thickening_iff.mp hth
        have hkR : dist k₀ 0 ≤ R := hR hk₀
        have hle : dist w 0 ≤ R + δ + 1 := by
          calc
            dist w 0 ≤ dist w k₀ + dist k₀ 0 := dist_triangle w k₀ 0
            _ ≤ (δ + 1) + R := add_le_add hdk.le hkR
            _ = R + δ + 1 := by ring
        exact hle
      exact (isCompact_closedBall (0 : X) (R + δ + 1)).of_isClosed_subset
        Metric.isClosed_cthickening hsub
    let τ : X → X := (e₂ : M → X) ∘ (e₁.symm : X → M)
    have hτ : ContDiffOn ℝ ∞ τ U := maximalTransition_contDiffOn he₂ he₁
    have hderiv_cont : ContinuousOn (fderiv ℝ τ) W :=
      ((hτ.fderiv_of_isOpen hU (m := 1) (by simp)).continuousOn).mono hthick
    obtain ⟨C, hC⟩ := hW_compact.exists_bound_of_continuousOn hderiv_cont
    refine ⟨max C 0, δ, le_max_right C 0, hδpos, ?_⟩
    intro p y hp1 hp2 hy hdist
    have hzpK : e₁ p ∈ K := ⟨p, ⟨hp1, hp2⟩, rfl⟩
    have hball_sub : Metric.closedBall (e₁ p) δ ⊆ W := fun w hw ↦
      Metric.mem_cthickening_of_dist_le w (e₁ p) δ K hzpK hw
    have hzy_in_ball : e₁ y ∈ Metric.closedBall (e₁ p) δ := hdist
    have hzyU : e₁ y ∈ U := hthick (hball_sub hzy_in_ball)
    have hy2 : y ∈ e₂.source := by
      have hsym : e₁.symm (e₁ y) ∈ e₂.source := hzyU.2
      rwa [e₁.left_inv hy] at hsym
    refine ⟨hy2, ?_⟩
    have hdiff : ∀ w ∈ Metric.closedBall (e₁ p) δ, DifferentiableAt ℝ τ w := fun w hw ↦
      (hτ.contDiffAt (hU.mem_nhds (hthick (hball_sub hw)))).differentiableAt (by simp)
    have hbound : ∀ w ∈ Metric.closedBall (e₁ p) δ, ‖fderiv ℝ τ w‖ ≤ max C 0 := fun w hw ↦
      (hC w (hball_sub hw)).trans (le_max_left C 0)
    have hmvt := (convex_closedBall (e₁ p) δ).norm_image_sub_le_of_norm_fderiv_le
      hdiff hbound (Metric.mem_closedBall_self hδpos.le) hzy_in_ball
    have hτy : τ (e₁ y) = e₂ y := by
      change e₂ (e₁.symm (e₁ y)) = e₂ y
      rw [e₁.left_inv hy]
    have hτp : τ (e₁ p) = e₂ p := by
      change e₂ (e₁.symm (e₁ p)) = e₂ p
      rw [e₁.left_inv (hW₁in hp1)]
    rw [dist_eq_norm, dist_eq_norm, ← hτy, ← hτp]
    exact hmvt
  · refine ⟨0, 1, le_rfl, zero_lt_one, ?_⟩
    intro p _ hp1 hp2 _ _
    exact (hne ⟨p, hp1, hp2⟩).elim

omit [Fintype L] [DecidableEq L] [ChartedSpace X M] [IsManifold IM ∞ M] [T2Space M] [CompactSpace M] in
private theorem nativeChart_dist_eq
    (e : OpenPartialHomeomorph M X) (c : X) (s : Pos) (y p : M) :
    dist (nativeChart e c s y) (nativeChart e c s p) = (s : ℝ)⁻¹ * dist (e y) (e p) := by
  simp only [nativeChart_apply, dist_eq_norm]
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr s.2)]

omit [DecidableEq L] [IsManifold IM ∞ M] [T2Space M] in
/-- Pure atlas/window transition Lipschitz bound: determined solely by `(atlas, win)`
strictly before any centers `c`, native scale `s`, transfer blocks, reference map `Fstar`,
stage, or reached state `p`. Directly discharges the transition-Lipschitz hypothesis
of `HistoryVisibleCarrier.history_visible_carrier`. -/
theorem exists_atlas_window_transition_lipschitz
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas) :
    ∃ A ε : ℝ, 1 ≤ A ∧ 0 < ε ∧
      ∀ (c : L → X) (s : Pos) (i j : L) (p y : M),
        p ∈ win.window j → p ∈ win.window i → y ∈ (atlas.nativeCharts c s i).source →
        (s : ℝ) * dist (atlas.nativeCharts c s i y) (atlas.nativeCharts c s i p) ≤ ε →
        y ∈ (atlas.nativeCharts c s j).source ∧
          dist (atlas.nativeCharts c s j y) (atlas.nativeCharts c s j p) ≤
            A * dist (atlas.nativeCharts c s i y) (atlas.nativeCharts c s i p) := by
  classical
  by_cases hL : Nonempty L
  · choose M_ij δ_ij hM_nn hδ_pos hpair using fun q : L × L ↦
      single_chart_pair_transition_lipschitz (atlas.chart q.1) (atlas.chart q.2)
        (atlas.smoothChart q.1) (atlas.smoothChart q.2)
        (win.window q.1) (win.window q.2) (win.closed q.1) (win.closed q.2)
        (win.inside q.1) (win.inside q.2)
    have huniv : (Finset.univ : Finset (L × L)).Nonempty := by
      obtain ⟨i₀⟩ := hL
      exact ⟨(i₀, i₀), Finset.mem_univ _⟩
    let A : ℝ := max 1 ((Finset.univ : Finset (L × L)).sup' huniv M_ij)
    let ε : ℝ := (Finset.univ : Finset (L × L)).inf' huniv δ_ij
    have hA1 : 1 ≤ A := le_max_left 1 _
    have hεpos : 0 < ε := (Finset.lt_inf'_iff huniv).2 fun q _ ↦ hδ_pos q
    refine ⟨A, ε, hA1, hεpos, ?_⟩
    intro c s i j p y hpj hpi hyi hscaled
    have hsrc_i : y ∈ (atlas.chart i).source := hyi
    have hdist_i : dist (atlas.chart i y) (atlas.chart i p) ≤ δ_ij (i, j) := by
      have hscale_eq :
          (s : ℝ) * dist (atlas.nativeCharts c s i y) (atlas.nativeCharts c s i p) =
            dist (atlas.chart i y) (atlas.chart i p) := by
        change (s : ℝ) * dist (nativeChart (atlas.chart i) (c i) s y)
          (nativeChart (atlas.chart i) (c i) s p) = _
        rw [nativeChart_dist_eq, ← mul_assoc, mul_inv_cancel₀ s.2.ne', one_mul]
      rw [← hscale_eq]
      exact hscaled.trans (Finset.inf'_le δ_ij (Finset.mem_univ (i, j)))
    obtain ⟨hyj, hlip⟩ := hpair (i, j) p y hpi hpj hsrc_i hdist_i
    refine ⟨hyj, ?_⟩
    have hMA : M_ij (i, j) ≤ A :=
      (Finset.le_sup' M_ij (Finset.mem_univ (i, j))).trans (le_max_right 1 _)
    change dist (nativeChart (atlas.chart j) (c j) s y) (nativeChart (atlas.chart j) (c j) s p) ≤
      A * dist (nativeChart (atlas.chart i) (c i) s y) (nativeChart (atlas.chart i) (c i) s p)
    rw [nativeChart_dist_eq, nativeChart_dist_eq]
    calc
      (s : ℝ)⁻¹ * dist (atlas.chart j y) (atlas.chart j p)
          ≤ (s : ℝ)⁻¹ * (M_ij (i, j) * dist (atlas.chart i y) (atlas.chart i p)) :=
            mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr s.2.le)
      _ ≤ (s : ℝ)⁻¹ * (A * dist (atlas.chart i y) (atlas.chart i p)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hMA dist_nonneg) (inv_nonneg.mpr s.2.le)
      _ = A * ((s : ℝ)⁻¹ * dist (atlas.chart i y) (atlas.chart i p)) := by ring
  · refine ⟨1, 1, le_rfl, zero_lt_one, ?_⟩
    intro _ _ i
    exact (hL ⟨i⟩).elim

omit [DecidableEq L] in
/-- Pre-state amplitude threshold discharging both the immersion lower bound
`α ^ 2 * ‖w‖ ^ 2 ≤ ‖fderiv ℝ G z w‖ ^ 2` and the derivative jet upper bound
`(Real.sqrt ref) ^ j * ‖iteratedFDeriv ℝ (j + 1) G z‖ ≤ max L_map 1` on
`live.obs o` directly from `PhysicalCorrectionOrderAt` and `PhysicalIterationStandard`. -/
theorem reached_site_carrier_map_prices
    (par : PhysicalFeedbackParameters n stage) :
    ∃ limit : Pos,
      ∀ (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
        (centers : L → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock)
        (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
        (Fstar : M → Y) (sm : ContMDiff IM IY ∞ Fstar)
        (μ L_map α ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (_floor : 0 < α)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase0 : L → Reg → X → ℝ) (tune0 : L → Reg → ℝ)
        (Q : ℕ),
        PhysicalCorrectionOrderAt atlas centers scale blocks g Fstar μ L_map α ρ stage Q p →
        PhysicalIterationStandard atlas centers scale hs blocks g Fstar ((scale : ℝ) * μ) stage p →
        (blocks stage).ε = blockExponent stage / 2048 →
        p.amplitude ≤ (limit : ℝ) →
        ∀ (φ : Reg → M → ℝ) (tune : Reg → ℝ),
          let base := physicalMixedSite atlas win centers scale hs (blocks stage) g Fstar sm
            μ mp unit stage par.β par.beta_pos.le par.fine_width p phase0 tune0
          let site := base.withMaterialPhases φ tune
          let ref := base.amplitude ^ (blockExponent stage + 2 * par.β)
          ∀ o : L, let G := site.G ∘ ((site.chart o).symm : X → M)
            (∀ z ∈ site.obs o, ∀ w : X, α ^ 2 * ‖w‖ ^ 2 ≤ ‖fderiv ℝ G z w‖ ^ 2) ∧
            (∀ j ≤ Q, ∀ z ∈ site.obs o,
              (Real.sqrt ref) ^ j * ‖iteratedFDeriv ℝ (j + 1) G z‖ ≤ max L_map 1) := by
  obtain ⟨limDraw, hdraw⟩ := installed_draw_width (M := M) par
  refine ⟨⟨min (limDraw : ℝ) 1, lt_min limDraw.2 zero_lt_one⟩, ?_⟩
  intro atlas win centers scale hs blocks g Fstar sm μ L_map α ρ mp unit floor p
    phase0 tune0 Q source std exp hamp φ tune base site ref o G
  have hamp1 : p.amplitude ≤ 1 := hamp.trans (min_le_right _ _)
  have href_le : ref ≤ p.amplitude ^ blockExponent stage := by
    apply Real.rpow_le_rpow_of_exponent_ge p.positive hamp1
    linarith [par.beta_pos]
  let w : Pos := ⟨Real.sqrt ref, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
  have hw_le : (w : ℝ) ≤ Real.sqrt (p.amplitude ^ blockExponent stage) :=
    Real.sqrt_le_sqrt href_le
  have hreg := (hdraw p (blocks stage).ε std.2 exp (hamp.trans (min_le_left _ _)) w hw_le).2
  have hw_le_reg : (w : ℝ) ≤ (registeredPrimaryWidth w : ℝ) := by
    nlinarith [registeredPrimaryWidth_sq w, w.2, (registeredPrimaryWidth w).2]
  have hwindow : Real.sqrt ref ≤ p.width * p.amplitude ^ (blocks stage).ε :=
    hw_le_reg.trans hreg
  have hmap := source.carrier_map_prices hs floor o (site.obs o) (site.obs o)
    Subset.rfl Subset.rfl (Real.sqrt ref) (Real.sqrt_nonneg _) hwindow
  exact ⟨hmap.2.2.1, hmap.2.2.2⟩

/-- Pre-state visible mixed-carrier oracle at any reached physical site:
quantifies `(rates, kernel, stable, det, limit)` strictly BEFORE
`(centers, scale, hs, blocks, g, Fstar, sm, μ, ρ, p, family, s, ...)`,
automatically discharging BOTH the chart-transition Lipschitz bound (via
`exists_atlas_window_transition_lipschitz`) AND the `site.G` immersion and
derivative-jet bounds (via `reached_site_carrier_map_prices`), and returning
`Nonempty (MaterialGridCarrierSource ...)` for **all three stages `i : Fin 3`**
and **all mixed words `2 ≤ l.support.card`**. -/
theorem exists_visible_carrier_oracle_at_reached_site
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ Cov) (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (collar : MaterialPhaseCollar atlas win.window)
    (par : PhysicalFeedbackParameters n stage) (positive : 0 < levels)
    (J : ℕ) (jp : 1 ≤ J)
    {fee value graph row inverse α L_map : ℝ}
    (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∃ rates : MixedInverseRates, ∃ kernel : MaterialGridKernelCosts,
    MaterialGridKernelCosts.rates basis rates = rates ∧
    ∃ det : ℝ, 1 ≤ det ∧ ∃ limit : Pos,
      ∀ (centers : L → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock)
        (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
        (Fstar : M → Y) (sm : ContMDiff IM IY ∞ Fstar)
        (μ ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase0 : L → Reg → X → ℝ) (tune0 : L → Reg → ℝ)
        {order Q : ℕ},
        J ≤ order → J ≤ Q →
        PhysicalCorrectionOrderAt atlas centers scale blocks g Fstar μ L_map α ρ stage Q p →
        PhysicalIterationStandard atlas centers scale hs blocks g Fstar ((scale : ℝ) * μ) stage p →
        (blocks stage).ε = blockExponent stage / 2048 →
        p.amplitude ≤ (limit : ℝ) →
        let base := physicalMixedSite atlas win centers scale hs (blocks stage) g Fstar sm
          μ mp unit stage par.β par.beta_pos.le par.fine_width p phase0 tune0
        let h := base.amplitude
        let e := blockExponent stage
        let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
        let ref := h ^ (e + 2 * par.β)
        ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
        ∀ (family : Fin levels → PhysicalBand n M)
          (s : Fin levels → ℝ) {Bank : Fin levels → Type*} [∀ t, Fintype (Bank t)]
          (slot : ∀ t, Fin (family t).count ↪ Bank t),
        let Key := Σ t, Bank t
        let idx := historyRetainedIndex family slot
        let width := fun a : Key => bandWidth par levels h (a.1.val + 1)
        let U := PhysicalBand.total family s
        ∀ (owner : Key → L) (center point : Key → X) (active : Key → Set X)
          (pencil : Key → Cov → Matrix (Fin n) (Fin n) ℝ) (draw : Key → X → Cov),
        let zone := historyVisibleZone base.chart owner point active halo
        let chart := fun a => base.chart (owner a)
        let frozen := fun a b =>
          let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
          (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
        (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆ active a) →
        (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆
          (chart a).target ∩ (chart a).symm ⁻¹' base.window (owner a)) →
        (∀ t j, (family t).wavelength j = (bandWidth par levels h (t.val + 1)) ^ 2) →
        (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
          (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
          ∃ a ∈ full.support,
            let coeff := fun b : Key => (full b : ℝ) * (ref / (width b) ^ 2)
            (∀ b ∈ full.support, 0 < ref ∧ ref ≤ (width b) ^ 2 ∧
              h ^ (2 * par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
            h ^ par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
        let src := fun j => owner (idx j)
        let letter := fun j => draw (idx j) (point (idx j))
        let offset := fun j => -(letter j (point (idx j)))
        let φ := historyPad (fun j =>
          (collar.affine base.center base.scale (src j) (letter j) (offset j)).phase) 0
        let tune := historyPad (PhysicalBand.wave family) 1
        let site := base.withMaterialPhases φ tune
        ∀ cover : MixedPrimaryCover site U,
        (∀ j, let a := idx j
          point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
          (∀ x ∈ (site.chart (cover.source j)).symm '' cover.body j,
            x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
          ∀ q₀ ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a q₀‖ ≤ value ∧
            ‖letter j - draw a q₀‖ ≤ (fee / (u : ℝ)) * dist (point a) q₀) →
        ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
          (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
        (∀ a, (N a).stress = tensor ∧
          PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
          closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
        (∀ j, let a := idx j
          ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
            |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
              ((N a).row (point a)) old ξ).det|) →
        ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3),
        (1 ≤ i.val → site.uses V (site.forcing U U U 0)) →
        (2 ≤ i.val → site.uses Z (site.forcing U V U 1)) →
        ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
        ∀ (o : L) (cell : Fin n → ℤ),
        let z := nativeGridCenter (origins o) mesh cell
        let ball₀ := closedBall z (materialGridRadius n mesh)
        let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
        let palette := fourierCellPrimaryPalette site U cover o
          (nativeGridPaletteWindow site origins mesh o cell)
        ball₀ ⊆ site.obs o →
        ∀ l ∈ selectedReturnWordSet palette (i.val + 2) mask (site.forcing U V Z i o),
          2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel J o l z
            (materialGridRadius n mesh) (e + 2 * par.β)
            (materialCenterReserve h par.detLoss det)) := by
  obtain ⟨A, ε, hA1, hεpos, hlip⟩ := exists_atlas_window_transition_lipschitz atlas win
  obtain ⟨rates, kernel, hstable, det, hdet, limVis, hvis⟩ :=
    history_visible_carrier (k := k) (levels := levels) (S := S)
      tensor dual basis atlas win carried collar par positive J jp
      (A := A) (ε := ε) (fee := fee) (value := value) (graph := graph)
      (row := row) (inverse := inverse) (α := α) (feeG := max L_map 1)
      hA1 hεpos fnn vn hg rn up ap
  obtain ⟨limMap, hmap⟩ := reached_site_carrier_map_prices (L := L) (M := M) par
  refine ⟨A, hA1, rates, kernel, hstable, det, hdet,
    ⟨min (limVis : ℝ) (limMap : ℝ), lt_min limVis.2 limMap.2⟩, ?_⟩
  intro centers scale hs blocks g Fstar sm μ ρ mp unit p phase0 tune0 order Q hJord hJQ
    source std exp hamp base h e halo ref u hu family s Bank _ slot Key idx width U
    owner center point active pencil draw zone chart frozen hact hwin hwave hdetTest
    src letter offset φ tune site cover hcover N metric domain hN hold V Z i hV hZ
    origins mesh hmesh o cell z ball₀ mask palette hball l hl hcard
  have hampVis : base.amplitude ≤ (limVis : ℝ) := hamp.trans (min_le_left _ _)
  have hampMap : p.amplitude ≤ (limMap : ℝ) := hamp.trans (min_le_right _ _)
  have htrans : ∀ (i₀ j₀ : L) (p₀ y₀ : M),
      p₀ ∈ base.window j₀ → p₀ ∈ base.window i₀ → y₀ ∈ (base.chart i₀).source →
      (base.scale : ℝ) * dist (base.chart i₀ y₀) (base.chart i₀ p₀) ≤ ε →
      y₀ ∈ (base.chart j₀).source ∧
        dist (base.chart j₀ y₀) (base.chart j₀ p₀) ≤ A * dist (base.chart i₀ y₀) (base.chart i₀ p₀) :=
    fun i₀ j₀ p₀ y₀ hpj hpi hyi hd ↦ hlip centers scale i₀ j₀ p₀ y₀ hpj hpi hyi hd
  have hmapBound := hmap atlas win centers scale hs blocks g Fstar sm μ L_map α ρ
    mp unit ap p phase0 tune0 Q source std exp hampMap φ tune
  exact hvis base rfl rfl hampVis htrans u hu family s slot owner center point active pencil draw
    hact hwin hwave hdetTest cover hcover hJord hJQ N metric domain hN hold hmapBound
    V Z i hV hZ origins mesh hmesh o cell hball l hl hcard

end VisibleCarrierOracle

/-! ## Part C: `HistoryPaletteBound` → `roomPaletteBound` Bridge -/

section RoomPaletteBridge

set_option backward.isDefEq.respectTransparency false

variable {n stage levels : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

omit [Fintype L] [DecidableEq L] [T2Space M] [CompactSpace M] in
/-- Monotonicity of `RegisteredGridSpectrum.roomPaletteBound` under partition
support and palette inclusion. -/
theorem roomPaletteBound_of_palette_subset
    {κ Cut : Type*} [DecidableEq κ]
    {base : MixedPhysicalSite κ L n M} {phase : κ → M → ℝ} {wave : κ → ℝ}
    {U V₁ Z₁ V₂ Z₂ : MixedPhysicalWeight κ n M} {i₁ i₂ : Fin 3}
    {G₁ : RegisteredGridSpectrum (base.withMaterialPhases phase wave) U V₁ Z₁ i₁ Cut}
    {G₂ : RegisteredGridSpectrum (base.withMaterialPhases phase wave) U V₂ Z₂ i₂ Cut}
    {cover : MixedPrimaryCover (base.withMaterialPhases phase wave) U}
    (hpart : ∀ t, tsupport (G₂.partition t) ⊆ tsupport (G₁.partition t))
    (hpal : ∀ t, G₂.palette t ⊆ G₁.palette t)
    (hbound : RegisteredGridSpectrum.roomPaletteBound base phase wave G₁ cover) :
    RegisteredGridSpectrum.roomPaletteBound base phase wave G₂ cover := by
  intro x
  obtain ⟨P, hcard, hsub⟩ := hbound x
  exact ⟨P, hcard, fun t ht ↦ (hpal t).trans (hsub t (hpart t ht))⟩

omit [DecidableEq L] in
/-- At the quadratic stage (`i = 0`), the cell-occupied letter palette on the
compact source body is contained in `fourierCellPrimaryPalette` on the
corresponding `nativeGridPaletteWindow`. -/
theorem occupiedFeedbackPalette_subset_fourierCellPrimaryPalette
    {κ : Type*} [DecidableEq κ]
    (site : MixedPhysicalSite κ L n M) (origin : L → X) (mesh : Pos)
    (o : L) (cell : Fin n → ℤ)
    (U : MixedPhysicalWeight κ n M) (cover : MixedPrimaryCover site U) :
    occupiedFeedbackPalette U U U 0
        ((site.chart o).symm '' physicalGridSourceBody site.atlas site.center site.scale origin mesh o cell) ⊆
      fourierCellPrimaryPalette site U cover o
        (nativeGridPaletteWindow site origin mesh o cell) := by
  classical
  intro l hl
  have h10 : ¬(1 ≤ (0 : ℕ)) := by decide
  have h20 : ¬(2 ≤ (0 : ℕ)) := by decide
  have hl' : l ∈ U.occupiedLetters
      ((site.chart o).symm '' physicalGridSourceBody site.atlas site.center site.scale origin mesh o cell) := by
    simpa only [occupiedFeedbackPalette, Fin.val_zero, h10, h20, ↓reduceIte, Finset.union_empty] using hl
  obtain ⟨a, ha_occ, hla⟩ := Finset.mem_biUnion.mp hl'
  obtain ⟨_, x, ⟨z, hzBody, rfl⟩, hxSupp⟩ := Finset.mem_filter.mp ha_occ
  have hlEq : l = cover.primary a := by
    rcases cover.label a with hpos | hneg
    · rw [hpos] at hla
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset hla)
    · rw [hneg] at hla
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset hla)
  have hxBody : (site.chart o).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a := by
    rcases hxSupp with hr | hi
    · exact cover.realBody a hr
    · exact cover.imagBody a hi
  have hzWin : z ∈ nativeGridPaletteWindow site origin mesh o cell :=
    (nativeGridPaletteWindow_spec site origin mesh o cell).2.2 hzBody
  rw [hlEq]
  exact Finset.mem_image.mpr
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, z, hzWin, hxBody⟩, rfl⟩

/-- Clean pre-state wrapper around `HistoryPaletteBound.history_palette_bound`
discharging `RegisteredGridSpectrum.roomPaletteBound` for `historyMixedSpectrum`
across all three stages `i : Fin 3` at any reached physical site. -/
theorem historyMixedSpectrum_roomPaletteBound_at_reached_site
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ o, tsupport (atlas.part o) ⊆ win.window o)
    (par : PhysicalFeedbackParameters n stage) (positive : 0 < levels) :
    ∃ limit : Pos,
      ∀ (base : MixedPhysicalSite Reg L n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ),
        base.atlas = atlas → base.window = win.window → base.amplitude ≤ (limit : ℝ) →
        let site := base.withMaterialPhases phase wave
        let h := base.amplitude
        let e := blockExponent stage
        ∀ (w : Pos), (w : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
        ∀ {Room Test : Type*} [Fintype Room] [Fintype Test],
        ∀ (owner : Room → L) (center : Room → X) (overlap : ℕ),
        (∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : Room =>
          owner i = b ∧ dist x (center i) ≤ (w : ℝ))).card ≤ overlap) →
        ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
          (sheets slots : Room → ℕ) (maxSheet maxSlot : ℕ),
        (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
        ∀ step : Fin levels → Pos,
        let d := fun t : Fin levels => bandWidth par levels h (t.val + 1)
        (∀ t, (step t : ℝ) = d t * h ^ par.β) →
        ∀ (dv : Test → ℕ) (power : Test → Pos),
        let roomCap := Fintype.card L * (history_room_net n).choose.card * overlap
        let count := samplingGridCountRate n ((levels * roomCap) * maxSheet * maxSlot) 2 dv power
        ∀ (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover site U)
          (ix : Fin U.weight.count ↪ (Σ t, HistoryLayerLabels K compact sheets slots (step t))),
        let room := fun j => (ix j).2.1
        let point := fun j => physicalLatticeSite (step (ix j).1 : ℝ) (ix j).2.2.2.1.val
        cover.countRate = count.coefficient → (cover.loss : ℝ) = (count.loss : ℝ) * (par.β + par.η) →
        (∀ j, point j ∈ closedBall (center (room j)) (4 * (w : ℝ)) ∧
          ∀ x ∈ (site.chart (cover.source j)).symm '' cover.body j,
            x ∈ site.window (owner (room j)) ∧
            ‖site.chart (owner (room j)) x - point j‖ ≤ d (ix j).1 * (2 / h ^ par.β)) →
        ∀ (origin : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
        ∀ (box : Finset (Fin n → ℤ))
          (enough : ∀ i x, x ∈ tsupport (site.atlas.part i) →
            gridCardinalStencil (nativeChart (site.chart i) (origin i) mesh x) ⊆ box)
          (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
          (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
          (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)),
        let G := historyMixedSpectrum site origin mesh box enough U V Z i cover priorB priorC
        RegisteredGridSpectrum.roomPaletteBound base phase wave G cover := by
  obtain ⟨limit, hpal⟩ := history_palette_bound (L := L) (M := M) atlas win par positive
  refine ⟨limit, ?_⟩
  intro base phase wave ha hw hamp site h e w hwEq Room Test _ _ owner center overlap hov
    K compact sheets slots maxSheet maxSlot hs haS step d hstep dv power roomCap count
    U cover ix room point hrate hloss hheld origin mesh hmesh box enough V Z i priorB priorC G
  have hcarry : ∀ o, tsupport (base.atlas.part o) ⊆ base.window o := by
    intro o; rw [ha, hw]; exact carried o
  exact hpal base phase wave ha hw hamp hcarry w hwEq owner center overlap
    (fun b x ↦ by convert hov b x)
    K compact sheets slots maxSheet maxSlot hs haS step hstep dv power
    U cover ix hrate hloss hheld origin mesh hmesh box enough V Z i priorB priorC

/-- Connects `HistoryPaletteBound.history_palette_bound` directly to Round 2's
`standardQuadraticGridSpectrum` at `i = 0`, discharging
`RegisteredGridSpectrum.roomPaletteBound base phase wave (standardQuadraticGridSpectrum ...) cover`
from the exact same pre-state threshold `limit`. -/
theorem standardQuadraticGridSpectrum_roomPaletteBound
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ o, tsupport (atlas.part o) ⊆ win.window o)
    (par : PhysicalFeedbackParameters n stage) (positive : 0 < levels) :
    ∃ limit : Pos,
      ∀ (base : MixedPhysicalSite Reg L n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ),
        base.atlas = atlas → base.window = win.window → base.amplitude ≤ (limit : ℝ) →
        let site := base.withMaterialPhases phase wave
        let h := base.amplitude
        let e := blockExponent stage
        ∀ (w : Pos), (w : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
        ∀ {Room Test : Type*} [Fintype Room] [Fintype Test],
        ∀ (owner : Room → L) (center : Room → X) (overlap : ℕ),
        (∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : Room =>
          owner i = b ∧ dist x (center i) ≤ (w : ℝ))).card ≤ overlap) →
        ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
          (sheets slots : Room → ℕ) (maxSheet maxSlot : ℕ),
        (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
        ∀ step : Fin levels → Pos,
        let d := fun t : Fin levels => bandWidth par levels h (t.val + 1)
        (∀ t, (step t : ℝ) = d t * h ^ par.β) →
        ∀ (dv : Test → ℕ) (power : Test → Pos),
        let roomCap := Fintype.card L * (history_room_net n).choose.card * overlap
        let count := samplingGridCountRate n ((levels * roomCap) * maxSheet * maxSlot) 2 dv power
        ∀ (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover site U)
          (ix : Fin U.weight.count ↪ (Σ t, HistoryLayerLabels K compact sheets slots (step t))),
        let room := fun j => (ix j).2.1
        let point := fun j => physicalLatticeSite (step (ix j).1 : ℝ) (ix j).2.2.2.1.val
        cover.countRate = count.coefficient → (cover.loss : ℝ) = (count.loss : ℝ) * (par.β + par.η) →
        (∀ j, point j ∈ closedBall (center (room j)) (4 * (w : ℝ)) ∧
          ∀ x ∈ (site.chart (cover.source j)).symm '' cover.body j,
            x ∈ site.window (owner (room j)) ∧
            ‖site.chart (owner (room j)) x - point j‖ ≤ d (ix j).1 * (2 / h ^ par.β)) →
        ∀ (origin : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
        let G := standardQuadraticGridSpectrum site U cover.hasLetterOrder origin mesh
        RegisteredGridSpectrum.roomPaletteBound base phase wave G cover := by
  obtain ⟨limit, hhist⟩ :=
    historyMixedSpectrum_roomPaletteBound_at_reached_site (L := L) (M := M) atlas win carried par positive
  refine ⟨limit, ?_⟩
  intro base phase wave ha hw hamp site h e w hwEq Room Test _ _ owner center overlap hov
    K compact sheets slots maxSheet maxSlot hs haS step d hstep dv power roomCap count
    U cover ix room point hrate hloss hheld origin mesh hmesh G
  let box := standardQuadraticGridBox site.atlas site.center site.scale origin mesh
  let enough := standardQuadraticGridBox_spec site.atlas site.center site.scale origin mesh
  let G_hist := historyMixedSpectrum site origin mesh box enough U U U 0 cover
    (fun h0 ↦ by simp at h0) (fun h0 ↦ by simp at h0)
  have hbound : RegisteredGridSpectrum.roomPaletteBound base phase wave G_hist cover :=
    hhist base phase wave ha hw hamp w hwEq owner center overlap hov
      K compact sheets slots maxSheet maxSlot hs haS step hstep dv power
      U cover ix hrate hloss hheld origin mesh hmesh box enough U U 0
      (fun h0 ↦ by simp at h0) (fun h0 ↦ by simp at h0)
  exact roomPaletteBound_of_palette_subset (G₁ := G_hist) (G₂ := G)
    (fun _ ↦ Subset.rfl)
    (fun t ↦ occupiedFeedbackPalette_subset_fourierCellPrimaryPalette site origin mesh t.1.1 t.1.2 U cover)
    hbound

omit [T2Space M] in
/-- Smooth-mean-shift invariance of `roomPaletteBound` on `standardQuadraticGridSpectrum`:
requires ZERO extra hypotheses because `standardQuadraticGridSpectrum` for
`U.shiftMean δM hδM` has identical partition and palette, and `cover.shiftMean δM hδM`
has identical `countRate` and `loss`. -/
theorem standardQuadraticGridSpectrum_roomPaletteBound_shiftMean
    {κ : Type*} [DecidableEq κ]
    (base : MixedPhysicalSite κ L n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (U : MixedPhysicalWeight κ n M)
    (cover : MixedPrimaryCover (base.withMaterialPhases phase wave) U)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (origin : L → X) (mesh : Pos)
    (hbound : RegisteredGridSpectrum.roomPaletteBound base phase wave
      (standardQuadraticGridSpectrum (base.withMaterialPhases phase wave) U cover.hasLetterOrder origin mesh)
      cover) :
    RegisteredGridSpectrum.roomPaletteBound base phase wave
      (standardQuadraticGridSpectrum (base.withMaterialPhases phase wave)
        (U.shiftMean δM hδM) (cover.shiftMean δM hδM).hasLetterOrder origin mesh)
      (cover.shiftMean δM hδM) :=
  hbound

omit [T2Space M] in
/-- Direct smooth-displacement corollary of `standardQuadraticGridSpectrum_roomPaletteBound_shiftMean`
for `V = U.displaced Bw Cw x y`. -/
theorem standardQuadraticGridSpectrum_roomPaletteBound_displaced
    {κ : Type*} [DecidableEq κ]
    (base : MixedPhysicalSite κ L n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (U : MixedPhysicalWeight κ n M)
    (cover : MixedPrimaryCover (base.withMaterialPhases phase wave) U)
    (Bw Cw : QuarticWeight n M) (x y : ℝ)
    (origin : L → X) (mesh : Pos)
    (hbound : RegisteredGridSpectrum.roomPaletteBound base phase wave
      (standardQuadraticGridSpectrum (base.withMaterialPhases phase wave) U cover.hasLetterOrder origin mesh)
      cover) :
    RegisteredGridSpectrum.roomPaletteBound base phase wave
      (standardQuadraticGridSpectrum (base.withMaterialPhases phase wave)
        (U.displaced Bw Cw x y) (cover.displaced Bw Cw x y).hasLetterOrder origin mesh)
      (cover.displaced Bw Cw x y) :=
  hbound

end RoomPaletteBridge

end CriticalEmbedding.Convergence
end
