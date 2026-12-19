import CriticalEmbedding.Feedback.MeasuredMaterialGeometry
import CriticalEmbedding.Feedback.NormalPriceRows
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices
import CriticalEmbedding.Convergence.PhysicalComparisonFirstArray
import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars

/-!
# Root-Room Geometry to Weighted Hermite Bridge (`Neon2RootGeometryToHermite`)

Ultra-lightweight zero-`Coefficients/` bridge converting the room outputs of
`Neon2TwoBandRootEntrance` (`NormalMeanChart ... site.reference (site.chart o) site.σ`,
`PurchasedNormalRowBounds N₁ met ord room t_row B_row I_row`, `FirstArrayOrderAt`, and
observation-set inclusions) directly into the exact geometric inputs of W3's
`raw_driven_weighted_ownerSolve_of_room_and_folded_source`:

1. **`NormalMeanChart.rescaleToSiteG`**: rescales `N₁ : NormalMeanChart S qFrame site.reference (site.chart o) site.σ`
   into `NormalMeanChart S qFrame site.G (site.chart o) site.slope` with definitionally identical
   `domain`, `stress`, `metric`, `row`, `frame`, and `forcing`.
2. **`physicalSourceRowGeometry_of_normalMeanChart`**: directly produces
   `PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ (site.chart o).symm) N₁.frame (fun _ => id) Ω Ω w 1 ord cG G₀ R₀ R_B 2 1`
   with pure pre-state constants `R₀ = (∑ l, ‖physicalNormalColumnRead N₁.stress l‖) * B_row` and
   `R_B = 1 + I_row`.
3. **`carrier_map_prices_of_firstArray`**: delivers `cG = α ^ 2` and `G₀ = max L 1` up to ANY
   arbitrary order `N` from `PhysicalAnalyticState` + the higher-order first-array table
   (ZERO `chartComparisonDemand` at order `N`!).
4. **`hermite_room_balls_of_observed`**: converts `P_win ⊆ site.obs o` + `closedBall c (w / 2) ⊆ P_win`
   + `site.obs o ⊆ sourceInterior` directly into W3's `hballP`, `hballWin`, and `hballRim`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2RootGeometryToHermite

open CriticalEmbedding.Reference
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance rghDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance rghDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance rghChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance rghChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: Exact Rescaling `NormalMeanChart ... site.reference site.σ → site.G site.slope` -/

section RescaleAndRowGeometry

variable {κ «ι» M : Type*} {S : Type} {n qFrame : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)

private theorem normal_range_const_smul {f : X → Y} {O : Set X} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) {s : ℝ} (hs : s ≠ 0) {z : X} (hz : z ∈ O) :
    LinearMap.range (fderiv ℝ (fun y => s • f y) z).toLinearMap =
      LinearMap.range (fderiv ℝ f z).toLinearMap := by
  have hd := ((hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hfd : fderiv ℝ (fun y => s • f y) z = s • fderiv ℝ f z := (hd.const_smul s).fderiv
  rw [hfd]
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨s • v, by change (fderiv ℝ f z) (s • v) = s • (fderiv ℝ f z) v; rw [map_smul]⟩
  · rintro ⟨v, rfl⟩
    refine ⟨s⁻¹ • v, ?_⟩
    change s • (fderiv ℝ f z) (s⁻¹ • v) = (fderiv ℝ f z) v
    rw [map_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- Rescale a `NormalMeanChart` from `(site.reference, site.σ)` to `(site.G, site.slope)` with
definitionally identical `domain`, `support`, `stress`, `metric`, `row`, `frame`, and `forcing`. -/
def rescaleNormalMeanChartToSiteG
    (site : MixedPhysicalSite κ «ι» n M) (o : «ι»)
    (N₁ : NormalMeanChart S qFrame site.reference (site.chart o) site.σ) :
    NormalMeanChart S qFrame site.G (site.chart o) site.slope where
  domain := N₁.domain
  openDomain := N₁.openDomain
  inside := N₁.inside
  support := N₁.support
  compact := N₁.compact
  buffered := N₁.buffered
  stress := N₁.stress
  metric := N₁.metric
  row := N₁.row
  frame := N₁.frame
  forcing := N₁.forcing
  metricSmooth := N₁.metricSmooth
  rowSmooth := N₁.rowSmooth
  frameSmooth := N₁.frameSmooth
  forcingSmooth := N₁.forcingSmooth
  positive := N₁.positive
  onto := N₁.onto
  vanishes := N₁.vanishes
  normal := by
    have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have hf : ContDiffOn ℝ ∞ (site.reference ∘ ((site.chart o).symm : X → M)) N₁.domain :=
      ((site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono N₁.inside
    have hs : (site.scale : ℝ)⁻¹ ≠ 0 := inv_ne_zero site.scale.property.ne'
    intro z hz b
    have hcomp : site.G ∘ ((site.chart o).symm : X → M) =
        fun y => (site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart o).symm : X → M)) y := rfl
    rw [hcomp, normal_range_const_smul N₁.openDomain hf hs hz]
    exact N₁.normal z hz b
  shape := by
    have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have hf : ContDiffOn ℝ ∞ (site.reference ∘ ((site.chart o).symm : X → M)) N₁.domain :=
      ((site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono N₁.inside
    have hs : (site.scale : ℝ)⁻¹ ≠ 0 := inv_ne_zero site.scale.property.ne'
    have hcomp : site.G ∘ ((site.chart o).symm : X → M) =
        fun y => (site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart o).symm : X → M)) y := rfl
    have hfdEq : EqOn (fderiv ℝ (fun y => (site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart o).symm : X → M)) y))
        (fun y => (site.scale : ℝ)⁻¹ • fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M)) y) N₁.domain := by
      intro y hy
      exact (((hf.contDiffAt (N₁.openDomain.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.const_smul (site.scale : ℝ)⁻¹).fderiv
    have hfdSmooth : ContDiffOn ℝ ∞ (fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M))) N₁.domain :=
      hf.fderiv_of_isOpen N₁.openDomain (m := ∞) (by simp)
    have hprojEq : ∀ {S₁ S₂ : Submodule ℝ Y} [S₁.HasOrthogonalProjection] [S₂.HasOrthogonalProjection],
        S₁ = S₂ → ∀ u, S₁.starProjection u = S₂.starProjection u := by
      intro S₁ S₂ _ _ h; subst h; intro u; rfl
    intro z hz v w
    change N₁.row z (N₁.stress.symm (symmetricSquareProduct X v w)) =
      site.slope⁻¹ • (N₁.frame z).adjoint
        ((LinearMap.range (fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M)) z).toLinearMap)ᗮ.starProjection
          (fderiv ℝ (fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M))) z v w))
    rw [hcomp, hprojEq (congrArg Submodule.orthogonal (normal_range_const_smul N₁.openDomain hf hs hz))]
    have h2 : fderiv ℝ (fderiv ℝ (fun y => (site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart o).symm : X → M)) y)) z =
        (site.scale : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M))) z := by
      have h1 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hfdEq.eventuallyEq_of_mem (N₁.openDomain.mem_nhds hz))
      have hhd := ((hfdSmooth.contDiffAt (N₁.openDomain.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      exact h1.trans (hhd.const_smul (site.scale : ℝ)⁻¹).fderiv
    rw [h2]
    change N₁.row z (N₁.stress.symm (symmetricSquareProduct X v w)) =
      site.slope⁻¹ • (N₁.frame z).adjoint
        ((LinearMap.range (fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M)) z).toLinearMap)ᗮ.starProjection
          ((site.scale : ℝ)⁻¹ • (fderiv ℝ (fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M))) z v w)))
    rw [map_smul, map_smul, smul_smul,
      show site.slope⁻¹ * (site.scale : ℝ)⁻¹ = site.σ⁻¹ by
        change site.slope⁻¹ * (site.scale : ℝ)⁻¹ = ((site.scale : ℝ) * site.slope)⁻¹
        rw [mul_inv, mul_comm]]
    exact N₁.shape z hz v w

/-- **Exact `PhysicalSourceRowGeometry` Constructor for W3's Weighted Hermite Solver**:
Converts `NormalMeanChart` + `PurchasedNormalRowBounds` + immersion/position jet bounds on an
open subset `Ω ⊆ N₁.domain ∩ room` directly into W3's exact `PhysicalSourceRowGeometry` input
at scale `(w, 1)` with pure pre-state constants
`R₀ = (∑ l, ‖physicalNormalColumnRead N₁.stress l‖) * B_row`, `R_B = 1 + I_row`, `F₀ = 2`, `E₀ = 1`. -/
theorem physicalSourceRowGeometry_of_normalMeanChart
    (site : MixedPhysicalSite κ «ι» n M) (o : «ι»)
    (N₁ : NormalMeanChart S qFrame site.reference (site.chart o) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S)
    {ord : ℕ} {room : Set X} {t_row B_row I_row : ℝ}
    (paid : PurchasedNormalRowBounds N₁ met ord room t_row B_row I_row)
    (Ω : Set X) (hOpen : IsOpen Ω) (hSubDom : Ω ⊆ N₁.domain) (hSubRoom : Ω ⊆ room)
    (w : Pos) (fitW : (w : ℝ) ≤ 2 * t_row)
    {cG G₀ : ℝ} (hcG : 0 < cG)
    (hGram : ∀ z ∈ Ω, ∀ v : X, cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M)) z v‖ ^ 2)
    (hPos : ∀ k ≤ ord, ∀ z ∈ Ω, (w : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (site.G ∘ ((site.chart o).symm : X → M)) z‖ ≤ G₀) :
    let Fc := site.G ∘ ((site.chart o).symm : X → M)
    let idF := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    let R₀ := (∑ l : Fin qFrame, ‖physicalNormalColumnRead N₁.stress l‖) * B_row
    PhysicalSourceRowGeometry N₁.stress site.slope Fc N₁.frame idF Ω Ω w 1 ord cG G₀ R₀ (1 + I_row) 2 1 := by
  intro Fc idF R₀
  let N_G := rescaleNormalMeanChartToSiteG site o N₁
  have hhe := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hGsmooth : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun z : Y => (site.scale : ℝ)⁻¹ • z) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  have hFcSmooth : ContDiffOn ℝ ∞ Fc Ω :=
    ((hGsmooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hhe)).contDiffOn).mono
      (hSubDom.trans N₁.inside)
  have hInj : ∀ z ∈ Ω, Function.Injective (fderiv ℝ Fc z) := by
    intro z hz u v huv
    have h0 := hGram z hz (u - v)
    rw [map_sub, huv, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at h0
    have hnorm0 : ‖u - v‖ = 0 := by
      by_contra hne
      have hpos : 0 < cG * ‖u - v‖ ^ 2 := mul_pos hcG (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))
      linarith only [h0, hpos]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  obtain ⟨hRowW, hDerW, hFrameW⟩ := paid.2 w fitW Ω hSubRoom
  have hRowLow : WeightedJetBound 1 ⟨1, zero_lt_one⟩ Ω N_G.row B_row := by
    refine ⟨hRowW.1, ?_⟩
    intro k hk z hz
    have hle1 : k = 0 ∨ k = 1 := by omega
    rcases hle1 with rfl | rfl
    · have h0 := hRowW.2 0 (Nat.zero_le _) z hz
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      exact h0
    · have hd0 := hDerW.2 0 (Nat.zero_le _) z hz
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hd0
      rw [pow_one, norm_iteratedFDeriv_one]
      change (1 : ℝ) * ‖fderiv ℝ N_G.row z‖ ≤ B_row
      rw [one_mul]
      exact hd0
  have hInv : ∀ z ∈ Ω, ∃ R : CriticalEmbedding.E qFrame →L[ℝ] S,
      Function.RightInverse R (N_G.row z) ∧ ‖R‖ ≤ I_row := fun z hz =>
    ⟨_, (paid.1 z (hSubRoom hz)).2.1, (paid.1 z (hSubRoom hz)).2.2.1⟩
  exact (geometry_of_measured_sections N_G Ω Ω hOpen hSubDom Subset.rfl ord w (w : ℝ) 1
    cG G₀ B_row B_row 2 I_row w.property.le le_rfl (by rw [div_self w.property.ne'])
    hRowLow hRowW hFrameW hInv hFcSmooth hInj hGram hPos).2.2

end RescaleAndRowGeometry

/-! ## Section 2: Arbitrary-Order Map Bounds from `PhysicalAnalyticState` + First-Array Table -/

section FirstArrayMapPrices

variable {«ι» M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)

/-- Arbitrary-order `cG = α ^ 2` and `G₀ = max L 1` bounds on `localG = (physicalMixedSite ...).G ∘ chart.symm`
using ONLY `PhysicalAnalyticState` and the higher-order first-array table (ZERO `chartComparisonDemand`
at order `N`!). -/
theorem carrier_map_prices_of_firstArray
    {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : Pos} (hs : (s : ℝ) ≤ 1)
    {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M} {F : M → Y}
    {μ L α ρ : ℝ} {r N : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
    (hα : 0 < α)
    (hAnalytic : PhysicalAnalyticState A c s B g F μ L α ρ r p)
    (hFirstArr :
      let w := p.width * p.amplitude ^ (B r).ε
      let σ := (s : ℝ) * μ
      let D₀ := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
      ∀ i z, z ∈ A.observationSet c s i →
        ∀ j : ℕ, 2 ≤ j → j ≤ N →
          w ^ (j - 1) * ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s (B r).grade w μ F p.position D₀ i) z‖ ≤ 1)
    (i : «ι») (Ω Z : Set X) (hZ : Z ⊆ Ω) (hΩ : Ω ⊆ A.observationSet c s i)
    (ell : ℝ) (hell : 0 ≤ ell) (hWindow : ell ≤ p.width * p.amplitude ^ (B r).ε) :
    let b := p.width * p.amplitude ^ (B r).ε
    let σ := (s : ℝ) * μ
    let D₀ := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade b G.part G.chart G.cutoff p.position D₀
    let Fbar := installedPosition F Q.1 σ
    let globalG := (s : ℝ)⁻¹ • Fbar
    let localG := globalG ∘ ((G.chart i).symm : X → M)
    ContDiffOn ℝ ∞ localG Ω ∧ (∀ z ∈ Ω, Function.Injective (fderiv ℝ localG z)) ∧
      (∀ z ∈ Z, ∀ v : X, α ^ 2 * ‖v‖ ^ 2 ≤ ‖fderiv ℝ localG z v‖ ^ 2) ∧
      ∀ j ≤ N, ∀ z ∈ Z, ell ^ j * ‖iteratedFDeriv ℝ (j + 1) localG z‖ ≤ max L 1 := by
  intro b σ D₀ G Q Fbar globalG localG
  let centered := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
  have hb : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have tables := hAnalytic.native_tables hs
  have hpair : Q = smoothedCorrectionPair (B r).grade ((s : ℝ) * b)
      A.part A.chart A.cutoff p.position D₀ :=
    smoothedCorrectionPair_eq_physical A c s (B r).grade hb p.position D₀
  have hsmooth (z : X) (hz : z ∈ Ω) : ContDiffAt ℝ ∞ localG z :=
    nativeReferenceMap_smooth A c s Fbar tables.1 i z (hΩ hz)
  have hequal (z : X) (hz : z ∈ Ω) : fderiv ℝ centered z = fderiv ℝ localG z := by
    let k := (s : ℝ)⁻¹ • Fbar ((A.chart i).symm (c i))
    have sub : centered = localG - fun _ => k := by
      funext y
      change (s : ℝ)⁻¹ • (Fbar ((A.chart i).symm (c i + (s : ℝ) • y)) - Fbar ((A.chart i).symm (c i))) =
        (s : ℝ)⁻¹ • Fbar ((A.chart i).symm (c i + (s : ℝ) • y)) - (s : ℝ)⁻¹ • Fbar ((A.chart i).symm (c i))
      rw [smul_sub]
    rw [sub]
    exact (((hsmooth z hz).differentiableAt (by simp)).hasFDerivAt.sub_const k).fderiv
  have hfloor (z : X) (hz : z ∈ Ω) (v : X) : α * ‖v‖ ≤ ‖fderiv ℝ localG z v‖ := by
    rw [← hequal z hz]
    exact (tables.2.2 i z (hΩ hz)).1.2 v
  have hb1 : b ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
    (Real.rpow_le_one p.positive.le p.small.le (B r).ε_pos.le)
  have he1 : ell ≤ 1 := hWindow.trans hb1
  refine ⟨fun z hz => (hsmooth z hz).contDiffWithinAt, ?_, ?_, ?_⟩
  · intro z hz v w eq
    have vzero := hfloor z hz (v - w)
    rw [map_sub, eq, sub_self, norm_zero] at vzero
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    by_contra hne
    exact (not_lt_of_ge vzero) (mul_pos hα (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))
  · intro z hz v
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hα.le (norm_nonneg _)) (hfloor z (hZ hz) v) 2
  · intro j hj z hz
    have hsame : iteratedFDeriv ℝ (j + 1) localG z = iteratedFDeriv ℝ (j + 1) centered z :=
      nativeReferenceMap_eq_centered_jet A c s Fbar tables.1 i z (hΩ (hZ hz)) (j + 1) (Nat.succ_ne_zero j)
    rw [hsame]
    by_cases hlow : j ≤ 2
    · have hL := (tables.2.2 i z (hΩ (hZ hz))).2.1 j hlow
      rw [norm_iteratedFDeriv_fderiv] at hL
      exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hell he1)).trans hL).trans (le_max_left _ _)
    · have hArrEq : physicalComparisonFirstArray A c s (B r).grade b μ F p.position D₀ i = fderiv ℝ centered := by
        dsimp only [physicalComparisonFirstArray, centered, Fbar]
        rw [hpair]
      have hHi := hFirstArr i z (hΩ (hZ hz)) j (by omega) hj
      rw [hArrEq, norm_iteratedFDeriv_fderiv] at hHi
      have hfac : ell ^ j ≤ b ^ (j - 1) :=
        (pow_le_pow_left₀ hell hWindow _).trans
          (pow_le_pow_of_le_one (hell.trans hWindow) hb1 (Nat.sub_le j 1))
      exact ((mul_le_mul_of_nonneg_right hfac (norm_nonneg _)).trans hHi).trans (le_max_right _ _)

end FirstArrayMapPrices

/-! ## Section 3: Exact W3 Ball Containment Hypotheses (`hballP`, `hballWin`, `hballRim`) -/

section BallContainments

variable {κ «ι» M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]

local notation "X" => E n

omit [Fintype «ι»] in
/-- Discharges all three ball containment hypotheses (`hballP`, `hballWin`, `hballRim`) of W3's
`raw_driven_weighted_ownerSolve_of_room_and_folded_source` from observation-set inclusion
`P_win ⊆ site.obs o`, `site.obs o ⊆ sourceInterior` (i.e. `hObsWin`), and `closedBall c (w / 2) ⊆ P_win`. -/
theorem hermite_room_balls_of_observed
    (site : MixedPhysicalSite κ «ι» n M)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (o : «ι») (P_win : Set X) (c : X) (w : Pos)
    (hWinObs : P_win ⊆ site.obs o)
    (hObsWin : ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    (hBallInP : Metric.closedBall c ((w : ℝ) / 2) ⊆ P_win) :
    Metric.closedBall c ((w : ℝ) / 2) ⊆ P_win ∩ (site.chart o).target ∧
    (site.chart o).symm '' Metric.closedBall c ((w : ℝ) / 2) ⊆ site.window o ∧
    (site.chart o).symm '' Metric.closedBall c ((w : ℝ) / 2) ⊆ rim.body o := by
  have hBallObs : Metric.closedBall c ((w : ℝ) / 2) ⊆ site.obs o := hBallInP.trans hWinObs
  have hBallTarget : Metric.closedBall c ((w : ℝ) / 2) ⊆ (site.chart o).target := fun z hz =>
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale (hBallObs hz)
  have hBallWin : (site.chart o).symm '' Metric.closedBall c ((w : ℝ) / 2) ⊆ site.window o := by
    rintro _ ⟨z, hz, rfl⟩
    exact hObsWin z (hBallObs hz)
  exact ⟨subset_inter hBallInP hBallTarget, hBallWin,
    hBallWin.trans ((rim.protects o).trans interior_subset)⟩

end BallContainments

#print axioms rescaleNormalMeanChartToSiteG
#print axioms physicalSourceRowGeometry_of_normalMeanChart
#print axioms carrier_map_prices_of_firstArray
#print axioms hermite_room_balls_of_observed

end CriticalEmbedding.Feedback.Neon2RootGeometryToHermite
