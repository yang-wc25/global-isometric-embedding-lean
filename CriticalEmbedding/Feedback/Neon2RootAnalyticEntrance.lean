import CriticalEmbedding.Feedback.Neon2MeasuredRootEntrance
import CriticalEmbedding.Convergence.PhysicalCorrectionOrderBudget
import CriticalEmbedding.Convergence.PhysicalGridCutoffJets

/-!
# Unconditional Analytic Root Entrance (`PhysicalCorrectionOrderAt` + Grid Box)

Extends `Neon2MeasuredRootEntrance` (with zero `TerminalSampledShape.lean` dependency) so that
the single first positive failure state `(r, p)` (`0 < r`) returned by `MeasuredRadialExecution`
unconditionally carries:

1. **Full `PhysicalCorrectionOrderAt`** (`PhysicalAnalyticState`, `CurrentPhysicalEllipticity`,
   `PhysicalComparisonLowJets` with pre-state `(L, α)` and `guard ≤ lowCap`, high-order
   `physicalComparisonFirstArray` bounds up to `max (orders r) (blocks.block (r + 1)).grade`,
   and high-order `chartComparisonDemand` bounds up to `max (orders r) (blocks.block (r + 1)).grade`),
   with `r = 1` handled pre-state via `exists_physicalComparisonFirstArray_perturbation_cap` and
   `r ≥ 2` handled via the `tail` quantifier in `MeasuredRadialExecution` (preserving `h ≤ tail 0`
   and `h ≤ tail 1` identically!).
2. **Full short-immersion & reached-state invariants** (`IsClosedEmbedding Fstar`,
   `Injective (mfderiv Fstar)`, `κ * g ≤ inducedMetric Fstar`, `hposRows`,
   `PhysicalIterationStandard`, `‖p.low‖ < guard`, `sys.Reached`, divided-Hessian `hoffer`).
3. **Unconditional finite grid box** (`exists_physicalGrid_box`), wrapping
   `exists_gridStencil_truncation` so downstream callers never carry `(origin, box, enough)` as
   an unproved assumption.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2RootAnalyticEntrance

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Feedback.Neon2MeasuredRootEntrance

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev analyticMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev analyticMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev analyticMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] analyticMapNorm analyticMapSeminorm analyticMapSpace

private abbrev analyticMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev analyticMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := analyticMapNorm A B
  infer_instance

attribute [local instance 2300] analyticMapOpNorm analyticMapTopology

private local instance (priority := 2100) analyticRootFormSeminorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

universe u v

local notation "Pos" => {x : ℝ // 0 < x}

/-- Unconditional finite grid-stencil truncation box for any compact manifold, buffered atlas,
arbitrary chart origins, and positive mesh spacing. -/
theorem exists_physicalGrid_box {n : ℕ} {M : Type u} {«ι» : Type v}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype «ι»] [DecidableEq «ι»]
    (atlas : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : Pos)
    (origin : «ι» → E n) (mesh : Pos) :
    ∃ box : Finset (Fin n → ℤ),
      ∀ a x, x ∈ tsupport (atlas.part a) →
        gridCardinalStencil (nativeChart (atlas.nativeCharts c s a) (origin a) mesh x) ⊆ box :=
  exists_gridStencil_truncation atlas c s origin mesh

/-- **Unconditional `MeasuredRadialExecution` + `UniformPhysicalComparisonLowJets` installer**:
shrinks `guard := min reserve lowCap` before installing `blocks` and `(Fstar, s)`, and bumps
`hposRows` to cover `max (blocks.block 1).grade (max 1 (max (orders 1) (blocks.block 2).grade) + 1)`. -/
theorem exists_unconditional_measured_radial_analytic_execution {n : ℕ} (hn : 8 ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : Draft.Metric n M) :
    ∃ (I : Finset M) (atlas : BufferedScalarAtlas I n M) (guard : ℝ) (hg : 0 < guard)
      (initial : ℝ) (κ L α lowCap : ℝ),
      0 < initial ∧ 0 < κ ∧ 0 < L ∧ 0 < α ∧ 0 < lowCap ∧ lowCap ≤ 1 ∧ guard ≤ lowCap ∧
      (∀ i z, |atlas.cutoff i z| ≤ 1) ∧
      UniformPhysicalComparisonLowJets g atlas (1 / 2) L α lowCap ∧
      ∀ (orders : ℕ → ℕ), ∃ firstCap : ℝ, 0 < firstCap ∧
      ∀ (K fee : ℕ → Fin 4 → ℝ≥0), 0 < (fee 0 1 : ℝ) →
      ∃ blocks : PhysicalTransferBlocks atlas,
        QuarticBlockPrices blocks
          (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
            (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        (∀ r, CorrectionSourceObservation atlas (blocks.block r)
          (max (orders r) (blocks.block (r + 1)).grade)) ∧
        ∀ (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
          request 0 ≤ measuredExitCap atlas blocks 0 →
          common 0 ≤ initial → common 1 ≤ firstCap →
          (hβ0 : ∀ r, 0 ≤ β r) → (hβfine : ∀ r, 2 * β r ≤ blockExponent r / 4096) →
          ∃ (Fstar : M → E (criticalDim n)) (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
            (s : Pos),
            IsClosedEmbedding Fstar ∧
            (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) Fstar x)) ∧
            (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ, E n)) Fstar x v v) ∧
            (∀ (c : I → E n) i, ∀ z ∈ atlas.observationSet c s i, ∀ j,
              1 ≤ j → j ≤ max (blocks.block 1).grade (max 1 (max (orders 1) (blocks.block 2).grade) + 1) →
              ‖iteratedFDeriv ℝ (j + 1)
                (nativePosition (Fstar ∘ ((atlas.chart i).symm : E n → M)) (c i) s) z‖ ≤ 1 / 2) ∧
            MeasuredRadialExecution atlas guard hg orders K fee blocks request common β
              req pos hβ0 hβfine
              g Fstar smooth s 1 zero_lt_one le_rfl := by
  obtain ⟨I, atlas, hcut⟩ := exists_unit_bufferedScalarAtlas (n := n) (M := M)
  obtain ⟨R, cb, db, κ, hcb, hdb, hκ, selectF⟩ := unconditional_finiteEmbeddingEntrance.{u, u} hn g
  obtain ⟨L, α, lowCap, hL, hα, hLow, hLow1, lowJets⟩ :=
    exists_prepaid_physicalComparison_low_jets g atlas (1 / 2)
  obtain ⟨_, _, selectReserve⟩ := exists_measured_grid_execution g atlas hcut
  obtain ⟨reserve, hres, _, _, selectBlocks⟩ := selectReserve R hcb hdb
  let guard : ℝ := min reserve lowCap
  have hguard : 0 < guard := lt_min hres hLow
  have hguard_res : guard ≤ reserve := min_le_left _ _
  have hguard_low : guard ≤ lowCap := min_le_right _ _
  obtain ⟨initial, hinit, selectFirstCap⟩ := measured_radial_packet_failure atlas guard hguard
  refine ⟨I, atlas, guard, hguard, initial, κ, L, α, lowCap,
    hinit, hκ, hL, hα, hLow, hLow1, hguard_low, hcut, lowJets, ?_⟩
  intro orders
  obtain ⟨firstCap, hfirstCap, toRadial⟩ := selectFirstCap orders
  refine ⟨firstCap, hfirstCap, ?_⟩
  intro K fee hfee01
  obtain ⟨blocks, hprices, hobs, toGrid⟩ := selectBlocks guard hguard hguard_res K fee orders
  refine ⟨blocks, hprices, hobs, ?_⟩
  intro request common β req pos hreq0 hcom0 hcom1 hβ0 hβfine
  let G : ℕ := max (blocks.block 1).grade (max 1 (max (orders 1) (blocks.block 2).grade) + 1)
  have hG1 : (blocks.block 1).grade ≤ G := le_max_left _ _
  have hGord : max 1 (orders 1) + 1 ≤ G := by
    refine le_trans ?_ (le_max_right _ _)
    omega
  let J : ℕ := max (blocks.block 0).grade (G + 1)
  have hJ0 : (blocks.block 0).grade ≤ J := le_max_left _ _
  let ε : Pos := ⟨(fee 0 1 : ℝ), hfee01⟩
  let paid := nativeFirstGridBudget atlas blocks request common guard hguard
  let h := installedQuarticAmplitude atlas blocks paid guard hguard
  let spec := nativeFirstGridBudget_entrance atlas blocks request common req pos guard hguard
  let fdp : Pos := firstDemandPrice atlas (blocks.block 1).grade ε ⟨h, spec.1⟩
  let h₀ : ℝ := min (min h (1 / 2)) ((fdp : ℝ) * h)
  have hh₀ : 0 < h₀ := lt_min (lt_min spec.1 (by norm_num)) (mul_pos fdp.property spec.1)
  have hh₀1 : h₀ < 1 := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hh₀_le_h : h₀ ≤ h := (min_le_left _ _).trans (min_le_left _ _)
  have hh₀_le_half : h₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hh₀_le_fdp : h₀ ≤ (fdp : ℝ) * h := min_le_right _ _
  obtain ⟨Fstar, smooth, hEmb, hImm, hGram, zeroOrder, hmargins⟩ :=
    selectF atlas 1 h₀ zero_lt_one hh₀
  obtain ⟨δ, hδ, hδ1, _, hEntry⟩ := exists_radius_physicalBlockEntrance atlas blocks.block
    g Fstar smooth 1 h₀ zero_lt_one hh₀ hh₀1 (fun _ ↦ h₀) 1 le_rfl J hJ0 zeroOrder 1 zero_lt_one
  let s : Pos := ⟨δ, hδ⟩
  have hs1 : (s : ℝ) ≤ 1 := hδ1
  have hrows : ∀ c : I → E n, ∃ _hs : (s : ℝ) ≤ 1,
      ∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ k ≤ G,
        ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s : ℝ) * 1) Fstar (atlas.nativeCharts c s i)) z‖ ≤ h := by
    intro c
    refine ⟨hs1, fun i z hz k hk ↦ ?_⟩
    exact ((hEntry s le_rfl c hs1).tensor i z hz k (hk.trans (by omega))).trans hh₀_le_h
  have hzero : ∀ (c : I → E n) i, ∀ z ∈ atlas.observationSet c s i,
      ‖chartHistoryTensor g ((s : ℝ) * 1) Fstar (atlas.nativeCharts c s i) z‖ ≤ (fdp : ℝ) * h := by
    intro c i z hz
    have h0 := (hEntry s le_rfl c hs1).tensor i z hz 0 (Nat.zero_le J)
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans hh₀_le_fdp
  have hgrid : MeasuredGridExecution g atlas blocks K fee guard hguard request common β req pos Fstar s 1 :=
    toGrid request common β req pos hreq0 hβ0 hβfine G hG1 ε le_rfl Fstar smooth s 1
      zero_lt_one le_rfl hrows hzero hmargins
  have hposRows : ∀ (c : I → E n) i, ∀ z ∈ atlas.observationSet c s i, ∀ j, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j + 1) (nativePosition (Fstar ∘ ((atlas.chart i).symm : E n → M)) (c i) s) z‖ ≤ 1 / 2 := by
    intro c i z hz j hj1 hjG
    have hr := (hEntry s le_rfl c hs1).referencePosition i z hz (j + 1) (by omega) (by omega)
    rw [div_one] at hr
    exact hr.trans hh₀_le_half
  refine ⟨Fstar, smooth, s, hEmb, hImm, hGram, hposRows, ?_⟩
  exact toRadial K fee blocks hprices request common β req pos hcom0 hcom1 hβ0 hβfine
    g Fstar smooth s 1 zero_lt_one le_rfl hgrid G hGord hposRows

/-- **Direct Root Reduction to `CriticalEmbedding.PrescribedMetricTarget.{u}` with UNCONDITIONAL
`PhysicalCorrectionOrderAt` (`PhysicalAnalyticState` + high-order `physicalComparisonFirstArray`
and `chartComparisonDemand` up to `max (orders r) (blocks.block (r + 1)).grade`)** alongside
all short-immersion, standard-class, low-jet guard, uniform-cap, reachability, and divided-Hessian
invariants! -/
theorem prescribedMetricTarget_of_measured_radial_analytic_packet_solve (n₀ : ℕ)
    (hsolve :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M],
      ∀ (g : Draft.Metric n M) (I : Finset M) (atlas : BufferedScalarAtlas I n M)
        (guard : ℝ) (hg : 0 < guard) (κ L α : ℝ)
        (hκ : 0 < κ) (hL : 0 < L) (hα : 0 < α),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∃ (orders : ℕ → ℕ),
        ∀ (blocks : PhysicalTransferBlocks atlas),
          (∀ r, (blocks.block r).grade = Checks.outputGrade (blockExponent r) ∧
            (blocks.block r).ε = blockExponent r / 2048) →
          (∀ r, 4 * (16 : ℝ) ≤ ((blocks.block r).velocityPrice : ℝ) ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              ((blocks.block r).comparisonPrice : ℝ)) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (orders r) (blocks.block (r + 1)).grade)) →
          ∃ (common β : ℕ → ℝ) (_hpos : ∀ r, 0 < common r)
            (hβ0 : ∀ r, 0 ≤ β r) (hβfine : ∀ r, 2 * β r ≤ blockExponent r / 4096)
            (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
            ∀ (Fstar : M → E (criticalDim n))
              (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
              (s : Pos) (hs : (s : ℝ) ≤ 1) (r : ℕ)
              (p : PhysicalIterationState (n := n) (M := M)),
              IsClosedEmbedding Fstar →
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) Fstar x)) →
              (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ, E n)) Fstar x v v) →
              (∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ j,
                1 ≤ j → j ≤ max (blocks.block 1).grade (max 1 (max (orders 1) (blocks.block 2).grade) + 1) →
                ‖iteratedFDeriv ℝ (j + 1)
                  (nativePosition (Fstar ∘ ((atlas.chart i).symm : E n → M)) (c i) s) z‖ ≤ 1 / 2) →
              0 < r →
              PhysicalIterationStandard atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) r p →
              ‖p.low atlas c s‖ < guard →
              p.amplitude ≤ common r →
              PhysicalCorrectionOrderAt atlas c s blocks.block g Fstar 1 L α guard r
                (max (orders r) (blocks.block (r + 1)).grade) p →
              (∃ (analytic : ℕ → ℝ), (∀ k, 0 < analytic k ∧ analytic k ≤ common k) ∧
                p.amplitude ≤ finiteExitCap atlas blocks analytic guard hg r ∧
                ∃ (h0 : ℝ) (hh0 : 0 < h0) (hh01 : h0 < 1),
                  (finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β
                    (finiteExitCap atlas blocks analytic guard hg) guard).Reached
                    (ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β)
                    (PhysicalIterationState.first h0 hh0 hh01) r p) →
              let d := 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
              let b := p.width * p.amplitude ^ (blocks.block r).ε
              let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar smooth
                1 zero_lt_one le_rfl r (β r) (hβ0 r) (hβfine r) p windows.phase windows.wavelength
              (Real.sqrt (p.amplitude ^ (blockExponent r)) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
                ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
                  let current := (site.scale : ℝ)⁻¹ •
                    (site.reference ∘ ((site.chart i).symm : E n → M))
                  let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
                  ForcingJet (orders r) ell (site.chart i).target (site.obs i) Hessian
                    (1 / 2 + 2 + 1 + max 0 1) ∧
                  ∀ j, j + 1 ≤ orders r →
                    ForcingJet j ell (site.chart i).target (site.obs i)
                      (fderiv ℝ Hessian) (1 / 2 + 2 + 1) ∧
                    ∀ (center : E n) (body : Set (E n)) (radius : ℝ),
                      (ell : ℝ) ≤ radius →
                      (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                      (∀ y ∈ body, ‖y - center‖ ≤ radius) →
                      ForcingJet (j + 1) ell (site.chart i).target body
                        (Hessian - fun _ ↦ Hessian center) ((1 / 2 + 2 + 1) * radius)) →
              PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) r (β r) p) :
    PrescribedMetricTarget.{u} := by
  apply prescribedMetricTarget_iff_connected_tail.{u}.mpr
  refine ⟨max 8 n₀, ?_⟩
  intro n hn M _ _ _ _ _ _ _ g
  have h8 : 8 ≤ n := (le_max_left 8 n₀).trans hn
  obtain ⟨I, atlas, guard, hg, initial, κ, L, α, lowCap,
    hinit, hκ, hL, hα, hLow, hLow1, hguard_low, hcut, lowJets, step1⟩ :=
    exists_unconditional_measured_radial_analytic_execution.{u} h8 g
  obtain ⟨_, ellipticCap, _, hElliptic, _, elliptic⟩ :=
    exists_standard_physical_ellipticity atlas g
  obtain ⟨orders, hblocks⟩ := hsolve n hn M g I atlas guard hg κ L α hκ hL hα hcut
  obtain ⟨firstCap, hfirstCap, step2⟩ := step1 orders
  let K4 : ℕ → Fin 4 → ℝ≥0 := fun _ _ ↦ 4
  have hfee01 : 0 < (K4 0 1 : ℝ) := by norm_num [K4]
  obtain ⟨blocks, hprices, hobs, step3⟩ := step2 K4 K4 hfee01
  have hblockShape : ∀ r, (blocks.block r).grade = Checks.outputGrade (blockExponent r) ∧
      (blocks.block r).ε = blockExponent r / 2048 :=
    fun r ↦ ⟨(hprices r).1, (hprices r).2.1⟩
  have hgradeMono : ∀ r, (blocks.block r).grade ≤ (blocks.block (r + 1)).grade := fun r ↦ by
    rw [(hblockShape r).1, (hblockShape (r + 1)).1]
    exact physicalOutputGrade_mono r
  have hbook16 : ∀ r, 4 * (16 : ℝ) ≤ ((blocks.block r).velocityPrice : ℝ) ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        ((blocks.block r).comparisonPrice : ℝ) :=
    fun r ↦ quarticBlockPrices_book16 hprices r
  obtain ⟨common, β, hpos, hβ0, hβfine, c, windows, hpacket⟩ := hblocks blocks hblockShape hbook16 hobs
  let N : ℕ → ℕ := fun r ↦ max (orders r) (blocks.block (r + 1)).grade
  obtain ⟨_, cap₁, _, hcap₁, _, perturb₁⟩ :=
    exists_physicalComparisonFirstArray_perturbation_cap atlas (blocks.block 1).grade (N 1)
      (blocks.block 1).ε_pos hg.le
  let common' : ℕ → ℝ := fun r ↦ min (common r) (min (min initial firstCap) (min ellipticCap cap₁))
  have hpos' : ∀ r, 0 < common' r := fun r ↦
    lt_min (hpos r) (lt_min (lt_min hinit hfirstCap) (lt_min hElliptic hcap₁))
  let request : ℕ → ℝ := fun r ↦ min (common' r) (measuredExitCap atlas blocks r)
  have hreq : ∀ r, 0 < request r := fun r ↦ lt_min (hpos' r) (measuredExitCap_pos atlas blocks r)
  have hreq0 : request 0 ≤ measuredExitCap atlas blocks 0 := min_le_right _ _
  have hcom0 : common' 0 ≤ initial :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcom1 : common' 1 ≤ firstCap :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcomEllip (k : ℕ) : common' k ≤ ellipticCap :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcomCap1 (k : ℕ) : common' k ≤ cap₁ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Fstar, smooth, s, hEmb, hImm, hGram, hposRows, hrad⟩ :=
    step3 request common' β hreq hpos' hreq0 hcom0 hcom1 hβ0 hβfine
  by_contra hno
  unfold MeasuredRadialExecution at hrad
  let paid := nativeFirstGridBudget atlas blocks request common' guard hg
  let h := installedQuarticAmplitude atlas blocks paid guard hg
  let spec := nativeFirstGridBudget_entrance atlas blocks request common' hreq hpos' guard hg
  obtain ⟨hs, hwin⟩ := hrad c
  obtain ⟨first, W, _, _, _, _, hradTail⟩ := hwin windows
  choose later laterPos _ laterRows using fun k : ℕ ↦
    exists_physicalComparisonFirstArray_cap atlas c s hs Fstar smooth
      (blocks.block (k + 2)).grade (N (k + 2)) (blocks.block (k + 2)).ε_pos hg.le
  let tail : ℕ → ℝ
    | 0 => paid 0
    | 1 => paid 1
    | k + 2 => min (paid (k + 2)) (later k)
  have hpaidBounds : ∀ k, 0 < paid k ∧ paid k ≤ common' k := fun k ↦
    ⟨(nativeFirstGridBudget_bounds atlas blocks request common' hreq hpos' guard hg k).1,
     (nativeFirstGridBudget_bounds atlas blocks request common' hreq hpos' guard hg k).2.2⟩
  have htailBounds : ∀ k, 0 < tail k ∧ tail k ≤ paid k := by
    intro k
    match k with
    | 0 => exact ⟨(hpaidBounds 0).1, le_rfl⟩
    | 1 => exact ⟨(hpaidBounds 1).1, le_rfl⟩
    | k + 2 => exact ⟨lt_min (hpaidBounds (k + 2)).1 (laterPos k), min_le_left _ _⟩
  have hh0 : h ≤ tail 0 :=
    spec.2.2.1.trans ((finiteExitCap_le_uniform atlas blocks paid guard hg 0).trans (min_le_left _ _))
  have hh1 : h ≤ tail 1 :=
    spec.2.2.2.1.trans ((finiteExitCap_le_uniform atlas blocks paid guard hg 1).trans (min_le_left _ _))
  obtain ⟨adjusted, hadjBounds, _, hraw0, _, _, hfail⟩ := hradTail tail htailBounds hh0 hh1
  have hRefSecThird : NativeReferenceSecondThird atlas c s (1 / 2) Fstar := by
    intro i z hz
    have hG2 : 2 ≤ max (blocks.block 1).grade (max 1 (N 1) + 1) :=
      le_trans (by omega : 2 ≤ max 1 (N 1) + 1) (le_max_right _ _)
    exact ⟨hposRows c i z hz 1 le_rfl (by omega), hposRows c i z hz 2 (by omega) hG2⟩
  have hFstarEllip : CurrentPhysicalEllipticity g Fstar := by
    have hstd0 : PhysicalIterationStandard atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) 0
        (PhysicalIterationState.first h spec.1 spec.2.1) := hraw0.input
    have hhEllip : h ≤ ellipticCap :=
      (hh0.trans (hpaidBounds 0).2).trans (hcomEllip 0)
    have hrawE := (elliptic c s hs (blocks.block 0) Fstar (0 : M → E (criticalDim n)) 1 h
      (PhysicalIterationState.first h spec.1 spec.2.1).width zero_lt_one spec.1 hstd0.1).2 le_rfl hhEllip
    simpa only [installedPosition, smul_zero, add_zero] using hrawE
  obtain ⟨r, p, hrpos, helig, hreached, _, _, hampCom', _, hnotSolve, _, hoffer, _⟩ := hfail hno
  have hampCom : p.amplitude ≤ common r := hampCom'.trans (min_le_left _ _)
  have hstd : PhysicalIterationStandard atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) r p := helig.2.1
  have hlow : ‖p.low atlas c s‖ < guard := helig.2.2.2.2
  let clipped : ℕ → ℝ := fun k ↦ min (min (adjusted k) (common' k)) h
  have hclipPos : ∀ k, 0 < clipped k ∧ clipped k ≤ common k := fun k ↦
    ⟨lt_min (lt_min (hadjBounds k).1 (hpos' k)) spec.1,
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)⟩
  have hampCap : p.amplitude ≤ finiteExitCap atlas blocks clipped guard hg r := helig.2.2.2.1
  have hampUniform : p.amplitude ≤ physicalUniformThreshold atlas blocks.block clipped guard hg r :=
    hampCap.trans (finiteExitCap_le_uniform atlas blocks clipped guard hg r)
  have hampExit : p.amplitude ≤ physicalExitThreshold (TransferAtlas.ofBufferedScalarAtlas atlas c s hs) (blocks.block r) :=
    hampUniform.trans (physicalUniformThreshold_native atlas blocks.block clipped guard hg c s hs r).2
  have hampAdj : p.amplitude ≤ adjusted r :=
    ((hampUniform.trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hOrderAt : PhysicalCorrectionOrderAt atlas c s blocks.block g Fstar 1 L α guard r (N r) p := by
    have hEllipP : CurrentPhysicalEllipticity g (installedPosition Fstar p.position ((s : ℝ) * 1)) :=
      (elliptic c s hs (blocks.block r) Fstar p.position 1 p.amplitude p.width
        zero_lt_one p.positive hstd.1).2 le_rfl (hampCom'.trans (hcomEllip r))
    have hLowJetsP :
        PhysicalComparisonLowJets atlas c s (blocks.block r).grade
          (p.width * p.amplitude ^ (blocks.block r).ε) 1 L α Fstar p.position
          (originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * 1)) ((s : ℝ) * 1) p.amplitude) :=
      lowJets.at_state Fstar smooth hFstarEllip.relative c s hs hRefSecThird blocks.block clipped
        guard hg hguard_low r p 1 zero_lt_one le_rfl hampUniform hlow.le
    have hFirstArr : ∀ i z, z ∈ atlas.observationSet c s i → ∀ j : ℕ, 2 ≤ j → j ≤ N r →
        (p.width * p.amplitude ^ (blocks.block r).ε) ^ (j - 1) *
          ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray atlas c s (blocks.block r).grade
            (p.width * p.amplitude ^ (blocks.block r).ε) 1 Fstar p.position
            (originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * 1))
              ((s : ℝ) * 1) p.amplitude) i) z‖ ≤ 1 := by
      cases r with
      | zero => exact absurd hrpos (Nat.lt_irrefl 0)
      | succ r' =>
        cases r' with
        | zero =>
          intro i z hz j hj2 hjN
          have hamp1 : p.amplitude ≤ cap₁ := hampCom'.trans (hcomCap1 1)
          obtain ⟨hb0, hb1, _, hrows1⟩ := perturb₁ p.amplitude p.width p.positive hamp1 p.width_pos p.width_le_one
          have hrefHalf :
              (p.width * p.amplitude ^ (blocks.block 1).ε) ^ (j - 1) *
                ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas c s Fstar i)) z‖ ≤ 1 / 2 := by
            have hpow1 : (p.width * p.amplitude ^ (blocks.block 1).ε) ^ (j - 1) ≤ 1 :=
              pow_le_one₀ hb0.le hb1
            have hjN1 : j ≤ N 1 := hjN
            have hjG : j ≤ max (blocks.block 1).grade (max 1 (N 1) + 1) :=
              le_trans (by omega : j ≤ max 1 (N 1) + 1) (le_max_right _ _)
            have hnorm : ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas c s Fstar i)) z‖ ≤ 1 / 2 := by
              rw [norm_iteratedFDeriv_fderiv,
                nativeReferenceMap_eq_centered_jet atlas c s Fstar smooth i z hz (j + 1) (Nat.succ_ne_zero j)]
              exact hposRows c i z hz j (by omega) hjG
            exact (mul_le_of_le_one_left (norm_nonneg _) hpow1).trans hnorm
          exact (hrows1 c s hs 1 zero_le_one le_rfl p.position p.smooth hlow.le).2
            Fstar smooth _ i j hj2 hjN z hz hrefHalf
        | succ k =>
          intro i z hz j hj2 hjN
          have hampLat : p.amplitude ≤ later k :=
            (hampAdj.trans (hadjBounds (k + 2)).2).trans (min_le_right _ _)
          exact laterRows k p.amplitude p.width p.positive hampLat p.width_pos p.width_le_one
            1 zero_le_one le_rfl p.position p.smooth hlow.le _ j hj2 hjN i z hz
    have hDemHigh : ∀ i z, z ∈ atlas.observationSet c s i → ∀ k ≤ N r,
        (p.width * p.amplitude ^ (blocks.block r).ε) ^ k *
          ‖iteratedFDeriv ℝ k (fun y ↦ chartComparisonDemand p.amplitude (atlas.nativeCharts c s i)
            (smoothedCorrectionPair (blocks.block r).grade
              ((s : ℝ) * (p.width * p.amplitude ^ (blocks.block r).ε))
              atlas.part atlas.chart atlas.cutoff p.position
              (originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * 1))
                ((s : ℝ) * 1) p.amplitude)).2 y) z‖ ≤
          p.amplitude * exitGainPrice (n := n) (blocks.block r) (N r) guard := by
      intro i z hz
      exact nativeComparisonDemand_high_jets atlas hcut c s hs (blocks.block r) (N r)
        ((hgradeMono r).trans (le_max_right _ _)) g Fstar p.position smooth p.smooth 1
        p.amplitude p.width guard p.positive p.width_pos p.width_le_one hg.le hampExit
        hstd.1 hlow.le i z hz (hobs r c s hs i z hz)
    have hDemNext : ∀ i z, z ∈ atlas.observationSet c s i → ∀ k ≤ (blocks.block (r + 1)).grade,
        (p.width * p.amplitude ^ (blocks.block r).ε) ^ k *
          ‖iteratedFDeriv ℝ k (fun y ↦ chartComparisonDemand p.amplitude (atlas.nativeCharts c s i)
            (smoothedCorrectionPair (blocks.block r).grade
              ((s : ℝ) * (p.width * p.amplitude ^ (blocks.block r).ε))
              atlas.part atlas.chart atlas.cutoff p.position
              (originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * 1))
                ((s : ℝ) * 1) p.amplitude)).2 y) z‖ ≤
          p.amplitude * exitGainPrice (n := n) (blocks.block r) (blocks.block (r + 1)).grade guard := by
      intro i z hz
      exact nativeComparisonDemand_high_jets atlas hcut c s hs (blocks.block r)
        (blocks.block (r + 1)).grade (hgradeMono r) g Fstar p.position smooth p.smooth 1
        p.amplitude p.width guard p.positive p.width_pos p.width_le_one hg.le hampExit
        hstd.1 hlow.le i z hz ((hobs r c s hs i z hz).lower_grade (le_max_right _ _))
    refine ⟨⟨hEllipP, hLowJetsP, fun i z hz ↦ ⟨hDemNext i z hz, fun j hj2 hjg ↦
      hFirstArr i z hz j hj2 (hjg.trans (le_max_right _ _))⟩⟩,
      fun i z hz ↦ ⟨hFirstArr i z hz, hDemHigh i z hz⟩⟩
  have hreachPack : ∃ (analytic : ℕ → ℝ), (∀ k, 0 < analytic k ∧ analytic k ≤ common k) ∧
      p.amplitude ≤ finiteExitCap atlas blocks analytic guard hg r ∧
      ∃ (h0 : ℝ) (hh0 : 0 < h0) (hh01 : h0 < 1),
        (finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β
          (finiteExitCap atlas blocks analytic guard hg) guard).Reached
          (ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β)
          (PhysicalIterationState.first h0 hh0 hh01) r p :=
    ⟨clipped, hclipPos, hampCap, h, spec.1, spec.2.1, hreached⟩
  have hofferHalf :
      let d := 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
      let b := p.width * p.amplitude ^ (blocks.block r).ε
      let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar smooth
        1 zero_lt_one le_rfl r (β r) (hβ0 r) (hβfine r) p windows.phase windows.wavelength
      Real.sqrt (p.amplitude ^ (blockExponent r)) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
        ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
          let current := (site.scale : ℝ)⁻¹ •
            (site.reference ∘ ((site.chart i).symm : E n → M))
          let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
          ForcingJet (orders r) ell (site.chart i).target (site.obs i) Hessian
            (1 / 2 + 2 + 1 + max 0 1) ∧
          ∀ j, j + 1 ≤ orders r →
            ForcingJet j ell (site.chart i).target (site.obs i)
              (fderiv ℝ Hessian) (1 / 2 + 2 + 1) ∧
            ∀ (center : E n) (body : Set (E n)) (radius : ℝ),
              (ell : ℝ) ≤ radius →
              (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
              (∀ y ∈ body, ‖y - center‖ ≤ radius) →
              ForcingJet (j + 1) ell (site.chart i).target body
                (Hessian - fun _ ↦ Hessian center) ((1 / 2 + 2 + 1) * radius) := by
    simpa only [inv_one] using hoffer
  exact hnotSolve (hpacket Fstar smooth s hs r p hEmb hImm hGram (hposRows c) hrpos
    hstd hlow hampCom hOrderAt hreachPack hofferHalf)

#print axioms exists_physicalGrid_box
#print axioms exists_unconditional_measured_radial_analytic_execution
#print axioms prescribedMetricTarget_of_measured_radial_analytic_packet_solve

end CriticalEmbedding.Feedback.Neon2RootAnalyticEntrance
