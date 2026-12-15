import CriticalEmbedding.Feedback.NeonGlobalSmoothKernelAnnihilation
import CriticalEmbedding.Endpoint.MaterialTargetJets
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain

/-!
# Stage-3 (`i = 2`) `MaterialGridMeanData` Bridge from Annihilating `NormalMeanChart`s

Connects `NeonGlobalSmoothKernelAnnihilation` and `MaterialTargetJets.exists_observer_normal_readings_of_placed`
directly to `CriticalEmbedding.Convergence.MaterialGridMeanData ... U V Z 2` (the sole remaining mean
input at stage 3 of `NeonSplitStageChain.three_stage_feedback_components_of_history_split_inputs`).

Key structural facts proved here (all modular, zero extra axioms):
1. **Vacuous Stage-3 mean jets (`stage3_materialGridMeanJets_trivial`)**:
   Because `MaterialGridMeanJets ... i means` quantifies over `l : Fin 2` with `l.castSucc = i`,
   at `i = 2` (the final quartic stage, with no subsequent reader) `MaterialGridMeanJets` holds
   unconditionally for EVERY finite family `means : Fin cnt → QuarticMeanField n M`.
2. **General placed-chart Stage-3 `MaterialGridMeanData` (`stage3_materialGridMeanData_of_placed_charts`)**:
   Given ANY finite family of annihilating placed `NormalMeanChart`s `(owner, rank, chartD, means)`
   on a site `live := site.withMaterialPhases phase wave`, constructs `MaterialGridMeanData ... U V Z 2`
   directly via `exists_observer_normal_readings_of_placed` + `NormalMeanReading.eq_strain` +
   `finite_normal_mean_strain`.
3. **Zero-error exact Stage-3 `MaterialGridMeanData` (`stage3_materialGridMeanData_exact_zero_error`)**:
   Whenever the global sum of placed normal mean strains agrees locally with
   `(mixedChartLift live U V Z 2).formalMean` around every `z ∈ live.obs a`, sets `error = 0`
   (`left = 0`, `right = 0`), discharges `paidError` and `jets` automatically, and reduces
   `MaterialGridMeanData ... U V Z 2` solely to the single movement bound `paidPosition`.
4. **Atlas-partition exact Stage-3 reconstruction (`stage3_partition_exact_mean_data`)**:
   Given ANY global smooth symmetric 2-tensor `H : SymmetricTensorSection` matching
   `(mixedChartLift live U V Z 2).formalMean` on every `(live.chart a).target` and annihilating
   `(chartD j).row z` on `(chartD j).domain` (for one `NormalMeanChart` per atlas chart `j : «ι»`
   whose support covers `live.chart j '' tsupport (site.atlas.part j)`), weights `H` by the
   smooth partition of unity `site.atlas.part j`, places global normal fields `P_j`, proves
   exact global strain reconstruction `linearStrain live.slope live.G (∑ j, P_j) = H` everywhere
   on `M`, and builds the complete zero-error `MaterialGridMeanData ... U V Z 2` solely from the
   movement budget `paidPosition`!
-/

noncomputable section

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical

namespace CriticalEmbedding.Feedback.NeonStage3Mean

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
  CriticalEmbedding.Phase1 CriticalEmbedding.Correction.Phase1
  CriticalEmbedding.Feedback.NeonGlobalKernel

section Helpers

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- Constant-zero `QuarticComponentJet` at any point, order, and width with fee `0`. -/
private theorem zero_component_jet (z : X) (k : ℕ) (δ : ℝ) :
    Nonempty (QuarticComponentJet (fun _ : X ↦ (0 : ℝ)) z k δ 0) := by
  refine ⟨⟨univ, isOpen_univ, mem_univ z, contDiffWithinAt_const, ?_⟩⟩
  cases k with
  | zero => simp
  | succ j => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]

/-- `QuarticComponentJet` with fee `0` on any open neighborhood `O ∋ z` where `f` vanishes identically. -/
private theorem zero_component_jet_of_eqOn {f : X → ℝ} {O : Set X} {z : X}
    (hO : IsOpen O) (hz : z ∈ O) (hzero : ∀ y ∈ O, f y = 0) (k : ℕ) (δ : ℝ) :
    Nonempty (QuarticComponentJet f z k δ 0) := by
  have hcongr : EqOn f (fun _ : X ↦ (0 : ℝ)) O := fun y hy ↦ hzero y hy
  have hreg : ContDiffWithinAt ℝ k f O z :=
    (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_mem hcongr hz
  refine ⟨⟨O, hO, hz, hreg, ?_⟩⟩
  rw [hcongr.iteratedFDerivWithin (𝕜 := ℝ) k hz]
  cases k with
  | zero => simp
  | succ j =>
    simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]

/-- `MixedPhysicalSite.G` is globally `C^∞`. -/
private theorem site_G_smooth {κ «ι» : Type*} [Fintype «ι»]
    (L : MixedPhysicalSite κ «ι» n M) :
    ContMDiff IM IY ∞ L.G :=
  (show ContDiff ℝ ∞ (fun w : Y ↦ (L.scale : ℝ)⁻¹ • w) from
    contDiff_id.const_smul ((L.scale : ℝ)⁻¹)).contMDiff.comp L.smooth

/-- Every native chart of a `MixedPhysicalSite` belongs to the maximal `C^∞` atlas. -/
private theorem site_chart_maximal {κ «ι» : Type*} [Fintype «ι»]
    (L : MixedPhysicalSite κ «ι» n M) (b : «ι») :
    L.chart b ∈ IsManifold.maximalAtlas IM ∞ M :=
  nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale

/-- Every observation point `z ∈ L.obs a` lies in `(L.chart a).target`. -/
private theorem site_obs_mem_target {κ «ι» : Type*} [Fintype «ι»]
    (L : MixedPhysicalSite κ «ι» n M) (a : «ι») {z : X} (hz : z ∈ L.obs a) :
    z ∈ (L.chart a).target :=
  nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff a) (L.center a) L.scale hz

/-- Pointwise strain identity for a single annihilating placed `NormalMeanChart`:
at any `x ∈ M`, if `x ∈ e.source` and `e x ∈ chartD.domain`, `linearStrain σ F P.field x`
equals the pullback of `chartD.forcing (e x)`; if `x ∉ e.symm '' chartD.support`, it is `0`. -/
private theorem placed_chart_global_strain {S : Type} {k : ℕ}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (hF : ContMDiff IM IY ∞ F) (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (hσ : σ ≠ 0)
    (chartD : NormalMeanChart (n := n) S k F e σ)
    (P : QuarticMeanField n M)
    (hsupp : tsupport P.field ⊆ e.symm '' chartD.support)
    (hgerm : ∀ y ∈ chartD.domain, P.field ∘ (e.symm : X → M) =ᶠ[𝓝 y] chartD.position)
    (hann : ∀ y ∈ chartD.domain, ∀ q ∈ (chartD.row y).ker, chartD.forcing y q = 0)
    {d : OpenPartialHomeomorph M X} (hd : d ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ d.target) (u v : X) :
    quarticPacketComponent d u v (linearStrain (I := IM) σ F P.field) z =
      if hsrc : d.symm z ∈ e.source then
        if hdom : e (d.symm z) ∈ chartD.domain then
          let R := (e : M → X) ∘ (d.symm : X → M)
          chartD.forcing (R z) (chartD.stress.symm
            (symmetricSquareProduct X (fderiv ℝ R z u) (fderiv ℝ R z v)))
        else 0
      else 0 := by
  by_cases hsrc : d.symm z ∈ e.source
  · simp only [hsrc, ↓reduceDIte]
    by_cases hdom : e (d.symm z) ∈ chartD.domain
    · simp only [hdom, ↓reduceDIte]
      let R := (e : M → X) ∘ (d.symm : X → M)
      have htrans := quarticPacketComponent_chart_transition e d he hd
        (linearStrain (I := IM) σ F P.field) z u v hz hsrc
      rw [htrans]
      have hst := chartD.strain he hF hσ hdom (hgerm (R z) hdom) (fderiv ℝ R z u) (fderiv ℝ R z v)
      exact hst.trans (by
        rw [hann (e (d.symm z)) hdom _ (chartD.kernelPart_mem hdom _), sub_zero]; rfl)
    · simp only [hdom, ↓reduceDIte]
      have hout : d.symm z ∉ tsupport P.field := by
        intro hmem
        obtain ⟨y, hy, hyx⟩ := hsupp hmem
        have hydom : y ∈ chartD.domain := chartD.buffered hy
        have hytgt : y ∈ e.target := chartD.inside hydom
        have heq : e (d.symm z) = y := by rw [← hyx, e.right_inv hytgt]
        exact hdom (heq ▸ hydom)
      have hcurve := quarticMetricPath_off_support F P.field (d.symm z) hout
        (inverseChartTangent d z u) (inverseChartTangent d z v)
      rw [deriv_actual_metric_path F P.field hF P.smooth] at hcurve
      change σ⁻¹ * metricCrossTerm (I := IM) F P.field (d.symm z)
        (inverseChartTangent d z u) (inverseChartTangent d z v) = 0
      rw [hcurve, mul_zero]
  · simp only [hsrc, ↓reduceDIte]
    have hout : d.symm z ∉ tsupport P.field := by
      intro hmem
      obtain ⟨y, hy, hyx⟩ := hsupp hmem
      have hytgt : y ∈ e.target := chartD.inside (chartD.buffered hy)
      exact hsrc (hyx ▸ e.map_target hytgt)
    have hcurve := quarticMetricPath_off_support F P.field (d.symm z) hout
      (inverseChartTangent d z u) (inverseChartTangent d z v)
    rw [deriv_actual_metric_path F P.field hF P.smooth] at hcurve
    change σ⁻¹ * metricCrossTerm (I := IM) F P.field (d.symm z)
      (inverseChartTangent d z u) (inverseChartTangent d z v) = 0
    rw [hcurve, mul_zero]

end Helpers

section Stage3MeanData

variable {κ «ι» M BIdx F : Type*} {S : Type} {n q : ℕ}
  [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

omit [CompactSpace M] in
/-- **Vacuous Stage-3 mean jets**: `MaterialGridMeanJets` at `i = 2` holds unconditionally
for ANY finite family of mean fields, since no `l : Fin 2` satisfies `l.castSucc = 2`. -/
theorem stage3_materialGridMeanJets_trivial
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis BIdx ℝ (StrongDual ℝ X)) (basis : Module.Basis BIdx ℝ F)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    {cnt : ℕ} (means : Fin cnt → QuarticMeanField n M) :
    MaterialGridMeanJets (q := q) j β basis site phase wave r m rawRates rawCost 2 means := by
  intro l hl
  fin_cases l <;> exact absurd hl (by decide)

/-- **General Stage-3 (`i = 2`) `MaterialGridMeanData` from annihilating placed charts**:
Given ANY finite family of annihilating placed `NormalMeanChart`s `(owner, rank, chartD, means)`
whose combined linear strain approximates `(mixedChartLift live U V Z 2).formalMean` up to
`error a z k * (‖u‖ * ‖v‖)` in `QuarticComponentJet`, constructs `MaterialGridMeanData ... 2`. -/
def stage3_materialGridMeanData_of_placed_charts
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis BIdx ℝ (StrongDual ℝ X)) (basis : Module.Basis BIdx ℝ F)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (U V Z : MixedPhysicalWeight κ n M)
    {cnt : ℕ} (owner : Fin cnt → «ι») (rank : Fin cnt → ℕ)
    (chartD : ∀ t : Fin cnt, NormalMeanChart (n := n) S (rank t)
      (site.withMaterialPhases phase wave).G
      ((site.withMaterialPhases phase wave).chart (owner t))
      (site.withMaterialPhases phase wave).slope)
    (means : Fin cnt → QuarticMeanField n M)
    (hsupp : ∀ t, tsupport (means t).field ⊆
      ((site.withMaterialPhases phase wave).chart (owner t)).symm '' (chartD t).support)
    (hgerm : ∀ t y, y ∈ (chartD t).domain →
      (means t).field ∘ (((site.withMaterialPhases phase wave).chart (owner t)).symm : X → M) =ᶠ[𝓝 y]
        (chartD t).position)
    (hann : ∀ t y, y ∈ (chartD t).domain →
      ∀ q' ∈ ((chartD t).row y).ker, (chartD t).forcing y q' = 0)
    (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ)
    (hmov : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘
        (((site.withMaterialPhases phase wave).chart a).symm : X → M)) z
        (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2)
        (site.withMaterialPhases phase wave).δ ≤ value a z)
    (hrem : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2, ∀ u v : X,
        Nonempty (QuarticComponentJet (fun x ↦
          (mixedChartLift (site.withMaterialPhases phase wave) U V Z 2).formalMean a
            ((site.withMaterialPhases phase wave).chart a) u v x -
          quarticPacketComponent ((site.withMaterialPhases phase wave).chart a) u v
            (linearStrain (I := IM) (site.withMaterialPhases phase wave).slope
              (site.withMaterialPhases phase wave).G (finiteNormalMean Finset.univ means).field) x)
          z k (site.withMaterialPhases phase wave).δ (error a z k * (‖u‖ * ‖v‖))))
    (hpaidPos : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      (Real.sqrt site.amplitude) ^ ((2 : Fin 3).succ.val + 1) * value a z ≤
        (rawCost.meanMovement 2 : ℝ) *
          (site.amplitude ^ ((((2 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) *
            (site.withMaterialPhases phase wave).δ ^ (-3 * ((2 : Fin 3).succ.val : ℝ) / 2)))
    (hpaidErr : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2,
        (Real.sqrt site.amplitude) ^ ((2 : Fin 3).succ.val + 1) * error a z k ≤
          (rawCost.meanError 2 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ)) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V Z 2 where
  count := cnt
  summands := means
  value := value
  error := error
  movement := hmov
  remaining := by
    let live := site.withMaterialPhases phase wave
    have hG := site_G_smooth live
    have hmax := site_chart_maximal live
    intro a z hz k hk u v
    have hzT : z ∈ (live.chart a).target := site_obs_mem_target live a hz
    obtain ⟨O, read, hO, hzO, _, hreads⟩ := exists_observer_normal_readings_of_placed
      (hG.of_le (by simp)) (fun t ↦ live.chart (owner t)) (fun t ↦ hmax (owner t))
      rank chartD means hsupp hgerm hann (live.chart a) (hmax a) z hzT
    obtain ⟨jet⟩ := hrem a z hz k hk u v
    let W := jet.window ∩ O
    have hW : IsOpen W := jet.isOpen.inter hO
    have hzW : z ∈ W := ⟨jet.mem, hzO⟩
    have hsame : EqOn
        (fun x ↦ (mixedChartLift live U V Z 2).formalMean a (live.chart a) u v x - ∑ t, read t u v x)
        (fun x ↦ (mixedChartLift live U V Z 2).formalMean a (live.chart a) u v x -
          quarticPacketComponent (live.chart a) u v
            (linearStrain (I := IM) live.slope live.G (finiteNormalMean Finset.univ means).field) x) W := by
      intro x hx
      have hterms (t : Fin cnt) (_ : t ∈ (Finset.univ : Finset (Fin cnt))) :=
        (hreads t).eq_strain hG (hmax a) live.slope_ne hO x hx.2 u v
      have htot := (finite_normal_mean_strain Finset.univ means live.G live.slope).2
        ((live.chart a).symm x) (inverseChartTangent (live.chart a) x u)
        (inverseChartTangent (live.chart a) x v)
      exact congrArg (fun val : ℝ ↦ (mixedChartLift live U V Z 2).formalMean a (live.chart a) u v x - val)
        (htot.trans (Finset.sum_congr rfl hterms)).symm
    have hrightJet : Nonempty (QuarticComponentJet
        (fun x ↦ (mixedChartLift live U V Z 2).formalMean a (live.chart a) u v x - ∑ t, read t u v x)
        z k live.δ (error a z k * (‖u‖ * ‖v‖))) := by
      refine ⟨⟨W, hW, hzW, (jet.reg.mono Set.inter_subset_left).congr_of_mem (fun _ hy ↦ hsame hy) hzW, ?_⟩⟩
      rw [hsame.iteratedFDerivWithin (𝕜 := ℝ) k hzW]
      exact jet.restrict_bound hW hzW
    refine ⟨O, read, fun x ↦ (mixedChartLift live U V Z 2).formalMean a (live.chart a) u v x,
      0, error a z k * (‖u‖ * ‖v‖), hO, hzO, fun t _ ↦ hreads t, by linarith, ?_, hrightJet⟩
    change Nonempty (QuarticComponentJet (fun x ↦
      (mixedChartLift live U V Z 2).formalMean a (live.chart a) u v x -
      (mixedChartLift live U V Z 2).formalMean a (live.chart a) u v x) z k live.δ 0)
    simpa only [sub_self] using zero_component_jet z k live.δ
  paidPosition := hpaidPos
  paidError := hpaidErr
  jets := stage3_materialGridMeanJets_trivial j β basis site phase wave r m rawRates rawCost means

/-- **Zero-error exact Stage-3 `MaterialGridMeanData`**:
Whenever the sum of placed normal strains matches `(mixedChartLift live U V Z 2).formalMean`
identically on an open neighborhood of every observation point `z ∈ live.obs a`, `error = 0`,
`paidError` and `jets` are discharged unconditionally, and ONLY `paidPosition` remains. -/
def stage3_materialGridMeanData_exact_zero_error
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis BIdx ℝ (StrongDual ℝ X)) (basis : Module.Basis BIdx ℝ F)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (U V Z : MixedPhysicalWeight κ n M)
    {cnt : ℕ} (owner : Fin cnt → «ι») (rank : Fin cnt → ℕ)
    (chartD : ∀ t : Fin cnt, NormalMeanChart (n := n) S (rank t)
      (site.withMaterialPhases phase wave).G
      ((site.withMaterialPhases phase wave).chart (owner t))
      (site.withMaterialPhases phase wave).slope)
    (means : Fin cnt → QuarticMeanField n M)
    (hsupp : ∀ t, tsupport (means t).field ⊆
      ((site.withMaterialPhases phase wave).chart (owner t)).symm '' (chartD t).support)
    (hgerm : ∀ t y, y ∈ (chartD t).domain →
      (means t).field ∘ (((site.withMaterialPhases phase wave).chart (owner t)).symm : X → M) =ᶠ[𝓝 y]
        (chartD t).position)
    (hann : ∀ t y, y ∈ (chartD t).domain →
      ∀ q' ∈ ((chartD t).row y).ker, (chartD t).forcing y q' = 0)
    (hexact : ∀ a, ∀ z ∈ ((site.withMaterialPhases phase wave).chart a).target, ∀ u v : X,
      (mixedChartLift (site.withMaterialPhases phase wave) U V Z 2).formalMean a
        ((site.withMaterialPhases phase wave).chart a) u v z =
      quarticPacketComponent ((site.withMaterialPhases phase wave).chart a) u v
        (linearStrain (I := IM) (site.withMaterialPhases phase wave).slope
          (site.withMaterialPhases phase wave).G (finiteNormalMean Finset.univ means).field) z)
    (value : «ι» → X → ℝ)
    (hmov : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘
        (((site.withMaterialPhases phase wave).chart a).symm : X → M)) z
        (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2)
        (site.withMaterialPhases phase wave).δ ≤ value a z)
    (hpaidPos : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      (Real.sqrt site.amplitude) ^ ((2 : Fin 3).succ.val + 1) * value a z ≤
        (rawCost.meanMovement 2 : ℝ) *
          (site.amplitude ^ ((((2 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) *
            (site.withMaterialPhases phase wave).δ ^ (-3 * ((2 : Fin 3).succ.val : ℝ) / 2))) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V Z 2 := by
  let live := site.withMaterialPhases phase wave
  refine stage3_materialGridMeanData_of_placed_charts j β basis site phase wave r m rawRates rawCost
    U V Z owner rank chartD means hsupp hgerm hann value (fun _ _ _ ↦ 0) hmov ?_ hpaidPos ?_
  · intro a z hz k _ u v
    have hzT : z ∈ (live.chart a).target := site_obs_mem_target live a hz
    simpa only [zero_mul] using zero_component_jet_of_eqOn (live.chart a).open_target hzT
      (fun y hy ↦ sub_eq_zero.mpr (hexact a y hy u v)) k live.δ
  · intro a z _ k _
    simp only [mul_zero]
    exact mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg site.positive.le _)

/-- Partition-weighted `NormalMeanChart` for a global smooth symmetric tensor `H : SymmetricTensorSection`:
weights `chartD.readGlobalMeanTensor H` by the smooth atlas partition function `part j`. -/
def partitionWeightedChart {k : ℕ} {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (chartD : NormalMeanChart (n := n) S k F e σ)
    (part : M → ℝ) (hpartSmooth : ContMDiff IM 𝓘(ℝ, ℝ) ∞ part)
    (hpartSupp : tsupport part ⊆ e.symm '' chartD.support)
    (H : SymmetricTensorSection (I := IM) (M := M))
    (hHSmooth : ContDiffOn ℝ ∞ (fun z ↦ chartD.readGlobalMeanTensor H z) chartD.domain) :
    NormalMeanChart (n := n) S k F e σ where
  domain := chartD.domain
  openDomain := chartD.openDomain
  inside := chartD.inside
  support := chartD.support
  compact := chartD.compact
  buffered := chartD.buffered
  stress := chartD.stress
  metric := chartD.metric
  row := chartD.row
  frame := chartD.frame
  forcing := fun z ↦ part (e.symm z) • chartD.readGlobalMeanTensor H z
  metricSmooth := chartD.metricSmooth
  rowSmooth := chartD.rowSmooth
  frameSmooth := chartD.frameSmooth
  forcingSmooth := by
    have hcomp : ContDiffOn ℝ ∞ (part ∘ (e.symm : X → M)) e.target :=
      (hpartSmooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
    exact (hcomp.mono chartD.inside).smul hHSmooth
  positive := chartD.positive
  onto := chartD.onto
  vanishes := by
    intro z hz hout
    have h0 : part (e.symm z) = 0 := by
      by_contra hne
      have hmem : e.symm z ∈ tsupport part := subset_tsupport part hne
      obtain ⟨y, hy, hyx⟩ := hpartSupp hmem
      have hytgt : y ∈ e.target := chartD.inside (chartD.buffered hy)
      have heq : z = y := by
        calc
          z = e (e.symm z) := (e.right_inv (chartD.inside hz)).symm
          _ = e (e.symm y) := congrArg e hyx.symm
          _ = y := e.right_inv hytgt
      exact hout (heq ▸ hy)
    rw [h0, zero_smul]
  normal := chartD.normal
  shape := chartD.shape

omit [DecidableEq κ] [DecidableEq «ι»] [CompactSpace M] in
/-- **Exact atlas-partition Stage-3 reconstruction**:
If a global smooth symmetric 2-tensor `H` reads `(mixedChartLift live U V Z 2).formalMean` on
every `(live.chart a).target` and annihilates `(chartD b).row z` on `(chartD b).domain` for one
`NormalMeanChart` per atlas chart `b : «ι»` whose support covers `tsupport (site.atlas.part b)`,
then placing the partition-weighted charts `P b` reconstructs `formalMean` **IDENTICALLY** on
every chart (`error = 0`)! -/
theorem exists_stage3_partition_exact_means
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (U V Z : MixedPhysicalWeight κ n M)
    (rank : «ι» → ℕ)
    (chartD : ∀ b : «ι», NormalMeanChart (n := n) S (rank b)
      (site.withMaterialPhases phase wave).G
      ((site.withMaterialPhases phase wave).chart b)
      (site.withMaterialPhases phase wave).slope)
    (hpartSupp : ∀ b : «ι», tsupport (site.atlas.part b) ⊆
      ((site.withMaterialPhases phase wave).chart b).symm '' (chartD b).support)
    (H : SymmetricTensorSection (I := IM) (M := M))
    (hHSmooth : ∀ b : «ι», ContDiffOn ℝ ∞ (fun z ↦ (chartD b).readGlobalMeanTensor H z) (chartD b).domain)
    (hHRead : ∀ a : «ι», ∀ z ∈ ((site.withMaterialPhases phase wave).chart a).target, ∀ u v : X,
      quarticPacketComponent ((site.withMaterialPhases phase wave).chart a) u v H.val z =
        (mixedChartLift (site.withMaterialPhases phase wave) U V Z 2).formalMean a
          ((site.withMaterialPhases phase wave).chart a) u v z)
    (hHAnn : ∀ b : «ι», ∀ z ∈ (chartD b).domain, ∀ q' ∈ ((chartD b).row z).ker,
      (chartD b).readGlobalMeanTensor H z q' = 0) :
    let live := site.withMaterialPhases phase wave
    let idx := (Fintype.equivFin «ι»).symm
    let Dpart := fun t : Fin (Fintype.card «ι») ↦
      partitionWeightedChart (site_chart_maximal live (idx t)) (chartD (idx t))
        (site.atlas.part (idx t)) (site.atlas.part (idx t)).contMDiff (hpartSupp (idx t))
        H (hHSmooth (idx t))
    ∃ means : Fin (Fintype.card «ι») → QuarticMeanField n M,
      (∀ t, tsupport (means t).field ⊆ (live.chart (idx t)).symm '' (Dpart t).support) ∧
      (∀ t y, y ∈ (Dpart t).domain →
        (means t).field ∘ ((live.chart (idx t)).symm : X → M) =ᶠ[𝓝 y] (Dpart t).position) ∧
      (∀ t y, y ∈ (Dpart t).domain → ∀ q' ∈ ((Dpart t).row y).ker, (Dpart t).forcing y q' = 0) ∧
      (∀ a, ∀ z ∈ (live.chart a).target, ∀ u v : X,
        (mixedChartLift live U V Z 2).formalMean a (live.chart a) u v z =
        quarticPacketComponent (live.chart a) u v
          (linearStrain (I := IM) live.slope live.G (finiteNormalMean Finset.univ means).field) z) := by
  intro live idx Dpart
  have hG := site_G_smooth live
  have hmax := site_chart_maximal live
  have hplaced (t : Fin (Fintype.card «ι»)) := (Dpart t).exists_placed (hmax (idx t))
  choose means hsupp hgerm using hplaced
  have hann : ∀ t y, y ∈ (Dpart t).domain → ∀ q' ∈ ((Dpart t).row y).ker, (Dpart t).forcing y q' = 0 := by
    intro t y hy q' hq'
    change site.atlas.part (idx t) ((live.chart (idx t)).symm y) •
      (chartD (idx t)).readGlobalMeanTensor H y q' = 0
    rw [hHAnn (idx t) y hy q' hq', smul_zero]
  refine ⟨means, hsupp, hgerm, hann, ?_⟩
  intro a z hz u v
  rw [← hHRead a z hz u v]
  have htot := (finite_normal_mean_strain Finset.univ means live.G live.slope).2
    ((live.chart a).symm z) (inverseChartTangent (live.chart a) z u)
    (inverseChartTangent (live.chart a) z v)
  change quarticPacketComponent (live.chart a) u v H.val z =
    linearStrain (I := IM) live.slope live.G (∑ l : Fin (Fintype.card «ι»), (means l).field)
      ((live.chart a).symm z) (inverseChartTangent (live.chart a) z u)
      (inverseChartTangent (live.chart a) z v)
  rw [htot]
  have hterm (t : Fin (Fintype.card «ι»)) :
      quarticPacketComponent (live.chart a) u v
        (linearStrain (I := IM) live.slope live.G (means t).field) z =
      site.atlas.part (idx t) ((live.chart a).symm z) *
        quarticPacketComponent (live.chart a) u v H.val z := by
    rw [placed_chart_global_strain hG (hmax (idx t)) live.slope_ne (Dpart t) (means t)
      (hsupp t) (hgerm t) (hann t) (hmax a) hz u v]
    by_cases hsrc : (live.chart a).symm z ∈ (live.chart (idx t)).source
    · simp only [hsrc, ↓reduceDIte]
      by_cases hdom : (live.chart (idx t)) ((live.chart a).symm z) ∈ (Dpart t).domain
      · simp only [hdom, ↓reduceDIte]
        let R := (live.chart (idx t) : M → X) ∘ ((live.chart a).symm : X → M)
        change site.atlas.part (idx t) ((live.chart (idx t)).symm (R z)) *
          (chartD (idx t)).readGlobalMeanTensor H (R z)
            ((chartD (idx t)).stress.symm (symmetricSquareProduct X (fderiv ℝ R z u) (fderiv ℝ R z v))) = _
        rw [(chartD (idx t)).readGlobalMeanTensor_slot H (R z) (fderiv ℝ R z u) (fderiv ℝ R z v)]
        have hleft : (live.chart (idx t)).symm (R z) = (live.chart a).symm z :=
          (live.chart (idx t)).left_inv hsrc
        rw [hleft, ← quarticPacketComponent_chart_transition (live.chart (idx t)) (live.chart a)
          (hmax (idx t)) (hmax a) H.val z u v hz hsrc]
      · simp only [hdom, ↓reduceDIte]
        have hpart0 : site.atlas.part (idx t) ((live.chart a).symm z) = 0 := by
          by_contra hne
          obtain ⟨y, hy, hyx⟩ := hpartSupp (idx t) (subset_tsupport _ hne)
          have hydom : y ∈ (Dpart t).domain := (chartD (idx t)).buffered hy
          have hytgt : y ∈ (live.chart (idx t)).target := (chartD (idx t)).inside hydom
          have heq : (live.chart (idx t)) ((live.chart a).symm z) = y := by
            rw [← hyx, (live.chart (idx t)).right_inv hytgt]
          exact hdom (heq ▸ hydom)
        rw [hpart0, zero_mul]
    · simp only [hsrc, ↓reduceDIte]
      have hpart0 : site.atlas.part (idx t) ((live.chart a).symm z) = 0 := by
        by_contra hne
        obtain ⟨y, hy, hyx⟩ := hpartSupp (idx t) (subset_tsupport _ hne)
        have hytgt : y ∈ (live.chart (idx t)).target := (chartD (idx t)).inside ((chartD (idx t)).buffered hy)
        exact hsrc (hyx ▸ (live.chart (idx t)).map_target hytgt)
      rw [hpart0, zero_mul]
  change quarticPacketComponent (live.chart a) u v H.val z =
    ∑ t : Fin (Fintype.card «ι»),
      quarticPacketComponent (live.chart a) u v (linearStrain (I := IM) live.slope live.G (means t).field) z
  rw [Finset.sum_congr rfl (fun t _ ↦ hterm t), ← Finset.sum_mul]
  have hsum1 : (∑ t : Fin (Fintype.card «ι»), site.atlas.part (idx t) ((live.chart a).symm z)) = 1 := by
    rw [idx.sum_comp (fun b : «ι» ↦ site.atlas.part b ((live.chart a).symm z))]
    have hfin := site.atlas.part.sum_eq_one (Set.mem_univ ((live.chart a).symm z))
    simpa only [finsum_eq_sum_of_fintype] using hfin
  rw [hsum1, one_mul]

end Stage3MeanData

#print axioms CriticalEmbedding.Feedback.NeonStage3Mean.stage3_materialGridMeanJets_trivial
#print axioms CriticalEmbedding.Feedback.NeonStage3Mean.stage3_materialGridMeanData_of_placed_charts
#print axioms CriticalEmbedding.Feedback.NeonStage3Mean.stage3_materialGridMeanData_exact_zero_error
#print axioms CriticalEmbedding.Feedback.NeonStage3Mean.partitionWeightedChart
#print axioms CriticalEmbedding.Feedback.NeonStage3Mean.exists_stage3_partition_exact_means

end CriticalEmbedding.Feedback.NeonStage3Mean
