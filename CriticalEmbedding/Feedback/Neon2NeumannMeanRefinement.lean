import CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import CriticalEmbedding.Endpoint.PhysicalAngularSpatialQuadrature

/-!
# Arbitrary-Guard Hessian Jets, Room `PhysicalSourceRowGeometry`, and `K`-Step Depth-0 Neumann Mean Refinement

Zero `Coefficients/` imports (fast verification cone). Provides the four quantitative bridges needed
by `Neon2TwoBandTransportPrimaries.lean`:

1. **Section 1 — Arbitrary-`guard` Divided Hessian Jets (`exists_smoothed_displacement_rawHessian_jets_any_guard`,
   `divided_hessian_forcingJet_of_reference_and_guard`)**:
   Lifts `exists_terminal_sampled_displacement` from `‖A.lowPosition‖ ≤ ρ` to arbitrary `guard ≥ 0`
   directly from `A.exists_lowPosition_smoothing_bound` and `exists_smoothed_displacement_first_array_gain`,
   supplying `ForcingJet N b O O (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s Fbar i)) (P + H_u)`
   on any open room `O ⊆ A.observationSet c s i`.

2. **Section 2 — `NormalMeanChart.rescale` + Room `PhysicalShapeRowSource` & `PhysicalSourceRowGeometry`**:
   - Rescales `D : NormalMeanChart S k F e ((s : ℝ) * μ)` to `NormalMeanChart S k ((s : ℝ)⁻¹ • F) e μ`
     keeping `row`, `frame`, `metric`, `domain`, and `groundVector` identical.
   - Constructs `PhysicalShapeRowSource` and all 14 fields of `PhysicalSourceRowGeometry` on an open
     room `O ⊆ D.domain` directly from `FirstArrayOrderAt` / `PhysicalCorrectionOrderAt` position jets
     and `WeightedJetBound` on `fderiv ℝ D.row`, `D.frame`, and right-inverse norm `≤ R_B`.

3. **Section 3 — Abstract `K`-Step Depth-0 Neumann Mean Contraction (`neumann_depth0_transport_mean_solve`)**:
   Iterates any exact depth-0 algebraic solver `(t_k, M_k) = Solve(T_k)` with `T_{k+1} = -R_cont(t_k)`
   for `K` steps, losing only 1 derivative per step and contracting by `(C_R * C_S * θ)^K` while
   preserving positivity (`1/2 ≤ t_tot`) and smooth `WeightedJetBound` bounds.

4. **Section 4 — MVT Continuum Transport Shift Jet Bound (`continuum_transport_shift_jet`)**:
   Bounds `WeightedJetBound J w univ (Φ_d - Φ_0)` by `C_shift * (M_F + M_r) * (d / w) * B_t` via
   `shiftedBanachSource_original_volume`, `MaterialIntegralRows.weighted`, and mean-value inequalities
   in `x` and `r = d / w`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold IsManifold Bundle MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2NeumannMeanRefinement

open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RealizedNormalMean
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.NewBatch09
open CriticalEmbedding.Phase1
open CriticalEmbedding.Correction.Phase1

@[reducible] private local instance nnmrChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance nnmrChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-! ## Section 1: Arbitrary-Guard Divided Hessian Jets -/

section AnyGuardHessianJets

variable {n : ℕ} {«ι» M : Type*} [Fintype «ι»] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))

/-- Arbitrary-`guard` `rawHessian` jet bound for the smoothed displacement
`U := A.smoothMap c s m b W ∘ (A.nativeCharts c s i).symm` up to arbitrary order `N`. -/
theorem exists_smoothed_displacement_rawHessian_jets_any_guard
    (A : BufferedScalarAtlas «ι» n M) (m N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (b : ℝ), 0 < b → b ≤ 1 → 2 * b ≤ A.radius →
      ∀ (W : M → Y) (hW : ContMDiff IM IY ∞ W) (guard : ℝ),
        ‖A.lowPosition c s W hW‖ ≤ guard →
      ∀ (i : «ι») (x : X), x ∈ A.observationSet c s i →
        let U := A.smoothMap c s m b W ∘ ((A.nativeCharts c s i).symm : X → M)
        ∀ k ≤ N, b ^ k * ‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian U) x‖ ≤ C * guard := by
  obtain ⟨C_low, hClow, hLow⟩ := A.exists_lowPosition_smoothing_bound (F := Y)
  obtain ⟨C_high, hChigh, hHigh⟩ := exists_smoothed_displacement_first_array_gain A m (N + 1)
  refine ⟨max C_low C_high, hClow.le.trans (le_max_left _ _), ?_⟩
  intro c s hs b hb hb1 hbuf W hW guard hGuard i x hx U k hk
  have hGuardNN : 0 ≤ guard := (norm_nonneg _).trans hGuard
  let SW := A.smoothMap c s m b W
  have hSW : ContMDiff IM IY ∞ SW := A.smoothMap_contMDiff c s m b hW
  cases k with
  | zero =>
    have hLowBound : ‖A.lowPosition c s SW hSW‖ ≤ C_low * guard :=
      (hLow c s hs m b hb hbuf W hW).trans (mul_le_mul_of_nonneg_left hGuard hClow.le)
    have hTable := (A.lowPosition_norm_le_iff c s SW hSW (mul_nonneg hClow.le hGuardNN)).mp hLowBound
    have h2 : ‖iteratedFDeriv ℝ 2 U x‖ ≤ C_low * guard := hTable i 2 (by decide) x hx
    have hRaw : ‖ShapeResponse.rawHessian U x‖ ≤ ‖iteratedFDeriv ℝ 2 U x‖ :=
      (ShapeResponse.raw_jet_norms U x).1.le
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      hRaw.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left C_low C_high) hGuardNN))
  | succ l =>
    have hGain := hHigh c s hs b hb hb1 hbuf W hW (l + 2) (by omega) (by omega) i x hx
    have hNormEq : ‖iteratedFDeriv ℝ (l + 1) (ShapeResponse.rawHessian U) x‖ =
        ‖iteratedFDeriv ℝ (l + 3) U x‖ := by
      simp only [ShapeResponse.rawHessian, norm_iteratedFDeriv_fderiv]
    rw [hNormEq]
    have hSub : l + 2 - 2 = l := by omega
    rw [hSub] at hGain
    calc
      b ^ (l + 1) * ‖iteratedFDeriv ℝ (l + 3) U x‖
        = b * (b ^ l * ‖iteratedFDeriv ℝ (l + 3) U x‖) := by rw [pow_succ]; ring
      _ ≤ 1 * (b ^ l * ‖iteratedFDeriv ℝ (l + 3) U x‖) :=
          mul_le_mul_of_nonneg_right hb1 (mul_nonneg (pow_nonneg hb.le l) (norm_nonneg _))
      _ = b ^ l * ‖iteratedFDeriv ℝ (l + 3) U x‖ := one_mul _
      _ ≤ C_high * ‖A.lowPosition c s W hW‖ := hGain
      _ ≤ C_high * guard := mul_le_mul_of_nonneg_left hGuard hChigh
      _ ≤ max C_low C_high * guard := mul_le_mul_of_nonneg_right (le_max_right C_low C_high) hGuardNN

/-- Combines reference divided Hessian jets (`P`) with arbitrary-`guard` smoothed displacement jets
to obtain `ForcingJet N b O O (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s Fbar i)) (P + C * guard)`. -/
theorem divided_hessian_forcingJet_of_reference_and_guard
    (A : BufferedScalarAtlas «ι» n M) (m N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (μ : ℝ) (b : {r : ℝ // 0 < r}), 0 < μ → (b : ℝ) ≤ 1 → 2 * (b : ℝ) ≤ A.radius →
      ∀ (F W : M → Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W)
        (guard P : ℝ), 0 ≤ P → ‖A.lowPosition c s W hW‖ ≤ guard →
      ∀ («D» : SymmetricTensorSection (I := IM) (M := M)) (i : «ι») (O : Set X),
        IsOpen O → O ⊆ A.observationSet c s i →
        (∀ x ∈ O, ∀ k ≤ N, (b : ℝ) ^ k *
          ‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s F i)) x‖ ≤ P) →
        let pair := smoothedCorrectionPair m ((s : ℝ) * (b : ℝ)) A.part A.chart A.cutoff W «D»
        let Fbar := installedPosition F pair.1 ((s : ℝ) * μ)
        ForcingJet N b O O
          (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s Fbar i)) (P + C * guard) := by
  obtain ⟨C, hC, hDisp⟩ := exists_smoothed_displacement_rawHessian_jets_any_guard A m N
  refine ⟨C, hC, ?_⟩
  intro c s hs μ b hμ hb1 hbuf F W hF hW guard P hP hGuard «D» i O opO hOsub hRef pair Fbar
  have hGuardNN : 0 ≤ guard := (norm_nonneg _).trans hGuard
  let SW := A.smoothMap c s m (b : ℝ) W
  have hSW : ContMDiff IM IY ∞ SW := A.smoothMap_contMDiff c s m (b : ℝ) hW
  have hEqSW : pair.1 = SW := (A.smoothMap_eq_physical c s m b.property W).symm
  let U := SW ∘ ((A.nativeCharts c s i).symm : X → M)
  have hFbarSmooth : ContMDiff IM IY ∞ Fbar := by
    unfold Fbar installedPosition
    rw [hEqSW]
    exact hF.add (((contDiff_const_smul ((s : ℝ) * μ)).contMDiff).comp hSW)
  have hGsm : ContDiffOn ℝ ∞ (nativeReferenceMap A c s F i) O := fun x hx =>
    (nativeReferenceMap_smooth A c s F hF i x (hOsub hx)).contDiffWithinAt
  have hGbarSm : ContDiffOn ℝ ∞ (nativeReferenceMap A c s Fbar i) O := fun x hx =>
    (nativeReferenceMap_smooth A c s Fbar hFbarSmooth i x (hOsub hx)).contDiffWithinAt
  have hUsm : ContDiffOn ℝ ∞ U O := fun x hx =>
    ((hSW _).comp x (contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s)
      (nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s (hOsub hx)))).contDiffAt.contDiffWithinAt
  have hHessSm : ContDiffOn ℝ ∞ (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s Fbar i)) O :=
    ((hGbarSm.fderiv_of_isOpen (m := (∞ : WithTop ℕ∞)) opO (by simp)).fderiv_of_isOpen
      (m := (∞ : WithTop ℕ∞)) opO (by simp)).const_smul μ⁻¹
  have hHessFSm : ContDiffOn ℝ ∞ (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s F i)) O :=
    ((hGsm.fderiv_of_isOpen (m := (∞ : WithTop ℕ∞)) opO (by simp)).fderiv_of_isOpen
      (m := (∞ : WithTop ℕ∞)) opO (by simp)).const_smul μ⁻¹
  have hHessUSm : ContDiffOn ℝ ∞ (ShapeResponse.rawHessian U) O :=
    (hUsm.fderiv_of_isOpen (m := (∞ : WithTop ℕ∞)) opO (by simp)).fderiv_of_isOpen
      (m := (∞ : WithTop ℕ∞)) opO (by simp)
  have hMapEq : nativeReferenceMap A c s Fbar i = nativeReferenceMap A c s F i + μ • U := by
    funext x
    change (s : ℝ)⁻¹ • (F ((A.nativeCharts c s i).symm x) + ((s : ℝ) * μ) • pair.1 ((A.nativeCharts c s i).symm x)) =
      (s : ℝ)⁻¹ • F ((A.nativeCharts c s i).symm x) + μ • U x
    rw [hEqSW, smul_add, smul_smul]
    have hmul : (s : ℝ)⁻¹ * ((s : ℝ) * μ) = μ := by field_simp [s.property.ne']
    rw [hmul]
    rfl
  have hHessEq : EqOn (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s Fbar i))
      (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s F i) + ShapeResponse.rawHessian U) O := by
    intro x hx
    have hD1 : fderiv ℝ (nativeReferenceMap A c s Fbar i) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ (nativeReferenceMap A c s F i) y + μ • fderiv ℝ U y) := by
      filter_upwards [opO.mem_nhds hx] with y hy
      rw [hMapEq]
      have hdF : DifferentiableAt ℝ (nativeReferenceMap A c s F i) y :=
        (hGsm.contDiffAt (opO.mem_nhds hy)).differentiableAt (by simp)
      have hdU : DifferentiableAt ℝ U y :=
        (hUsm.contDiffAt (opO.mem_nhds hy)).differentiableAt (by simp)
      rw [fderiv_add hdF (hdU.const_smul μ), fderiv_const_smul hdU]
    have hD2 : fderiv ℝ (fderiv ℝ (nativeReferenceMap A c s Fbar i)) x =
        fderiv ℝ (fderiv ℝ (nativeReferenceMap A c s F i)) x + μ • fderiv ℝ (fderiv ℝ U) x := by
      rw [hD1.fderiv_eq]
      have hdF2 : DifferentiableAt ℝ (fderiv ℝ (nativeReferenceMap A c s F i)) x :=
        ((hGsm.fderiv_of_isOpen (m := (∞ : WithTop ℕ∞)) opO (by simp)).contDiffAt
          (opO.mem_nhds hx)).differentiableAt (by simp)
      have hdU2 : DifferentiableAt ℝ (fderiv ℝ U) x :=
        ((hUsm.fderiv_of_isOpen (m := (∞ : WithTop ℕ∞)) opO (by simp)).contDiffAt
          (opO.mem_nhds hx)).differentiableAt (by simp)
      rw [fderiv_add hdF2 (hdU2.const_smul μ), fderiv_const_smul hdU2]
    change μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s Fbar i) x =
      μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s F i) x + ShapeResponse.rawHessian U x
    unfold ShapeResponse.rawHessian
    rw [hD2, smul_add, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  refine ⟨hHessSm, hHessSm.of_le (by simp), add_nonneg hP (mul_nonneg hC hGuardNN), ?_⟩
  intro k hk x hx
  have hGerm : (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s Fbar i)) =ᶠ[𝓝 x]
      (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s F i) + ShapeResponse.rawHessian U) :=
    hHessEq.eventuallyEq_of_mem (opO.mem_nhds hx)
  rw [(hGerm.iteratedFDeriv ℝ k).eq_of_nhds]
  rw [iteratedFDeriv_add_apply ((hHessFSm.contDiffAt (opO.mem_nhds hx)).of_le (by simp))
    ((hHessUSm.contDiffAt (opO.mem_nhds hx)).of_le (by simp))]
  calc
    (b : ℝ) ^ k * ‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s F i)) x +
        iteratedFDeriv ℝ k (ShapeResponse.rawHessian U) x‖
      ≤ (b : ℝ) ^ k * (‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s F i)) x‖ +
          ‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian U) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg b.property.le k)
    _ = (b : ℝ) ^ k * ‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s F i)) x‖ +
        (b : ℝ) ^ k * ‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian U) x‖ := mul_add _ _ _
    _ ≤ P + C * guard :=
        add_le_add (hRef x hx k hk) (hDisp c s hs (b : ℝ) b.property hb1 hbuf W hW guard hGuard i x (hOsub hx) k hk)

end AnyGuardHessianJets

/-! ## Section 2: `NormalMeanChart.rescale` + Room `PhysicalShapeRowSource` & `PhysicalSourceRowGeometry` -/

section NormalChartGeometry

variable {n k : ℕ} {M S : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Q" => E k

private lemma firstJetNormal_smul {f : X → Y} {z : X} {c : ℝ} (hc : c ≠ 0)
    (hd : DifferentiableAt ℝ f z) :
    (LinearMap.range (fderiv ℝ (c • f) z).toLinearMap)ᗮ =
      (LinearMap.range (fderiv ℝ f z).toLinearMap)ᗮ := by
  have hrange : LinearMap.range (fderiv ℝ (c • f) z).toLinearMap =
      LinearMap.range (fderiv ℝ f z).toLinearMap := by
    have hfd : fderiv ℝ (c • f) z = c • fderiv ℝ f z := fderiv_const_smul hd c
    rw [hfd]
    ext y
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨c • v, by simpa only [ContinuousLinearMap.coe_coe, map_smul, smul_apply] using hv⟩
    · rintro ⟨v, hv⟩
      refine ⟨c⁻¹ • v, ?_⟩
      change c • (fderiv ℝ f z) (c⁻¹ • v) = y
      rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
      exact hv
  rw [hrange]

/-- Rescales `D : NormalMeanChart S k F e ((s : ℝ) * μ)` to `NormalMeanChart S k ((s : ℝ)⁻¹ • F) e μ`
with identical `domain`, `support`, `stress`, `metric`, `row`, `frame`, and `forcing`. -/
def normalMeanChartRescale {F : M → Y} {e : OpenPartialHomeomorph M X}
    {s : {r : ℝ // 0 < r}} {μ : ℝ} (hμ : μ ≠ 0)
    («D» : NormalMeanChart S k F e ((s : ℝ) * μ))
    (hF : ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) «D».domain) :
    NormalMeanChart S k ((s : ℝ)⁻¹ • F) e μ where
  domain := «D».domain
  openDomain := «D».openDomain
  inside := «D».inside
  support := «D».support
  compact := «D».compact
  buffered := «D».buffered
  stress := «D».stress
  metric := «D».metric
  row := «D».row
  frame := «D».frame
  forcing := «D».forcing
  metricSmooth := «D».metricSmooth
  rowSmooth := «D».rowSmooth
  frameSmooth := «D».frameSmooth
  forcingSmooth := «D».forcingSmooth
  positive := «D».positive
  onto := «D».onto
  vanishes := «D».vanishes
  normal := by
    intro z hz b
    have hComp : (((s : ℝ)⁻¹ • F) ∘ (e.symm : X → M)) = (s : ℝ)⁻¹ • (F ∘ (e.symm : X → M)) := rfl
    rw [hComp, firstJetNormal_smul (inv_ne_zero s.property.ne')
      ((hF.contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp))]
    exact «D».normal z hz b
  shape := by
    intro z hz v w
    let Fc := F ∘ (e.symm : X → M)
    have hComp : (((s : ℝ)⁻¹ • F) ∘ (e.symm : X → M)) = (s : ℝ)⁻¹ • Fc := rfl
    have hN : (LinearMap.range (fderiv ℝ ((s : ℝ)⁻¹ • Fc) z).toLinearMap)ᗮ =
        (LinearMap.range (fderiv ℝ Fc z).toLinearMap)ᗮ :=
      firstJetNormal_smul (inv_ne_zero s.property.ne')
        ((hF.contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp))
    have hD1 : fderiv ℝ ((s : ℝ)⁻¹ • Fc) =ᶠ[𝓝 z] (s : ℝ)⁻¹ • fderiv ℝ Fc := by
      filter_upwards [«D».openDomain.mem_nhds hz] with y hy
      exact fderiv_const_smul ((hF.contDiffAt («D».openDomain.mem_nhds hy)).differentiableAt (by simp)) (s : ℝ)⁻¹
    have hD2 : fderiv ℝ (fderiv ℝ ((s : ℝ)⁻¹ • Fc)) z = (s : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ Fc) z := by
      rw [hD1.fderiv_eq]
      exact fderiv_const_smul
        (((hF.fderiv_of_isOpen (m := (∞ : WithTop ℕ∞)) «D».openDomain (by simp)).contDiffAt
          («D».openDomain.mem_nhds hz)).differentiableAt (by simp))
        (s : ℝ)⁻¹
    dsimp only
    rw [hComp, hN, hD2]
    have hApply : (((s : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ Fc) z) v) w = (s : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ Fc) z v w := rfl
    rw [hApply, map_smul, map_smul, smul_smul]
    have hInv : μ⁻¹ * (s : ℝ)⁻¹ = ((s : ℝ) * μ)⁻¹ := by field_simp [s.property.ne', hμ]
    rw [hInv]
    exact «D».shape z hz v w

/-- Fixed continuous linear map reading the `i`-th bilinear shape form from a stress row `B : S →L[ℝ] E k`. -/
def rowCoordToForm (j : S ≃ₗ[ℝ] SymmetricSquare X) (i : Fin k) :
    (S →L[ℝ] Q) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ) :=
  (normalMeanStressReader j).comp ((ContinuousLinearMap.compL ℝ S Q ℝ) (EuclideanSpace.proj i))

theorem rowCoordToForm_apply (j : S ≃ₗ[ℝ] SymmetricSquare X) (i : Fin k)
    (B : S →L[ℝ] Q) (v w : X) :
    rowCoordToForm j i B v w = (B (j.symm (symmetricSquareProduct X v w))) i := rfl

/-- Builds `PhysicalShapeRowSource` and the Riesz right-inverse bound on an open set `O ⊆ D.domain`
directly from a uniform bound `R_B` on `‖metricRowRightInverse (D.metric x) (D.row x)‖`. -/
theorem physicalShapeRowSource_of_normalChart_inverse_bound
    (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ C_tr : ℝ, 0 ≤ C_tr ∧
      ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {μ : ℝ}
        («D» : NormalMeanChart S k F e μ), «D».stress = j →
        ∀ (O : Set X), O ⊆ «D».domain →
        ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) «D».domain →
        ∀ (R_B : ℝ), 0 < R_B →
        (∀ x ∈ O, ‖metricRowRightInverse («D».metric x) («D».row x)‖ ≤ R_B) →
        let R_riesz := (1 + C_tr) * R_B
        let α := (R_riesz * (‖integerFeedbackStressRead j‖ + 1))⁻¹
        0 < α ∧
        (∀ x ∈ O, ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row x)‖ ≤ R_riesz) ∧
        PhysicalShapeRowSource μ α (F ∘ (e.symm : X → M)) «D».frame
          (fun _ => ContinuousLinearMap.id ℝ Q) O := by
  obtain ⟨C_tr, hCtr, hTrans⟩ := exists_metricRowRightInverse_transfer_price (W := Q)
    (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (fun v hv => real_inner_self_pos.mpr hv)
  refine ⟨C_tr, hCtr, ?_⟩
  intro F e μ «D» hj O hOsub hGsm R_B hRB hInv R_riesz α
  have hRrieszPos : 0 < R_riesz := mul_pos (by linarith) hRB
  have hDenPos : 0 < R_riesz * (‖integerFeedbackStressRead j‖ + 1) :=
    mul_pos hRrieszPos (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)
  have hαPos : 0 < α := inv_pos.mpr hDenPos
  have hRieszBound : ∀ x ∈ O,
      ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row x)‖ ≤ R_riesz := by
    intro x hx
    have hRight := metricRowRightInverse_rightInverse («D».metric x) («D».positive x (hOsub hx))
      («D».row x) («D».onto x (hOsub hx))
    have hT := (hTrans («D».row x) (metricRowRightInverse («D».metric x) («D».row x)) hRight).2.2
    exact hT.trans (mul_le_mul_of_nonneg_left (hInv x hx) (by linarith))
  refine ⟨hαPos, hRieszBound, ?_⟩
  refine ⟨hαPos, fun x hx => hGsm.contDiffAt («D».openDomain.mem_nhds (hOsub hx)), ?_⟩
  intro x hx z
  let R₀ := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row x)
  have hRight0 := metricRowRightInverse_rightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    (fun v hv => real_inner_self_pos.mpr hv) («D».row x) («D».onto x (hOsub hx))
  let syn := normalRowSynthesis μ (F ∘ (e.symm : X → M))
    (physicalShapeColumns «D».frame (fun _ => ContinuousLinearMap.id ℝ Q)) x z
  have hRead : ∀ s : S, inner ℝ z («D».row x s) = integerFeedbackStressRead «D».stress syn s := by
    let lhs : S →ₗ[ℝ] ℝ := ((innerSL ℝ z).comp («D».row x)).toLinearMap
    let rhs : S →ₗ[ℝ] ℝ := (integerFeedbackStressRead «D».stress syn).toLinearMap
    have hProd : lhs.comp («D».stress.symm.toLinearMap.comp (symmetricSquareQuotient X)) =
        rhs.comp («D».stress.symm.toLinearMap.comp (symmetricSquareQuotient X)) := by
      apply TensorProduct.ext'
      intro a b
      change inner ℝ z («D».row x («D».stress.symm (symmetricSquareProduct X a b))) =
        integerFeedbackStressRead «D».stress syn («D».stress.symm (symmetricSquareProduct X a b))
      rw [integerFeedbackStressRead_product]
      have hSymm : syn b a = syn a b := by
        have h1 := synthesis_pair «D» x (hOsub hx) z b a
        have h2 := synthesis_pair «D» x (hOsub hx) z a b
        have hcol : physicalShapeColumns «D».frame (fun _ => ContinuousLinearMap.id ℝ Q) =
            fun i y => «D».frame y (EuclideanSpace.basisFun (Fin k) ℝ i) := by
          funext i y; simp [physicalShapeColumns, EuclideanSpace.basisFun_apply]
        change normalRowSynthesis μ (F ∘ (e.symm : X → M))
          (physicalShapeColumns «D».frame (fun _ => ContinuousLinearMap.id ℝ Q)) x z b a =
          normalRowSynthesis μ (F ∘ (e.symm : X → M))
            (physicalShapeColumns «D».frame (fun _ => ContinuousLinearMap.id ℝ Q)) x z a b
        rw [hcol, h1, h2, symmetricSquareProduct_comm]
      rw [hSymm]
      have hcol : physicalShapeColumns «D».frame (fun _ => ContinuousLinearMap.id ℝ Q) =
          fun i y => «D».frame y (EuclideanSpace.basisFun (Fin k) ℝ i) := by
        funext i y; simp [physicalShapeColumns, EuclideanSpace.basisFun_apply]
      change inner ℝ z («D».row x («D».stress.symm (symmetricSquareProduct X a b))) =
        normalRowSynthesis μ (F ∘ (e.symm : X → M))
          (physicalShapeColumns «D».frame (fun _ => ContinuousLinearMap.id ℝ Q)) x z a b
      rw [hcol, synthesis_pair «D» x (hOsub hx) z a b]
    have hQuot : lhs.comp «D».stress.symm.toLinearMap = rhs.comp «D».stress.symm.toLinearMap := by
      apply LinearMap.ext
      intro t
      induction t using Submodule.Quotient.induction_on with
      | _ t => exact DFunLike.congr_fun hProd t
    intro s
    have hVal := DFunLike.congr_fun hQuot («D».stress s)
    change lhs («D».stress.symm («D».stress s)) = rhs («D».stress.symm («D».stress s)) at hVal
    simpa only [LinearEquiv.symm_apply_apply] using hVal
  have hSq : ‖z‖ ^ 2 ≤ (‖integerFeedbackStressRead «D».stress‖ * ‖syn‖) * (R_riesz * ‖z‖) := by
    calc
      ‖z‖ ^ 2 = inner ℝ z z := (real_inner_self_eq_norm_sq z).symm
      _ = inner ℝ z («D».row x (R₀ z)) := by rw [hRight0 z]
      _ = integerFeedbackStressRead «D».stress syn (R₀ z) := hRead (R₀ z)
      _ ≤ ‖integerFeedbackStressRead «D».stress syn (R₀ z)‖ := le_abs_self _
      _ ≤ ‖integerFeedbackStressRead «D».stress syn‖ * ‖R₀ z‖ :=
          (integerFeedbackStressRead «D».stress syn).le_opNorm (R₀ z)
      _ ≤ (‖integerFeedbackStressRead «D».stress‖ * ‖syn‖) * (R_riesz * ‖z‖) :=
          mul_le_mul ((integerFeedbackStressRead «D».stress).le_opNorm syn)
            ((R₀.le_opNorm z).trans (mul_le_mul_of_nonneg_right (hRieszBound x hx) (norm_nonneg z)))
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  by_cases hz0 : z = 0
  · subst hz0; simp [norm_nonneg]
  · have hzPos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hNorm : ‖z‖ ≤ R_riesz * (‖integerFeedbackStressRead j‖ + 1) * ‖syn‖ := by
      subst hj
      have h1 : ‖z‖ ≤ (‖integerFeedbackStressRead «D».stress‖ * ‖syn‖) * R_riesz := by
        nlinarith only [hSq, hzPos]
      have h2 : ‖integerFeedbackStressRead «D».stress‖ ≤ ‖integerFeedbackStressRead «D».stress‖ + 1 := by linarith
      calc
        ‖z‖ ≤ R_riesz * ‖integerFeedbackStressRead «D».stress‖ * ‖syn‖ := by linarith
        _ ≤ R_riesz * (‖integerFeedbackStressRead «D».stress‖ + 1) * ‖syn‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hRrieszPos.le) (norm_nonneg _)
    calc
      α * ‖z‖ ≤ α * (R_riesz * (‖integerFeedbackStressRead j‖ + 1) * ‖syn‖) :=
        mul_le_mul_of_nonneg_left hNorm hαPos.le
      _ = ‖syn‖ := by
        dsimp only [α]
        field_simp [hDenPos.ne']

/-- Assembles all 14 fields of `PhysicalSourceRowGeometry` on an open room `O ⊆ D.domain`
directly from `FirstArrayOrderAt` position jets and `WeightedJetBound` on `fderiv ℝ D.row`,
`D.frame`, and right-inverse norm `≤ R_B`. -/
theorem physicalSourceRowGeometry_of_normalChart_room
    (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ C_tr : ℝ, 0 ≤ C_tr ∧
      ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {μ : ℝ}
        («D» : NormalMeanChart S k F e μ), «D».stress = j →
        ∀ (O : Set X), IsOpen O → O ⊆ «D».domain →
        ∀ (b : {r : ℝ // 0 < r}) (N : ℕ) (cG G₀ R_fderiv R_B F₀ : ℝ),
        0 ≤ R_fderiv → 0 < R_B → 0 ≤ F₀ →
        ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) «D».domain →
        (∀ x ∈ O, Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) x)) →
        (∀ x ∈ O, ∀ v : X, cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (F ∘ (e.symm : X → M)) x v‖ ^ 2) →
        (∀ i ≤ N, ∀ x ∈ O, (b : ℝ) ^ i * ‖iteratedFDeriv ℝ (i + 1) (F ∘ (e.symm : X → M)) x‖ ≤ G₀) →
        WeightedJetBound N b O (fderiv ℝ «D».row) R_fderiv →
        WeightedJetBound N b O «D».frame F₀ →
        (∀ x ∈ O, ‖metricRowRightInverse («D».metric x) («D».row x)‖ ≤ R_B) →
        let G := F ∘ (e.symm : X → M)
        let str := fun _ : X => ContinuousLinearMap.id ℝ Q
        let R₀ := (k : ℝ) * ‖normalMeanStressReader j‖ * R_fderiv
        PhysicalSourceRowGeometry «D».stress μ G «D».frame str O O (b : ℝ) (b : ℝ) N
          cG G₀ R₀ ((1 + C_tr) * R_B) F₀ 1 := by
  obtain ⟨C_tr, hCtr, hTrans⟩ := exists_metricRowRightInverse_transfer_price (W := Q)
    (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (fun v hv => real_inner_self_pos.mpr hv)
  refine ⟨C_tr, hCtr, ?_⟩
  intro F e μ «D» hj O opO hOsub b N cG G₀ R_fderiv R_B F₀ hRf hRB hF0 hGsm hImm hGram hPos hRowFderiv hFrame hInv G str R₀
  have hRowEq : EqOn (physicalMaterialShapeRow «D».stress μ G «D».frame str) «D».row O := fun x hx =>
    (PhysicalRowReading.eq_material (fun a b => by
      simpa only [str, ContinuousLinearMap.comp_id] using «D».shape x (hOsub hx) a b)
      (hGsm.contDiffAt («D».openDomain.mem_nhds (hOsub hx)))).symm
  have hColEq : physicalShapeColumns «D».frame str =
      fun i y => «D».frame y (EuclideanSpace.basisFun (Fin k) ℝ i) := by
    funext i y; simp [physicalShapeColumns, str, EuclideanSpace.basisFun_apply]
  let gRow (i : Fin k) (y : X) : StrongDual ℝ S := (EuclideanSpace.proj i).comp («D».row y)
  have hgRowSm (i : Fin k) : ContDiffOn ℝ ∞ (gRow i) O :=
    ((ContinuousLinearMap.compL ℝ S Q ℝ) (EuclideanSpace.proj i)).contDiff.comp_contDiffOn
      («D».rowSmooth.mono hOsub)
  have hCompEq (i : Fin k) : EqOn (normalizedNormalShapeRow μ G (physicalShapeColumns «D».frame str i))
      (fun x => normalMeanStressReader «D».stress (gRow i x)) O := by
    intro x hx
    apply ContinuousLinearMap.ext; intro v
    apply ContinuousLinearMap.ext; intro w
    have hVal := normalizedNormalShapeRow_frame_apply μ G «D».frame str i x v w
    change normalizedNormalShapeRow μ G (physicalShapeColumns «D».frame str i) x v w =
      («D».row x («D».stress.symm (symmetricSquareProduct X v w))) i
    rw [«D».shape x (hOsub hx) v w]
    change normalizedNormalShapeRow μ G (physicalShapeColumns «D».frame str i) x v w =
      μ⁻¹ * (((«D».frame x).adjoint (nativeSecondFormArray G x v w)) i)
    dsimp only [physicalShapeColumns]
    rw [hVal]
    simp only [str, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, div_eq_mul_inv, mul_comm]
  refine
    { smooth := hGsm.mono hOsub
      immersion := hImm
      gram := hGram
      position := hPos
      rowSmooth := («D».rowSmooth.mono hOsub).congr hRowEq
      onto := fun x hx => by rw [hRowEq hx]; exact «D».onto x (hOsub hx)
      reading := fun x hx => physicalMaterialShapeRow_read «D».stress μ G «D».frame str
        (hGsm.contDiffAt («D».openDomain.mem_nhds (hOsub hx)))
      normal := fun x hx v => «D».normal x (hOsub hx) v
      components := fun i =>
        ((normalMeanStressReader «D».stress).contDiff.comp_contDiffOn (hgRowSm i)).congr
          (fun x hx => hCompEq i hx)
      rows := ?_
      frameSmooth := «D».frameSmooth.mono hOsub
      strengthSmooth := contDiffOn_const
      inverse := fun x hx => by
        rw [hRowEq hx]
        have hRight := metricRowRightInverse_rightInverse («D».metric x) («D».positive x (hOsub hx))
          («D».row x) («D».onto x (hOsub hx))
        exact (hTrans («D».row x) (metricRowRightInverse («D».metric x) («D».row x)) hRight).2.2.trans
          (mul_le_mul_of_nonneg_left (hInv x hx) (by linarith))
      frameJets := fun d hd x hx =>
        ⟨hFrame.2 d hd x hx, (id_strength_budget (k := k) O N b).2.2 d hd x hx⟩ }
  intro d hd1 hdN x hx
  cases d with
  | zero => omega
  | succ l =>
    have hlN : l ≤ N := by omega
    have hProjNorm (i : Fin k) :
        ‖iteratedFDeriv ℝ (l + 1) (gRow i) x‖ ≤ ‖iteratedFDeriv ℝ (l + 1) «D».row x‖ := by
      apply ContinuousMultilinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro v
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      intro s
      have hEvG : (iteratedFDeriv ℝ (l + 1) (gRow i) x v) s =
          iteratedFDeriv ℝ (l + 1) (fun y => gRow i y s) x v := by
        have h1 := (ContinuousLinearMap.apply ℝ ℝ s).iteratedFDeriv_comp_left
          ((hgRowSm i).contDiffAt (opO.mem_nhds hx)) (by simp : ((l + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        exact (congrFun (congrArg DFunLike.coe h1) v).symm
      have hEvRow : ((iteratedFDeriv ℝ (l + 1) «D».row x v) s) =
          iteratedFDeriv ℝ (l + 1) (fun y => «D».row y s) x v := by
        have h1 := (ContinuousLinearMap.apply ℝ Q s).iteratedFDeriv_comp_left
          («D».rowSmooth.contDiffAt («D».openDomain.mem_nhds (hOsub hx)))
          (by simp : ((l + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        exact (congrFun (congrArg DFunLike.coe h1) v).symm
      have hEvProj : iteratedFDeriv ℝ (l + 1) (fun y => gRow i y s) x v =
          (EuclideanSpace.proj i) (iteratedFDeriv ℝ (l + 1) (fun y => «D».row y s) x v) := by
        have hRowS : ContDiffAt ℝ ∞ (fun y => «D».row y s) x :=
          (ContinuousLinearMap.apply ℝ Q s).contDiff.contDiffAt.comp x
            («D».rowSmooth.contDiffAt («D».openDomain.mem_nhds (hOsub hx)))
        have h1 := (EuclideanSpace.proj i : Q →L[ℝ] ℝ).iteratedFDeriv_comp_left hRowS
          (by simp : ((l + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        exact congrFun (congrArg DFunLike.coe h1) v
      rw [hEvG, hEvProj, ← hEvRow]
      calc
        ‖(EuclideanSpace.proj i) ((iteratedFDeriv ℝ (l + 1) «D».row x v) s)‖
            ≤ ‖(iteratedFDeriv ℝ (l + 1) «D».row x v) s‖ :=
              PiLp.norm_apply_le ((iteratedFDeriv ℝ (l + 1) «D».row x v) s) i
        _ ≤ ‖iteratedFDeriv ℝ (l + 1) «D».row x v‖ * ‖s‖ :=
              ContinuousLinearMap.le_opNorm _ s
        _ ≤ (‖iteratedFDeriv ℝ (l + 1) «D».row x‖ * ∏ r, ‖v r‖) * ‖s‖ :=
              mul_le_mul_of_nonneg_right (ContinuousMultilinearMap.le_opNorm _ v) (norm_nonneg s)
    have hTerm (i : Fin k) :
        (b : ℝ) ^ (l + 1) * ‖iteratedFDeriv ℝ (l + 1)
          (normalizedNormalShapeRow μ G (physicalShapeColumns «D».frame str i)) x‖ ≤
        ‖normalMeanStressReader «D».stress‖ * (R_fderiv * (b : ℝ)) := by
      have hGerm : normalizedNormalShapeRow μ G (physicalShapeColumns «D».frame str i) =ᶠ[𝓝 x]
          (fun y => normalMeanStressReader «D».stress (gRow i y)) :=
        (hCompEq i).eventuallyEq_of_mem (opO.mem_nhds hx)
      rw [(hGerm.iteratedFDeriv ℝ (l + 1)).eq_of_nhds]
      have hLin := (normalMeanStressReader «D».stress).norm_iteratedFDeriv_comp_left
        ((hgRowSm i).contDiffAt (opO.mem_nhds hx))
        (by simp : ((l + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      have hShift : ‖iteratedFDeriv ℝ (l + 1) «D».row x‖ = ‖iteratedFDeriv ℝ l (fderiv ℝ «D».row) x‖ := by
        rw [norm_iteratedFDeriv_fderiv]
      calc
        (b : ℝ) ^ (l + 1) * ‖iteratedFDeriv ℝ (l + 1) (normalMeanStressReader «D».stress ∘ gRow i) x‖
          ≤ (b : ℝ) ^ (l + 1) * (‖normalMeanStressReader «D».stress‖ * ‖iteratedFDeriv ℝ (l + 1) (gRow i) x‖) :=
            mul_le_mul_of_nonneg_left hLin (pow_nonneg b.property.le _)
        _ ≤ (b : ℝ) ^ (l + 1) * (‖normalMeanStressReader «D».stress‖ * ‖iteratedFDeriv ℝ (l + 1) «D».row x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hProjNorm i) (norm_nonneg _)) (pow_nonneg b.property.le _)
        _ = ‖normalMeanStressReader «D».stress‖ * (((b : ℝ) ^ l * ‖iteratedFDeriv ℝ l (fderiv ℝ «D».row) x‖) * (b : ℝ)) := by
            rw [hShift, pow_succ]; ring
        _ ≤ ‖normalMeanStressReader «D».stress‖ * (R_fderiv * (b : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hRowFderiv.2 l hlN x hx) b.property.le) (norm_nonneg _)
    calc
      (∑ i : Fin k, (b : ℝ) ^ (l + 1) * ‖iteratedFDeriv ℝ (l + 1)
          (normalizedNormalShapeRow μ G (physicalShapeColumns «D».frame str i)) x‖)
        ≤ ∑ _i : Fin k, ‖normalMeanStressReader «D».stress‖ * (R_fderiv * (b : ℝ)) :=
          Finset.sum_le_sum fun i _ => hTerm i
      _ = (k : ℝ) * (‖normalMeanStressReader «D».stress‖ * (R_fderiv * (b : ℝ))) := by simp
      _ = R₀ * (b : ℝ) := by subst hj; dsimp only [R₀]; ring

end NormalChartGeometry

/-! ## Section 3: Abstract `K`-Step Depth-0 Neumann Mean Contraction -/

section AbstractNeumannMean

variable {n : ℕ} {I B M_sp : Type*} [Fintype I]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup M_sp] [NormedSpace ℝ M_sp]

local notation "X" => E n

/-- Iterates an exact depth-0 algebraic solver `Solve` (`T = L_mean M + Φ₀ t`) against a 1-derivative-loss
continuum transport shift `R_cont` (`‖R_cont t‖_{j, w} ≤ C_R * θ * ‖t‖_{j+1, w}`) for `K` steps.
Produces exact telescoping residual `-R_cont t_{K-1}` bounded by `(C_R * C_S * θ)^K * B₀`, plus
total intensity/mean jet bounds and positivity stability (`|t_tot - t_0| ≤ 2 * C_R * C_S² * θ * B₀`). -/
theorem neumann_depth0_transport_mean_solve
    (O : Set X) (opO : IsOpen O) (w : {r : ℝ // 0 < r})
    (K J_out : ℕ) (hK : 1 ≤ K)
    (Solve : (X → B) → (I → X → ℝ) × (X → M_sp))
    (L_mean : (X → M_sp) → (X → B))
    (Φ₀ R_cont : (I → X → ℝ) → (X → B))
    (hL_add : ∀ M₁ M₂ x, L_mean (fun y => M₁ y + M₂ y) x = L_mean M₁ x + L_mean M₂ x)
    (hL_zero : ∀ x, L_mean (fun _ => 0) x = 0)
    (hΦ_add : ∀ t₁ t₂ x, Φ₀ (fun a y => t₁ a y + t₂ a y) x = Φ₀ t₁ x + Φ₀ t₂ x)
    (hΦ_zero : ∀ x, Φ₀ (fun _ _ => 0) x = 0)
    (hR_add : ∀ t₁ t₂ x, R_cont (fun a y => t₁ a y + t₂ a y) x = R_cont t₁ x + R_cont t₂ x)
    (hR_zero : ∀ x, R_cont (fun _ _ => 0) x = 0)
    (C_S C_M C_R θ : ℝ) (hCS : 0 ≤ C_S) (hCM : 0 ≤ C_M) (hCR : 0 ≤ C_R) (hθ : 0 ≤ θ)
    (hExact : ∀ (T : X → B), ContDiffOn ℝ ∞ T O → ∀ x ∈ O,
      T x = L_mean (Solve T).2 x + Φ₀ (Solve T).1 x)
    (hSolveSmooth : ∀ (T : X → B), ContDiffOn ℝ ∞ T O →
      (∀ a, ContDiffOn ℝ ∞ ((Solve T).1 a) O) ∧ ContDiffOn ℝ ∞ ((Solve T).2) O)
    (hSolveJet : ∀ j ≤ J_out + K, ∀ (T : X → B) (B_T : ℝ),
      ContDiffOn ℝ ∞ T O → WeightedJetBound j w O T B_T →
      (∀ a, WeightedJetBound j w O ((Solve T).1 a) (C_S * B_T)) ∧
        WeightedJetBound j w O ((Solve T).2) (C_M * B_T))
    (hRSmooth : ∀ (t : I → X → ℝ), (∀ a, ContDiffOn ℝ ∞ (t a) O) → ContDiffOn ℝ ∞ (R_cont t) O)
    (hRJet : ∀ j < J_out + K, ∀ (t : I → X → ℝ) (B_t : ℝ),
      (∀ a, ContDiffOn ℝ ∞ (t a) O) → (∀ a, WeightedJetBound (j + 1) w O (t a) B_t) →
      WeightedJetBound j w O (R_cont t) (C_R * θ * B_t))
    (T₀ : X → B) (B₀ : ℝ) (hT₀Smooth : ContDiffOn ℝ ∞ T₀ O)
    (hT₀Jet : WeightedJetBound (J_out + K) w O T₀ B₀) :
    ∃ (t_tot : I → X → ℝ) (M_tot : X → M_sp),
      (∀ a, ContDiffOn ℝ ∞ (t_tot a) O) ∧
      ContDiffOn ℝ ∞ M_tot O ∧
      WeightedJetBound J_out w O
        (fun x => T₀ x - (L_mean M_tot x + (Φ₀ t_tot x + R_cont t_tot x)))
        ((C_R * C_S * θ) ^ K * B₀) ∧
      (C_R * C_S * θ ≤ 1 / 2 →
        (∀ a, WeightedJetBound (J_out + 1) w O (t_tot a) (2 * C_S * B₀)) ∧
        WeightedJetBound (J_out + 1) w O M_tot (2 * C_M * B₀) ∧
        (∀ a, ∀ x ∈ O, |t_tot a x - (Solve T₀).1 a x| ≤ 2 * C_R * C_S ^ 2 * θ * B₀)) := by
  classical
  have hB₀ : 0 ≤ B₀ := hT₀Jet.1
  let ρ : ℝ := C_R * C_S * θ
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  -- Define the Neumann iterates by recursion on `m : ℕ`
  let T_seq : ℕ → (X → B) := fun m => Nat.rec T₀ (fun _ prev => fun x => -(R_cont (Solve prev).1 x)) m
  let t_seq : ℕ → I → X → ℝ := fun m => (Solve (T_seq m)).1
  let M_seq : ℕ → X → M_sp := fun m => (Solve (T_seq m)).2
  have hT_smooth : ∀ m, ContDiffOn ℝ ∞ (T_seq m) O := by
    intro m
    induction m with
    | zero => exact hT₀Smooth
    | succ m ih => exact (hRSmooth _ (hSolveSmooth _ ih).1).neg
  have ht_smooth (m : ℕ) (a : I) : ContDiffOn ℝ ∞ (t_seq m a) O := (hSolveSmooth _ (hT_smooth m)).1 a
  have hM_smooth (m : ℕ) : ContDiffOn ℝ ∞ (M_seq m) O := (hSolveSmooth _ (hT_smooth m)).2
  have hT_jet : ∀ m ≤ K, WeightedJetBound (J_out + K - m) w O (T_seq m) (ρ ^ m * B₀) := by
    intro m hm
    induction m with
    | zero =>
      change WeightedJetBound (J_out + K - 0) w O T₀ (ρ ^ 0 * B₀)
      simpa only [Nat.sub_zero, pow_zero, one_mul] using hT₀Jet
    | succ m ih =>
      have hmK : m ≤ K := by omega
      have hPrev := ih hmK
      have hSol := hSolveJet (J_out + K - m) (by omega) (T_seq m) (ρ ^ m * B₀) (hT_smooth m) hPrev
      have hLt : J_out + K - (m + 1) < J_out + K := by omega
      have hIdx : J_out + K - (m + 1) + 1 = J_out + K - m := by omega
      have htBound : ∀ a, WeightedJetBound (J_out + K - (m + 1) + 1) w O (t_seq m a) (C_S * (ρ ^ m * B₀)) := by
        rw [hIdx]; exact hSol.1
      have hR := hRJet (J_out + K - (m + 1)) hLt (t_seq m) (C_S * (ρ ^ m * B₀)) (ht_smooth m) htBound
      have hEqCoef : C_R * θ * (C_S * (ρ ^ m * B₀)) = ρ ^ (m + 1) * B₀ := by
        dsimp only [ρ]; rw [pow_succ]; ring
      rw [hEqCoef] at hR
      refine ⟨hR.1, ?_⟩
      intro d hd x hx
      have hNeg : iteratedFDeriv ℝ d (fun y => -(R_cont (t_seq m) y)) x =
          -iteratedFDeriv ℝ d (R_cont (t_seq m)) x := by
        have hGerm : (fun y => -(R_cont (t_seq m) y)) = -(R_cont (t_seq m)) := rfl
        rw [hGerm, iteratedFDeriv_neg_apply]
      change (w : ℝ) ^ d * ‖iteratedFDeriv ℝ d (fun y => -(R_cont (t_seq m) y)) x‖ ≤ _
      rw [hNeg, norm_neg]
      exact hR.2 d hd x hx
  -- Partial sums over `Fin K`
  let t_tot : I → X → ℝ := fun a x => ∑ m ∈ Finset.range K, t_seq m a x
  let M_tot : X → M_sp := fun x => ∑ m ∈ Finset.range K, M_seq m x
  have ht_tot_smooth (a : I) : ContDiffOn ℝ ∞ (t_tot a) O :=
    ContDiffOn.sum fun m _ => ht_smooth m a
  have hM_tot_smooth : ContDiffOn ℝ ∞ M_tot O :=
    ContDiffOn.sum fun m _ => hM_smooth m
  -- Linearity over `Finset.range m`
  have hL_sum : ∀ N (x : X), L_mean (fun y => ∑ m ∈ Finset.range N, M_seq m y) x =
      ∑ m ∈ Finset.range N, L_mean (M_seq m) x := by
    intro N x
    induction N with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using hL_zero x
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      rw [hL_add, ih]
  have hΦ_sum : ∀ N (x : X), Φ₀ (fun a y => ∑ m ∈ Finset.range N, t_seq m a y) x =
      ∑ m ∈ Finset.range N, Φ₀ (t_seq m) x := by
    intro N x
    induction N with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using hΦ_zero x
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      rw [hΦ_add, ih]
  have hR_sum : ∀ N (x : X), R_cont (fun a y => ∑ m ∈ Finset.range N, t_seq m a y) x =
      ∑ m ∈ Finset.range N, R_cont (t_seq m) x := by
    intro N x
    induction N with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using hR_zero x
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      rw [hR_add, ih]
  -- Telescoping residual identity on `O`
  have hTele : ∀ N, 1 ≤ N → ∀ x ∈ O,
      T₀ x - (L_mean (fun y => ∑ m ∈ Finset.range N, M_seq m y) x +
        (Φ₀ (fun a y => ∑ m ∈ Finset.range N, t_seq m a y) x +
         R_cont (fun a y => ∑ m ∈ Finset.range N, t_seq m a y) x)) = T_seq N x := by
    intro N hN x hx
    rw [hL_sum, hΦ_sum, hR_sum]
    induction N with
    | zero => omega
    | succ N ih =>
      by_cases hN0 : N = 0
      · subst hN0
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
        have h0 := hExact T₀ hT₀Smooth x hx
        change T₀ x - (L_mean (M_seq 0) x + (Φ₀ (t_seq 0) x + R_cont (t_seq 0) x)) = -(R_cont (t_seq 0) x)
        rw [h0]
        abel
      · have hStep := hExact (T_seq N) (hT_smooth N) x hx
        have hPrev := ih (by omega)
        simp only [Finset.sum_range_succ]
        have hSub : T₀ x - ((∑ m ∈ Finset.range N, L_mean (M_seq m) x + L_mean (M_seq N) x) +
            ((∑ m ∈ Finset.range N, Φ₀ (t_seq m) x + Φ₀ (t_seq N) x) +
             (∑ m ∈ Finset.range N, R_cont (t_seq m) x + R_cont (t_seq N) x))) =
            (T₀ x - (∑ m ∈ Finset.range N, L_mean (M_seq m) x +
              (∑ m ∈ Finset.range N, Φ₀ (t_seq m) x + ∑ m ∈ Finset.range N, R_cont (t_seq m) x))) -
            (L_mean (M_seq N) x + Φ₀ (t_seq N) x + R_cont (t_seq N) x) := by abel
        rw [hSub, hPrev, hStep]
        change (L_mean (M_seq N) x + Φ₀ (t_seq N) x) -
          (L_mean (M_seq N) x + Φ₀ (t_seq N) x + R_cont (t_seq N) x) = -(R_cont (t_seq N) x)
        abel
  have hResBound : WeightedJetBound J_out w O
      (fun x => T₀ x - (L_mean M_tot x + (Φ₀ t_tot x + R_cont t_tot x))) (ρ ^ K * B₀) := by
    have hTK := hT_jet K le_rfl
    have hSubK : J_out + K - K = J_out := by omega
    rw [hSubK] at hTK
    refine ⟨hTK.1, ?_⟩
    intro d hd x hx
    have hGerm : (fun y => T₀ y - (L_mean M_tot y + (Φ₀ t_tot y + R_cont t_tot y))) =ᶠ[𝓝 x] T_seq K := by
      filter_upwards [opO.mem_nhds hx] with y hy
      exact hTele K hK y hy
    rw [(hGerm.iteratedFDeriv ℝ d).eq_of_nhds]
    exact hTK.2 d hd x hx
  refine ⟨t_tot, M_tot, ht_tot_smooth, hM_tot_smooth, hResBound, ?_⟩
  intro hContr
  have hGeomSum (N : ℕ) : (∑ m ∈ Finset.range N, ρ ^ m) ≤ 2 := by
    have h1 : (∑ m ∈ Finset.range N, ρ ^ m) ≤ ∑ m ∈ Finset.range N, ((1 / 2 : ℝ) ^ m) :=
      Finset.sum_le_sum fun m _ => pow_le_pow_left₀ hρ hContr m
    have h2 : (∑ m ∈ Finset.range N, ((1 / 2 : ℝ) ^ m)) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by
      have hg := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) N
      rw [hg]
      ring
    have h3 : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    linarith
  have hTermJet (m : ℕ) (hm : m < K) :
      (∀ a, WeightedJetBound (J_out + 1) w O (t_seq m a) (C_S * (ρ ^ m * B₀))) ∧
        WeightedJetBound (J_out + 1) w O (M_seq m) (C_M * (ρ ^ m * B₀)) := by
    have hTm := hT_jet m (by omega)
    have hTmLow : WeightedJetBound (J_out + 1) w O (T_seq m) (ρ ^ m * B₀) :=
      ⟨hTm.1, fun d hd x hx => hTm.2 d (by omega) x hx⟩
    exact hSolveJet (J_out + 1) (by omega) (T_seq m) (ρ ^ m * B₀) (hT_smooth m) hTmLow
  refine ⟨?_, ?_, ?_⟩
  · intro a
    refine ⟨by positivity, ?_⟩
    intro d hd x hx
    have hSumD : iteratedFDeriv ℝ d (t_tot a) x = ∑ m ∈ Finset.range K, iteratedFDeriv ℝ d (t_seq m a) x := by
      change iteratedFDeriv ℝ d (fun y => ∑ m ∈ Finset.range K, t_seq m a y) x = _
      exact iteratedFDeriv_fun_sum_apply fun m _ => ((ht_smooth m a).contDiffAt (opO.mem_nhds hx)).of_le (by simp)
    rw [hSumD]
    calc
      (w : ℝ) ^ d * ‖∑ m ∈ Finset.range K, iteratedFDeriv ℝ d (t_seq m a) x‖
        ≤ (w : ℝ) ^ d * ∑ m ∈ Finset.range K, ‖iteratedFDeriv ℝ d (t_seq m a) x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le d)
      _ = ∑ m ∈ Finset.range K, (w : ℝ) ^ d * ‖iteratedFDeriv ℝ d (t_seq m a) x‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ m ∈ Finset.range K, C_S * (ρ ^ m * B₀) :=
          Finset.sum_le_sum fun m hm => (hTermJet m (Finset.mem_range.mp hm)).1 a |>.2 d hd x hx
      _ = (∑ m ∈ Finset.range K, ρ ^ m) * (C_S * B₀) := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; ring
      _ ≤ 2 * (C_S * B₀) := mul_le_mul_of_nonneg_right (hGeomSum K) (mul_nonneg hCS hB₀)
      _ = 2 * C_S * B₀ := by ring
  · refine ⟨by positivity, ?_⟩
    intro d hd x hx
    have hSumD : iteratedFDeriv ℝ d M_tot x = ∑ m ∈ Finset.range K, iteratedFDeriv ℝ d (M_seq m) x := by
      change iteratedFDeriv ℝ d (fun y => ∑ m ∈ Finset.range K, M_seq m y) x = _
      exact iteratedFDeriv_fun_sum_apply fun m _ => ((hM_smooth m).contDiffAt (opO.mem_nhds hx)).of_le (by simp)
    rw [hSumD]
    calc
      (w : ℝ) ^ d * ‖∑ m ∈ Finset.range K, iteratedFDeriv ℝ d (M_seq m) x‖
        ≤ (w : ℝ) ^ d * ∑ m ∈ Finset.range K, ‖iteratedFDeriv ℝ d (M_seq m) x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le d)
      _ = ∑ m ∈ Finset.range K, (w : ℝ) ^ d * ‖iteratedFDeriv ℝ d (M_seq m) x‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ m ∈ Finset.range K, C_M * (ρ ^ m * B₀) :=
          Finset.sum_le_sum fun m hm => (hTermJet m (Finset.mem_range.mp hm)).2.2 d hd x hx
      _ = (∑ m ∈ Finset.range K, ρ ^ m) * (C_M * B₀) := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; ring
      _ ≤ 2 * (C_M * B₀) := mul_le_mul_of_nonneg_right (hGeomSum K) (mul_nonneg hCM hB₀)
      _ = 2 * C_M * B₀ := by ring
  · intro a x hx
    have hDiff : t_tot a x - (Solve T₀).1 a x = ∑ m ∈ Finset.range (K - 1), t_seq (m + 1) a x := by
      have hSplit : K = (K - 1) + 1 := by omega
      dsimp only [t_tot]
      conv_lhs => rw [hSplit, Finset.sum_range_succ']
      change (∑ m ∈ Finset.range (K - 1), t_seq (m + 1) a x + t_seq 0 a x) - t_seq 0 a x = _
      ring
    rw [hDiff]
    calc
      |∑ m ∈ Finset.range (K - 1), t_seq (m + 1) a x|
        ≤ ∑ m ∈ Finset.range (K - 1), |t_seq (m + 1) a x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (K - 1), C_S * (ρ ^ (m + 1) * B₀) := by
          apply Finset.sum_le_sum
          intro m hm
          have h0 := ((hTermJet (m + 1) (by have := Finset.mem_range.mp hm; omega)).1 a).2 0 (Nat.zero_le _) x hx
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
      _ = (∑ m ∈ Finset.range (K - 1), ρ ^ m) * (C_S * ρ * B₀) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          rw [pow_succ]; ring
      _ ≤ 2 * (C_S * ρ * B₀) := mul_le_mul_of_nonneg_right (hGeomSum (K - 1)) (by positivity)
      _ = 2 * C_R * C_S ^ 2 * θ * B₀ := by dsimp only [ρ]; ring

end AbstractNeumannMean

/-! ## Section 4: MVT Continuum Transport Shift Jet Bound -/

section ContinuumTransportShift

variable {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

local notation "X" => E n

private lemma scalar_smul_weighted_jet {J : ℕ} {w : {r : ℝ // 0 < r}}
    {t : X → ℝ} {f : X → B} {B_t B_f : ℝ}
    (htSm : ContDiff ℝ ∞ t) (hfSm : ContDiff ℝ ∞ f)
    (ht : WeightedJetBound J w univ t B_t) (hf : WeightedJetBound J w univ f B_f) :
    WeightedJetBound J w univ (fun x => t x • f x) ((2 : ℝ) ^ J * B_t * B_f) := by
  have hBt : 0 ≤ B_t := ht.1
  have hBf : 0 ≤ B_f := hf.1
  refine ⟨by positivity, ?_⟩
  intro k hk x _
  have hLeib := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (n := k)
    (htSm.of_le (by simp)) (hfSm.of_le (by simp)) x (by simp)
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      (w : ℝ) ^ k * ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i t x‖ * ‖iteratedFDeriv ℝ (k - i) f x‖) ≤
        (k.choose i : ℝ) * (B_t * B_f) := by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hPow : (w : ℝ) ^ k = (w : ℝ) ^ i * (w : ℝ) ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_of_le hik]
    calc
      (w : ℝ) ^ k * ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i t x‖ * ‖iteratedFDeriv ℝ (k - i) f x‖)
          = (k.choose i : ℝ) * (((w : ℝ) ^ i * ‖iteratedFDeriv ℝ i t x‖) *
              ((w : ℝ) ^ (k - i) * ‖iteratedFDeriv ℝ (k - i) f x‖)) := by rw [hPow]; ring
      _ ≤ (k.choose i : ℝ) * (B_t * B_f) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact mul_le_mul (ht.2 i (hik.trans hk) x (mem_univ x))
              (hf.2 (k - i) ((Nat.sub_le k i).trans hk) x (mem_univ x))
              (mul_nonneg (pow_nonneg w.property.le _) (norm_nonneg _)) hBt
  have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hk
  calc
    (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun y => t y • f y) x‖
        ≤ (w : ℝ) ^ k * ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i t x‖ * ‖iteratedFDeriv ℝ (k - i) f x‖ :=
          mul_le_mul_of_nonneg_left hLeib (pow_nonneg w.property.le k)
    _ = ∑ i ∈ Finset.range (k + 1),
          (w : ℝ) ^ k * ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i t x‖ * ‖iteratedFDeriv ℝ (k - i) f x‖) :=
          Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (B_t * B_f) := Finset.sum_le_sum hTerm
    _ = ((∑ i ∈ Finset.range (k + 1), k.choose i : ℕ) : ℝ) * (B_t * B_f) := by
          rw [← Finset.sum_mul]; push_cast; rfl
    _ = (2 : ℝ) ^ k * (B_t * B_f) := by rw [Nat.sum_range_choose]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ J * (B_t * B_f) := mul_le_mul_of_nonneg_right h2k (mul_nonneg hBt hBf)
    _ = (2 : ℝ) ^ J * B_t * B_f := by ring

/-- MVT continuum transport shift bound: for a smooth width-parameterized Gaussian kernel
`H : ℝ → X → X → B` and smooth compactly-supported scalar intensity `t : X → ℝ`, the continuum
transport shift `Φ_d(x) - Φ_0(x)` loses only 1 derivative on `t` and gains a full factor `d / w`! -/
theorem continuum_transport_shift_jet (J : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_shift : ℝ, 0 ≤ C_shift ∧
      ∀ (H : ℝ → X → X → B) (hHsm : ContDiff ℝ ∞ (fun p : (ℝ × X) × X => H p.1.1 p.1.2 p.2))
        (t : X → ℝ) (htSm : ContDiff ℝ ∞ t)
        (w d : {r : ℝ // 0 < r}), (d : ℝ) ≤ (w : ℝ) →
        ∀ (M_F M_r B_t : ℝ), 0 ≤ M_F → 0 ≤ M_r → 0 ≤ B_t →
        (∀ r ∈ Icc (0 : ℝ) 1, ∀ y : X, ∀ k ≤ J + 1, ∀ x : X,
          (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => H r u y) x‖ ≤ M_F * Real.exp (-c * ‖y‖ ^ 2)) →
        (∀ r ∈ Icc (0 : ℝ) 1, ∀ y : X, ∀ k ≤ J, ∀ x : X,
          (w : ℝ) ^ k * ‖deriv (fun s => iteratedFDeriv ℝ k (fun u => H s u y) x) r‖ ≤
            M_r * Real.exp (-c * ‖y‖ ^ 2)) →
        WeightedJetBound (J + 1) w univ t B_t →
        let r₀ : ℝ := (d : ℝ) / (w : ℝ)
        let Φ_d : X → B := fun x => ((d : ℝ) ^ n)⁻¹ • ∫ z : X, t z • H r₀ z (siteOffset d x z)
        let Φ_0 : X → B := fun x => t x • ∫ y : X, H 0 x y
        WeightedJetBound J w univ (fun x => Φ_d x - Φ_0 x)
          (C_shift * (M_F + M_r) * ((d : ℝ) / (w : ℝ)) * B_t) := by
  let b1 : ℝ := (1 : ℕ).factorial * Real.exp (1 + 1 / (2 * c))
  let I_half : ℝ := ∫ y : X, Real.exp (-(c / 2) * ‖y‖ ^ 2)
  have hb1 : 0 ≤ b1 := by dsimp only [b1]; positivity
  have hI : 0 ≤ I_half := integral_nonneg fun _ => (Real.exp_pos _).le
  let C_shift : ℝ := ((J + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (J + 1) * (b1 + 1) * I_half
  refine ⟨C_shift, by dsimp only [C_shift]; positivity, ?_⟩
  intro H hHsm t htSm w d hdw M_F M_r B_t hMF hMr hBt hHjet hHderiv htJet r₀ Φ_d Φ_0
  have hr₀_mem : r₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg d.property.le w.property.le, (div_le_one w.property).mpr hdw⟩
  have hr₀_nn : 0 ≤ r₀ := hr₀_mem.1
  have hdw_nn : 0 ≤ (d : ℝ) / (w : ℝ) := hr₀_mem.1
  have hwpos : 0 < (w : ℝ) := w.property
  have hdpos : 0 < (d : ℝ) := d.property
  let g : ℝ → X → X → B := fun r u y => t u • H r u y
  have hHslice (r : ℝ) (y : X) : ContDiff ℝ ∞ (fun u => H r u y) :=
    hHsm.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
  have hgSlice (r : ℝ) (y : X) : ContDiff ℝ ∞ (fun u => g r u y) :=
    htSm.smul (hHslice r y)
  have hΦ_d_eq (x : X) : Φ_d x = ∫ y : X, g r₀ (x - (d : ℝ) • y) y := by
    have hSh := shiftedBanachSource_original_volume (fun p : X × X => t p.1 • H r₀ p.1 p.2) d.property x
    exact hSh.symm
  have hΦ_0_eq (x : X) : Φ_0 x = ∫ y : X, g 0 x y := by
    dsimp only [Φ_0, g]
    rw [integral_smul]
  have hInt_d (x : X) : Integrable (fun y : X => g r₀ (x - (d : ℝ) • y) y) volume := by
    have hCont : Continuous (fun y : X => g r₀ (x - (d : ℝ) • y) y) := by
      change Continuous (fun y : X => t (x - (d : ℝ) • y) • H r₀ (x - (d : ℝ) • y) y)
      exact (htSm.continuous.comp (continuous_const.sub (continuous_const.smul continuous_id))).smul
        (hHsm.continuous.comp ((continuous_const.prodMk (continuous_const.sub (continuous_const.smul continuous_id))).prodMk continuous_id))
    refine ((integrable_floor_gaussian n hc).const_mul (B_t * M_F)).mono' hCont.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have ht0 : ‖t (x - (d : ℝ) • y)‖ ≤ B_t := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using htJet.2 0 (Nat.zero_le _) _ (mem_univ _)
    have hH0 : ‖H r₀ (x - (d : ℝ) • y) y‖ ≤ M_F * Real.exp (-c * ‖y‖ ^ 2) := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hHjet r₀ hr₀_mem y 0 (Nat.zero_le _) _
    rw [norm_smul, mul_assoc]
    exact mul_le_mul ht0 hH0 (norm_nonneg _) hBt
  have hInt_0 (x : X) : Integrable (fun y : X => g 0 x y) volume := by
    have hCont : Continuous (fun y : X => g 0 x y) :=
      continuous_const.smul (hHsm.continuous.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
    refine ((integrable_floor_gaussian n hc).const_mul (B_t * M_F)).mono' hCont.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have ht0 : ‖t x‖ ≤ B_t := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using htJet.2 0 (Nat.zero_le _) x (mem_univ _)
    have hH0 : ‖H 0 x y‖ ≤ M_F * Real.exp (-c * ‖y‖ ^ 2) := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        hHjet 0 ⟨le_rfl, zero_le_one⟩ y 0 (Nat.zero_le _) x
    rw [norm_smul, mul_assoc]
    exact mul_le_mul ht0 hH0 (norm_nonneg _) hBt
  let diff : X → X → B := fun y x => g r₀ (x - (d : ℝ) • y) y - g 0 x y
  have hDiffEq : (fun x => Φ_d x - Φ_0 x) = fun x => ∫ y : X, diff y x := by
    funext x
    rw [hΦ_d_eq x, hΦ_0_eq x, ← integral_sub (hInt_d x) (hInt_0 x)]
  -- Envelope for `MaterialIntegralRows`
  let envVal : X → ℝ := fun y =>
    (2 : ℝ) ^ (J + 1) * (b1 + 1) * (M_F + M_r) * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2)
  have hEnvNN (y : X) : 0 ≤ envVal y := by dsimp only [envVal]; positivity
  have hEnvInt : Integrable envVal volume :=
    (integrable_floor_gaussian n (half_pos hc)).const_mul _
  -- Pointwise MVT bound for `w^k * ‖D_x^k (diff y) x‖`
  have hDiffBound (y : X) (k : ℕ) (hk : k ≤ J) (x : X) :
      (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (diff y) x‖ ≤ envVal y := by
    have hSmShift : ContDiff ℝ ∞ (fun q => g r₀ (q - (d : ℝ) • y) y) :=
      (hgSlice r₀ y).comp (contDiff_id.sub contDiff_const)
    have hSubD : iteratedFDeriv ℝ k (diff y) x =
        iteratedFDeriv ℝ k (fun u => g r₀ u y) (x - (d : ℝ) • y) -
          iteratedFDeriv ℝ k (fun u => g 0 u y) x := by
      change iteratedFDeriv ℝ k ((fun q => g r₀ (q - (d : ℝ) • y) y) - (fun q => g 0 q y)) x = _
      rw [iteratedFDeriv_sub_apply (hSmShift.contDiffAt.of_le (by simp))
        ((hgSlice 0 y).contDiffAt.of_le (by simp)), iteratedFDeriv_comp_sub]
    rw [hSubD]
    -- Split into spatial shift + width-parameter shift
    let A := iteratedFDeriv ℝ k (fun u => g r₀ u y) (x - (d : ℝ) • y) -
      iteratedFDeriv ℝ k (fun u => g r₀ u y) x
    let E := iteratedFDeriv ℝ k (fun u => g r₀ u y) x -
      iteratedFDeriv ℝ k (fun u => g 0 u y) x
    have hSplit : iteratedFDeriv ℝ k (fun u => g r₀ u y) (x - (d : ℝ) • y) -
        iteratedFDeriv ℝ k (fun u => g 0 u y) x = A + E := by dsimp only [A, E]; abel
    rw [hSplit]
    -- 1. Spatial shift `‖A‖` via MVT on `convex_univ`
    have hgJet (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
        WeightedJetBound (J + 1) w univ (fun u => g r u y)
          ((2 : ℝ) ^ (J + 1) * B_t * (M_F * Real.exp (-c * ‖y‖ ^ 2))) :=
      scalar_smul_weighted_jet htSm (hHslice r y) htJet
        ⟨mul_nonneg hMF (Real.exp_pos _).le, fun j hj u _ => hHjet r hr y j hj u⟩
    have hA_mvt : (w : ℝ) ^ k * ‖A‖ ≤
        (2 : ℝ) ^ (J + 1) * b1 * M_F * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2) := by
      let ψ := fun u => iteratedFDeriv ℝ k (fun v => g r₀ v y) u
      have hψDiff : ∀ u ∈ (univ : Set X), DifferentiableAt ℝ ψ u := fun u _ =>
        ((hgSlice r₀ y).contDiffAt.differentiableAt_iteratedFDeriv
          (by simp : (k : WithTop ℕ∞) < (∞ : WithTop ℕ∞)))
      let M_sl : ℝ := ((w : ℝ) ^ (k + 1))⁻¹ * ((2 : ℝ) ^ (J + 1) * B_t * (M_F * Real.exp (-c * ‖y‖ ^ 2)))
      have hψBound : ∀ u ∈ (univ : Set X), ‖fderiv ℝ ψ u‖ ≤ M_sl := by
        intro u _
        rw [norm_fderiv_iteratedFDeriv]
        have hJk1 := (hgJet r₀ hr₀_mem).2 (k + 1) (by omega) u (mem_univ u)
        have hwp : 0 < (w : ℝ) ^ (k + 1) := pow_pos w.property _
        exact (le_inv_mul_iff₀ hwp).mpr hJk1
      have hMVT := Convex.norm_image_sub_le_of_norm_fderiv_le hψDiff hψBound convex_univ
        (mem_univ x) (mem_univ (x - (d : ℝ) • y))
      have hDist : ‖(x - (d : ℝ) • y) - x‖ = (d : ℝ) * ‖y‖ := by
        rw [show (x - (d : ℝ) • y) - x = -((d : ℝ) • y) by abel, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos d.property]
      rw [hDist] at hMVT
      have hAbsorb : ‖y‖ * Real.exp (-c * ‖y‖ ^ 2) ≤ b1 * Real.exp (-(c / 2) * ‖y‖ ^ 2) := by
        have h1 : ‖y‖ ^ 1 ≤ (1 + ‖y‖) ^ 1 := pow_le_pow_left₀ (norm_nonneg y) (by linarith) 1
        simpa only [pow_one, b1] using
          (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
            (absorb_gaussian_power 1 hc ‖y‖ (norm_nonneg y))
      calc
        (w : ℝ) ^ k * ‖A‖
          ≤ (w : ℝ) ^ k * (M_sl * ((d : ℝ) * ‖y‖)) :=
            mul_le_mul_of_nonneg_left hMVT (pow_nonneg w.property.le k)
        _ = (2 : ℝ) ^ (J + 1) * M_F * r₀ * B_t * (‖y‖ * Real.exp (-c * ‖y‖ ^ 2)) := by
            dsimp only [M_sl, r₀]
            rw [pow_succ]
            field_simp [w.property.ne']
        _ ≤ (2 : ℝ) ^ (J + 1) * M_F * r₀ * B_t * (b1 * Real.exp (-(c / 2) * ‖y‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hAbsorb (by positivity)
        _ = (2 : ℝ) ^ (J + 1) * b1 * M_F * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2) := by ring
    -- 2. Width-parameter shift `‖E‖` via 1D MVT on `convex_Icc 0 r₀` + `scalar_smul_weighted_jet`
    have hE_mvt : (w : ℝ) ^ k * ‖E‖ ≤
        (2 : ℝ) ^ (J + 1) * M_r * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2) := by
      let Gy : ℝ × X → B := fun p => H p.1 p.2 y
      have hGy : ContDiff ℝ ∞ Gy :=
        hHsm.comp (contDiff_id.prodMk contDiff_const)
      let ΔH : X → B := fun u => H r₀ u y - H 0 u y
      have hΔHsm : ContDiff ℝ ∞ ΔH := (hHslice r₀ y).sub (hHslice 0 y)
      have hΔHjet : WeightedJetBound J w univ ΔH (M_r * r₀ * Real.exp (-c * ‖y‖ ^ 2)) := by
        refine ⟨by positivity, ?_⟩
        intro j hj u _
        let Lj : ((ℝ × X) [×j]→L[ℝ] B) →L[ℝ] (X [×j]→L[ℝ] B) :=
          ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => ContinuousLinearMap.inr ℝ ℝ X)
        let φ : ℝ → (X [×j]→L[ℝ] B) := fun s => iteratedFDeriv ℝ j (fun v => H s v y) u
        have hφEq (s : ℝ) : φ s = Lj (iteratedFDeriv ℝ j Gy (s, u)) := by
          have hSlice := material_affine_slice_jet Gy hGy (s, (0 : X)) (ContinuousLinearMap.inr ℝ ℝ X) u j
          have hArg : (fun v : X => Gy ((s, (0 : X)) + ContinuousLinearMap.inr ℝ ℝ X v)) = fun v => H s v y := by
            funext v; simp [Gy]
          have hPt : (s, (0 : X)) + ContinuousLinearMap.inr ℝ ℝ X u = (s, u) := by simp
          rw [hArg, hPt] at hSlice
          exact hSlice
        have hφSmooth : ContDiff ℝ ∞ φ := by
          rw [funext hφEq]
          exact Lj.contDiff.comp ((hGy.iteratedFDeriv_right (m := ∞) (i := j) (by simp)).comp
            (contDiff_id.prodMk contDiff_const))
        have hφDiff : ∀ s ∈ Icc (0 : ℝ) r₀, DifferentiableAt ℝ φ s := fun s _ =>
          hφSmooth.contDiffAt.differentiableAt (by simp)
        let M_dr : ℝ := ((w : ℝ) ^ j)⁻¹ * (M_r * Real.exp (-c * ‖y‖ ^ 2))
        have hφBound : ∀ s ∈ Icc (0 : ℝ) r₀, ‖deriv φ s‖ ≤ M_dr := by
          intro s hs
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hr₀_mem.2⟩
          have hdB := hHderiv s hs01 y j hj u
          exact (le_inv_mul_iff₀ (pow_pos w.property j)).mpr hdB
        have hMVT1 := Convex.norm_image_sub_le_of_norm_deriv_le hφDiff hφBound
          (convex_Icc (0 : ℝ) r₀) ⟨le_rfl, hr₀_mem.1⟩ ⟨hr₀_mem.1, le_rfl⟩
        rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hr₀_mem.1] at hMVT1
        have hSubJ : iteratedFDeriv ℝ j ΔH u = φ r₀ - φ 0 :=
          iteratedFDeriv_sub_apply ((hHslice r₀ y).contDiffAt.of_le (by simp))
            ((hHslice 0 y).contDiffAt.of_le (by simp))
        rw [hSubJ]
        calc
          (w : ℝ) ^ j * ‖φ r₀ - φ 0‖
            ≤ (w : ℝ) ^ j * (M_dr * r₀) := mul_le_mul_of_nonneg_left hMVT1 (pow_nonneg w.property.le j)
          _ = M_r * r₀ * Real.exp (-c * ‖y‖ ^ 2) := by
              dsimp only [M_dr]
              field_simp [w.property.ne']
      have htJetJ : WeightedJetBound J w univ t B_t :=
        ⟨htJet.1, fun j hj u hu => htJet.2 j (by omega) u hu⟩
      have hSmulJet := scalar_smul_weighted_jet htSm hΔHsm htJetJ hΔHjet
      have hEeq : E = iteratedFDeriv ℝ k (fun u => t u • ΔH u) x := by
        have hFun : (fun u => t u • ΔH u) = (fun u => g r₀ u y) - (fun u => g 0 u y) := by
          funext u; simp [ΔH, g, smul_sub]
        rw [hFun, iteratedFDeriv_sub_apply ((hgSlice r₀ y).contDiffAt.of_le (by simp))
          ((hgSlice 0 y).contDiffAt.of_le (by simp))]
      rw [hEeq]
      have hExpLe : Real.exp (-c * ‖y‖ ^ 2) ≤ Real.exp (-(c / 2) * ‖y‖ ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖])
      have hPowLe : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ (J + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) J]
      calc
        (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => t u • ΔH u) x‖
          ≤ (2 : ℝ) ^ J * B_t * (M_r * r₀ * Real.exp (-c * ‖y‖ ^ 2)) := hSmulJet.2 k hk x (mem_univ x)
        _ ≤ (2 : ℝ) ^ (J + 1) * B_t * (M_r * r₀ * Real.exp (-(c / 2) * ‖y‖ ^ 2)) := by
            have h1 : (2 : ℝ) ^ J * B_t ≤ (2 : ℝ) ^ (J + 1) * B_t :=
              mul_le_mul_of_nonneg_right hPowLe hBt
            have h2 : M_r * r₀ * Real.exp (-c * ‖y‖ ^ 2) ≤ M_r * r₀ * Real.exp (-(c / 2) * ‖y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hExpLe (mul_nonneg hMr hr₀_mem.1)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (J + 1) * M_r * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2) := by ring
    calc
      (w : ℝ) ^ k * ‖A + E‖
        ≤ (w : ℝ) ^ k * (‖A‖ + ‖E‖) := mul_le_mul_of_nonneg_left (norm_add_le A E) (pow_nonneg w.property.le k)
      _ = (w : ℝ) ^ k * ‖A‖ + (w : ℝ) ^ k * ‖E‖ := mul_add _ _ _
      _ ≤ (2 : ℝ) ^ (J + 1) * b1 * M_F * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2) +
          (2 : ℝ) ^ (J + 1) * M_r * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2) := add_le_add hA_mvt hE_mvt
      _ ≤ envVal y := by
          dsimp only [envVal]
          have hFactor : 0 ≤ (2 : ℝ) ^ (J + 1) * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2) := by positivity
          have hCoef : b1 * M_F + M_r ≤ (b1 + 1) * (M_F + M_r) := by nlinarith
          calc
            (2 : ℝ) ^ (J + 1) * b1 * M_F * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2) +
                (2 : ℝ) ^ (J + 1) * M_r * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2)
              = (b1 * M_F + M_r) * ((2 : ℝ) ^ (J + 1) * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2)) := by ring
            _ ≤ ((b1 + 1) * (M_F + M_r)) * ((2 : ℝ) ^ (J + 1) * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2)) :=
                mul_le_mul_of_nonneg_right hCoef hFactor
            _ = (2 : ℝ) ^ (J + 1) * (b1 + 1) * (M_F + M_r) * r₀ * B_t * Real.exp (-(c / 2) * ‖y‖ ^ 2) := by ring
  -- Assemble `MaterialIntegralRows J w univ volume diff`
  have hDiffCont (j : ℕ) (x : X) : Continuous (fun y : X => iteratedFDeriv ℝ j (diff y) x) := by
    let F_big : X × X → B := fun p => g r₀ (p.1 - (d : ℝ) • p.2) p.2 - g 0 p.1 p.2
    have hFbig : ContDiff ℝ ∞ F_big :=
      ((htSm.comp (contDiff_fst.sub (contDiff_snd.const_smul (d : ℝ)))).smul
        (hHsm.comp ((contDiff_const.prodMk (contDiff_fst.sub (contDiff_snd.const_smul (d : ℝ)))).prodMk contDiff_snd))).sub
        ((htSm.comp contDiff_fst).smul
          (hHsm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)))
    let Lj : ((X × X) [×j]→L[ℝ] B) →L[ℝ] (X [×j]→L[ℝ] B) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => ContinuousLinearMap.inl ℝ X X)
    have hEq (y : X) : iteratedFDeriv ℝ j (diff y) x = Lj (iteratedFDeriv ℝ j F_big (x, y)) := by
      have hSlice := material_affine_slice_jet F_big hFbig ((0 : X), y) (ContinuousLinearMap.inl ℝ X X) x j
      have hArg : (fun u : X => F_big (((0 : X), y) + ContinuousLinearMap.inl ℝ X X u)) = diff y := by
        funext u; simp [F_big, diff]
      have hPt : ((0 : X), y) + ContinuousLinearMap.inl ℝ X X x = (x, y) := by simp
      rw [hArg, hPt] at hSlice
      exact hSlice
    rw [funext hEq]
    exact Lj.continuous.comp ((hFbig.iteratedFDeriv_right (m := ∞) (i := j) (by simp)).continuous.comp
      (continuous_const.prodMk continuous_id))
  let rows : MaterialIntegralRows J w univ volume diff :=
    { openDomain := isOpen_univ
      regular := ae_of_all _ fun y =>
        (((hgSlice r₀ y).comp (contDiff_id.sub contDiff_const)).sub (hgSlice 0 y)).contDiffOn
      measurable := fun j _ x _ => (hDiffCont j x).aestronglyMeasurable
      envelope := fun _ => envVal
      nonnegative := fun _ _ => ae_of_all _ hEnvNN
      integrable := fun _ _ => hEnvInt
      bound := fun j hj => ae_of_all _ fun y x _ => hDiffBound y j hj x }
  have hWeighted := rows.weighted
  rw [hDiffEq]
  refine ⟨by positivity, ?_⟩
  intro j hj x hx
  have hBound := hWeighted.2 j hj x hx
  have hPriceEq : rows.price = C_shift * (M_F + M_r) * r₀ * B_t := by
    change ∑ _k ∈ Finset.range (J + 1), ∫ y : X, envVal y = _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [envVal, C_shift, I_half]
    rw [integral_const_mul]
    ring
  rw [hPriceEq] at hBound
  exact hBound

end ContinuumTransportShift

#print axioms exists_smoothed_displacement_rawHessian_jets_any_guard
#print axioms divided_hessian_forcingJet_of_reference_and_guard
#print axioms normalMeanChartRescale
#print axioms physicalShapeRowSource_of_normalChart_inverse_bound
#print axioms physicalSourceRowGeometry_of_normalChart_room
#print axioms neumann_depth0_transport_mean_solve
#print axioms continuum_transport_shift_jet

end CriticalEmbedding.Feedback.Neon2NeumannMeanRefinement
