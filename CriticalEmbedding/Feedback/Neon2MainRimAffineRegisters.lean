import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars

/-!
# Totalized `rim.affine` Two-Band Phase/Wave & Key Metadata Registers (`Neon2MainRimAffineRegisters`)

Ultra-lightweight slice factored out of `Neon2MainTwoBandCarrierGlueCore` (imports only
`PhysicalMaterialPhaseCollars`, zero `ReachedGaussianPartition` / `Neon2MainPaletteAdapter`
dependencies):
- `idxClamp`, `idxClamp_lt`
- `rimAffineOfMat`, `rimAffineOfMat_eqOn_window`, `rimAffineOfMat_eqOn_open_of_window`,
  `rimAffineOfMat_germ_eq_affine`
-/

noncomputable section

set_option autoImplicit false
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
open CriticalEmbedding.Convergence.Smoothing

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section RimAffineRegisters

variable {n : ℕ} {M L : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L]

local notation "X" => E n

/-- Clamp a natural number into `Fin k` (using `0` for out-of-range indices) given `0 < k`. -/
def idxClamp {k : ℕ} (hk : 0 < k) (j : ℕ) : Fin k :=
  if h : j < k then ⟨j, h⟩ else ⟨0, hk⟩

theorem idxClamp_lt {k : ℕ} (hk : 0 < k) (a : Fin k) : idxClamp hk a.val = a := by
  simp only [idxClamp, a.isLt, ↓reduceDIte]

/-- Shared collar affine phase associated with a `FixedGaussianMaterial site`. -/
def rimAffineOfMat {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window) (m : FixedGaussianMaterial site) : M → ℝ :=
  (rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).phase

/-- On any subset `B ⊆ (site.chart m.source).target` mapping into `site.window m.source`,
`rimAffineOfMat rim m ∘ (site.chart m.source).symm` equals `GaussianPrimary.phase m.frequency m.center`
identically! Directly discharges `hPhaseWave` in `solve_singleBand_transport_primary_and_mean`. -/
theorem rimAffineOfMat_eqOn_window {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window) (m : FixedGaussianMaterial site)
    {B : Set X} (hBtgt : B ⊆ (site.chart m.source).target)
    (hBwin : (site.chart m.source).symm '' B ⊆ site.window m.source) :
    EqOn (rimAffineOfMat rim m ∘ ((site.chart m.source).symm : X → M))
      (GaussianPrimary.phase m.frequency m.center) B := by
  intro z hz
  have hWin : (site.chart m.source).symm z ∈ site.window m.source := hBwin ⟨z, hz, rfl⟩
  have hRim : (site.chart m.source).symm z ∈ rim.body m.source := interior_subset (rim.protects m.source hWin)
  have hBody : z ∈ (rim.localAffine site.center site.scale m.source m.frequency (-(m.frequency m.center))).body :=
    ⟨(site.chart m.source).symm z, hRim, (site.chart m.source).right_inv (hBtgt hz)⟩
  have hAg := (rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).agrees
    ((rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).bodyIn hBody)
  change (rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).phase
      ((site.chart m.source).symm z) = m.frequency (z - m.center)
  exact Eq.trans hAg (by
    change m.frequency z + (-(m.frequency m.center)) = m.frequency (z - m.center)
    rw [map_sub, sub_eq_add_neg])

/-- Open-buffer upgrade of `rimAffineOfMat_eqOn_window`: directly discharges `hPhaseWave`
in `solve_singleBand_transport_primary_and_mean` via `Ω = target ∩ chart.symm ⁻¹' interior (rim.body s)`! -/
theorem rimAffineOfMat_eqOn_open_of_window {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window) (m : FixedGaussianMaterial site)
    {B : Set X} (hBtgt : B ⊆ (site.chart m.source).target)
    (hBwin : (site.chart m.source).symm '' B ⊆ site.window m.source) :
    ∃ Ω : Set X, IsOpen Ω ∧ B ⊆ Ω ∧ Ω ⊆ (site.chart m.source).target ∧
      EqOn (rimAffineOfMat rim m ∘ ((site.chart m.source).symm : X → M))
        (GaussianPrimary.phase m.frequency m.center) Ω := by
  let Ω : Set X := (site.chart m.source).target ∩ (site.chart m.source).symm ⁻¹' interior (rim.body m.source)
  have opΩ : IsOpen Ω :=
    (site.chart m.source).symm.continuousOn.isOpen_inter_preimage
      (site.chart m.source).open_target isOpen_interior
  refine ⟨Ω, opΩ, fun z hz => ⟨hBtgt hz, rim.protects m.source (hBwin ⟨z, hz, rfl⟩)⟩, inter_subset_left, ?_⟩
  intro z hz
  have hRim : (site.chart m.source).symm z ∈ rim.body m.source := interior_subset hz.2
  have hBody : z ∈ (rim.localAffine site.center site.scale m.source m.frequency (-(m.frequency m.center))).body :=
    ⟨(site.chart m.source).symm z, hRim, (site.chart m.source).right_inv hz.1⟩
  have hAg := (rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).agrees
    ((rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).bodyIn hBody)
  change (rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).phase
      ((site.chart m.source).symm z) = m.frequency (z - m.center)
  exact Eq.trans hAg (by
    change m.frequency z + (-(m.frequency m.center)) = m.frequency (z - m.center)
    rw [map_sub, sub_eq_add_neg])

/-- At any observer point `z ∈ (site.chart o).target` with `(site.chart o).symm z ∈ site.window m.source`,
`rimAffineOfMat rim m ∘ (site.chart o).symm` has the exact local affine germ
`fun y => m.frequency (m.chart ((site.chart o).symm y) - m.center)`. -/
theorem rimAffineOfMat_germ_eq_affine {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window) (m : FixedGaussianMaterial site)
    (o : L) {z : X} (hz : z ∈ (site.chart o).target)
    (hWin : (site.chart o).symm z ∈ site.window m.source) :
    (rimAffineOfMat rim m ∘ ((site.chart o).symm : X → M)) =ᶠ[𝓝 z]
      fun y => m.frequency (m.chart ((site.chart o).symm y) - m.center) := by
  have hRim : (site.chart o).symm z ∈ rim.body m.source := interior_subset (rim.protects m.source hWin)
  have hInChart : (site.chart o).symm z ∈ (site.chart m.source).source := rim.inChart m.source hRim
  have hG := ((rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).observed_germ
    (site.chart o) hz hInChart ⟨(site.chart o).symm z, hRim, rfl⟩).symm
  filter_upwards [hG] with y hy
  change (rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).phase ((site.chart o).symm y) =
    m.frequency (site.chart m.source ((site.chart o).symm y) - m.center)
  exact Eq.trans hy (by
    change m.frequency (site.chart m.source ((site.chart o).symm y)) + (-(m.frequency m.center)) =
      m.frequency (site.chart m.source ((site.chart o).symm y) - m.center)
    rw [map_sub, sub_eq_add_neg])

end RimAffineRegisters

end CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
