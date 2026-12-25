import CriticalEmbedding.Feedback.Neon2MainRimAffineRegisters

/-! The actual transported phase on a registered cutoff body.
After the source, center and frequency rows have been paid, the local
phase equality only involves the installed material. It does not depend on
the book or its selection of rooms, lattice indices, nodes or jet prices. -/

noncomputable section
set_option autoImplicit false

open Set Function Metric Manifold IsManifold Bundle
open scoped Classical Topology ContDiff

namespace CriticalEmbedding.Feedback.Neon2MainBandBridge

open CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- Transport all four already registered phase/wave metadata fields and
the open affine phase germ of precisely the same material. -/
theorem bandBridge_registered_phase_and_wave
    {n : ℕ} {M L : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L]
    {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window) (material : FixedGaussianMaterial site)
    {o : L} {z₀ : E n} {ξ : StrongDual ℝ (E n)} {d : Pos}
    {keyOwner : L} {keyCenter : E n} {keyScale : Pos} {keyWave : ℝ} {phase : M → ℝ}
    {B : Set (E n)}
    (hSource : material.source = o) (hCenter : material.center = z₀)
    (hFreq : material.frequency = ξ)
    (hOwner : keyOwner = o) (hKeyCenter : keyCenter = z₀)
    (hScale : keyScale = d) (hWave : keyWave = (d : ℝ) ^ 2)
    (hPhase : phase = rimAffineOfMat rim material)
    (hBtgt : B ⊆ (site.chart o).target)
    (hBwin : (site.chart o).symm '' B ⊆ site.window o) :
    keyOwner = o ∧ keyCenter = z₀ ∧ keyScale = d ∧ keyWave = (d : ℝ) ^ 2 ∧
      ∃ Ω : Set (E n), IsOpen Ω ∧ B ⊆ Ω ∧ Ω ⊆ (site.chart o).target ∧
        EqOn (phase ∘ ((site.chart o).symm : E n → M))
          (GaussianPrimary.phase ξ z₀) Ω := by
  have htgt : B ⊆ (site.chart material.source).target := by
    simpa only [hSource] using hBtgt
  have hwin : (site.chart material.source).symm '' B ⊆ site.window material.source := by
    simpa only [hSource] using hBwin
  obtain ⟨Ω, hOpen, hSub, hTarget, hEq⟩ :=
    rimAffineOfMat_eqOn_open_of_window rim material htgt hwin
  refine ⟨hOwner, hKeyCenter, hScale, hWave, Ω, hOpen, hSub, ?_, ?_⟩
  · simpa only [hSource] using hTarget
  · simpa only [hSource, hCenter, hFreq, ← hPhase] using hEq

end CriticalEmbedding.Feedback.Neon2MainBandBridge
