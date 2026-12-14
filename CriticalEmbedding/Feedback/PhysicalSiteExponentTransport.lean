import CriticalEmbedding.Convergence.PhysicalSpatialLocalModes
import CriticalEmbedding.Feedback.HistoryMixedSpectrum

/-!
# One physical spectrum at two observer widths

The run exponent and the exponent fixed by a purchase need not agree.
Changing this field preserves the actual map, tensor, charts, phases,
partition and all Fourier readings. The new observer width is recorded
explicitly. Bounds whose statements contain that width are not moved.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal BigOperators Classical

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

universe u v w
variable {n : ℕ} {κ : Type v} {idx : Type w} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Change the observer width while retaining every geometric field. -/
def MixedPhysicalSite.withExponent (site : MixedPhysicalSite κ idx n M) (exponent : ℝ)
    (nonneg : 0 ≤ exponent) (small : exponent ≤ 1/100) : Site :=
  { site with exponent := exponent, exponent_nonneg := nonneg, exponent_small := small }

theorem MixedPhysicalSite.withExponent_state (site : MixedPhysicalSite κ idx n M) (exponent : ℝ)
    (nonneg : 0 ≤ exponent) (small : exponent ≤ 1/100) :
    let next := site.withExponent exponent nonneg small
    next.chart = site.chart ∧ next.obs = site.obs ∧
      next.reference = site.reference ∧ next.demand = site.demand ∧
      next.G = site.G ∧ next.σ = site.σ ∧ next.amplitude = site.amplitude ∧
      next.phase = site.phase ∧ next.wavelength = site.wavelength ∧
      next.δ = site.amplitude^exponent :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The direction of the width comparison is important when a later
consumer pays its derivatives. A larger exponent gives a smaller width. -/
theorem MixedPhysicalSite.withExponent_width_le (site : MixedPhysicalSite κ idx n M)
    {a b : ℝ} (an : 0 ≤ a) (asmall : a ≤ 1/100)
    (bn : 0 ≤ b) (bsmall : b ≤ 1/100) (order : a ≤ b) :
    (site.withExponent b bn bsmall).δ ≤ (site.withExponent a an asmall).δ :=
  Real.rpow_le_rpow_of_exponent_ge site.positive site.small order

theorem MixedPhysicalSite.withExponent_material (site : MixedPhysicalSite κ idx n M) (exponent : ℝ)
    (nonneg : 0 ≤ exponent) (small : exponent ≤ 1/100)
    (phase : κ → M → ℝ) (wave : κ → ℝ) :
    (site.withExponent exponent nonneg small).withMaterialPhases phase wave =
      (site.withMaterialPhases phase wave).withExponent exponent nonneg small := rfl

variable [DecidableEq κ] [Fintype idx] [T2Space M]

/-- Reuse the existing cover transport. Its original sources, bodies,
labels and counting constants are retained, including empty covers. -/
abbrev MixedPrimaryCover.withExponent {site : MixedPhysicalSite κ idx n M}
    {U : MixedPhysicalWeight κ n M}
    (cover : MixedPrimaryCover site U) (exponent : ℝ)
    (nonneg : 0 ≤ exponent) (small : exponent ≤ 1/100) :
    MixedPrimaryCover (site.withExponent exponent nonneg small) U :=
  cover.on_same_observations (site.withExponent exponent nonneg small) rfl rfl rfl

section Spectrum

variable {Cut : Type*} [Fintype Cut] {site : MixedPhysicalSite κ idx n M}
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}

/-- Keep the actual partition and the entire selected source table.
Neither the carrier set nor its finite enumeration is chosen again. -/
def RegisteredGridSpectrum.withExponent (G : RegisteredGridSpectrum site U V Z i Cut)
    (exponent : ℝ) (nonneg : 0 ≤ exponent) (small : exponent ≤ 1/100) :
    RegisteredGridSpectrum (site.withExponent exponent nonneg small) U V Z i Cut where
  origin := G.origin
  palette := G.palette
  body := G.body
  partition := G.partition
  support := G.support
  carries := G.carries

theorem RegisteredGridSpectrum.withExponent_labels
    (G : RegisteredGridSpectrum site U V Z i Cut)
    (exponent : ℝ) (nonneg : 0 ≤ exponent) (small : exponent ≤ 1/100) :
    (G.withExponent exponent nonneg small).labels = G.labels ∧
      (G.withExponent exponent nonneg small).count = G.count := ⟨rfl,rfl⟩

theorem RegisteredGridSpectrum.withExponent_entry
    (G : RegisteredGridSpectrum site U V Z i Cut)
    (exponent : ℝ) (nonneg : 0 ≤ exponent) (small : exponent ≤ 1/100)
    (a : Fin G.count) (b : idx) (z u v : X) :
    (G.withExponent exponent nonneg small).entry a b z u v = G.entry a b z u v := rfl

theorem RegisteredGridSpectrum.withExponent_reads
    (G : RegisteredGridSpectrum site U V Z i Cut)
    (exponent : ℝ) (nonneg : 0 ≤ exponent) (small : exponent ≤ 1/100)
    (data : QuarticComponentData n idx G.count) (a : Fin G.count) :
    (G.withExponent exponent nonneg small).reads data a ↔ G.reads data a := Iff.rfl

end Spectrum

/-- Specialize the new width to a block schedule without identifying
its parameter with the parameter used by the attained run. -/
def MixedPhysicalSite.withBlockExponent (site : MixedPhysicalSite κ idx n M) (r : ℕ)
    (fine : ℝ) (nonneg : 0 ≤ fine) (small : 2*fine ≤ blockExponent r/4096) : Site :=
  site.withExponent (blockExponent r+2*fine)
    (by linarith only [blockExponent_pos r,nonneg])
    (by linarith only [blockExponent_le r,small])

/-- The two actual physical sites have the very same smoothing pair.
Only the observer exponent changes; the state and its installed map do not. -/
theorem physicalMixedSite_withBlockExponent
    (ag : BufferedScalarAtlas idx n M) (windows : MixedPriceGeometry ag)
    (c : idx → X) (s : {a : ℝ // 0 < a}) (hs : (s:ℝ) ≤ 1)
    (block : TransferBlock) (g : Reference.Draft.Metric n M)
    (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (r : ℕ)
    (fine other : ℝ) (nonneg : 0 ≤ fine) (small : 2*fine ≤ blockExponent r/4096)
    (otherNonneg : 0 ≤ other) (otherSmall : 2*other ≤ blockExponent r/4096)
    (p : PhysicalIterationState (n:=n) (M:=M))
    (phase : idx → κ → X → ℝ) (wave : idx → κ → ℝ) :
    (physicalMixedSite ag windows c s hs block g Fstar smooth μ positive unit
      r fine nonneg small p phase wave).withBlockExponent r other otherNonneg otherSmall =
      physicalMixedSite ag windows c s hs block g Fstar smooth μ positive unit
        r other otherNonneg otherSmall p phase wave := rfl

#print axioms MixedPhysicalSite.withExponent_state
#print axioms MixedPhysicalSite.withExponent_width_le
#print axioms MixedPhysicalSite.withExponent_material
#print axioms RegisteredGridSpectrum.withExponent_labels
#print axioms RegisteredGridSpectrum.withExponent_entry
#print axioms RegisteredGridSpectrum.withExponent_reads
#print axioms physicalMixedSite_withBlockExponent

end CriticalEmbedding.Convergence

namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing

universe u w
variable {n : ℕ} {idx : Type w} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]

/-- The transport is the actual history spectrum at the new width.
Both constructions use the original physical grid and primary cover. -/
theorem historyMixedSpectrum_withExponent
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (origin : idx → CriticalEmbedding.E n) (mesh : {a : ℝ // 0 < a})
    (box : Finset (Fin n → ℤ))
    (enough : ∀ j x, x ∈ tsupport (site.atlas.part j) →
      gridCardinalStencil (nativeChart (site.chart j) (origin j) mesh x) ⊆ box)
    (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3) (cover : MixedPrimaryCover site U)
    (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
    (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1))
    (exponent : ℝ) (nonneg : 0 ≤ exponent) (small : exponent ≤ 1/100) :
    (historyMixedSpectrum site origin mesh box enough U V Z i cover priorB priorC).withExponent
        exponent nonneg small =
      historyMixedSpectrum (site.withExponent exponent nonneg small) origin mesh box enough
        U V Z i (cover.withExponent exponent nonneg small) priorB priorC := rfl

#print axioms historyMixedSpectrum_withExponent

end CriticalEmbedding.Feedback.PhysicalBand
end
