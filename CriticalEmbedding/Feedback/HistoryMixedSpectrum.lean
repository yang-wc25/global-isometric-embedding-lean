import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # The selected spectrum on the unmodified physical partition

The lower fields are used on the open palette window, then the
frequency table is restricted to the actual compact mask. No cell
or label is discarded in passing to the split-stage interface.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)
variable (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (origin : L → CriticalEmbedding.E n)
    (mesh : {s : ℝ // 0 < s})
    (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (site.atlas.part i) →
      gridCardinalStencil (nativeChart (site.chart i) (origin i) mesh x) ⊆ box)
    (U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin 3) (cover : MixedPrimaryCover site U)
    (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
    (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1))

local notation "Cuts" => (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
local notation "owner" => (fun c : Cuts => c.val.1)
local notation "sector" => (fun c : Cuts => nativeGridPaletteWindow site origin mesh (owner c) c.val.2)
local notation "part" => physicalGridPartition site.atlas site.center site.scale origin mesh box enough

def historyMixedSpectrum : RegisteredGridSpectrum site U V Z i Cuts where
  origin := owner
  palette := fun c => fourierCellPrimaryPalette site U cover (owner c) (sector c)
  body := fun c => physicalGridSourceBody site.atlas site.center site.scale origin mesh (owner c) c.val.2
  partition := part
  support := by
    have windows (c : Cuts) := nativeGridPaletteWindow_spec site origin mesh (owner c) c.val.2
    have all := physicalGrid_source_spectrum site U V Z i cover owner sector
      (fun c => (windows c).1) (fun c => (windows c).2.1) priorB priorC
    exact fun c y hy => all c y ((windows c).2.2 hy)
  carries := by
    intro c x hx
    have live : x ∈ tsupport (physicalGridMask site.atlas site.center site.scale origin mesh
        (owner c) c.val.2) := subset_tsupport _ hx
    exact ⟨site.atlas.subordinate (owner c)
      (physicalGridMask_tsupport site.atlas site.center site.scale origin mesh _ _ live),x,live,rfl⟩

theorem history_mixed_spectrum :
    let G : RegisteredGridSpectrum site U V Z i Cuts :=
      historyMixedSpectrum site origin mesh box enough U V Z i cover priorB priorC
    Injective (fun c : Cuts => (G.origin c,c.val.2)) ∧
    (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card L*2^n) ∧
    ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c) ∧
      G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) c.val.2 ∧
      (G.partition c : M → ℝ) =
        physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) c.val.2 ∧
      G.labels c = selectedReturnWordSet (fourierCellPrimaryPalette site U cover
        (G.origin c) (sector c)) (i.val+2) (G.body c) (site.forcing U V Z i (G.origin c)) := by
  intro G
  exact ⟨fun _ _ h => Subtype.ext h,
    (physicalGridPartition_spec site.atlas site.center site.scale origin mesh box enough).2.2.1,
    fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

#print axioms historyMixedSpectrum
#print axioms history_mixed_spectrum

end CriticalEmbedding.Feedback.PhysicalBand
