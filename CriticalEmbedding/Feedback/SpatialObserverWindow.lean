import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars
import CriticalEmbedding.Convergence.PhysicalCommonMaterialPurchase
import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder

/-! The collar is fixed before any physical centers or sampling scales.
At every observation, including the boundary of the cutoff support,
its original closed body provides an open source neighborhood. Only
the observer estimates use the larger window. All physical fields and
the complete sampling parameter are retained. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx]

def MaterialPhaseCollar.observerGeometry {ag : BufferedScalarAtlas idx n M} {window : idx → Set M}
    (collar : MaterialPhaseCollar ag window) : MixedPriceGeometry ag :=
  ⟨collar.body,fun a ↦ (collar.compact a).isClosed,collar.inChart⟩

def MixedPhysicalSite.onObserverWindow (site : MixedPhysicalSite Key idx n M)
    (collar : MaterialPhaseCollar site.atlas site.window) : MixedPhysicalSite Key idx n M :=
  {site with window := collar.body
             closed := fun a ↦ (collar.compact a).isClosed
             inside := collar.inChart}

/-- The support of the native cutoff maps into the physical observation
body. The chosen collar contains that body in its interior. -/
theorem MixedPhysicalSite.observer_interior (site : MixedPhysicalSite Key idx n M)
    (collar : MaterialPhaseCollar site.atlas site.window)
    (atBody : ∀ a, site.atlas.observationBody a ⊆ site.window a) (a : idx) :
    site.obs a ⊆ CenteredGaussianMenu.sourceInterior (site.onObserverWindow collar) a := by
  intro z hz
  change z ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff a) (site.center a) site.scale) at hz
  have target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a)
    (site.center a) site.scale hz
  have physical : (site.chart a).symm z ∈ site.atlas.observationBody a := by
    rw [nativeOuterCutoff_tsupport] at hz
    exact ⟨site.center a + (site.scale:ℝ) • z,hz,rfl⟩
  let e := site.chart a
  let O := e.target ∩ e.symm ⁻¹' interior (collar.body a)
  have opened : IsOpen O := e.symm.continuousOn.isOpen_inter_preimage e.open_target isOpen_interior
  have mem : z ∈ O := ⟨target,collar.protects a (atBody a physical)⟩
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (opened.mem_nhds mem) ?_)
  intro y hy
  have openBody : e.symm y ∈ interior (collar.body a) := hy.2
  have inBody : e.symm y ∈ collar.body a := interior_subset openBody
  exact ⟨hy.1,inBody⟩

#print axioms MaterialPhaseCollar.observerGeometry
#print axioms MixedPhysicalSite.onObserverWindow
#print axioms MixedPhysicalSite.observer_interior

variable {q : ℕ} {S F J : Type*} [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)

/-- The native transition coefficients may differ. The primitive losses
are equal, so the parameter chosen by the real grid selector is equal. -/
theorem MixedPhysicalSite.observer_parameters
    (site : MixedPhysicalSite Key idx n M) (collar : MaterialPhaseCollar site.atlas site.window)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) :
    pricedGridParameters (κ:=Key) (q:=q) j dual basis site.atlas collar.observerGeometry r m rates cost =
    pricedGridParameters (κ:=Key) (q:=q) j dual basis site.atlas
      ⟨site.window,site.closed,site.inside⟩ r m rates cost := by
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=Key) (Atlas₁:=idx) (codim₁:=q) (Manifold₁:=M) j dual basis r m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    rfl

#print axioms MixedPhysicalSite.observer_parameters

/-- The physical tensor uses only the actual labels, phases, charts
and the three given weights. The chart cover and tensor entries agree. -/
theorem MixedPhysicalSite.observer_fourth_tensor
    (site : MixedPhysicalSite Key idx n M) (collar : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M) :
    mixedFourthZeroTensor ((site.onObserverWindow collar).withMaterialPhases phase wave) U V Z =
      mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z := rfl

/-- The selected mean, its normal readings and both prices use the
same fields and the same physical reference. -/
def CommonGridFourthNormalMeans.restoreObserver
    (cost : NativeGridSeedCosts) (site : MixedPhysicalSite Key idx n M)
    (collar : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (r m : ℕ) (U V Z : MixedPhysicalWeight Key n M)
    (paid : CommonGridFourthNormalMeans cost (site.onObserverWindow collar) phase wave r m U V Z) :
    CommonGridFourthNormalMeans cost site phase wave r m U V Z where
  count := paid.count
  means := paid.means
  movement := paid.movement
  reading := paid.reading
  strainError := paid.strainError

theorem CommonGridFourthNormalMeans.restoreObserver_field
    (cost : NativeGridSeedCosts) (site : MixedPhysicalSite Key idx n M)
    (collar : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (r m : ℕ) (U V Z : MixedPhysicalWeight Key n M)
    (paid : CommonGridFourthNormalMeans cost (site.onObserverWindow collar) phase wave r m U V Z) :
    let old := CommonGridFourthNormalMeans.restoreObserver cost site collar phase wave r m U V Z paid
    (finiteNormalMean Finset.univ old.means).field = (finiteNormalMean Finset.univ paid.means).field := rfl

#print axioms MixedPhysicalSite.observer_fourth_tensor
#print axioms CommonGridFourthNormalMeans.restoreObserver
#print axioms CommonGridFourthNormalMeans.restoreObserver_field

end CriticalEmbedding.Convergence
end
