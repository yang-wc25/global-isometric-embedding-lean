import CriticalEmbedding.Convergence.PhysicalMaterialWordGeometry
import CriticalEmbedding.Convergence.PhysicalGridCutoffJets
import CriticalEmbedding.Convergence.PhysicalReturnedVelocityTables

/-!
# Source windows of the actual gridded material mask

In source coordinates the mask body is the chart image of the closed
support of the product of the original partition entry and the scaled
cardinal cube. The mixed word uses this very set for both of its sampled
and outer sets. Only its symbol and its smoothness require an open
neighborhood. All payments for an earlier velocity use points of the
original atlas observation set.
-/

noncomputable section
open Set Function Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
variable {κ «ι» J M S F : Type*} {n q : ℕ}
  [Fintype «ι»] [DecidableEq «ι»] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M] [T2Space M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Pos" => {r : ℝ // 0 < r}
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Word" => MixedIntegerWord κ «ι» S F n q
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000

section Support
variable (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : {r : ℝ // 0 < r}) (i : «ι») (m : Fin n → ℤ)
local notation "e" => L.chart i
local notation "mask" => physicalGridMask L.atlas L.center L.scale o b i m
local notation "K" => physicalGridSourceBody L.atlas L.center L.scale o b i m
local notation "extmask" => nativeGridMaskExtension L.atlas L.center L.scale o b i m

/-- In both directions the source chart retains precisely the physical
support. Consequently membership of a physical point in this outer set
is a test of the actual cutoff's closed support. -/
theorem physicalGridSourceBody_inverse_image : (e).symm '' K = tsupport mask := by
  have src := (physicalGridMask_tsupport L.atlas L.center L.scale o b i m).trans (L.atlas.subordinate i)
  ext x
  constructor
  · rintro ⟨y,⟨x',hx',rfl⟩,rfl⟩
    simpa only [(e).left_inv (src hx')] using hx'
  · intro hx
    exact ⟨e x,⟨x,hx,rfl⟩,(e).left_inv (src hx)⟩

/-- The global smooth extension has exactly the physical source body as
its topological support, even at boundary points where its value vanishes. -/
theorem physicalGridMaskExtension_tsupport : tsupport extmask = K := by
  have known := nativeGridMaskExtension_spec L.atlas L.center L.scale o b i m L.smallScale
  apply le_antisymm known.1
  rintro _ ⟨x,hx,rfl⟩
  by_contra out
  have src : x ∈ (e).source := L.atlas.subordinate i
    (physicalGridMask_tsupport L.atlas L.center L.scale o b i m hx)
  have cont := (e).continuousAt src
  have dead := (notMem_tsupport_iff_eventuallyEq.mp out).comp_tendsto cont
  have value := (known.2.2 (e x) ((e).map_source src)).comp_tendsto cont
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [dead,value,(e).open_source.mem_nhds src] with z zero eq hit
  change extmask (e z) = 0 at zero
  change extmask (e z) = mask ((e).symm (e z)) at eq
  change mask z = 0
  rw [(e).left_inv hit] at eq
  exact eq.symm.trans zero

/-- Every order of the source germ agrees with the actual manifold
mask in the native chart. Outside the compact body the full jet of its
smooth extension vanishes, including outside the chart target. -/
theorem physicalGridMaskExtension_all_jets :
    (∀ x ∈ (e).target, ∀ k, iteratedFDeriv ℝ k extmask x =
      iteratedFDeriv ℝ k (mask ∘ ((e).symm : X → M)) x) ∧
    (∀ x ∉ K, extmask =ᶠ[𝓝 x] (fun _ : X ↦ (0:ℝ)) ∧
      ∀ k, iteratedFDeriv ℝ k extmask x = 0) := by
  have smooth := nativeGridMaskExtension_spec L.atlas L.center L.scale o b i m L.smallScale
  refine ⟨fun x hx k ↦ ((smooth.2.2 x hx).iteratedFDeriv ℝ k).eq_of_nhds,?_⟩
  intro x hx
  have out : x ∉ tsupport extmask := fun h ↦ hx (smooth.1 h)
  have eq : extmask =ᶠ[𝓝 x] (fun _ : X ↦ (0:ℝ)) := notMem_tsupport_iff_eventuallyEq.mp out
  refine ⟨eq,fun k ↦ ?_⟩
  rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
  cases k with
  | zero => apply norm_eq_zero.mp; simp only [norm_iteratedFDeriv_zero,norm_zero]
  | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0:ℝ),Pi.zero_apply]

/-- On a genuine source chart the original pulled-back mask vanishes in
a neighborhood of every point outside the observation body. -/
theorem physicalGridMask_native_germ_off {x : X} (chart : x ∈ (e).target) (outside : x ∉ K) :
    (mask ∘ ((e).symm : X → M)) =ᶠ[𝓝 x] (fun _ : X ↦ (0:ℝ)) :=
  ((nativeGridMaskExtension_spec L.atlas L.center L.scale o b i m L.smallScale).2.2 x chart).symm.trans
    ((physicalGridMaskExtension_all_jets L o b i m).2 x outside).1

end Support

section Geometry
variable [DecidableEq κ] [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {L : MixedPhysicalSite κ «ι» n M} {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {i : «ι»}
variable (P : MaterialWordPatch L j i F q) (o : «ι» → E n) (b : {r : ℝ // 0 < r}) (m : Fin n → ℤ)
local notation "K" => physicalGridSourceBody L.atlas L.center L.scale o b i m
local notation "mask" => physicalGridMask L.atlas L.center L.scale o b i m
local notation "readMask" => (mask ∘ ((L.chart i).symm : X → M))

/-- Keep the given carrier geometry and kernel choice, and use the
closed support of the actual native lattice mask for both word sets. -/
def MaterialWordPatch.atGridMask : MaterialWordPatch L j i F q :=
  {P with samples := K,body := K}

/-- The sampled geometry and the raw minor and columns may be supplied
on any observed set containing K. The finite geometric prices restrict
to K. The enlarged source domain only carries regularity and ranks. -/
theorem MaterialWordPatch.measured_atGridMask
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (R : MixedInverseRates)
    (N : ℕ) (label : Row) (Z : Set X) (included : K ⊆ Z) (window : K ⊆ P.domain)
    (openO : IsOpen P.domain) (inKernel : K ⊆ P.kernel.domain)
    (hd : 0 < P.determinant) (unit : P.determinant ≤ 1)
    (phase : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (L.phase i l) P.domain)
    (first : ∀ x ∈ Z, ∀ l ∈ label.support, ‖fderiv ℝ (L.phase i l) x‖ ≤ R.phase) :
    let w := L.amplitude^P.exponent
    let ell := Real.sqrt w
    (∀ l ∈ label.support, w ≤ L.wavelength i l) →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, ∀ l ∈ label.support,
      ell^k*‖iteratedFDeriv ℝ (k+1) (L.phase i l) x‖ ≤ (R.phaseJet:ℝ)*P.determinant) →
    PhysicalSourceRowGeometry j L.slope (L.G ∘ ((L.chart i).symm : X → M)) P.frame P.strength P.domain Z
      ell (P.determinant/2) N R.immersion R.position (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength →
    (∀ x ∈ K, P.determinant ≤ (P.cell label P.domain).kernelDet j β u w x) →
    (∀ x ∈ K, ∀ l, ‖P.kernel.inclusion x (u l)‖ ≤ R.kernel) →
    (P.atGridMask o b m).Measured β u R N label := by
  intro w ell fast jets geo det cols
  have observed := physicalGridSourceBody_spec L.atlas L.center L.scale o b i m L.smallScale
  refine ⟨openO,window,observed.1,Subset.rfl,hd,unit,observed.2.2,inKernel,phase,
    fun x hx ↦ first x (included hx),fast,fun k one hk x hx ↦ jets k one hk x (included hx),?_,det,cols⟩
  exact {geo with
    gram := fun x hx ↦ geo.gram x (included hx)
    position := fun k hk x hx ↦ geo.position k hk x (included hx)
    rows := fun k one hk x hx ↦ geo.rows k one hk x (included hx)
    inverse := fun x hx ↦ geo.inverse x (included hx)
    frameJets := fun k hk x hx ↦ geo.frameJets k hk x (included hx)}

/-- This is exactly the one-point output of the returned velocity
construction, including its true chart target and the sum of its
individual full dual prices. -/
def MixedPhysicalSite.observedVelocityWindow (L : Site) (W : Weight) (i : «ι») (N : ℕ) (ell : Pos)
    (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) (z : X) : Prop :=
  ∃ O : Set X, ∃ fees : Option (Fin W.weight.count) → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart i).target ∧
    FullVelocityJetTable (WeightCarrierTable.integer W.weight W.label (L.phase i) (L.wavelength i))
      (L.chart i) N ell O {z} fees ∧ rate.Pays L.amplitude L.δ τ prior (∑ a,fees a)

/-- The cutoff coefficient depends on the fixed atlas and derivative
order. The native scale, the current site, the lattice and the realized
integer labels are read only after it is fixed. -/
def carrierObservationCutoffPrice (A : BufferedScalarAtlas «ι» n M) (N : ℕ) : ℝ≥0 :=
  (exists_physicalGridMask_prices A N).choose

/-- The actually purchased fixed cutoff price gives the cutoff table
on any solving domain, at every point of K, for either carrier band
which fits the mesh. No derivatives are charged outside K. -/
theorem carrierObservationCutoffPrice_spec (L : Site) (N : ℕ) (o : «ι» → X) (b : Pos) (small : (b:ℝ) ≤ 1)
    (i : «ι») (m : Fin n → ℤ) (ell : Pos) (fit : (ell:ℝ) ≤ b) (O : Set X)
    (op : IsOpen O) (inside : O ⊆ (L.chart i).target) (z : X)
    (inO : z ∈ O) (hz : z ∈ physicalGridSourceBody L.atlas L.center L.scale o b i m) (τ : ℝ) :
    let C := carrierObservationCutoffPrice L.atlas N
    ForcingJet N ell O {z} ((physicalGridMask L.atlas L.center L.scale o b i m) ∘ ((L.chart i).symm : X → M)) C ∧
      (ForcingSeedRate.fixed C).Pays L.amplitude L.δ τ 0 C := by
  intro C
  have measured := physicalGridSourceBody_spec L.atlas L.center L.scale o b i m L.smallScale
  have price := (exists_physicalGridMask_prices L.atlas N).choose_spec L.center L.scale L.smallScale o b small
    ell i m O {z} op inside (Set.singleton_subset_iff.mpr inO) (Set.singleton_subset_iff.mpr (measured.2.1 hz))
  exact ⟨by simpa only [C, carrierObservationCutoffPrice, max_eq_left ((div_le_one b.property).mpr fit), one_pow, one_mul] using price,
    ForcingSeedRate.fixed_pays C.property le_rfl⟩

/-- Combine the three genuine earlier observations and the native grid
cutoff at a single sample of an already chosen word domain. Different
velocity slots may use different neighborhoods of the point. -/
theorem MixedIntegerWord.observedGridPointTable («D» : Word) (L : Site) (o : «ι» → X) (b : Pos)
    (m : Fin n → ℤ) (N : ℕ) (small : (b:ℝ) ≤ 1) (fit : Real.sqrt (L.amplitude^«D».exponent) ≤ b)
    (op : IsOpen «D».domain) (inside : «D».domain ⊆ (L.chart «D».source).target)
    (z : X) (inO : z ∈ «D».domain) (hz : z ∈ physicalGridSourceBody L.atlas L.center L.scale o b «D».source m)
    (U V W : Weight) (stage : Fin 3) (primary second third : ForcingSeedRate) (τ : ℝ) :
    let i := «D».source
    let cut := ForcingSeedRate.fixed (carrierObservationCutoffPrice L.atlas N)
    let nativeMask := physicalGridMask L.atlas L.center L.scale o b i m ∘ ((L.chart i).symm : X → M)
    let ell : Pos := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    L.observedVelocityWindow U i N ell primary τ 0 z →
    (1 ≤ stage.val → L.observedVelocityWindow V i N ell second τ 1 z) →
    (2 ≤ stage.val → L.observedVelocityWindow W i N ell third τ 2 z) →
    Nonempty (MixedCellPointTables «D» L U V W stage N nativeMask cut primary second third τ z) := by
  intro i cut nativeMask ell first mv mw
  have cost := carrierObservationCutoffPrice_spec L N o b small i m ell fit «D».domain op inside z inO hz τ
  have supply (Z : Weight) (a : ℕ) (price : ForcingSeedRate)
      (paid : L.observedVelocityWindow Z i N ell price τ a z) :
      ∃ T : Set X, ∃ fees : Option (Fin Z.weight.count) → ℝ, IsOpen T ∧ z ∈ T ∧
        (True → FullVelocityJetTable (WeightCarrierTable.integer Z.weight Z.label (L.phase i) (L.wavelength i))
          (L.chart i) N ell T {z} fees ∧ price.Pays L.amplitude L.δ τ a (∑ l,fees l)) := by
    obtain ⟨T,fees,opT,hit,_,table,charge⟩ := paid
    exact ⟨T,fees,opT,hit,fun _ ↦ ⟨table,charge⟩⟩
  exact nonempty_mixedCellPointTables_of_windows «D» L U V W stage N nativeMask cut primary second third τ z «D».domain op
    inO Subset.rfl (carrierObservationCutoffPrice L.atlas N) cost.1 cost.2
    (supply _ _ _ first) (fun h ↦ supply _ _ _ (mv h))
    (fun h ↦ supply _ _ _ (mw h))

/-- Use the same native support for the point tables, chart support and
source mask. The earlier nonzero-mode velocity tables and the primary
table are requested only on the original atlas observation set. -/
theorem MaterialWordPatch.exists_observedGridWord
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (R : MixedInverseRates)
    (N : ℕ) (label : Row) (material : (P.atGridMask o b m).Measured β u R N label)
    (mass : (∑ l ∈ label.support, |(label l:ℝ)|) ≤ 4) (small : (b:ℝ) ≤ 1)
    (fits : Real.sqrt (L.amplitude^P.exponent) ≤ b) :
    let cut := ForcingSeedRate.fixed (carrierObservationCutoffPrice L.atlas N)
    let ell : Pos := ⟨Real.sqrt (L.amplitude^P.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    ∃ (O : Set X) (δ : ℝ), IsOpen O ∧ K ⊆ O ∧ O ⊆ P.domain ∧ 0 < δ ∧ thickening δ K ⊆ O ∧
      let «D» := (P.atGridMask o b m).cell label O
      «D».samples = K ∧ «D».outerBody = K ∧ O ∩ tsupport readMask ⊆ K ∧
      R.buffered.words j β u ({«D».blank with seed := 1} : Word) (L.chart i) L.G L.slope L.amplitude N ∧
      ∀ (U V W : Weight) (stage : Fin 3) (primary second third : ForcingSeedRate) (τ : ℝ), 0 ≤ τ →
        (∀ z ∈ L.obs i, L.observedVelocityWindow U i N ell primary τ 0 z) →
        (1 ≤ stage.val → ∀ z ∈ L.obs i, L.observedVelocityWindow V i N ell second τ 1 z) →
        (2 ≤ stage.val → ∀ z ∈ L.obs i, L.observedVelocityWindow W i N ell third τ 2 z) →
        (∀ z ∈ K, Nonempty (MixedCellPointTables «D» L U V W stage N readMask cut primary second third τ z)) ∧
        let actual := «D».prepaidMaterialCell j L U V W stage readMask N cut primary second third τ
        R.buffered.words j β u actual (L.chart i) L.G L.slope L.amplitude N ∧
          (L.chart i).symm '' actual.body ⊆ tsupport mask := by
  intro cut ell
  obtain ⟨O,δ,op,inO,sub,hd,pad,blank⟩ := material.unitBlank mass
  refine ⟨O,δ,op,inO,sub,hd,pad,?_⟩
  intro «D»
  have trueBody := physicalGridSourceBody_spec L.atlas L.center L.scale o b i m L.smallScale
  have chart : O ⊆ (L.chart i).target := blank.inChart
  have support := physicalGrid_mask_samples L.atlas L.center L.scale o b i m L.smallScale chart
  refine ⟨rfl,rfl,support.1,blank,?_⟩
  intro U V W stage primary second third τ hτ first mv mw
  have mk (z : X) (hz : z ∈ K) : Nonempty (MixedCellPointTables «D» L U V W stage N readMask cut primary second third τ z) :=
    «D».observedGridPointTable L o b m N small fits op chart z (inO hz) hz U V W stage primary second third τ
      (first z (trueBody.2.1 hz)) (fun h ↦ mv h z (trueBody.2.1 hz)) (fun h ↦ mw h z (trueBody.2.1 hz))
  have nonneg := (Real.rpow_pos_of_pos L.positive P.exponent).le
  have width : L.amplitude^P.exponent ≤ 1 := by
    have hs : Real.sqrt (L.amplitude^P.exponent) ≤ 1 := fits.trans small
    calc
      _ = (Real.sqrt (L.amplitude^P.exponent))^2 := (Real.sq_sqrt nonneg).symm
      _ ≤ (1:ℝ)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      _ = 1 := one_pow 2
  refine ⟨mk,?_⟩
  intro actual
  have raw := «D».prepaid_geometry_on_mask j β u L R.buffered U V W stage N readMask cut primary second third τ hτ
    blank support.2.2 width (fun _ hz ↦ trueBody.2.1 hz.1) (fun z hz _ ↦ (mk z hz).some)
  have subset : actual.body ⊆ K := mixedWordBody_subset actual.forcing raw.compact.isClosed raw.input.2.2.1
  refine ⟨raw,?_⟩
  rw [← physicalGridSourceBody_inverse_image L o b i m]
  exact Set.image_mono subset

end Geometry

section EntireGrid
variable [DecidableEq κ] [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : {r : ℝ // 0 < r})
  (box : Finset (Fin n → ℤ))
  (enough : ∀ i x, x ∈ tsupport (L.atlas.part i) →
    gridCardinalStencil (nativeChart (L.chart i) (o i) b x) ⊆ box)
local notation "I" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
local notation "partΠ" => physicalGridPartition L.atlas L.center L.scale o b box enough
local notation "origin" => (fun c : I ↦ c.val.1)
local notation "body" => (fun c : I ↦ physicalGridSourceBody L.atlas L.center L.scale o b (origin c) c.val.2)

/-- In this open grid neighborhood the already installed lower weight
can invoke its return-to-source theorem. This use of a larger window
only establishes its signed alphabet; no analytic derivative price is
ever requested on the larger neighborhood. -/
def nativeGridPaletteWindow (L : Site) (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ) : Set X :=
  (L.chart i).target ∩ (L.chart i).symm ⁻¹' nativeGridWindow (L.chart i) (L.chart i).source (o i) b m

theorem nativeGridPaletteWindow_spec (i : «ι») (m : Fin n → ℤ) :
    let O := nativeGridPaletteWindow L o b i m
    IsOpen O ∧ O ⊆ (L.chart i).target ∧ physicalGridSourceBody L.atlas L.center L.scale o b i m ⊆ O := by
  intro O
  have window := isOpen_nativeGridWindow (L.chart i) (L.chart i).open_source Subset.rfl (o i) b m
  refine ⟨(L.chart i).symm.continuousOn.isOpen_inter_preimage (L.chart i).open_target window,Set.inter_subset_left,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hit := physicalGridMask_window L.atlas L.center L.scale o b i m hx
  refine ⟨(L.chart i).map_source hit.1,?_⟩
  change (L.chart i).symm ((L.chart i) x) ∈ nativeGridWindow (L.chart i) (L.chart i).source (o i) b m
  rwa [(L.chart i).left_inv hit.1]

local notation "search" => (fun c : I ↦ nativeGridPaletteWindow L o b (origin c) c.val.2)

/-- Construct the finite Fourier grid with the actual partition and the
compact mask body as its precise search-forcing window. Previous signed
ancestry is proved on an open grid window and then restricted. Thus the
window need not be open in order to produce the final grid. A solve
domain is elected for each selected label, and its actual geometric
blank and observation membership are retained at every grid index. -/
theorem exists_materialCarrier_observation_grid (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (R : MixedInverseRates) (N : ℕ)
    (U V W : Weight) (stage : Fin 3) (P : MixedPrimaryCover L U)
    (priorV : 1 ≤ stage.val → L.uses V (L.forcing U U U 0))
    (priorW : 2 ≤ stage.val → L.uses W (L.forcing U V U 1))
    (patch : ∀ c : I, Row → MaterialWordPatch L j (origin c) F q) :
    let atlas := fun c : I ↦ fourierCellPrimaryPalette L U P (origin c) (search c)
    let selected := fun c : I ↦ selectedReturnWordSet (atlas c) (stage.val+2) (body c) (L.forcing U V W stage (origin c))
    let p := fun (c : I) (l : Row) ↦ (patch c l).atGridMask o b c.val.2
    (∀ c l, l ∈ selected c → (p c l).Measured β u R N l) →
    ∃ grid : MixedFourierCells (Cut := I) (S := S) (F := F) (q := q) L U V W stage,
      grid.origin = origin ∧ grid.palette = atlas ∧ grid.window = body ∧ grid.partition = partΠ ∧
      (∀ x, (grid.partition.fintsupport x).card ≤ Fintype.card «ι»*2^n) ∧
      ∀ a : Fin (Fintype.card (MixedGridEntries selected)),
        let c := mixedGridCell selected a
        let «D» := mixedGridWord L selected grid.origin grid.geometry a
        let ψ := grid.partition c ∘ ((L.chart «D».source).symm : X → M)
        «D».source = origin c ∧ «D».exponent = (patch c (mixedGridLabel selected a)).exponent ∧
          «D».determinant = (patch c (mixedGridLabel selected a)).determinant/2 ∧
          «D».samples = body c ∧ «D».outerBody = body c ∧ «D».samples ⊆ L.obs «D».source ∧
          «D».domain ∩ tsupport ψ ⊆ «D».outerBody ∧
          (L.chart «D».source).symm '' «D».outerBody = tsupport (grid.partition c) ∧
          (∃ δ : ℝ, 0 < δ ∧ thickening δ «D».outerBody ⊆ «D».domain) ∧
          R.buffered.words j β u ({«D».blank with seed := 1} : Word) (L.chart «D».source) L.G L.slope L.amplitude N := by
  classical
  intro atlas selected p material
  obtain ⟨domains,pad,guard,unit⟩ :=
    exists_materialGrid_unitBlanks L j β u R N origin atlas body U V W stage p material
      (fun _ _ _ ↦ Subset.rfl)
  let geo := fun c l ↦ (p c l).cell l (domains c l)
  have keep (c : I) := nativeGridPaletteWindow_spec L o b (origin c) c.val.2
  have cover (c : I) (x : M) (hx : partΠ c x ≠ 0) :
      x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ body c := by
    have alive : x ∈ tsupport (physicalGridMask L.atlas L.center L.scale o b (origin c) c.val.2) :=
      subset_tsupport _ hx
    exact ⟨L.atlas.subordinate (origin c)
      (physicalGridMask_tsupport L.atlas L.center L.scale o b (origin c) c.val.2 alive),⟨x,alive,rfl⟩⟩
  let probe := MixedFourierCells.of_previous (S := S) (F := F) (q := q) L U V W stage P origin search
    (fun c ↦ (keep c).1) (fun c ↦ (keep c).2.1) partΠ (fun c l ↦ (p c l).cell l (search c))
    priorV priorW (fun c x hx ↦ ⟨(cover c x hx).1,(keep c).2.2 (cover c x hx).2⟩) (fun _ _ _ ↦ Subset.rfl)
  let grid : MixedFourierCells (Cut := I) (S := S) (F := F) (q := q) L U V W stage :=
    ⟨origin,atlas,body,partΠ,geo,fun c x hx ↦ probe.primary c x ((keep c).2.2 hx),
      fun h c x hx ↦ probe.second h c x ((keep c).2.2 hx),fun h c x hx ↦ probe.third h c x ((keep c).2.2 hx),
      cover,fun c l hl ↦ (guard c l hl).2.2⟩
  have πspec := physicalGridPartition_spec L.atlas L.center L.scale o b box enough
  refine ⟨grid,rfl,rfl,rfl,rfl,πspec.2.2.1,?_⟩
  intro a c «D» ψ
  let l := mixedGridLabel selected a
  have chosen : l ∈ selected c := (mixedGridIndex selected a).2.property
  have observed := physicalGridSourceBody_spec L.atlas L.center L.scale o b (origin c) c.val.2 L.smallScale
  have raw : R.buffered.words j β u ({«D».blank with seed := 1} : Word) (L.chart «D».source) L.G L.slope L.amplitude N := unit a
  have carry := physicalGrid_mask_samples L.atlas L.center L.scale o b (origin c) c.val.2 L.smallScale
    (Ω := «D».domain) raw.inChart
  exact ⟨rfl,rfl,rfl,rfl,rfl,observed.2.1,carry.1,physicalGridSourceBody_inverse_image L o b (origin c) c.val.2,
    ⟨pad c l,(guard c l chosen).1,(guard c l chosen).2.1⟩,raw⟩

end EntireGrid
end CriticalEmbedding.Convergence
end
