import CriticalEmbedding.Feedback.SpatialOwnerStart
import CriticalEmbedding.Feedback.SpatialOwnerHarmonic
import CriticalEmbedding.Feedback.HistoryHermitePlacement
import CriticalEmbedding.Feedback.ActualTerminalDelayed

/-! Place a delayed ordinary history with the original folded rows.
The kernel and the affine register are fixed throughout. The full
first force belongs to the first edge even though its prefix vanishes.
Both physical sums remain in the same closed receiving body. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle
  GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal TensorProduct
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.PrimaryGaussianTransport Installation
  Correction.Phase1 Convergence Convergence.Smoothing Correction.IntegerCarriers SignedPencils.P04
  GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

variable {n dim visits ord q r : ℕ} {idx M Cut Test F : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  [Fintype Cut] [Fintype Test] [DecidableEq Test] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
  {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {yc : CriticalEmbedding.E n}

/-- Only the original registered first rows enter the inhomogeneous
representatives. The terminal error includes the whole unentered part
of the source, with no cancellation inferred from the support alone. -/
theorem registered_owner_grid_placement
    (site : MixedPhysicalSite Letter idx n M) (o : idx)
    (rim : MaterialPhaseCollar site.atlas site.window)
    {chart : NormalMeanChart S dim site.reference (site.chart o) site.σ}
    (room : MaterialHaarRoom law body chart yc)
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (tensor : chart.stress = j)
    (dual : Module.Basis Test ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis Test ℝ F)
    (m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (initial : NativeGridSeedCosts)
    (origin : idx → CriticalEmbedding.E n) (mesh : Pos) (unit : (mesh:ℝ) ≤ 1)
    (cell : Cut) (index : Fin n → ℤ) (d : Pos) (fits : (d:ℝ) ≤ mesh)
    (c : CriticalEmbedding.E n) (hc : c ∈ room.window)
    (met : S ≃L[ℝ] StrongDual ℝ S) (metric : chart.metric = fun _ ↦ met)
    {τ B I cG G₀ R₀ R_B F₀ E₀ : ℝ} (width : Pos) (fit : (width:ℝ) ≤ 2*τ)
    (paid : PurchasedNormalRowBounds chart met ord room.window τ B I)
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n)) (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (φ : Letter → M → ℝ) (wave : Letter → ℝ) (key : Letter)
    {W : MixedPhysicalWeight Letter n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases φ wave) W W W 0 Cut)
    (registered : φ key = (rim.affine site.center site.scale o ξ (-(ξ c))).phase)
    (period : wave key = (d:ℝ)^2) (k : ℤ) (hp : 0 < k)
    (u : Pos) (pulse : (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2)
    (χ : ℕ → CriticalEmbedding.E n → ℝ)
    (smooth : ∀ i, ContDiff ℝ ∞ (χ i)) (compact : ∀ i, HasCompactSupport (χ i))
    (held : ∀ i, tsupport (χ i) ⊆ room.window ∩ (site.chart o).target)
    (nested : ∀ i < visits+1, ∀ z ∈ tsupport (χ i), χ (i+1) z = 1)
    (receiver : Set M) (back : (site.chart o).symm '' tsupport (χ visits) ⊆ receiver)
    (seed : SchwartzMap (CriticalEmbedding.E n) ((chart.row c).ker →L[ℝ] ℂ))
    (balance pref : Fin (visits+1+1) → SchwartzMap (CriticalEmbedding.E n) ((chart.row c).ker →L[ℝ] ℂ))
    (start : balance 0 = pref 0)
    (A B₀ : Fin (visits+1) → SchwartzMap (CriticalEmbedding.E n) ℂ)
    (a b : Fin (visits+1) → SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n))) :
    let active := site.withMaterialPhases φ wave
    let windows : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let depth := nativeGridFeedbackDepth n r
    let N := quarticFeedbackSourceOrder m depth 0
    let K := initial.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let book := prepaidGridBook (κ:=Letter) («ι»:=idx) (q:=q) (M:=M) j dual basis m depth
      (fun i ↦ (rawRates i).buffered) K (nativeGridCountRate idx n)
    let par := pricedGridParameters (κ:=Letter) (q:=q) j dual basis site.atlas windows r m rawRates initial
    let grid := G.origin cell
    let ob := site.chart o
    let label := Finsupp.single key k
    let waves := W.carriers (active.phase o) (active.wavelength o)
    let f := G.ownerMask cell o
    let pair := quarticFoldedSourceRows j waves waves waves ob ob label 0 f
    let actual := materialIntegerPhase label (active.phase o) (active.wavelength o)
    let Ω := room.window ∩ ob.target
    let ref := site.reference ∘ (ob.symm : CriticalEmbedding.E n → M)
    let str := fun _ : CriticalEmbedding.E n ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let cov := fun i ↦ ordinaryReturnCovectors c u β actual (A i) (B₀ i) (a i) (b i)
    let first := fun (g : CriticalEmbedding.E n → StrongDual ℝ S) (i : Fin (visits+1)) ↦
      if i = 0 then g else 0
    let row := fun z v ↦ (pair.1 z v : ℂ)+Complex.I*(pair.2 z v : ℂ)
    let x := fun y : CriticalEmbedding.E n ↦ c+(u:ℝ) • y
    let proj := fun z ↦ metricKernelProjection (chart.metric z) (chart.row z)
    let hom := fun (i : Fin (visits+1)) z l ↦
      (homogeneousStress chart.stress ref (fun y ↦ χ i.val y • (cov i y).1) z l : ℂ)+
        Complex.I*(homogeneousStress chart.stress ref (fun y ↦ χ i.val y • (cov i y).2) z l : ℂ)
    let last := registeredDelayedRemainder seed balance pref (Fin.last (visits+1))
    PhysicalSourceRowGeometry chart.stress site.slope
      (site.G ∘ (ob.symm : CriticalEmbedding.E n → M))
      chart.frame str Ω Ω width 1 ord cG G₀ R₀ R_B F₀ E₀ →
    (G.partition cell : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh grid index →
    tsupport (G.partition cell) ⊆ rim.body o →
    (∀ z ∈ site.obs grid, active.observedVelocityWindow W grid N d (book.2 0) (par.β+par.η) 0 z) →
    (∀ z ∈ tsupport f, χ 0 z = 1) →
    (∀ y (v : (chart.row c).ker), seed y v = row (x y) (proj (x y) v.val)/2) →
    (∀ i y (v : (chart.row c).ker), hom i (x y) (proj (x y) v.val) =
      actual (x y)*(balance i.castSucc y v+(pref i.succ y v-pref i.castSucc y v)-balance i.succ y v)) →
    ∃ U V : Fin (visits+1) → M → CriticalEmbedding.E (criticalDim n),
      (∀ i, RegisteredSlotRepresentatives chart.stress (chart.metric c) site.σ ref chart.frame str ob Ω
        (χ i.val) (cov i) actual (first pair.1 i) (first pair.2 i) (U i) (V i)) ∧
      tsupport (∑ i, U i) ∪ tsupport (∑ i, V i) ⊆ receiver ∧
      ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ (∑ i, U i) ∧
      ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ (∑ i, V i) ∧
      ∀ z ∈ Ω, ∀ p t : CriticalEmbedding.E n,
        let v := chart.stress.symm (symmetricSquareProduct (CriticalEmbedding.E n) p t)
        let strain := fun g ↦ quarticPacketComponent ob p t
          (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference g) z
        ∀ l : (chart.row c).ker, proj z l.val = proj z v →
          (strain (∑ i, U i) : ℂ)+Complex.I*(strain (∑ i, V i) : ℂ)-actual z*row z v =
            -(2*(actual z*last ((u:ℝ)⁻¹ • (z-c)) l)) := by
  intro active windows depth N K book par grid ob label waves f pair actual Ω ref str cov first
    row x proj hom last geo mask physical measured plateau source links
  have openΩ : IsOpen Ω := room.openWindow.inter ob.open_target
  have sub : Ω ⊆ room.window := inter_subset_left
  have reference := reference_hermite_geometry site o chart met room.window Ω openΩ sub room.inDomain
    paid width fit geo
  obtain ⟨_,_,_,dead,_,both⟩ := RegisteredGridSpectrum.owner_start_at_placement (q:=q)
    j site φ wave G dual basis rim r m rawRates initial origin mesh unit cell index o label d fits
    mask physical measured
  have off (z : CriticalEmbedding.E n) (_ : z ∈ Ω) (out : z ∉ tsupport (χ 0)) :
      pair.1 z = 0 ∧ pair.2 z = 0 := by
    have absent : z ∉ tsupport f := fun hz ↦
      one_ne_zero ((plateau z hz).symm.trans (image_eq_zero_of_notMem_tsupport out))
    exact ⟨(dead z absent).1.eq_of_nhds,(dead z absent).2.eq_of_nhds⟩
  have phase : ContDiffOn ℝ ∞ actual Ω :=
    (owner_harmonic_on_gates site rim φ wave o key ξ c d registered period k hp u pulse
      0 (show ‖ξ‖ ≤ ‖ξ‖ from le_rfl)).1.mono inter_subset_right
  have same (z : CriticalEmbedding.E n) (_ : z ∈ Ω) : chart.metric z = chart.metric c := by
    rw [metric]
  have atlas : ob ∈ maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have nonzero : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  obtain ⟨U,V,_,_,_,_,reps,supportU,supportV,smoothU,smoothV,read⟩ :=
    room.registered_actual_delayed_terminal_placement c hc u β atlas site.smooth nonzero
      χ smooth compact held nested seed balance pref start A B₀ a b actual pair.1 pair.2
      same reference phase (both Ω).1.smooth (both Ω).2.smooth off source links
  exact ⟨U,V,reps,union_subset (supportU.trans back) (supportV.trans back),smoothU,smoothV,read⟩

#print axioms registered_owner_grid_placement
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
