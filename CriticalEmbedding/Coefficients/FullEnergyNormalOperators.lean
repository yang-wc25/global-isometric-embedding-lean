import CriticalEmbedding.Coefficients.FullEnergyCarrierAugmentation
import CriticalEmbedding.Coefficients.RetainedEnergyGeneratorCover
import CriticalEmbedding.Coefficients.RealizedRoomReadings
import CriticalEmbedding.Coefficients.OriginalRectangleThom
import CriticalEmbedding.Coefficients.NestedNormalFlagFiltration
import CriticalEmbedding.Coefficients.CostalkFlagProducts

/-! Signed normal chains on the original retained energy rectangles.
The chart at each vertex reads the primitive on the actual lifted
sheet over that vertex throughout the rectangle. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 48000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.RealizedRoomReadings

open CategoryTheory CategoryTheory.Limits Set Filter Function
open FlagStarRows.ClosedIncidence LocalRelativeHomology SingularChainComparison
open NormalSlicePatches ResidualHomologyPatch NormalHomologyCostalk DiscriminantCostalkTransport
open CostalkMapGerms ResidualSliceCostalk
open scoped Classical Topology

variable {P Y B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace B]
  {F : P → Y} {a : P} {O : Set P}
  (H : ResidualCoordinates F a O) (U : Set P)
  (good : ∀ p ∈ H.chart.source, p ∈ U ↔ (H.chart p).2 ≠ 0)
  (e : OpenPartialHomeomorph P B) (W : Set B) (i : RadiusPair H)

/-- A homology class with a prescribed residual reading has the same
value under the additive equivalence of the full normal patch. -/
private theorem fullIso_of_read (k : ℕ)
    (x : (integral k).obj (originalPair H U i.s i.r))
    {y : (integral k).obj (normalPair Y)}
    (h : (integral k).map (ResidualHomologyPatch.read H U good i.s i.r) x = y) :
    NormalOrientationClass.underlyingGroup
      (fullIso H U good i.s i.r i.hs i.hr i.box k) x = y := by
  exact (congrArg (fun f : (integral k).obj (originalPair H U i.s i.r) ⟶
      (integral k).obj (normalPair Y) => f x)
    (ResidualHomologyPatch.fullIso_hom H U good i.s i.r i.hs i.hr i.box k)).trans h

#print axioms fullIso_of_read

/-- The value of a costalk on a realized rectangle can be read by pulling
its ambient germ back to the normal chart. Both readings use the same
normal-disk isomorphism, including its sign. -/
private theorem rectangle_numeric
    (src : (NormalHomologyCostalk.neighborhood H i).val ⊆ e.source)
    (kept : MapsTo e (NormalHomologyCostalk.neighborhood H i).val W)
    (q : W) (hq : q ∈ realized e W (NormalHomologyCostalk.neighborhood H i).val)
    (ambient : Set B) (physical : Germ U ambient (e.symm q.val) q.val)
    (acts : physical.f = e)
    (agrees : ∀ p ∈ (NormalHomologyCostalk.neighborhood H i).val,
      ∀ _ : e p ∈ W, e p ∈ ambient ↔ p ∈ U)
    (loss : q.val ∉ ambient) (op : IsOpen W) (k : ℕ) (bij : Bijective (physical.push k))
    (number : (integral k).obj (normalPair Y) ≃+ ℤ)
    (v : costalk (Subtype.val ⁻¹' ambient) q k) :
    let G : Set W := Subtype.val ⁻¹' ambient
    let box := rectangleIso H U e W G i src kept agrees
    let disk := fullIso H U good i.s i.r i.hs i.hr i.box k
    let L := NormalOrientationClass.underlyingGroup ((integral k).mapIso box.symm ≪≫ disk)
    let near := near_rectangle H U good e W G i kept agrees q hq loss
    let atZero := zeroPoint H U good e W G i kept agrees q hq loss
    let E := AddEquiv.ofBijective (physical.push k) bij
    (L.trans number) (v.val ⟨_,near⟩) =
      ((trivialization H U good atZero k).trans number)
        (E.symm ((retainedInclusion W ambient q).push k v)) := by
  intro G box disk L near atZero E
  let back := inward H U good e W G i kept agrees q hq loss
  let T := trivialization H U good atZero k
  have invertible := inward_bijective H U good e W i kept q hq ambient physical acts
    agrees loss op k bij
  have eval₀ : L.symm (T (back.push k v)) = v.val ⟨_,near⟩ :=
    evaluationIso_apply H U good e W G i src kept agrees q hq loss k invertible v
  have maps : E (back.push k v) = (retainedInclusion W ambient q).push k v :=
    to_ambient H U good e W i kept q hq ambient physical acts agrees loss k v
  have recover := (congrArg L eval₀.symm).trans (L.apply_symm_apply _)
  have inverse := (E.symm_apply_apply (back.push k v)).symm.trans (congrArg E.symm maps)
  exact congrArg number (recover.trans (congrArg T inverse))

#print axioms rectangle_numeric
end CriticalEmbedding.Coefficients.RealizedRoomReadings

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Set Function Filter Manifold Module
open scoped Topology Classical ContDiff
open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

private def normalRoomRestriction {X : Type*} (W U : Set X) : Set ↥W :=
  (Subtype.val : ↥W → X) ⁻¹' U

-- The coordinate isomorphisms identify a vertex class by its signed reading.
private theorem normalVertexByReading {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (place₀ : A ≃+ B) (disk₀ : A ≃+ C) (number : C ≃+ ℤ)
    (x : A) (u v : B) (j : ℤ)
    (placed : u = place₀ x) (read₀ : disk₀ x = j • (number.symm 1))
    (signed : j = number (disk₀ (place₀.symm v))) : u = v := by
  apply place₀.symm.injective
  apply disk₀.injective
  apply number.injective
  rw [placed,place₀.symm_apply_apply,read₀,map_zsmul,AddEquiv.apply_symm_apply,zsmul_eq_mul,mul_one]
  exact signed

section RoomCoordinates
open CategoryTheory IntegralOrientationCover NormalHomologyCostalk
open NormalSlicePatches ResidualHomologyPatch FlagStarRows.ClosedIncidence

-- Transport the chosen generator in the abstract atlas fiber. Its
-- orientation subgroup is fixed only when the room is instantiated.
private abbrev normalPullbackPrimitive {B X I : Type*}
    [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type*} [gL : ∀ x, AddCommGroup (L x)]
    (T : Atlas (ι := I) L) (p : B → X) (w : Atlas.PullbackTotal T p) : L (p w.val.1) :=
  Eq.ndrec (motive := L) (T.primitive w.val.2).val w.property.symm

-- Restrict the actual cover chart to the lifted room.
private def normalSheetOn {X B I : Type} [TopologicalSpace X] [TopologicalSpace B]
    {L : B → Type} [∀ t,AddCommGroup (L t)] (T : Atlas (ι := I) L) (e : X ≃ₜ T.Total)
    (p : X → B) (project : ∀ x,T.proj (e x)=p x) (j : I) (A : Set X)
    (inside : ∀ w : A,p w.val∈T.domain j) : C(A,Sheet) := by
  let tr := T.core.localTriv j
  have cont : Continuous (fun w : A => e w.val) := e.continuous.comp continuous_subtype_val
  have lands (w : A) : e w.val ∈ tr.source := by
    apply tr.mem_source.mpr
    change T.proj (e w.val) ∈ T.domain j
    rw [project]
    exact inside w
  exact ⟨fun w => (tr (e w.val)).2,continuous_snd.comp
    (tr.continuousOn.comp_continuous cont lands)⟩

-- First return from the ambient chart to the rectangle, then project onto its base.
private def normalBaseOn {X : TopCat.{0}} {B P Y : Type} [TopologicalSpace B]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : P → Y} {a : P} {O : Set P} (H : ResidualCoordinates F a O)
    (i : RadiusPair H) (e : OpenPartialHomeomorph P B) (W : Set B)
    (p : X ⟶ TopCat.of W) (A : Set X)
    (inside : ∀ w : A,p w.val∈realized e W (neighborhood H i).val) :
    TopCat.of A ⟶ TopCat.of (Base (F := F) (a := a) i.s) := by
  have onBase : Continuous (fun w : A => p w.val) :=
    p.hom.continuous.comp continuous_subtype_val
  have inAmbient : Continuous (fun w : A => (p w.val).val) :=
    continuous_subtype_val.comp onBase
  have point : Continuous (fun w : A => e.symm (p w.val).val) :=
    e.symm.continuousOn.comp_continuous inAmbient (fun w => (inside w).1)
  have coords : Continuous (fun w : A => H.chart (e.symm (p w.val).val)) :=
    H.chart.continuousOn.comp_continuous point (fun w => (inside w).2.1)
  exact TopCat.ofHom ⟨fun w : A => ⟨(H.chart (e.symm (p w.val).val)).1,
    (inside w).2.2.1⟩,coords.fst.subtype_mk _⟩

private theorem normalResidualNonzero {Y : Type} [Zero Y] {u v : Y} (e : u = v) :
    u ≠ 0 ↔ v ≠ 0 := by rw [e]

-- Specialize the box comparison to a center, forgetting the extra
-- index equality before transporting the neighborhood to a sheet.
open NestedCarrierResolution in
private theorem normalResidualBox
    {B : Type} [TopologicalSpace B] (W : Set B) («G» : Set W)
    {J : Type} {P Z : J → Type}
    [∀ i,NormedAddCommGroup (P i)] [∀ i,NormedSpace ℝ (P i)] [∀ i,FiniteDimensional ℝ (P i)]
    [∀ i,NormedAddCommGroup (Z i)] [∀ i,NormedSpace ℝ (Z i)] [∀ i,FiniteDimensional ℝ (Z i)]
    (e : (i : J) → OpenPartialHomeomorph (P i) B) {a : (i : J) → P i}
    {res : (i : J) → P i → Z i} {env : (i : J) → Set (P i)}
    (coords : ∀ i,ResidualCoordinates (res i) (a i) (env i)) («guard» : (i : J) → Set (P i))
    (base : J → W) (src : ∀ i,a i∈(e i).source) (center : ∀ i,(e i) (a i)=(base i).val)
    (op : IsOpen W) (localGuard : ∀ i,«guard» i∈𝓝 (a i))
    (residual : ∀ i,∀ᶠ p in 𝓝 (a i),∀ h : (e i) p∈W,((⟨(e i) p,h⟩ : W)∈«G» ↔ res i p≠0))
    (j : J) (U : Set W) (near : U∈𝓝 (base j)) :
    ∃ i : RealizedAtlas.BoxIndex W «G» e coords «guard»,
      base j∈interior (RealizedAtlas.room W «G» e coords «guard» i) ∧
      RealizedAtlas.room W «G» e coords «guard» i⊆U := by
  have sign (i : J) : ∀ᶠ p in 𝓝 (a i),∀ h : (e i) p∈W,
      ((⟨(e i) p,h⟩ : W)∈«G» ↔ ((coords i).chart p).2≠0) :=
    (residual i).mono fun p hp h =>
      (hp h).trans (normalResidualNonzero ((coords i).normal_coordinate p).symm)
  obtain ⟨i,_,hit,small⟩ := RealizedAtlas.box_in_neighborhood W «G» e coords «guard»
    base src center op localGuard sign j U near
  exact ⟨i,hit,small⟩

-- Infer the entire atlas from the chosen box. The open-core calculation
-- only uses its membership and the failure of the good predicate.
open NestedCarrierResolution in
private theorem normalNearFromIndex
    {B : Type} [TopologicalSpace B] {W : Set B} {«G» : Set W}
    {J : Type} {P Z : J → Type}
    [∀ i,NormedAddCommGroup (P i)] [∀ i,NormedSpace ℝ (P i)] [∀ i,FiniteDimensional ℝ (P i)]
    [∀ i,NormedAddCommGroup (Z i)] [∀ i,NormedSpace ℝ (Z i)] [∀ i,FiniteDimensional ℝ (Z i)]
    {e : (i : J) → OpenPartialHomeomorph (P i) B} {a : (i : J) → P i}
    {res : (i : J) → P i → Z i} {env : (i : J) → Set (P i)}
    {coords : ∀ i,ResidualCoordinates (res i) (a i) (env i)} {«guard» : (i : J) → Set (P i)}
    (i : RealizedAtlas.BoxIndex W «G» e coords «guard») (q : W)
    (hit : q ∈ RealizedAtlas.room W «G» e coords «guard» i) (bad : q ∉ «G») :
    RealizedAtlas.room W «G» e coords «guard» i ∈ 𝓝 q :=
  mem_interior_iff_mem_nhds.mp (RealizedAtlas.open_core W «G» e coords «guard» i hit bad)

private theorem normalStability {X P : TopCat.{0}} (U : Set P) (p : X ⟶ P) (k : ℕ)
    (ν : (x : X) → costalk U (p x) k) {I : Type} (box : I → Set P)
    (nearby : ∀ i (w : p ⁻¹' box i),box i∈𝓝 (p w.val))
    (signs : ∀ i,C(p ⁻¹' box i,Sheet)) (number : ∀ i,localGroup U (box i) k ≃+ ℤ)
    (reads : ∀ i (w : p ⁻¹' box i),number i ((ν w.val).val ⟨box i,nearby i w⟩)=(signs i w).val)
    (basis : ∀ x W,W∈𝓝 (p x) → ∃ i,p x∈interior (box i) ∧ box i⊆W) :
    CostalkFlagProducts.StableRead U p k ν := by
  refine CostalkFlagProducts.stable_from_boxes U p k ν box (fun i => p ⁻¹' box i) nearby ?_ ?_
  · intro x W hW
    obtain ⟨i,hi,small⟩ := basis x W hW
    have h : p ⁻¹' box i ∈ 𝓝 x :=
      p.hom.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
    exact ⟨i,mem_interior_iff_mem_nhds.mpr h,small⟩
  · intro i w
    have single : ({signs i w} : Set Sheet)∈𝓝 (signs i w) := (isOpen_discrete _).mem_nhds rfl
    filter_upwards [(signs i).continuous.continuousAt.preimage_mem_nhds single] with y hy
    have eq : signs i y=signs i w := hy
    exact (number i).injective ((reads i y).trans ((congrArg Subtype.val eq).trans (reads i w).symm))

private abbrev normalBasisAt {X I : Type} [TopologicalSpace X]
    (rooms : I → Set X) (p : X) (U : Set X) : Prop :=
  ∃ i, p ∈ interior (rooms i) ∧ rooms i ⊆ U

private abbrev operatorProductChart {I V : Type} [Fintype I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (R : I → ℝ) (hR : ∀ i, 0 < R i) (a : EnergySphereProduct (V := V) R)
    (W : Type) [topW : TopologicalSpace W] :
    OpenPartialHomeomorph (EnergyTangentProduct a.val × W) (EnergySphereProduct (V := V) R × W) :=
  (energyProductHemisphere R hR a).prod (OpenPartialHomeomorph.refl W)

private abbrev operatorTangentNS {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v) := inferInstance

private abbrev operatorProductNS {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v × W) := inferInstance

-- Resolve finite dimensionality with an arbitrary inner product space.
-- The product component W need not expose its polynomial coordinates.
private abbrev operatorTangentFinite {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (v : ι → V) :
    FiniteDimensional ℝ (EnergyTangentProduct v) := inferInstance

private abbrev operatorProductFinite {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (v : ι → V) :
    FiniteDimensional ℝ (EnergyTangentProduct v × W) := inferInstance

section
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite

-- Resolve the finite Pi and product normed spaces while the column space
-- and the polynomial coefficients are still arbitrary.
private abbrev operatorNormedReading {I J V F Q Y : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (a : I → V) {G : Set (EnergyTangentProduct a × (J → F))}
    {c : EnergyTangentProduct a × (J → F)} {k : ℕ}
    (H : ResidualOrientationCover.Chart Q Y G c k) (pos : 0 < k)
    (p : EnergyTangentProduct a × (J → F))
    (inside : p ∈ H.coordinates.chart.source) (outside : p ∉ G) :
    NormalHomologyCostalk.costalk G p k ≃+ ℤ :=
  H.reading pos p inside outside
end

-- Recover the same nodes used in the augmentation, before specializing to any degree.
open NestedCarrierResolution HomologicalComplex in
private abbrev normalNodesOfIso {X Y : TopCat.{0}} {I : Type} [Preorder I]
    {τ : X ⟶ X} {nodes : I →o NestedNormalFlags.Carrier τ Y}
    (_ : IsIso (homologyMap (augmentation τ nodes) 0)) := nodes

private abbrev normalSetsOfNodes {X Y : TopCat.{0}} {I : Type} [Preorder I]
    {τ : X ⟶ X} (nodes : I →o NestedNormalFlags.Carrier τ Y) : I → Set Y :=
  fun i => (nodes i).val.2

private abbrev roomChartDomain {B Y : Type} [TopologicalSpace Y]
    {P : B → Type} [topP : ∀ i, TopologicalSpace (P i)]
    (q : B → Y) (E : (i : B) → OpenPartialHomeomorph (P i) Y)
    (U : (i : B) → Set (P i)) (domains : B → Set B) : Prop :=
  ∀ i t : B, q t ∈ (E i).target → (E i).symm (q t) ∈ U i → t ∈ domains i

private abbrev roomChartRead {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {P : B → Type} [topP : ∀ i, TopologicalSpace (P i)]
    {N : B → Type} [gN : ∀ t, AddCommGroup (N t)]
    {Local : (i : B) → P i → Type} [gLocal : ∀ i p, AddCommGroup (Local i p)]
    (T : Atlas (ι := B) N)
    (q : B → Y) (E : (i : B) → OpenPartialHomeomorph (P i) Y)
    (U : (i : B) → Set (P i)) (Bad : (i : B) → P i → Prop)
    (read : ∀ i p, p ∈ U i → Bad i p → Local i p ≃+ ℤ)
    (lift₀ : ∀ i p t, E i p = q t → Local i p ≃+ N t) : Prop :=
  ∀ i t : B,
    let p := (E i).symm (q t)
    ∀ (ht : q t ∈ (E i).target) (hp : p ∈ U i) (bad : Bad i p) (v : N t),
      T.read i t v = read i p hp bad ((lift₀ i p t ((E i).right_inv ht)).symm v)

private abbrev roomChartTopology {I V : Type} [Fintype I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : I → V) (W : Type) [topW : TopologicalSpace W] :
    TopologicalSpace (EnergyTangentProduct a × W) :=
  @instTopologicalSpaceProd (EnergyTangentProduct a) W Pi.topologicalSpace topW

end RoomCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
section StressFiberNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))
end StressFiberNorms
attribute [local instance] oldNorm oldSpace oldFinite

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow «D» raw z sf ds b x
local notation "Read" => originalNominatedRead «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "A₀" => (SparseIntegerCharacters.oldRows z)
local notation "compression" => fullEnergyCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
private abbrev operatorChartGood (a : Sphere) : Set (EnergyTangentProduct a.val × Pol) :=
  {p | ∀ α : Angles,Surjective (compression (energyHemisphereFamily R a.val p.1) p.2 α)}

local notation:max "good" a:max => operatorChartGood
  (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a
local notation "except" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol)
  «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
private abbrev normalRoomAmbientGood : Set (Sphere × Pol) :=
  {p | (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (p.1.val i)).range) ∧
    ∀ angle : Torus (n/20),Surjective (compression p.1.val p.2 angle)}

local notation "ambientGood" => normalRoomAmbientGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (normalRoomRestriction (X := Sphere × Pol) remaining ambientGood)
local notation:max "hemi" a:max => operatorProductChart (topW := Pi.topologicalSpace) R hR a Pol
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation (E := Nrm x) (V := Old x) (SparseIntegerCharacters.oldRows z) K (Fin mDim) (Fin cDim)
local notation:max "Tangent" a:max => (EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol)
local notation:max "Patch" a:max u:max => EnergyOrientationPatch (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation:max "normalChart" a:max u:max H:max => EnergyOrientationPatch.normChart (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (n := n) (M := M)
    (pos := pos) (Nmin := Nmin) (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε η)

include hR hf hs frames in
private def normalRoomFullMark (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) : C(Disc,Mk) :=
  ⟨discriminantMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis,
    mark_continuous (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis
      (energyMarkGraph_closed (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric η frames hR hf hs basis)⟩

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MarkedRectangleRestrictions NormalSlicePatches NestedCarrierResolution

local notation "At" => (fun t : Disc => Prod.fst (Subtype.val (Subtype.val t)))
local notation "PolAt" => (fun t : Disc => Prod.snd (Subtype.val (Subtype.val t)))
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite

section
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

-- Only the chosen normal chart uses the normed-space reading.
private abbrev operatorPatchReading (a : Sphere) (u : Pol) (H : Patch a u)
    (p : Tangent a) (hp : p ∈ H.domain) (bad : p ∉ good a) :
    costalk (good a) p cDim ≃+ ℤ :=
  operatorNormedReading (I := OldLine n) (J := J) (V := EnergyColumnSpace (Nrm x))
    (F := Old x →L[ℝ] Nrm x) (Q := FC) (Y := Mod) a.val
    (G := good a) (c := (0,u)) (k := cDim) (normalChart a u H)
    (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20))) p (H.inside hp) bad
end

local notation:max "patchRead" a:max u:max H:max =>
  operatorPatchReading (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H

local notation "ModelAt" => (fun t : Disc => EnergyTangentProduct (Subtype.val (At t)) × Pol)
local notation "chartAtMark" => (fun t : Disc => hemi (At t))
local notation "origin" => (fun t : Disc => ((0,PolAt t) : ModelAt t))
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) (n := n) f finrank_euclideanSpace_fin x inj)
local notation "μ" => normalRoomFullMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "Lift" => Atlas.PullbackTotal full μ
local notation "roomPrimitive" => normalPullbackPrimitive
  (B := ↥(Disc)) (X := Mk) (I := Mk)
  (L := fun m₀ : Mk => ↥(Orientation m₀))
  (gL := fun m₀ => AddSubgroup.toAddCommGroup (Orientation m₀)) full μ
local notation "deckFull" => fullFlip full μ
private abbrev normalRoomFoot : TopCat.of Lift ⟶ TopCat.of remaining :=
  fullEnergyCarrierFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "foot" => normalRoomFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

private theorem normalRoomFoot_deck (w : Lift) : foot (deckFull w) = foot w := rfl

local notation "footDeck" => normalRoomFoot_deck (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

variable (H : (t : (
    let fiberSpace := normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x
    let rowSpace := J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] fiberSpace
    let sphereSpace := EnergySphereProduct (V := EnergyColumnSpace fiberSpace) R
    let excluded := exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) (P := rowSpace) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ rowSpace)
    let visible := ({w : sphereSpace × rowSpace | (Subtype.val (Prod.fst w),Prod.snd w)∉excluded} : Set (sphereSpace × rowSpace))
    let ambientSet := normalRoomAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
    ((normalRoomRestriction (X := sphereSpace × rowSpace) visible ambientSet)ᶜ : Set visible))) → EnergyOrientationPatch (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R (Prod.fst (Subtype.val (Subtype.val t)))
    (Prod.snd (Subtype.val (Subtype.val t))))

private abbrev normalRoomGuard (t : Disc) : Set (ModelAt t) :=
  fullEnergyRoomGuard (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H t

local notation "guardAt" => normalRoomGuard (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "coordAt" => (fun t : Disc => EnergyOrientationPatch.coord (H t))
local notation "keptOpen" => (show IsOpen remaining from
  isOpen_remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs)

local notation "Idx" => FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

private abbrev normalRoomCarrier :=
  normalNodesOfIso
    (fullEnergyRoom_augmentation (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H 0)

local notation "carrier" => normalRoomCarrier (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

open IntegralOrientationCover IncidenceOrientation NormalDisk NormalHomologyDegrees
open ResidualHomologyPatch NormalHomologyCostalk DiscriminantCostalkTransport SignedNormalChainComparison
open SingularChainComparison LocalRelativeHomology OriginalNormalProductComparison SignedSubspaceChains
open SingularSubdivision.Realization NestedNormalFlags NormalCostalkEvaluation SignedSingular NormalChains

local notation:max "NChart" j:max => normalChart (At j) (PolAt j) (H j)
local notation:max "place" i:max t:max => OpenPartialHomeomorph.symm (chartAtMark (i : Disc)) (Subtype.val (Subtype.val (t : Disc)))
private abbrev normalRoomSets := normalSetsOfNodes carrier

local notation "normalRooms" => normalRoomSets (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation:max "inside" i:max => normalRooms i

private theorem normalRoomNear (i : Idx) (t : Disc) (hit : t.val ∈ inside i) :
    inside i ∈ 𝓝 t.val :=
  normalNearFromIndex i t.val hit t.property

local notation:max "nearZ" i:max t:max h:max => normalRoomNear (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i t h

local notation "orient" => (fun t : Disc => Orientation ((μ) t))

private theorem normalRoomResidualNear (t : Disc) :
    ∀ᶠ p in 𝓝 (origin t),∀ h : (chartAtMark t) p∈remaining,
      ((⟨(chartAtMark t) p,h⟩ : remaining)∈trueGood ↔ (H t).germ.residual p≠0) := by
  have near := fullEnergyRoom_sign (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H t
  exact near.mono fun p hp h =>
    (hp h).trans (normalResidualNonzero ((H t).coord.normal_coordinate p))

private theorem normalRoomBasis (t : Disc) (V : Set remaining) (hV : V∈𝓝 t.val) :
    normalBasisAt (X := ↥remaining) normalRooms t.val V := by
  have src (q : Disc) : origin q ∈ (chartAtMark q).source :=
    ⟨mem_univ _,mem_univ _⟩
  have ctr (q : Disc) : chartAtMark q (origin q) = q.val.val :=
    Prod.ext (energyChart_center R hR (At q)) rfl
  exact normalResidualBox (B := Sphere × Pol) (J := Disc) (P := ModelAt)
    (Z := fun t : Disc => ↥((H t).germ.read.toLinearMap.ker))
    (a := origin) (res := fun t : Disc => (H t).germ.residual)
    (env := fun t : Disc => (H t).environment) remaining trueGood chartAtMark coordAt guardAt
    (fun q : Disc => q.val) src ctr keptOpen
    (fullEnergyRoomGuard_near (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
    (normalRoomResidualNear (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H) t V hV

local notation "roomTop" => (fun i : Disc =>
  roomChartTopology (topW := Pi.topologicalSpace) (Subtype.val (At i)) Pol)

private abbrev normalRoomReadLaw (op : IsOpen remaining)
    (T : Atlas (ι := Disc) (fun t : Disc => costalk trueGood t.val cDim)) : Prop :=
  roomChartRead (B := ↥Disc) (Y := Sphere × Pol) (P := ModelAt) (topP := roomTop)
    (N := fun t : Disc => ↥(costalk trueGood t.val cDim))
    (Local := fun (i : Disc) (p : ModelAt i) => ↥(costalk (good (At i)) p cDim))
    (gN := fun t => AddSubgroup.toAddCommGroup (costalk trueGood t.val cDim))
    (gLocal := fun i p => AddSubgroup.toAddCommGroup (costalk (good (At i)) p cDim))
    T (fun t : Disc => t.val.val) chartAtMark (fun i => (H i).domain)
    (fun i p => p ∉ good (At i)) (fun i => patchRead (At i) (PolAt i) (H i))
    (fun i p t eq => retainedChart (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R hR (At i) p t.val eq op cDim)

/-- All entries are supplied together by the original regular-energy
generator cover. The last coordinate identity is imposed at each
point of the chart domain. -/
structure FullRoomOrientation where
  atlas : Atlas (ι := Disc) (fun t : Disc => costalk trueGood t.val cDim)
  coefficient : ∀ t : Disc,orient t ≃+ costalk trueGood t.val cDim
  cover : Lift ≃ₜ atlas.Total
  project : ∀ w : Lift,atlas.proj (cover w)=w.val.1
  minus : ∀ w : Lift,cover (deckFull w)=atlas.deck (cover w)
  primitive : ∀ w : Lift,
    (⟨atlas.proj (cover w),(atlas.primitive (cover w)).val⟩ : Σ t : Disc,costalk trueGood t.val cDim)=
      ⟨w.val.1,coefficient w.val.1 (roomPrimitive w)⟩
  domain : roomChartDomain (B := ↥Disc) (Y := Sphere × Pol) (P := ModelAt)
    (topP := roomTop) (fun t : Disc => t.val.val) chartAtMark (fun i => (H i).domain) atlas.domain
  read : normalRoomReadLaw (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H keptOpen atlas

local notation:max "Orients" L:max => FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames L

theorem exists_fullRoomOrientation : ∃ L : (t : Disc) → Patch (At t) (PolAt t),Nonempty (Orients L) := by
  obtain ⟨L,T,ξ,E,_,project,minus,primitive,rows⟩ := retained_energy_generator_cover
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
    x s c b R hR hf hs metric hn inj η frames
  refine ⟨L,⟨{
    atlas := T
    coefficient := ξ
    cover := E
    project := project
    minus := minus
    primitive := primitive
    domain := fun j t ht hp => (rows j t ht hp).1
    read := fun j t ht hp bad v => (rows j t ht hp).2.2 bad v
  }⟩⟩

variable (S : FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H)

include S in
def fullEnergyPrimitive (w : Lift) : costalk trueGood w.val.1.val cDim :=
  S.coefficient w.val.1 (roomPrimitive w)

local notation "prim" => fullEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S
local notation:max "X₀" i:max => TopCat.of (Prod.fst (Subtype.val (carrier i)))
local notation:max "π₀" i:max => (fun w : X₀ i => Prod.fst (Subtype.val (Subtype.val w)))
local notation:max "τ₀" i:max => SignedSubspaceChains.deck deckFull (Prod.fst (Subtype.val (carrier i))) (Subtype.property (carrier i))

include S in
def fullRoomSheet (i : Idx) : C(X₀ i,Sheet) :=
  normalSheetOn (X := Lift) (B := Disc) (I := Disc) S.atlas S.cover
    (fun w : Lift => w.val.1) S.project i.index (carrier i).val.1
    (fun w => S.domain i.index w.val.val.1 w.property.1 (i.guard_inside w.property.2).1)

local notation "χ" => fullRoomSheet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S

theorem fullRoomSheet_at (i : Idx) (w : X₀ i) :
    ((χ i) w).val=S.atlas.read i.index (π₀ i w) (prim w.val) := by
  exact (S.atlas.chart_reads i.index (S.cover w.val)).trans
    (congrArg (fun v : Σ t : Disc,costalk trueGood t.val cDim => S.atlas.read i.index v.1 v.2)
      (S.primitive w.val))

theorem fullRoomSheet_deck (i : Idx) (w : X₀ i) : χ i (τ₀ i w)=IntegralOrientationCover.flip (χ i w) := by
  exact (congrArg (fun v : S.atlas.Total => (S.atlas.core.localTriv i.index v).2)
    (S.minus w.val)).trans (S.atlas.chart_deck i.index (S.cover w.val))

variable (i : FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H)
local notation "j₀" => i.index
local notation "E₀'" => chartAtMark j₀
local notation "H₀'" => EnergyOrientationPatch.coord (H j₀)
local notation "U₀" => good (At j₀)
local notation "V₀" => inside i
local notation "A₀'" => Subtype.val (NormalHomologyCostalk.neighborhood H₀' i.radii)

private theorem models_match (p : ModelAt j₀) (hp : p∈A₀') (h : E₀' p∈remaining) :
    E₀' p∈ambientGood ↔ p∈U₀ :=
  (i.good p hp h).trans ((H j₀).good _ hp.1).symm

local notation "match₀" => models_match (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

private abbrev normalRectangleIso :=
  RealizedRoomReadings.rectangleIso H₀' U₀ E₀' remaining trueGood i.radii
    i.source i.keep match₀

local notation "actualIso" => normalRectangleIso (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

private abbrev normalChartNumber :=
  ResidualOrientationCover.Chart.numeric (NChart j₀)
    (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20)))

local notation "num₀" => normalChartNumber (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

def fullRoomNumeric : localGroup trueGood V₀ cDim ≃+ ℤ :=
  (NormalOrientationClass.underlyingGroup ((integral cDim).mapIso (actualIso).symm ≪≫
    fullIso H₀' U₀ (H j₀).good i.radii.s i.radii.r i.radii.hs i.radii.hr i.radii.box cDim)).trans num₀

local notation "roomNum" => fullRoomNumeric (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

theorem fullRoomNumeric_value (t : Disc) (hit : t.val∈V₀) (v : costalk trueGood t.val cDim) :
    roomNum (v.val ⟨V₀,nearZ i t hit⟩)=S.atlas.read j₀ t v := by
  let p := place j₀ t
  have hp : p∈A₀' := hit.2
  have ht := hit.1
  have eq : E₀' p=t.val.val := (E₀').right_inv ht
  have keep : E₀' p∈remaining := i.keep hp
  have bad : p∉U₀ := by
    intro ok
    have belongs : E₀' p ∈ ambientGood := (match₀ p hp keep).mpr ok
    exact t.property (show t.val.val ∈ ambientGood from eq ▸ belongs)
  let hg := chart_to_physical_germ (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR (At j₀) p t.val eq
  exact (RealizedRoomReadings.rectangle_numeric H₀' U₀ (H j₀).good E₀' remaining i.radii
    i.source i.keep t.val hit ambientGood hg.choose hg.choose_spec.1 match₀ t.property
    keptOpen cDim (hg.choose_spec.2 cDim) num₀ v).trans
    (S.read j₀ t ht (i.guard_inside hp).1 bad v).symm

def fullRoomTangent : X₀ i ⟶ TopCat.of (ResidualHomologyPatch.Base (F := (H j₀).germ.residual) (a := origin j₀) i.radii.s) :=
  normalBaseOn (X := TopCat.of Lift) (B := Sphere × Pol) (P := ModelAt j₀)
    (Y := ↥((H j₀).germ.read.toLinearMap.ker)) H₀' i.radii E₀' remaining foot
    (carrier i).val.1 (fun w => w.property)

local notation "base₀" => fullRoomTangent (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i
private theorem normalRoomTangent_deck (w : X₀ i) : base₀ (τ₀ i w) = base₀ w := rfl

local notation "tangentDeck" => normalRoomTangent_deck (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H i

local notation "negχ" => fullRoomSheet_deck (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S i

include S in
def fullRoomOperator : Operator (τ₀ i) cDim (NestedNormalFlags.region deckFull trueGood (carrier i)) :=
  move (actualIso).hom (OriginalNormalProductComparison.original H₀' U₀ (H j₀).good (τ₀ i) base₀ (χ i) tangentDeck negχ
    cDim (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20))) (H j₀).dim ((num₀).symm 1) i.radii.hr i.radii.box)

local notation "entry" => fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S

theorem fullEnergyRoom_vertex_read (σ : Simplex (X₀ i) 0) :
    let w := CostalkFlagProducts.vertexPoint σ
    classOf _ cDim (atVertex (entry i) σ)=(prim w.val).val ⟨V₀,nearZ i (π₀ i w) w.property⟩ := by
  intro w
  let A := OriginalNormalProductComparison.original H₀' U₀ (H j₀).good (τ₀ i) base₀ (χ i) tangentDeck negχ
    cDim (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20))) (H j₀).dim ((num₀).symm 1) i.radii.hr i.radii.box
  have readA : (integral cDim).map (ResidualHomologyPatch.read H₀' U₀ (H j₀).good i.radii.s i.radii.r)
      (classOf _ cDim (atVertex A σ)) = ((χ i) w).val • ((num₀).symm 1) :=
    OriginalNormalProductComparison.read_vertex H₀' U₀ (H j₀).good (τ₀ i) base₀ (χ i) tangentDeck
      negχ cDim (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20))) (H j₀).dim
      ((num₀).symm 1) i.radii.hr i.radii.box σ
  refine normalVertexByReading
    (NormalOrientationClass.underlyingGroup ((integral cDim).mapIso actualIso))
    (NormalOrientationClass.underlyingGroup
      (fullIso H₀' U₀ (H j₀).good i.radii.s i.radii.r i.radii.hs i.radii.hr i.radii.box cDim))
    (num₀) (classOf _ cDim (atVertex A σ)) _ _ ((χ i) w).val
    (OriginalNormalProductComparison.move_vertex (actualIso).hom A σ) ?_ ?_
  · exact RealizedRoomReadings.fullIso_of_read H₀' U₀ (H j₀).good i.radii cDim
      (classOf _ cDim (atVertex A σ)) readA
  · exact (fullRoomSheet_at (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i w).trans
      (fullRoomNumeric_value (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i
        (π₀ i w) w.property (prim w.val)).symm

theorem fullRoom_off_degree (k : ℕ) (neq : k≠cDim) :
    IsZero (NormalChains.Group (NestedNormalFlags.region deckFull trueGood (carrier i)) k) :=
  IsZero.of_iso (original_off (H j₀).germ.read.ker cDim (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20))) (H j₀).dim k neq)
    ((integral k).mapIso (actualIso).symm ≪≫ fullIso H₀' U₀ (H j₀).good i.radii.s i.radii.r i.radii.hs
      i.radii.hr i.radii.box k)

theorem fullRoom_off (k : ℕ) (high : cDim<k) :
    IsZero (NormalChains.Group (NestedNormalFlags.region deckFull trueGood (carrier i)) k) :=
  fullRoom_off_degree (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H i k high.ne'

local notation "off" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H
local notation "nr" => (fun i (w : Prod.fst (Subtype.val (carrier i))) => nearZ i (π₀ i w) (Subtype.property w))

theorem fullRoom_calibrated :
    CostalkFlagProducts.Calibrated deckFull trueGood foot cDim prim carrier nr entry :=
  fun i => fullEnergyRoom_vertex_read (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i

def fullRoom_edges (j : Idx) (ij : i≤j) : Comparison
    (upperEdge deckFull trueGood carrier entry ij) (lowerEdge deckFull trueGood carrier entry ij) :=
  CostalkFlagProducts.edge deckFull trueGood foot cDim prim carrier nr entry
    (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S)
    (fullFlip_squared full μ) (fullFlip_free full μ) off i j ij

include S in
def fullEnergyNormalFiltration : (r : ℕ) → Stage deckFull trueGood carrier r (cDim+r) (parity r) :=
  filtration deckFull trueGood carrier (fullFlip_squared full μ) (fullFlip_free full μ) entry
    (fullRoom_edges (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S) off

/-- The actual sheet has a locally constant value in every containing
relative neighborhood, including neighborhoods specified independently
of the chosen residual charts. -/
theorem fullEnergyPrimitive_stable :
    CostalkFlagProducts.StableRead trueGood foot cDim prim := by
  refine normalStability (X := TopCat.of Lift) (P := TopCat.of remaining) (I := Idx)
    trueGood foot cDim prim (fun i : Idx => inside i) nr χ
    (fullRoomNumeric (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H) ?_ ?_
  · intro i w
    exact (fullRoomNumeric_value (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i
      (π₀ i w) w.property (prim w.val)).trans
      (fullRoomSheet_at (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i w).symm
  · intro w V hV
    exact normalRoomBasis (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H w.val.1 V hV

#print axioms normalRoomRestriction
#print axioms normalResidualNonzero
#print axioms normalResidualBox
#print axioms normalRoomResidualNear
#print axioms normalRoomBasis
#print axioms normalVertexByReading
#print axioms normalPullbackPrimitive
#print axioms normalSheetOn
#print axioms normalBaseOn
#print axioms normalStability
#print axioms normalRoomAmbientGood
#print axioms normalRoomFullMark
#print axioms normalRoomFoot
#print axioms normalRoomFoot_deck
#print axioms normalRoomGuard
#print axioms normalRoomCarrier
#print axioms models_match
#print axioms normalRoomTangent_deck
#print axioms FullRoomOrientation
#print axioms exists_fullRoomOrientation
#print axioms fullEnergyPrimitive
#print axioms fullRoomSheet
#print axioms fullRoomSheet_at
#print axioms fullRoomSheet_deck
#print axioms fullRoomNumeric
#print axioms fullRoomNumeric_value
#print axioms fullRoomTangent
#print axioms fullRoomOperator
#print axioms fullEnergyRoom_vertex_read
#print axioms fullRoom_off_degree
#print axioms fullRoom_off
#print axioms fullRoom_calibrated
#print axioms fullRoom_edges
#print axioms fullEnergyNormalFiltration
#print axioms fullEnergyPrimitive_stable

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
