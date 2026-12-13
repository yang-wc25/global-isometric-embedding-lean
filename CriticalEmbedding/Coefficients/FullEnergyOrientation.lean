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
set_option maxErrors 20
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
theorem fullIso_of_read (k : ℕ)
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
theorem rectangle_numeric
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

def normalRoomRestriction {X : Type*} (W U : Set X) : Set ↥W :=
  (Subtype.val : ↥W → X) ⁻¹' U

-- The coordinate isomorphisms identify a vertex class by its signed reading.
theorem normalVertexByReading {A B C : Type*}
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

-- Read the dependent equality and the deck equation in an arbitrary
-- orientation atlas, before unfolding any energy spaces or costalks.
private theorem normalAtlasNumber {B I : Type} [TopologicalSpace B]
    {N : B → Type} [gN : ∀ t, AddCommGroup (N t)]
    (T : Atlas (ι := I) N) (j : I) (y : T.Total) (t : B) (v : N t)
    (eq : (⟨T.proj y,(T.primitive y).val⟩ : Σ a : B, N a) = ⟨t,v⟩) :
    (T.core.localTriv j y).2.val = T.read j t v :=
  (T.chart_reads j y).trans (congrArg (fun u : Σ a : B, N a => T.read j u.1 u.2) eq)

private theorem normalAtlasFlip {B I : Type} [TopologicalSpace B]
    {N : B → Type} [gN : ∀ t, AddCommGroup (N t)]
    (T : Atlas (ι := I) N) (j : I) (y y' : T.Total) (eq : y' = T.deck y) :
    (T.core.localTriv j y').2 = IntegralOrientationCover.flip (T.core.localTriv j y).2 :=
  (congrArg (fun u : T.Total => (T.core.localTriv j u).2) eq).trans (T.chart_deck j y)

-- First return from the ambient chart to the rectangle, then project onto its base.
def normalBaseOn {X : TopCat.{0}} {B P Y : Type} [TopologicalSpace B]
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

private abbrev normalBasisAt {X I : Type} [TopologicalSpace X]
    (rooms : I → Set X) (p : X) (U : Set X) : Prop :=
  ∃ i, p ∈ interior (rooms i) ∧ rooms i ⊆ U

private theorem normalResidualTest {Z : Type} [Zero Z] {x y : Z} (eq : x = y) :
    x ≠ 0 ↔ y ≠ 0 := by rw [eq]
-- Records both uses of the same room family before specialising any
-- of the dependent residual coordinates.
private structure NormalRoomFilters {X I J : Type} [TopologicalSpace X]
    (rooms : I → Set X) (base : J → X) : Prop where
  near : ∀ i t, base t ∈ rooms i → rooms i ∈ 𝓝 (base t)
  basis : ∀ t V, V ∈ 𝓝 (base t) → normalBasisAt rooms (base t) V

-- Read off the chart and all its instances from the chosen rectangle.
section IndexedRooms
open NestedCarrierResolution
variable {B : Type} [TopologicalSpace B] {W : Set B} {«G» : Set W}
    {J : Type} {P Z : J → Type}
    [∀ i,NormedAddCommGroup (P i)] [∀ i,NormedSpace ℝ (P i)] [∀ i,FiniteDimensional ℝ (P i)]
    [∀ i,NormedAddCommGroup (Z i)] [∀ i,NormedSpace ℝ (Z i)] [∀ i,FiniteDimensional ℝ (Z i)]
    {e : (i : J) → OpenPartialHomeomorph (P i) B} {a : (i : J) → P i}
    {res : (i : J) → P i → Z i} {env : (i : J) → Set (P i)}
    {coords : ∀ i,ResidualCoordinates (res i) (a i) (env i)} {«guard» : (i : J) → Set (P i)}

private abbrev normalSetAtIndex
    (i : RealizedAtlas.BoxIndex W «G» e coords «guard») : Set W :=
  RealizedAtlas.room W «G» e coords «guard» i

private abbrev normalBaseAtIndex
    (i : RealizedAtlas.BoxIndex W «G» e coords «guard») : J :=
  i.index


private theorem normalResidualBox
    (base : J → W) (loss : ∀ t, base t ∉ «G»)
    (src : ∀ t, a t ∈ (e t).source) (center : ∀ t, (e t) (a t) = (base t).val)
    (op : IsOpen W) (localGuard : ∀ t, «guard» t ∈ 𝓝 (a t))
    (sign : ∀ t, ∀ᶠ p in 𝓝 (a t), ∀ h : (e t) p ∈ W,
      ((⟨(e t) p,h⟩ : W) ∈ «G» ↔ res t p ≠ 0)) :
    NormalRoomFilters
      (normalSetAtIndex (W := W) («G» := «G») (e := e) (coords := coords) («guard» := «guard»)) base where
  near := fun i t hit => mem_interior_iff_mem_nhds.mp
    (RealizedAtlas.open_core W «G» e coords «guard» i hit (loss t))
  basis := by
    intro t V hV
    have signs (i : J) : ∀ᶠ p in 𝓝 (a i), ∀ h : (e i) p ∈ W,
        ((⟨(e i) p,h⟩ : W) ∈ «G» ↔ ((coords i).chart p).2 ≠ 0) := by
      filter_upwards [sign i] with p hp
      intro h
      rw [(coords i).normal_coordinate p]
      exact hp h
    obtain ⟨i,_,hit,small⟩ := RealizedAtlas.box_in_neighborhood W «G» e coords «guard»
      base src center op localGuard signs t V hV
    exact ⟨i,hit,small⟩
end IndexedRooms

-- One reading on the lifted room. Keep the projection and the section
-- as whole maps while passing between the atlas, vertices and stability.
structure NormalSignedValue {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    (G : Set P) (p : X → P) (k : ℕ) (ν : ∀ x, costalk G (p x) k)
    (V : Set P) (A : Set X) (nh : ∀ w : A, V ∈ 𝓝 (p w.val))
    (number : localGroup G V k ≃+ ℤ) (signs : C(A,Sheet)) : Prop where
  atPoint : ∀ w : A, number ((ν w.val).val ⟨V,nh w⟩) = (signs w).val

theorem normalStability {X P : TopCat.{0}} (U : Set P) (p : X ⟶ P) (k : ℕ)
    (ν : (x : X) → costalk U (p x) k) {I : Type} (box : I → Set P)
    (sheet : I → Set X) (covers : ∀ i, p ⁻¹' box i ⊆ sheet i)
    (nearby : ∀ i (w : sheet i),box i∈𝓝 (p w.val))
    (signs : ∀ i,C(sheet i,Sheet)) (number : ∀ i,localGroup U (box i) k ≃+ ℤ)
    (reads : ∀ i, NormalSignedValue (X := X) (P := P) U p k ν (box i) (sheet i)
      (nearby i) (number i) (signs i))
    (basis : ∀ x W,W∈𝓝 (p x) → ∃ i,p x∈interior (box i) ∧ box i⊆W) :
    CostalkFlagProducts.StableRead U p k ν := by
  refine CostalkFlagProducts.stable_from_boxes U p k ν box sheet nearby ?_ ?_
  · intro x W hW
    obtain ⟨i,hi,small⟩ := basis x W hW
    have h : p ⁻¹' box i ∈ 𝓝 x :=
      p.hom.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
    exact ⟨i,mem_interior_iff_mem_nhds.mpr (mem_of_superset h (covers i)),small⟩
  · intro i w
    have single : ({signs i w} : Set Sheet)∈𝓝 (signs i w) := (isOpen_discrete _).mem_nhds rfl
    filter_upwards [(signs i).continuous.continuousAt.preimage_mem_nhds single] with y hy
    have eq : signs i y=signs i w := hy
    exact (number i).injective (((reads i).atPoint y).trans ((congrArg Subtype.val eq).trans ((reads i).atPoint w).symm))

abbrev operatorProductChart {I V : Type} [Fintype I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (R : I → ℝ) (hR : ∀ i, 0 < R i) (a : EnergySphereProduct (V := V) R)
    (W : Type) [topW : TopologicalSpace W] :
    OpenPartialHomeomorph (EnergyTangentProduct a.val × W) (EnergySphereProduct (V := V) R × W) :=
  (energyProductHemisphere R hR a).prod (OpenPartialHomeomorph.refl W)

private theorem operatorProductCenter {I V : Type} [Fintype I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (R : I → ℝ) (hR : ∀ i, 0 < R i)
    (W : Type) [topW : TopologicalSpace W] (v : EnergySphereProduct (V := V) R × W) :
    let e := operatorProductChart R hR v.1 W
    let a : EnergyTangentProduct v.1.val × W := (0,v.2)
    a ∈ e.source ∧ e a = v :=
  ⟨⟨mem_univ _,mem_univ _⟩,Prod.ext (energyChart_center R hR v.1) rfl⟩

abbrev operatorTangentNS {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v) := inferInstance

abbrev operatorProductNS {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v × W) := inferInstance

-- Resolve finite dimensionality with an arbitrary inner product space.
-- The product component W need not expose its polynomial coordinates.
abbrev operatorTangentFinite {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (v : ι → V) :
    FiniteDimensional ℝ (EnergyTangentProduct v) := inferInstance

abbrev operatorProductFinite {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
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
-- Some maps use the explicit symmetric square, others its bundle fiber.
-- Keep the model instances without registering square topology for every type.
private abbrev operatorModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev operatorModelSpace : NormedSpace ℝ (SymmetricSquare E₀) :=
  inferInstance
private abbrev operatorModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) :=
  inferInstance
end StressFiberNorms
attribute [local instance] operatorModelNorm operatorModelSpace operatorModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)

local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
abbrev operatorChartGood (a : Sphere) : Set (EnergyTangentProduct a.val × Pol) :=
  {p | ∀ α : Angles,Surjective (compression (energyHemisphereFamily R a.val p.1) p.2 α)}

local notation:max "good" a:max => operatorChartGood
  (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a
local notation "remaining" => remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
abbrev normalRoomAmbientGood : Set (Sphere × Pol) :=
  {p | (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (p.1.val i)).range) ∧
    ∀ angle : Torus (n/20),Surjective (compression p.1.val p.2 angle)}

local notation "ambientGood" => normalRoomAmbientGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (normalRoomRestriction (X := Sphere × Pol) remaining ambientGood)
local notation:max "hemi" a:max => operatorProductChart (topW := Pi.topologicalSpace) R hR a Pol

open IntegralOrientationCover ResidualOrientationCover
abbrev normalRoomDomain : Set remaining := (trueGood)ᶜ
local notation "Disc" => normalRoomDomain (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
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

-- Fix the ambient orientation atlas before forming its pullback.
abbrev normalRoomAtlas :
    @Atlas Mk Mk (inferInstanceAs (TopologicalSpace Mk))
      (fun m₀ : Mk => Orientation m₀)
      (fun m₀ : Mk => AddSubgroup.toAddCommGroup (Orientation m₀)) :=
  NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
    (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
    x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

local notation "full" => normalRoomAtlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s b hf hs metric hn inj η frames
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
abbrev normalRoomChosenMark : C(Disc,Mk) :=
  normalRoomFullMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hs metric η frames canonical

local notation "μ" => normalRoomChosenMark (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames

abbrev normalRoomLift : Type := Atlas.PullbackTotal full μ
local notation "Lift" => normalRoomLift (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "roomPrimitive" => normalPullbackPrimitive
  (B := ↥(Disc)) (X := Mk) (I := Mk)
  (L := fun m₀ : Mk => ↥(Orientation m₀))
  (gL := fun m₀ => AddSubgroup.toAddCommGroup (Orientation m₀)) full μ
abbrev normalRoomDeck : TopCat.of Lift ⟶ TopCat.of Lift := fullFlip full μ
local notation "deckFull" => normalRoomDeck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

abbrev normalRoomFoot : TopCat.of Lift ⟶ TopCat.of remaining :=
  fullEnergyCarrierFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "foot" => normalRoomFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

theorem normalRoomFoot_deck (w : Lift) : foot (deckFull w) = foot w := rfl

abbrev normalRoomPatches : Type _ := (t : Disc) → Patch (At t) (PolAt t)

variable (H : normalRoomPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R)

private abbrev normalRoomGuard (t : Disc) : Set (ModelAt t) :=
  fullEnergyRoomGuard (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H t

local notation "guardAt" => normalRoomGuard (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "coordAt" => (fun t : Disc => EnergyOrientationPatch.coord (H t))

include hR hf hs hn inj frames in
theorem normalRoomOpen : IsOpen remaining :=
  isOpen_remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs

local notation "keptOpen" => normalRoomOpen (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "Idx" => FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

abbrev normalRoomSets : Idx → Set remaining :=
  fun i => normalSetAtIndex i

-- Infer the base from the entire rectangle rather than rebuilding
-- the inner-product data of its coordinate space at each application.
abbrev normalRoomBase (i : Idx) : Disc := normalBaseAtIndex i
local notation "normalRooms" => normalRoomSets (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

-- RealizedAtlas.carrierNodes uses exactly these preimages with this order.
-- Construct them from the rooms without extracting the diagram from homology.
abbrev normalRoomCarrier :
    Idx →o NestedNormalFlags.Carrier deckFull (TopCat.of remaining) :=
  AmbientBasis.nodes (X := TopCat.of Lift) (B := TopCat.of remaining) (I := Idx)
    deckFull foot
    (normalRoomFoot_deck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
    normalRooms (fun _ _ h => h)

local notation "carrier" => normalRoomCarrier (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

open IntegralOrientationCover IncidenceOrientation NormalDisk NormalHomologyDegrees
open ResidualHomologyPatch NormalHomologyCostalk DiscriminantCostalkTransport SignedNormalChainComparison
open SingularChainComparison LocalRelativeHomology OriginalNormalProductComparison SignedSubspaceChains
open SingularSubdivision.Realization NestedNormalFlags NormalCostalkEvaluation SignedSingular NormalChains

local notation:max "NChart" j:max => normalChart (At j) (PolAt j) (H j)
local notation:max "place" i:max t:max => OpenPartialHomeomorph.symm (chartAtMark (i : Disc)) (Subtype.val (Subtype.val (t : Disc)))

-- The residual test uses only zero in the target. Convert it once on
-- the original chart, before constructing any room or asking for a radius.
private theorem normalRoomResidual (t : Disc) :
    ∀ᶠ p in 𝓝 (origin t), ∀ h : (chartAtMark t) p ∈ remaining,
      ((⟨(chartAtMark t) p,h⟩ : remaining) ∈ trueGood ↔ (H t).germ.residual p ≠ 0) := by
  have near := fullEnergyRoom_sign (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H t
  exact near.mono fun p hp h =>
    (hp h).trans (normalResidualTest ((H t).coord.normal_coordinate p))

set_option maxHeartbeats 960000 in
private theorem normalRoomFilters :
    NormalRoomFilters (I := Idx) (X := ↥remaining) normalRooms (fun t : Disc => t.val) := by
  refine normalResidualBox (base := fun t : Disc => t.val) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun t => t.property
  · exact fun t => (operatorProductCenter (topW := Pi.topologicalSpace) R hR Pol t.val.val).1
  · exact fun t => (operatorProductCenter (topW := Pi.topologicalSpace) R hR Pol t.val.val).2
  · exact keptOpen
  · exact fullEnergyRoomGuard_near (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
  · exact normalRoomResidual (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H

local notation "roomFilters" => normalRoomFilters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

theorem normalRoomNear (i : Idx) (t : Disc) (hit : t.val ∈ normalRooms i) :
    normalRooms i ∈ 𝓝 t.val :=
  (roomFilters).near i t hit

local notation:max "nearZ" i:max t:max h:max => normalRoomNear (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i t h

local notation "orient" => (fun t : Disc => Orientation ((μ) t))

theorem normalRoomBasis (t : Disc) (V : Set remaining) (hV : V∈𝓝 t.val) :
    normalBasisAt (X := ↥remaining) normalRooms t.val V :=
  (roomFilters).basis t V hV

local notation "roomTop" => (fun i : Disc =>
  roomChartTopology (topW := Pi.topologicalSpace) (Subtype.val (At i)) Pol)

-- The transported primitive is computed in the original atlas fiber.
-- Keep the dependent pair in that abstract fiber until the field is used.
private abbrev normalRoomPrimitiveLaw {B : Type} {X I : Type*}
    [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type*} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type*} [gN : ∀ t, AddCommGroup (N t)]
    (S : Atlas (ι := I) L) (p : B → X) (T : Atlas (ι := B) N)
    (ξ : ∀ t, L (p t) ≃+ N t) (e : Atlas.PullbackTotal S p ≃ₜ T.Total) : Prop :=
  ∀ w : Atlas.PullbackTotal S p,
    (⟨T.proj (e w),(T.primitive (e w)).val⟩ : Σ t : B, N t) =
      ⟨w.val.1,ξ w.val.1 (normalPullbackPrimitive S p w)⟩

-- Keep the sheet application on the two sides of the specialization.
-- Reducing a trivialization after inserting the analytic model would
-- force the kernel to compare the underlying costalk chain complexes.
private theorem normalSheetPullbackAt {B X I : Type}
    [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type} [gN : ∀ t, AddCommGroup (N t)]
    (S₀ : Atlas (ι := I) L) (p : B → X) (T : Atlas (ι := B) N)
    (ξ : ∀ t, L (p t) ≃+ N t) (e : Atlas.PullbackTotal S₀ p ≃ₜ T.Total)
    (project : ∀ w, T.proj (e w) = w.val.1)
    (law : normalRoomPrimitiveLaw S₀ p T ξ e)
    (j : B) (A : Set (Atlas.PullbackTotal S₀ p))
    (inside : ∀ w : A, w.val.val.1 ∈ T.domain j) (w : A) :
    (normalSheetOn T e (fun v => v.val.1) project j A inside w).val =
      T.read j w.val.val.1 (ξ w.val.val.1 (normalPullbackPrimitive S₀ p w.val)) :=
  normalAtlasNumber T j (e w.val) w.val.val.1 _ (law w.val)

private theorem normalSheetPullbackFlip {B X I : Type}
    [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type} [gN : ∀ t, AddCommGroup (N t)]
    (S₀ : Atlas (ι := I) L) (p : B → X) (T : Atlas (ι := B) N)
    (e : Atlas.PullbackTotal S₀ p ≃ₜ T.Total)
    (project : ∀ w, T.proj (e w) = w.val.1)
    (law : ∀ w, e (Atlas.pullbackNeg S₀ p w) = T.deck (e w))
    (j : B) (A : Set (Atlas.PullbackTotal S₀ p))
    (inside : ∀ w : A, w.val.val.1 ∈ T.domain j) (w w' : A)
    (move : w'.val = Atlas.pullbackNeg S₀ p w.val) :
    normalSheetOn T e (fun v => v.val.1) project j A inside w' =
      IntegralOrientationCover.flip (normalSheetOn T e (fun v => v.val.1) project j A inside w) :=
  normalAtlasFlip T j (e w.val) (e w'.val) ((congrArg e move).trans (law w.val))

-- Keep the read and deck laws attached to exactly the same sheet.
structure NormalSignedSheet (A : Type) [TopologicalSpace A]
    (flip : A → A) (read : A → ℤ) where
  sheet : C(A,Sheet)
  value : ∀ w, (sheet w).val = read w
  deck : ∀ w, sheet (flip w) = IntegralOrientationCover.flip (sheet w)

-- Combine the atlas and numeric readings at an abstract sheet.
-- The concrete pullback is used once, after the pointwise law.
private theorem normalSignedAtSheet {X P T : Type}
    [TopologicalSpace X] [TopologicalSpace P]
    (G : Set P) (base : T → P) (coord : X → T) (k : ℕ)
    (ν : ∀ x, costalk G (base (coord x)) k) (V : Set P) (A : Set X)
    (hit : ∀ w : A, base (coord w.val) ∈ V)
    (nh : ∀ t, base t ∈ V → V ∈ 𝓝 (base t))
    (number : localGroup G V k ≃+ ℤ)
    (read : ∀ t, costalk G (base t) k ≃+ ℤ)
    (room : ∀ t (h : base t ∈ V) (v : costalk G (base t) k),
      number (v.val ⟨V,nh t h⟩) = read t v)
    {flip : A → A}
    (D₀ : NormalSignedSheet A flip (fun w => read (coord w.val) (ν w.val))) :
    NormalSignedValue G (fun x => base (coord x)) k ν V A
      (fun w => nh (coord w.val) (hit w)) number D₀.sheet :=
  ⟨fun w => (room (coord w.val) (hit w) (ν w.val)).trans (D₀.value w).symm⟩

private def normalSheetFromCover {B X I : Type}
    [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type} [gN : ∀ t, AddCommGroup (N t)]
    (S₀ : Atlas (ι := I) L) (p : B → X) (T : Atlas (ι := B) N)
    (ξ : ∀ t, L (p t) ≃+ N t) (e : Atlas.PullbackTotal S₀ p ≃ₜ T.Total)
    (project : ∀ w, T.proj (e w) = w.val.1)
    (law : normalRoomPrimitiveLaw S₀ p T ξ e)
    (minus : ∀ w, e (Atlas.pullbackNeg S₀ p w) = T.deck (e w))
    (j : B) (A : Set (Atlas.PullbackTotal S₀ p))
    (inside : ∀ w : A, w.val.val.1 ∈ T.domain j)
    (flip : A → A) (move : ∀ w, (flip w).val = Atlas.pullbackNeg S₀ p w.val) :
    NormalSignedSheet A flip (fun w =>
      T.read j w.val.val.1 (ξ w.val.val.1 (normalPullbackPrimitive S₀ p w.val))) where
  sheet := normalSheetOn T e (fun v => v.val.1) project j A inside
  value := normalSheetPullbackAt S₀ p T ξ e project law j A inside
  deck := fun w =>
    normalSheetPullbackFlip S₀ p T e project minus j A inside w (flip w) (move w)

-- Keep the coefficient evaluation under a single head in both the
-- numerical identity and the physical reading of that identity.
private def normalReadPrimitive {B X I : Type}
    [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type} [gN : ∀ t, AddCommGroup (N t)]
    (S₀ : Atlas (ι := I) L) (p : B → X)
    (ξ : ∀ t, L (p t) ≃+ N t) (w : Atlas.PullbackTotal S₀ p) : N w.val.1 :=
  ξ w.val.1 (normalPullbackPrimitive S₀ p w)

-- The transport to the local group can be proved once on an abstract
-- pullback. The chart and the normalization must use the same origin.
theorem normalCountFromCover {P B X I : Type}
    [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type} [gL : ∀ x, AddCommGroup (L x)]
    (G : Set P) (base : B → P) (k : ℕ)
    (S₀ : Atlas (ι := I) L) (p : B → X)
    (T : Atlas (ι := B) (fun t => costalk G (base t) k))
    (ξ : ∀ t, L (p t) ≃+ costalk G (base t) k)
    (e : Atlas.PullbackTotal S₀ p ≃ₜ T.Total)
    (project : ∀ w, T.proj (e w) = w.val.1)
    (law : normalRoomPrimitiveLaw S₀ p T ξ e)
    (minus : ∀ w, e (Atlas.pullbackNeg S₀ p w) = T.deck (e w))
    (j : B) (A : Set (Atlas.PullbackTotal S₀ p))
    (inside : ∀ w : A, w.val.val.1 ∈ T.domain j)
    (flip : A → A) (move : ∀ w, (flip w).val = Atlas.pullbackNeg S₀ p w.val)
    (V : Set P) (hit : ∀ w : A, base w.val.val.1 ∈ V)
    (nh : ∀ t, base t ∈ V → V ∈ 𝓝 (base t))
    (number : localGroup G V k ≃+ ℤ)
    (room : ∀ t (h : base t ∈ V) (v : costalk G (base t) k),
      number (v.val ⟨V,nh t h⟩) = T.read j t v) :
    NormalSignedValue (X := Atlas.PullbackTotal S₀ p) G (fun w => base w.val.1) k
      (normalReadPrimitive S₀ p ξ) V A
      (fun w => nh w.val.val.1 (hit w)) number
      (normalSheetFromCover S₀ p T ξ e project law minus j A inside flip move).sheet :=
  normalSignedAtSheet G base (fun w : Atlas.PullbackTotal S₀ p => w.val.1) k
    (normalReadPrimitive S₀ p ξ)
    V A hit nh number (T.read j) room
    (normalSheetFromCover S₀ p T ξ e project law minus j A inside flip move)

-- The two expansions below are definitionally the read and deck
-- equations. They avoid forcing reduction of the analytic atlas.
private abbrev NormalSignedSheet.readLaw {A : Type} [TopologicalSpace A]
    {flip : A → A} {read : A → ℤ} (D₀ : NormalSignedSheet A flip read) : Prop :=
  ∀ w, (D₀.sheet w).val = read w

private abbrev NormalSignedSheet.deckLaw {A : Type} [TopologicalSpace A]
    {flip : A → A} {read : A → ℤ} (D₀ : NormalSignedSheet A flip read) : Prop :=
  ∀ w, D₀.sheet (flip w) = IntegralOrientationCover.flip (D₀.sheet w)

-- Build the field types in the abstract cover before inserting the energy
-- spaces. The public constructor still takes all eight original entries.
private structure NormalOrientationFields where
  atlasType : Type
  coefficientType : Type
  coverType : atlasType → Type
  projectionLaw : ∀ T, coverType T → Prop
  minusLaw : ∀ T, coverType T → Prop
  primitiveLaw : ∀ T, coefficientType → coverType T → Prop
  domainLaw : atlasType → Prop
  readingLaw : atlasType → Prop

private abbrev orientationFieldsOfCover {B X I : Type}
    [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type} [gN : ∀ t, AddCommGroup (N t)]
    (S₀ : Atlas (ι := I) L) (p : B → X)
    (dom : (B → Set B) → Prop) (reads : Atlas (ι := B) N → Prop) :
    NormalOrientationFields where
  atlasType := Atlas (ι := B) N
  coefficientType := ∀ t, L (p t) ≃+ N t
  coverType := fun T => Atlas.PullbackTotal S₀ p ≃ₜ T.Total
  projectionLaw := fun T e => ∀ w : Atlas.PullbackTotal S₀ p, T.proj (e w) = w.val.1
  minusLaw := fun T e => ∀ w : Atlas.PullbackTotal S₀ p, e (Atlas.pullbackNeg S₀ p w) = T.deck (e w)
  primitiveLaw := fun T ξ e => normalRoomPrimitiveLaw S₀ p T ξ e
  domainLaw := fun T => dom T.domain
  readingLaw := reads

-- Keep the dependent row, including the marked coefficient comparison,
-- on abstract chart spaces. The two projections of that row are taken
-- here, before the energy atlas or the homology spaces are inserted.
private structure NormalAtlasSource where
  fields : NormalOrientationFields
  supply : Prop
  build : ∀ (Result : Type),
    (∀ (T : fields.atlasType) (ξ : fields.coefficientType) (e : fields.coverType T),
       fields.projectionLaw T e → fields.minusLaw T e → fields.primitiveLaw T ξ e →
       fields.domainLaw T → fields.readingLaw T → Result) →
    supply → Nonempty Result

section
set_option autoImplicit false
-- Eliminate the retained family at its abstract index. No specialised
-- cover, fibre or chart row is destructured in the energy theorem.
private abbrev normalAtlasAssembly (F : NormalOrientationFields) (A : Type) :=
  ∀ (T : F.atlasType) (ξ : F.coefficientType) (e : F.coverType T),
    F.projectionLaw T e → F.minusLaw T e → F.primitiveLaw T ξ e →
    F.domainLaw T → F.readingLaw T → A

private theorem normalAtlasFromFamily {D₀ : Type*}
    (family : D₀ → NormalAtlasSource) (target : D₀ → Type)
    (assemble : ∀ j : D₀, normalAtlasAssembly (family j).fields (target j))
    (given : ∃ j, (family j).supply) : ∃ j, Nonempty (target j) := by
  obtain ⟨j,one⟩ := given
  exact ⟨j,(family j).build (target j) (assemble j) one⟩

end

private abbrev normalSourceOfCover {B : Type} {X Y I : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    {P : B → Type} [topP : ∀ i, TopologicalSpace (P i)]
    {L : X → Type} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type} [gN : ∀ t, AddCommGroup (N t)]
    {Local : (i : B) → P i → Type} [gLocal : ∀ i p, AddCommGroup (Local i p)]
    (S : Atlas (ι := I) L) (ν : B → X)
    (q : B → Y)
    (E : (i : B) → OpenPartialHomeomorph (P i) Y)
    (U : (i : B) → Set (P i))
    (Hit : (i : B) → P i → B → Prop) (Bad : (i : B) → P i → Prop)
    (coeff : ∀ i p, p ∈ U i → ∀ t, Hit i p t → Bad i p → L (ν t) ≃+ Local i p)
    (read : ∀ i p, p ∈ U i → Bad i p → Local i p ≃+ ℤ)
    (lift₀ : ∀ i p t, E i p = q t → Local i p ≃+ N t) : NormalAtlasSource where
  fields := orientationFieldsOfCover (B := B) (X := X) (I := I) (L := L) (N := N)
    S ν (roomChartDomain (P := P) q E U)
    (fun T => roomChartRead (P := P) (N := N) (Local := Local) T q E U Bad read lift₀)
  supply :=
    ∃ (T : Atlas (ι := B) N) (ξ : ∀ t, L (ν t) ≃+ N t)
      (e : Atlas.PullbackTotal S ν ≃ₜ T.Total),
      IsCoveringMap T.proj ∧ (∀ a, T.proj (e a) = a.val.1) ∧
      (∀ a, e (Atlas.pullbackNeg S ν a) = T.deck (e a)) ∧
      (∀ a, (⟨T.proj (e a),(T.primitive (e a)).val⟩ : Σ t : B, N t) =
        ⟨a.val.1,ξ a.val.1 (normalPullbackPrimitive S ν a)⟩) ∧
      ∀ i t : B,
        let p := (E i).symm (q t)
        ∀ (ht : q t ∈ (E i).target) (hp : p ∈ U i), t ∈ T.domain i ∧
          (∀ (hi : Hit i p t) (bi : Bad i p) w,
            ξ t w = lift₀ i p t ((E i).right_inv ht) (coeff i p hp t hi bi w)) ∧
          ∀ (bi : Bad i p) v,
            T.read i t v = read i p hp bi ((lift₀ i p t ((E i).right_inv ht)).symm v)
  build := by
    intro Result make supply
    obtain ⟨T,ξ,e,_,project,minus,primitive,rows⟩ := supply
    exact ⟨make T ξ e project minus primitive
      (fun i t ht hp => (rows i t ht hp).1)
      (fun i t ht hp => (rows i t ht hp).2.2)⟩

local notation "roomHit" => fullEnergyMarkedRoot (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation:max "roomCoefficient" a:max u:max H:max => EnergyOrientationPatch.coefficient (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs H

private abbrev normalNativeSource : NormalAtlasSource :=
  normalSourceOfCover (B := ↥Disc) (X := Mk) (I := Mk) (Y := Sphere × Pol)
    (P := ModelAt) (topP := roomTop)
    (L := fun m₀ : Mk => ↥(Orientation m₀))
    (gL := fun m₀ => AddSubgroup.toAddCommGroup (Orientation m₀))
    (N := fun t : Disc => ↥(costalk trueGood t.val cDim))
    (Local := fun (i : Disc) (p : ModelAt i) => ↥(costalk (good (At i)) p cDim))
    (gN := fun t => AddSubgroup.toAddCommGroup (costalk trueGood t.val cDim))
    (gLocal := fun i p => AddSubgroup.toAddCommGroup (costalk (good (At i)) p cDim))
    full μ (fun t : Disc => t.val.val) chartAtMark (fun i => (H i).domain)
    (fun i p t => roomHit (energyHemisphereFamily R (At i).val p.1) p.2 ((μ) t))
    (fun i p => p ∉ good (At i))
    (fun i p hp t => roomCoefficient (At i) (PolAt i) (H i) p hp ((μ) t))
    (fun i => patchRead (At i) (PolAt i) (H i))
    (fun i p t eq => retainedChart (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R hR (At i) p t.val eq keptOpen cDim)

private def normalNativeFields : NormalOrientationFields :=
  (normalNativeSource (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hs metric hn inj η frames H).fields

local notation "roomFields" => normalNativeFields (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H

-- During automatic recursor, SizeOf and injectivity generation only
-- the eight field types are needed. Avoid expanding the energy atlas.
section
attribute [local irreducible] normalNativeFields
set_option backward.isDefEq.respectTransparency true
-- This structure records the original atlas and laws. It has no recursive
-- arguments and is used only by projecting those eight fields.
set_option genSizeOf false
set_option genInjectivity false

/-- All entries are supplied together by the original regular-energy
generator cover. The last coordinate identity is imposed at each
point of the chart domain. -/
structure FullRoomOrientation : Type where
  atlas : (roomFields).atlasType
  coefficient : (roomFields).coefficientType
  cover : (roomFields).coverType atlas
  project : (roomFields).projectionLaw atlas cover
  minus : (roomFields).minusLaw atlas cover
  primitive : (roomFields).primitiveLaw atlas coefficient cover
  domain : (roomFields).domainLaw atlas
  read : (roomFields).readingLaw atlas

-- Build the public constructor while its field types are still sealed.
-- This avoids comparing the dependent projections with the retained
-- generator cover separately for each constructor argument.
private def normalRoomAssembly : normalAtlasAssembly roomFields
    (FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H) :=
  fun T ξ e proj neg value dom read => ⟨T,ξ,e,proj,neg,value,dom,read⟩

end

attribute [reducible] normalNativeFields

local notation:max "Orients" L:max => FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames L

theorem exists_fullRoomOrientation : ∃ L : (t : Disc) → Patch (At t) (PolAt t),Nonempty (Orients L) := by
  exact normalAtlasFromFamily (D₀ := (t : Disc) → Patch (At t) (PolAt t))
    (normalNativeSource (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames)
    (fun L => Orients L)
    (normalRoomAssembly (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames)
    (retained_energy_generator_cover (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
      x s c b R hR hf hs metric hn inj η frames)

variable (S : FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H)

include S in
def fullEnergyPrimitive (w : Lift) : costalk trueGood w.val.1.val cDim :=
  normalReadPrimitive full μ S.coefficient w

local notation "prim" => fullEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S
-- A room on the cover is the full preimage of its base rectangle.
-- Keep the order-homomorphism projection out of the sheet computations.
local notation:max "liftedRoom" i:max => (Set.preimage foot (normalRooms i))
local notation:max "X₀" i:max => TopCat.of (liftedRoom i)
local notation:max "π₀" i:max => (fun w : X₀ i => Prod.fst (Subtype.val (Subtype.val w)))
local notation:max "τ₀" i:max => SignedSubspaceChains.deck deckFull (liftedRoom i) (Subtype.property (carrier i))

-- The room index projects to an actual base point. Supply the
-- four-column inner product before elaborating that projection.
abbrev operatorColumnInner (y : M) :
    InnerProductSpace ℝ (EnergyColumnSpace (Nrm y)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : Fin 4 => Nrm y)

attribute [local instance 2300] operatorColumnInner
set_option synthInstance.maxHeartbeats 165000
set_option maxHeartbeats 1500000

-- Avoid repeatedly walking the shared dependent types in the
-- unused-section-variable warning. The kernel still checks each declaration.
set_option linter.unusedSectionVars false

local notation:max "baseIndex" j:max => normalRoomBase (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H j

include S in
theorem normalRoomInside (i : Idx) (w : liftedRoom i) :
    w.val.val.1 ∈ S.atlas.domain (baseIndex i) :=
  S.domain (baseIndex i) w.val.val.1 w.property.1 (i.guard_inside w.property.2).1

local notation:max "domainAt" j:max => normalRoomInside (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S j

include S in
def normalRoomSignedSheet (i : Idx) :=
  normalSheetFromCover full μ S.atlas S.coefficient S.cover S.project S.primitive S.minus
    (baseIndex i) (liftedRoom i) (domainAt i) (fun w => τ₀ i w) (fun _ => rfl)

local notation:max "chartData" j:max => normalRoomSignedSheet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S j

include S in
def fullRoomSheet (i : Idx) : C(X₀ i,Sheet) :=
  (chartData i).sheet

local notation "χ" => fullRoomSheet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S

section

/-- At every point, the chosen sheet has the signed reading of the pulled-back
primitive in this chart. The abbreviation expands to the equation for all points. -/
theorem fullRoomSheet_at (i : Idx) :
    (chartData i).readLaw :=
  (chartData i).value

/-- Pullback negation flips the chosen sheet at every point in the room. -/
theorem fullRoomSheet_deck (i : Idx) :
    (chartData i).deckLaw :=
  (chartData i).deck
end

#print axioms normalRoomRestriction
#print axioms normalSetAtIndex
#print axioms normalResidualBox
#print axioms normalRoomOpen
#print axioms normalRoomBasis
#print axioms normalVertexByReading
#print axioms normalPullbackPrimitive
#print axioms normalSheetOn
#print axioms normalBaseOn
#print axioms normalStability
#print axioms normalRoomAmbientGood
#print axioms normalRoomFullMark
#print axioms normalRoomAtlas
#print axioms normalRoomChosenMark
#print axioms normalRoomLift
#print axioms normalRoomDeck
#print axioms normalRoomPatches
#print axioms normalRoomFoot
#print axioms normalRoomFoot_deck
#print axioms normalRoomGuard
#print axioms normalRoomCarrier
#print axioms normalRoomPrimitiveLaw
#print axioms FullRoomOrientation
#print axioms exists_fullRoomOrientation
#print axioms fullEnergyPrimitive
#print axioms fullRoomSheet
#print axioms fullRoomSheet_at
#print axioms fullRoomSheet_deck

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
