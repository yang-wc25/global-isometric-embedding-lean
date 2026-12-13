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
private structure NormalSignedValue {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    (G : Set P) (p : X → P) (k : ℕ) (ν : ∀ x, costalk G (p x) k)
    (V : Set P) (A : Set X) (nh : ∀ w : A, V ∈ 𝓝 (p w.val))
    (number : localGroup G V k ≃+ ℤ) (signs : C(A,Sheet)) : Prop where
  atPoint : ∀ w : A, number ((ν w.val).val ⟨V,nh w⟩) = (signs w).val

-- Compose the two equalities before specializing to a pullback point.
-- The middle integer uses the very same atlas map on the very same fiber.
private theorem normalSignedValueOfAtlas {X P T : Type}
    [TopologicalSpace X] [TopologicalSpace P]
    (G : Set P) (base : T → P) (coord : X → T) (k : ℕ)
    (ν : ∀ x, costalk G (base (coord x)) k) (V : Set P) (A : Set X)
    (hit : ∀ w : A, base (coord w.val) ∈ V)
    (nh : ∀ t, base t ∈ V → V ∈ 𝓝 (base t))
    (number : localGroup G V k ≃+ ℤ) (signs : C(A,Sheet))
    (read : ∀ t, costalk G (base t) k ≃+ ℤ)
    (room : ∀ t (h : base t ∈ V) (v : costalk G (base t) k),
      number (v.val ⟨V,nh t h⟩) = read t v)
    (sheet : ∀ w : A, (signs w).val = read (coord w.val) (ν w.val)) :
    NormalSignedValue G (fun x => base (coord x)) k ν V A
      (fun w => nh (coord w.val) (hit w)) number signs :=
  ⟨fun w => (room (coord w.val) (hit w) (ν w.val)).trans (sheet w).symm⟩

private theorem normalStability {X P : TopCat.{0}} (U : Set P) (p : X ⟶ P) (k : ℕ)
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

private abbrev operatorProductChart {I V : Type} [Fintype I]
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
private abbrev operatorChartGood (a : Sphere) : Set (EnergyTangentProduct a.val × Pol) :=
  {p | ∀ α : Angles,Surjective (compression (energyHemisphereFamily R a.val p.1) p.2 α)}

local notation:max "good" a:max => operatorChartGood
  (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a
local notation "remaining" => remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
private abbrev normalRoomAmbientGood : Set (Sphere × Pol) :=
  {p | (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (p.1.val i)).range) ∧
    ∀ angle : Torus (n/20),Surjective (compression p.1.val p.2 angle)}

local notation "ambientGood" => normalRoomAmbientGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (normalRoomRestriction (X := Sphere × Pol) remaining ambientGood)
local notation:max "hemi" a:max => operatorProductChart (topW := Pi.topologicalSpace) R hR a Pol

open IntegralOrientationCover ResidualOrientationCover
private abbrev normalRoomDomain : Set remaining := (trueGood)ᶜ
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
private abbrev normalRoomAtlas :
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
private abbrev normalRoomChosenMark : C(Disc,Mk) :=
  normalRoomFullMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hs metric η frames canonical

local notation "μ" => normalRoomChosenMark (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames

private abbrev normalRoomLift : Type := Atlas.PullbackTotal full μ
local notation "Lift" => normalRoomLift (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "roomPrimitive" => normalPullbackPrimitive
  (B := ↥(Disc)) (X := Mk) (I := Mk)
  (L := fun m₀ : Mk => ↥(Orientation m₀))
  (gL := fun m₀ => AddSubgroup.toAddCommGroup (Orientation m₀)) full μ
private abbrev normalRoomDeck : TopCat.of Lift ⟶ TopCat.of Lift := fullFlip full μ
local notation "deckFull" => normalRoomDeck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

private abbrev normalRoomFoot : TopCat.of Lift ⟶ TopCat.of remaining :=
  fullEnergyCarrierFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "foot" => normalRoomFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

private theorem normalRoomFoot_deck (w : Lift) : foot (deckFull w) = foot w := rfl

private abbrev normalRoomPatches : Type _ := (t : Disc) → Patch (At t) (PolAt t)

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
private theorem normalRoomOpen : IsOpen remaining :=
  isOpen_remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs

local notation "keptOpen" => normalRoomOpen (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "Idx" => FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

private abbrev normalRoomSets : Idx → Set remaining :=
  fun i => normalSetAtIndex i

local notation "normalRooms" => normalRoomSets (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

-- RealizedAtlas.carrierNodes uses exactly these preimages with this order.
-- Construct them from the rooms without extracting the diagram from homology.
private abbrev normalRoomCarrier :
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

private theorem normalRoomNear (i : Idx) (t : Disc) (hit : t.val ∈ normalRooms i) :
    normalRooms i ∈ 𝓝 t.val :=
  (roomFilters).near i t hit

local notation:max "nearZ" i:max t:max h:max => normalRoomNear (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i t h

local notation "orient" => (fun t : Disc => Orientation ((μ) t))

private theorem normalRoomBasis (t : Disc) (V : Set remaining) (hV : V∈𝓝 t.val) :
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
private structure NormalSignedSheet (A : Type) [TopologicalSpace A]
    (flip : A → A) (read : A → ℤ) where
  sheet : C(A,Sheet)
  value : ∀ w, (sheet w).val = read w
  deck : ∀ w, sheet (flip w) = IntegralOrientationCover.flip (sheet w)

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
  S.coefficient w.val.1 (roomPrimitive w)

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
private abbrev operatorColumnInner (y : M) :
    InnerProductSpace ℝ (EnergyColumnSpace (Nrm y)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : Fin 4 => Nrm y)

attribute [local instance 2300] operatorColumnInner
set_option synthInstance.maxHeartbeats 165000
set_option maxHeartbeats 830000

-- Avoid repeatedly walking the shared dependent types in the
-- unused-section-variable warning. The kernel still checks each declaration.
set_option linter.unusedSectionVars false

-- Infer the base from the entire rectangle rather than rebuilding
-- the inner-product data of its coordinate space at each application.
private abbrev normalRoomBase (i : Idx) : Disc := normalBaseAtIndex i
local notation:max "baseIndex" j:max => normalRoomBase (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H j

include S in
private theorem normalRoomInside (i : Idx) (w : liftedRoom i) :
    w.val.val.1 ∈ S.atlas.domain (baseIndex i) :=
  S.domain (baseIndex i) w.val.val.1 w.property.1 (i.guard_inside w.property.2).1

local notation:max "domainAt" j:max => normalRoomInside (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S j

include S in
private def normalRoomSignedSheet (i : Idx) :=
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

-- Compare the moved vertex with a prescribed local class before
-- specializing the rectangle to the energy chart and its coefficient group.
section
open FlagStarRows.ClosedIncidence
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
private theorem normalVertexOnRectangle
    {P Y B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace B]
    {F : P → Y} {a : P} {O : Set P} {G V : Set B} {X : TopCat.{0}}
    (D₀ : ResidualCoordinates F a O) (U : Set P)
    (ok : ∀ p ∈ D₀.chart.source, p ∈ U ↔ (D₀.chart p).2 ≠ 0)
    (r : RadiusPair D₀) (k : ℕ)
    (box : originalPair D₀ U r.s r.r ≅ neighborhoodPair G V)
    (number : (integral k).obj (normalPair Y) ≃+ ℤ)
    (τ : X ⟶ X) (A : Operator τ k (originalPair D₀ U r.s r.r))
    (σ : Simplex X 0) (v : localGroup G V k) (j : ℤ)
    (read₀ : (integral k).map (ResidualHomologyPatch.read D₀ U ok r.s r.r)
      (classOf _ k (atVertex A σ)) = j • (number.symm 1))
    (signed₀ : ((NormalOrientationClass.underlyingGroup ((integral k).mapIso box.symm ≪≫
      fullIso D₀ U ok r.s r.r r.hs r.hr r.box k)).trans number) v = j) :
    classOf _ k (atVertex (move box.hom A) σ) = v :=
  normalVertexByReading
    (NormalOrientationClass.underlyingGroup ((integral k).mapIso box))
    (NormalOrientationClass.underlyingGroup (fullIso D₀ U ok r.s r.r r.hs r.hr r.box k))
    number (classOf _ k (atVertex A σ)) _ v j
    (OriginalNormalProductComparison.move_vertex box.hom A σ)
    (RealizedRoomReadings.fullIso_of_read D₀ U ok r k (classOf _ k (atVertex A σ)) read₀)
    signed₀.symm

-- A single moved product and its signed vertex formula. The formula
-- is proved using the very operator appearing in this record.
private structure NormalMovedProduct {B : Type} [TopologicalSpace B]
    (G V : Set B) (k : ℕ) (number : localGroup G V k ≃+ ℤ)
    {X : TopCat.{0}} (τ : X ⟶ X) (signs : C(X,Sheet)) where
  mapOp : Operator τ k (neighborhoodPair G V)
  vertex : ∀ (σ : Simplex X 0) (v : localGroup G V k),
    number v = (signs (CostalkFlagProducts.vertexPoint σ)).val →
    classOf _ k (atVertex mapOp σ) = v

-- Convert the neighborhood pair to the flag region on an arbitrary
-- carrier. The conversion needs neither the residual chart nor its inverse.
section CarrierReadings
variable {X P : TopCat.{0}} (τ : X ⟶ X) (G : Set P)
  (N : NestedNormalFlags.Carrier τ P) (k : ℕ)

private theorem normalCarrierAway
    (away : ∀ m : ℕ, m ≠ k → IsZero (NormalChains.Group (neighborhoodPair G N.val.2) m)) :
    ∀ m : ℕ, m ≠ k → IsZero (NormalChains.Group (NestedNormalFlags.region τ G N) m) :=
  away

variable (number : localGroup G N.val.2 k ≃+ ℤ) (signs : C(TopCat.of N.val.1,Sheet))
  (prod₀ : NormalMovedProduct G N.val.2 k number (SignedSubspaceChains.deck τ N.val.1 N.property) signs)

private def normalCarrierOperator :
    Operator (SignedSubspaceChains.deck τ N.val.1 N.property) k (NestedNormalFlags.region τ G N) :=
  prod₀.mapOp

private theorem normalCarrierVertex
    (p : X → P) (ν : ∀ x, costalk G (p x) k)
    (nh : ∀ w : N.val.1, N.val.2 ∈ 𝓝 (p w.val))
    (read : NormalSignedValue (X := X) (P := P) G p k ν N.val.2 N.val.1 nh number signs)
    (σ : Simplex (TopCat.of N.val.1) 0) :
    let w := CostalkFlagProducts.vertexPoint σ
    classOf _ k (atVertex (normalCarrierOperator τ G N k number signs prod₀) σ) =
      (ν w.val).val ⟨N.val.2,nh w⟩ :=
  let w := CostalkFlagProducts.vertexPoint σ
  prod₀.vertex σ ((ν w.val).val ⟨N.val.2,nh w⟩) (read.atPoint w)
end CarrierReadings

-- Restrict the deck identity before inserting the residual coordinates.
private theorem normalBaseDeck {X P Y : TopCat.{0}}
    (τ : X ⟶ X) (p : X ⟶ P) (same : ∀ x, p (τ x) = p x)
    (A : Set X) (inv : SignedExcision.Invariant τ A)
    (tangent : TopCat.of A ⟶ Y)
    (respects : ∀ u v : A, p u.val = p v.val → tangent u = tangent v) :
    ∀ w : A, tangent (SignedSubspaceChains.deck τ A inv w) = tangent w :=
  fun w => respects (SignedSubspaceChains.deck τ A inv w) w (same w.val)

-- Build the edge comparisons once and use these exact comparisons in
-- every stage, before specializing the carrier to the energy rectangles.
private structure NormalFlagExtension {X P : TopCat.{0}} {I : Type} [Preorder I]
    (τ : X ⟶ X) (G : Set P) (N : I →o NestedNormalFlags.Carrier τ P) (k : ℕ)
    (op : ∀ j : I, Operator (SignedSubspaceChains.deck τ (N j).val.1 (N j).property)
      k (NestedNormalFlags.region τ G (N j))) where
  edges : ∀ i j : I, ∀ h : i ≤ j,
    Comparison (upperEdge τ G N op h) (lowerEdge τ G N op h)
  stages : ∀ r : ℕ, Stage τ G N r (k+r) (parity r)

private def normalExtendFlags {X P : TopCat.{0}} {I : Type} [Preorder I]
    (τ : X ⟶ X) (G : Set P) (p : X ⟶ P) (k : ℕ) (ν : ∀ x, costalk G (p x) k)
    (N : I →o NestedNormalFlags.Carrier τ P)
    (nh : ∀ j (w : (N j).val.1), (N j).val.2 ∈ 𝓝 (p w.val))
    (op : ∀ j : I, Operator (SignedSubspaceChains.deck τ (N j).val.1 (N j).property)
      k (NestedNormalFlags.region τ G (N j)))
    (actual : CostalkFlagProducts.Calibrated τ G p k ν N nh op)
    (sq : ∀ w, τ (τ w) = w) (free : ∀ w, τ w ≠ w)
    (away : ∀ j : I, ∀ m : ℕ, k < m → IsZero (NormalChains.Group (NestedNormalFlags.region τ G (N j)) m)) :
    NormalFlagExtension τ G N k op :=
  let edge₀ := CostalkFlagProducts.edge τ G p k ν N nh op actual sq free away
  ⟨edge₀, filtration τ G N sq free op edge₀ away⟩

-- First compute the number and off-degree laws without a sheet.
-- The sheet and its base map enter only through the final constructor.
private structure NormalRectangleData {B : Type} [TopologicalSpace B]
    (G V : Set B) (k : ℕ) (D₁ : TopCat.{0}) where
  number : localGroup G V k ≃+ ℤ
  away : ∀ m : ℕ, m ≠ k → IsZero (NormalChains.Group (neighborhoodPair G V) m)
  enter : ∀ {X : TopCat.{0}} (τ : X ⟶ X) (p : X ⟶ D₁) (signs : C(X,Sheet)),
    (∀ x, p (τ x) = p x) →
    (∀ x, signs (τ x) = IntegralOrientationCover.flip (signs x)) →
    NormalMovedProduct G V k number τ signs

private abbrev normalAssembleRectangle
    {P Y B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace B]
    {F : P → Y} {a : P} {O : Set P} {G V : Set B}
    (D₀ : ResidualCoordinates F a O) (U : Set P)
    (ok : ∀ p ∈ D₀.chart.source, p ∈ U ↔ (D₀.chart p).2 ≠ 0)
    (r : RadiusPair D₀) (k : ℕ)
    (box : originalPair D₀ U r.s r.r ≅ neighborhoodPair G V)
    (number : (integral k).obj (normalPair Y) ≃+ ℤ)
    (positive : 0 < k) (dimension : Module.finrank ℝ Y = k) :
    NormalRectangleData G V k (TopCat.of (ResidualHomologyPatch.Base (F := F) (a := a) r.s)) where
  number := (NormalOrientationClass.underlyingGroup ((integral k).mapIso box.symm ≪≫
    fullIso D₀ U ok r.s r.r r.hs r.hr r.box k)).trans number
  away := fun m neq => IsZero.of_iso (original_off Y k positive dimension m neq)
    ((integral m).mapIso box.symm ≪≫ fullIso D₀ U ok r.s r.r r.hs r.hr r.box m)
  enter := fun {X} τ p signs overBase opp =>
    let generator := number.symm 1
    let originalOp := OriginalNormalProductComparison.original D₀ U ok τ p signs overBase opp
      k positive dimension generator r.hr r.box
    { mapOp := move box.hom originalOp
      vertex := fun σ v eqn =>
        normalVertexOnRectangle (P := P) (Y := Y) (B := B) (G := G) (V := V) (X := X)
          D₀ U ok r k box number τ originalOp σ v (signs (CostalkFlagProducts.vertexPoint σ)).val
          (OriginalNormalProductComparison.read_vertex D₀ U ok τ p signs overBase opp
            k positive dimension generator r.hr r.box σ) eqn }

private theorem normalBaseOn_congr {X : TopCat.{0}} {B P Y : Type} [TopologicalSpace B]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : P → Y} {a : P} {O : Set P} (H : ResidualCoordinates F a O)
    (i : RadiusPair H) (e : OpenPartialHomeomorph P B) (W : Set B)
    (p : X ⟶ TopCat.of W) (A : Set X)
    (inside : ∀ w : A,p w.val∈realized e W (NormalHomologyCostalk.neighborhood H i).val)
    (w w' : A) (eq : p w.val = p w'.val) :
    normalBaseOn H i e W p A inside w = normalBaseOn H i e W p A inside w' := by
  apply Subtype.ext
  exact congrArg (fun t : W => (H.chart (e.symm t.val)).1) eq

-- Keep the chart reading next to the product from which its integer
-- is computed.  In particular the inverse below uses the same germ and
-- the same inclusion as the retained coefficient, in that order.
private structure NormalRetainedRectangle {P Q Y B : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [TopologicalSpace B] {a : P} {U : Set P} {k : ℕ}
    (D₀ : ResidualOrientationCover.Chart Q Y U a k) (positive : 0 < k)
    (e : OpenPartialHomeomorph P B) (W A : Set B) (op : IsOpen W)
    (r : RadiusPair D₀.coordinates) where
  rect : NormalRectangleData (normalRoomRestriction W A)
    (realized e W (NormalHomologyCostalk.neighborhood D₀.coordinates r).val) k
    (TopCat.of (ResidualHomologyPatch.Base (F := D₀.residual) (a := a) r.s))
  -- Keep the base map with its congruence law, before specifying the cover.
  tangent : ∀ {X : TopCat.{0}} (p : X ⟶ TopCat.of W) (L : Set X),
    (∀ w : L,p w.val ∈ realized e W (NormalHomologyCostalk.neighborhood D₀.coordinates r).val) →
    (TopCat.of L ⟶ TopCat.of (ResidualHomologyPatch.Base (F := D₀.residual) (a := a) r.s))
  tangent_eq : ∀ {X : TopCat.{0}} (p : X ⟶ TopCat.of W) (L : Set X)
    (inside : ∀ w : L,p w.val ∈ realized e W (NormalHomologyCostalk.neighborhood D₀.coordinates r).val)
    (w w' : L), p w.val = p w'.val → tangent p L inside w = tangent p L inside w'
  -- Keep the retained discriminant as one subtype. Only the abstract
  -- rectangle constructor transports its complement proof through e.
  lossAt : ∀ t : ↥((normalRoomRestriction W A)ᶜ),
    t.val ∈ realized e W (NormalHomologyCostalk.neighborhood D₀.coordinates r).val →
      e.symm t.val.val ∉ U
  evaluate : ∀ (t : W)
    (hit : t ∈ realized e W (NormalHomologyCostalk.neighborhood D₀.coordinates r).val)
    (loss : t.val ∉ A) (outside : e.symm t.val ∉ U)
    (g : CostalkMapGerms.Germ U A (e.symm t.val) t.val), g.f = e → ∀ (bij : Bijective (g.push k))
    (v : costalk (normalRoomRestriction W A) t k)
    (nh : realized e W (NormalHomologyCostalk.neighborhood D₀.coordinates r).val ∈ 𝓝 t),
    let liftToAmbient := AddEquiv.ofBijective (g.push k) bij
    let includeToAmbient := AddEquiv.ofBijective ((retainedInclusion W A t).push k)
      (retained_bijective W A t (op.mem_nhds t.property) k)
    rect.number (v.val ⟨_,nh⟩) =
      D₀.reading positive (e.symm t.val) hit.2.1 outside
        ((liftToAmbient.trans includeToAmbient.symm).symm v)

-- Match whole isomorphisms. In particular the concrete inverse is never
-- reduced at a costalk vector in order to glue the two readings.
private structure NormalReadSquare {L N F : Type*} [Add L] [Add N] [Add F]
    (number : F ≃+ ℤ) (extract : N → F) (chart : L ≃+ ℤ) (lift₀ : L ≃+ N) : Prop where
  value : ∀ v, number (extract v) = chart (lift₀.symm v)

private theorem normalReadSquare_to_atlas {L N F : Type*} [Add L] [Add N] [Add F]
    {number : F ≃+ ℤ} {extract : N → F} {chart : L ≃+ ℤ} {lift₀ : L ≃+ N}
    (square : NormalReadSquare number extract chart lift₀)
    (atlas : N ≃+ ℤ) (law : ∀ v, atlas v = chart (lift₀.symm v)) (v : N) :
    number (extract v) = atlas v :=
  (square.value v).trans (law v).symm

private theorem normalRetainedEvaluateAt {P Q Y B : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [TopologicalSpace B] {a : P} {U : Set P} {k : ℕ}
    {D₀ : ResidualOrientationCover.Chart Q Y U a k} {positive : 0 < k}
    {e : OpenPartialHomeomorph P B} {W A : Set B} {op : IsOpen W}
    {r : RadiusPair D₀.coordinates}
    (data : NormalRetainedRectangle D₀ positive e W A op r)
    (t : ↥((normalRoomRestriction W A)ᶜ))
    (hit : t.val ∈ realized e W (NormalHomologyCostalk.neighborhood D₀.coordinates r).val)
    (hg : ∃ g : CostalkMapGerms.Germ U A (e.symm t.val.val) t.val.val,
      g.f = e ∧ ∀ m,Bijective (g.push m))
    (nh : realized e W (NormalHomologyCostalk.neighborhood D₀.coordinates r).val ∈ 𝓝 t.val) :
    let liftToAmbient := AddEquiv.ofBijective (hg.choose.push k) (hg.choose_spec.2 k)
    let includeToAmbient := AddEquiv.ofBijective ((retainedInclusion W A t.val).push k)
      (retained_bijective W A t.val (op.mem_nhds t.val.property) k)
    NormalReadSquare data.rect.number
      (fun v : costalk (normalRoomRestriction W A) t.val k => v.val ⟨_,nh⟩)
      (D₀.reading positive (e.symm t.val.val) hit.2.1 (data.lossAt t hit))
      (liftToAmbient.trans includeToAmbient.symm) :=
  ⟨fun v => data.evaluate t.val hit t.property (data.lossAt t hit)
    hg.choose hg.choose_spec.1 (hg.choose_spec.2 k) v nh⟩

-- Transfer nonmembership along the chart equality in an arbitrary space.
private theorem normalLossAtInverse {B : Type} (G : Set B) {u v : B} {P : Prop}
    (same : u = v) (loss : v ∉ G) (agrees : u ∈ G ↔ P) : ¬ P :=
  fun h => loss ((congrArg (fun y => y ∈ G) same).mp (agrees.mpr h))

private def normalRealizeRectangle {P Q Y B : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [TopologicalSpace B] {a : P} {U : Set P} {k : ℕ}
    (D₀ : ResidualOrientationCover.Chart Q Y U a k) (positive : 0 < k)
    (e : OpenPartialHomeomorph P B) (W A : Set B) (op : IsOpen W)
    (r : RadiusPair D₀.coordinates)
    (src : (NormalHomologyCostalk.neighborhood D₀.coordinates r).val ⊆ e.source)
    (kept : MapsTo e (NormalHomologyCostalk.neighborhood D₀.coordinates r).val W)
    (agrees : ∀ p ∈ (NormalHomologyCostalk.neighborhood D₀.coordinates r).val,
      ∀ _ : e p ∈ W, e p ∈ A ↔ p ∈ U) :
    NormalRetainedRectangle D₀ positive e W A op r where
  rect := normalAssembleRectangle D₀.coordinates U D₀.good r k
    (RealizedRoomReadings.rectangleIso D₀.coordinates U e W
      (normalRoomRestriction W A) r src kept agrees) (D₀.numeric positive) positive D₀.dim
  tangent := fun {X} p L inside => normalBaseOn (X := X) D₀.coordinates r e W p L inside
  tangent_eq := fun {X} p L inside => normalBaseOn_congr (X := X) D₀.coordinates r e W p L inside
  lossAt := fun t hit =>
    normalLossAtInverse A (u := e (e.symm t.val.val)) (v := t.val.val)
      (P := e.symm t.val.val ∈ U) (e.right_inv hit.1) t.property
      (agrees _ hit.2 (kept hit.2))
  evaluate := fun t hit loss _ g acts bij v _ =>
    RealizedRoomReadings.rectangle_numeric D₀.coordinates U D₀.good e W r src kept
      t hit A g acts agrees loss op k bij (D₀.numeric positive) v
end

variable (i : FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H)
local notation "j₀" => (baseIndex i)
local notation "E₀'" => chartAtMark j₀
local notation "H₀'" => EnergyOrientationPatch.coord (H j₀)
local notation "U₀" => good (At j₀)
local notation "V₀" => normalRooms i
local notation "A₀'" => Subtype.val (NormalHomologyCostalk.neighborhood H₀' i.radii)

private theorem models_match (p : ModelAt j₀) (hp : p∈A₀') (h : E₀' p∈remaining) :
    E₀' p∈ambientGood ↔ p∈U₀ :=
  (i.good p hp h).trans ((H j₀).good _ hp.1).symm

local notation "match₀" => models_match (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

private def normalEnergyRectangle :=
  normalRealizeRectangle (P := ModelAt j₀) (Q := FC) (Y := Mod) (B := Sphere × Pol)
    (a := origin j₀) (U := U₀) (k := cDim) (NChart j₀)
    (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20)))
    E₀' remaining ambientGood keptOpen i.radii i.source i.keep match₀

local notation "roomData" => normalEnergyRectangle (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

def fullRoomNumeric : localGroup trueGood V₀ cDim ≃+ ℤ :=
  (roomData).rect.number

local notation "roomNum" => fullRoomNumeric (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

section
attribute [local irreducible] normalEnergyRectangle

-- Infer the two readings directly from the retained rectangle.
private def normalEnergyReadAt (t : Disc) (hit : t.val ∈ V₀) :=
  normalRetainedEvaluateAt (roomData) t hit
    (chart_to_physical_germ (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R hR (At j₀) (place j₀ t) t.val
      ((E₀').right_inv hit.1)) (nearZ i t hit)

end

local notation "nr" => (fun (j : Idx) (w : liftedRoom j) => nearZ j (π₀ j w) (Subtype.property w))
local notation "point₀" => (fun u : Lift => u.val.1.val)

section
attribute [local irreducible] normalEnergyRectangle

theorem fullRoomNumeric_value (t : Disc) (hit : t.val∈V₀) (v : costalk trueGood t.val cDim) :
    roomNum (v.val ⟨V₀,nearZ i t hit⟩)=S.atlas.read j₀ t v := by
  unfold fullRoomNumeric
  exact normalReadSquare_to_atlas
    (normalEnergyReadAt (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H i t hit)
    (S.atlas.read j₀ t) (S.read j₀ t hit.1 (i.guard_inside hit.2).1 ((roomData).lossAt t hit)) v

private theorem normalRoomSheetNumber :
    NormalSignedValue (X := Lift) (P := ↥remaining) trueGood point₀ cDim prim
      V₀ (liftedRoom i) (nr i) roomNum (χ i) :=
  normalSignedValueOfAtlas (X := Lift) (P := ↥remaining) (T := ↥Disc)
    trueGood (fun t : Disc => t.val) (fun u : Lift => u.val.1) cDim prim
    V₀ (liftedRoom i) (fun w => w.property) (fun t h => nearZ i t h)
    roomNum (χ i) (S.atlas.read j₀)
    (fullRoomNumeric_value (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i)
    (fullRoomSheet_at (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i)

end

section
attribute [local irreducible] normalEnergyRectangle

def fullRoomTangent : X₀ i ⟶ TopCat.of (ResidualHomologyPatch.Base (F := (H j₀).germ.residual) (a := origin j₀) i.radii.s) :=
  (roomData).tangent (X := TopCat.of Lift) foot (liftedRoom i) (fun w => w.property)


local notation "base₀" => fullRoomTangent (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i
private theorem normalRoomTangent_deck : ∀ w : X₀ i, base₀ (τ₀ i w) = base₀ w :=
  normalBaseDeck (X := TopCat.of Lift) (P := TopCat.of remaining)
    deckFull foot
    (normalRoomFoot_deck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
    (liftedRoom i) (carrier i).property base₀
    ((roomData).tangent_eq (X := TopCat.of Lift) foot (liftedRoom i) (fun v => v.property))

local notation "tangentDeck" => normalRoomTangent_deck (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H i

local notation "negχ" => fullRoomSheet_deck (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S i

include S in
private def normalEnergyProduct :
    NormalMovedProduct trueGood V₀ cDim roomNum (τ₀ i) (χ i) :=
  (roomData).rect.enter (X := X₀ i) (τ₀ i) base₀ (χ i) tangentDeck negχ

attribute [local irreducible] normalEnergyProduct

local notation "roomProduct" => normalEnergyProduct (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S i


include S in
def fullRoomOperator : Operator (τ₀ i) cDim (NestedNormalFlags.region deckFull trueGood (carrier i)) :=
  normalCarrierOperator (X := TopCat.of Lift) (P := TopCat.of remaining)
    deckFull trueGood (carrier i) cDim roomNum (χ i) roomProduct

local notation "entry" => fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S


theorem fullEnergyRoom_vertex_read (σ : Simplex (X₀ i) 0) :
    let w := CostalkFlagProducts.vertexPoint σ
    classOf _ cDim (atVertex (entry i) σ)=(prim w.val).val ⟨V₀,nearZ i (π₀ i w) w.property⟩ :=
  normalCarrierVertex (X := TopCat.of Lift) (P := TopCat.of remaining)
    deckFull trueGood (carrier i) cDim roomNum (χ i) roomProduct
    point₀ prim (nr i)
    (normalRoomSheetNumber (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i) σ

theorem fullRoom_off_degree (k : ℕ) (neq : k≠cDim) :
    IsZero (NormalChains.Group (NestedNormalFlags.region deckFull trueGood (carrier i)) k) :=
  normalCarrierAway (X := TopCat.of Lift) (P := TopCat.of remaining)
    deckFull trueGood (carrier i) cDim (roomData).rect.away k neq

theorem fullRoom_off (k : ℕ) (high : cDim<k) :
    IsZero (NormalChains.Group (NestedNormalFlags.region deckFull trueGood (carrier i)) k) :=
  fullRoom_off_degree (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H i k high.ne'

end

local notation "entry" => fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S

local notation "off" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H

section
attribute [local irreducible] fullRoomOperator

theorem fullRoom_calibrated :
    CostalkFlagProducts.Calibrated deckFull trueGood foot cDim prim carrier nr entry :=
  fun i => fullEnergyRoom_vertex_read (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i

private def normalRoomFlags :
    NormalFlagExtension (X := TopCat.of Lift) (P := TopCat.of remaining) (I := Idx)
      deckFull trueGood carrier cDim entry :=
  normalExtendFlags (X := TopCat.of Lift) (P := TopCat.of remaining) (I := Idx)
    deckFull trueGood foot cDim prim carrier nr entry
    (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S)
    (fullFlip_squared full μ) (fullFlip_free full μ) off

attribute [local irreducible] normalRoomFlags
local notation "flagData" => normalRoomFlags (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S

def fullRoom_edges (j : Idx) (ij : i≤j) : Comparison
    (upperEdge deckFull trueGood carrier entry ij) (lowerEdge deckFull trueGood carrier entry ij) :=
  (flagData).edges i j ij

include S in
def fullEnergyNormalFiltration : (r : ℕ) → Stage deckFull trueGood carrier r (cDim+r) (parity r) :=
  (flagData).stages

end

/-- The actual sheet has a locally constant value in every containing
relative neighborhood, including neighborhoods specified independently
of the chosen residual charts. -/
theorem fullEnergyPrimitive_stable :
    CostalkFlagProducts.StableRead trueGood foot cDim prim := by
  refine normalStability (X := TopCat.of Lift) (P := TopCat.of remaining) (I := Idx)
    trueGood foot cDim prim normalRooms (fun j : Idx => liftedRoom j)
    (fun _ => Subset.rfl) nr χ
    (fullRoomNumeric (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
    (normalRoomSheetNumber (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S) ?_
  intro w V hV
  exact normalRoomBasis (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H w.val.1 V hV

#print axioms normalRoomRestriction
#print axioms normalSetAtIndex
#print axioms normalResidualBox
#print axioms normalRoomOpen
#print axioms normalRoomBasis
#print axioms normalVertexByReading
#print axioms normalVertexOnRectangle
#print axioms normalLossAtInverse
#print axioms normalPullbackPrimitive
#print axioms normalSheetOn
#print axioms normalBaseOn
#print axioms normalStability
#print axioms normalRoomSheetNumber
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
#print axioms models_match
#print axioms normalRoomTangent_deck
#print axioms normalRoomPrimitiveLaw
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
