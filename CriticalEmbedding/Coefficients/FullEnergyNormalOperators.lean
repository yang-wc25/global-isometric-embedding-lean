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
set_option maxErrors 4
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

include good in
private theorem rectangle_off_at {Q : TopPair.{0}}
    (box : originalPair H U i.s i.r ≅ Q)
    (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y = c) (k : ℕ) (neq : k ≠ c) :
    IsZero ((integral k).obj Q) :=
  IsZero.of_iso
    (IsZero.of_iso (NormalHomologyDegrees.original_off Y c pos dim k neq)
      (fullIso H U good i.s i.r i.hs i.hr i.box k))
    ((integral k).mapIso box.symm)

#print axioms rectangle_off_at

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

private theorem normalSheetReadAt {B I : Type} [TopologicalSpace B]
    {L : B → Type} [∀ t, AddCommGroup (L t)] (T : Atlas (ι := I) L)
    (i : I) (z : T.Total) (t : B) (v : L t)
    (h : (⟨T.proj z,(T.primitive z).val⟩ : Σ b : B, L b) = ⟨t,v⟩) :
    (T.core.localTriv i z).2.val = T.read i t v :=
  (T.chart_reads i z).trans
    (congrArg (fun u : Σ b : B, L b => T.read i u.1 u.2) h)

private theorem normalSheetFlipAt {B I : Type} [TopologicalSpace B]
    {L : B → Type} [∀ t, AddCommGroup (L t)] (T : Atlas (ι := I) L)
    (i : I) (z z' : T.Total) (h : z' = T.deck z) :
    (T.core.localTriv i z').2 = IntegralOrientationCover.flip (T.core.localTriv i z).2 :=
  (congrArg (fun u : T.Total => (T.core.localTriv i u).2) h).trans (T.chart_deck i z)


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

-- The sign on the coordinate chart is already the sign used by the box basis.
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
    (sign : ∀ i,∀ᶠ p in 𝓝 (a i),∀ h : (e i) p∈W,
      ((⟨(e i) p,h⟩ : W)∈«G» ↔ ((coords i).chart p).2≠0))
    (j : J) (U : Set W) (near : U∈𝓝 (base j)) :
    ∃ i : RealizedAtlas.BoxIndex W «G» e coords «guard»,
      base j∈interior (RealizedAtlas.room W «G» e coords «guard» i) ∧
      RealizedAtlas.room W «G» e coords «guard» i⊆U := by
  obtain ⟨i,_,hit,small⟩ := RealizedAtlas.box_in_neighborhood W «G» e coords «guard»
    base src center op localGuard sign j U near
  exact ⟨i,hit,small⟩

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

private theorem normalNearFromIndex
    (i : RealizedAtlas.BoxIndex W «G» e coords «guard») (q : W)
    (hit : q ∈ RealizedAtlas.room W «G» e coords «guard» i) (bad : q ∉ «G») :
    RealizedAtlas.room W «G» e coords «guard» i ∈ 𝓝 q :=
  mem_interior_iff_mem_nhds.mp (RealizedAtlas.open_core W «G» e coords «guard» i hit bad)
end IndexedRooms

private abbrev normalBasisAt {X I : Type} [TopologicalSpace X]
    (rooms : I → Set X) (p : X) (U : Set X) : Prop :=
  ∃ i, p ∈ interior (rooms i) ∧ rooms i ⊆ U

private theorem normalStability {X P : TopCat.{0}} (U : Set P) (p : X ⟶ P) (k : ℕ)
    (ν : (x : X) → costalk U (p x) k) {I : Type} (box : I → Set P)
    (sheet : I → Set X) (covers : ∀ i, p ⁻¹' box i ⊆ sheet i)
    (nearby : ∀ i (w : sheet i),box i∈𝓝 (p w.val))
    (signs : ∀ i,C(sheet i,Sheet)) (number : ∀ i,localGroup U (box i) k ≃+ ℤ)
    (reads : ∀ i (w : sheet i),number i ((ν w.val).val ⟨box i,nearby i w⟩)=(signs i w).val)
    (basis : ∀ x W,W∈𝓝 (p x) → normalBasisAt box (p x) W) :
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
    exact (number i).injective ((reads i y).trans ((congrArg Subtype.val eq).trans (reads i w).symm))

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
local notation:max "inside" i:max => normalRooms i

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

private theorem normalRoomNear (i : Idx) (t : Disc) (hit : t.val ∈ inside i) :
    inside i ∈ 𝓝 t.val :=
  normalNearFromIndex i t.val hit t.property

local notation:max "nearZ" i:max t:max h:max => normalRoomNear (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i t h

local notation "orient" => (fun t : Disc => Orientation ((μ) t))

-- Use the index type of the existing family to recover the chart,
-- its coordinates and the normed-space instances in a single step.
section
open FlagStarRows.ClosedIncidence

private theorem normalBasisFromRooms
    {B : Type} [TopologicalSpace B] {W : Set B} {G : Set W}
    {A : Type} {P Z : A → Type}
    [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, FiniteDimensional ℝ (P i)]
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)] [∀ i, FiniteDimensional ℝ (Z i)]
    {e : (i : A) → OpenPartialHomeomorph (P i) B} {a : (i : A) → P i}
    {res : (i : A) → P i → Z i} {env : (i : A) → Set (P i)}
    {coords : ∀ i, ResidualCoordinates (res i) (a i) (env i)}
    {cut : (i : A) → Set (P i)}
    (rooms : RealizedAtlas.BoxIndex W G e coords cut → Set W)
    (same : rooms = fun i => normalSetAtIndex i)
    (base : A → W) (src : ∀ i, a i ∈ (e i).source) (ctr : ∀ i, e i (a i) = (base i).val)
    (opened : IsOpen W) (guardNear : ∀ i, cut i ∈ 𝓝 (a i))
    (sign : ∀ i, ∀ᶠ p in 𝓝 (a i), ∀ h : e i p ∈ W,
      ((⟨e i p,h⟩ : W) ∈ G ↔ ((coords i).chart p).2 ≠ 0))
    (j : A) (V : Set W) (hV : V ∈ 𝓝 (base j)) :
    normalBasisAt (X := ↥W) rooms (base j) V := by
  subst rooms
  exact normalResidualBox W G e coords cut base src ctr opened guardNear sign j V hV

end

private theorem normalRoomSource (q : Disc) :
    origin q ∈ (chartAtMark q).source :=
  ⟨mem_univ _,mem_univ _⟩

private theorem normalRoomCenter (q : Disc) :
    chartAtMark q (origin q) = q.val.val :=
  Prod.ext (energyChart_center R hR (At q)) rfl

-- Leave the center, neighborhood and membership proof as arguments.
set_option maxHeartbeats 1200000 in
private abbrev normalRoomBasis :=
  normalBasisFromRooms normalRooms rfl (fun q : Disc => q.val)
    (normalRoomSource (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R hR)
    (normalRoomCenter (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R hR)
    keptOpen
    (fullEnergyRoomGuard_near (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
    (fullEnergyRoom_sign (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H)

#print axioms normalBasisFromRooms
#print axioms normalRoomSource
#print axioms normalRoomCenter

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

-- The data and laws are assembled before generating the dependent recursor.
private structure NormalRoomSignature.{u,v,w} where
  atlasType : Type u
  coeffType : Type v
  coverType : atlasType → Type w
  projLaw : ∀ T, coverType T → Prop
  minusLaw : ∀ T, coverType T → Prop
  primLaw : ∀ T, coeffType → coverType T → Prop
  domainLaw : atlasType → Prop
  readLaw : atlasType → Prop

set_option maxHeartbeats 900000 in
private def normalRoomSignature : NormalRoomSignature where
  atlasType := Atlas (ι := Disc) (fun t : Disc => costalk trueGood t.val cDim)
  coeffType := ∀ t : Disc, orient t ≃+ costalk trueGood t.val cDim
  coverType := fun T => Lift ≃ₜ T.Total
  projLaw := fun T E => ∀ w : Lift, T.proj (E w) = w.val.1
  minusLaw := fun T E => ∀ w : Lift, E (deckFull w) = T.deck (E w)
  primLaw := normalRoomPrimitiveLaw (B := ↥Disc) (X := Mk) (I := Mk)
    (L := fun m₀ : Mk => ↥(Orientation m₀))
    (gL := fun m₀ => AddSubgroup.toAddCommGroup (Orientation m₀))
    (N := fun t : Disc => ↥(costalk trueGood t.val cDim))
    (gN := fun t => AddSubgroup.toAddCommGroup (costalk trueGood t.val cDim))
    full μ
  domainLaw := fun T => roomChartDomain (B := ↥Disc) (Y := Sphere × Pol) (P := ModelAt)
    (topP := roomTop) (fun t : Disc => t.val.val) chartAtMark (fun i => (H i).domain) T.domain
  readLaw := normalRoomReadLaw (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H keptOpen

local notation "roomSig" => normalRoomSignature (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

-- Leave the signature abstract only during the automatic structure constructions.
private def nrAtlas.{ua,ub,uc} (σ : NormalRoomSignature.{ua,ub,uc}) : Type ua := σ.atlasType
private def nrCoeff.{ua,ub,uc} (σ : NormalRoomSignature.{ua,ub,uc}) : Type ub := σ.coeffType
private def nrCover.{ua,ub,uc} (σ : NormalRoomSignature.{ua,ub,uc}) (T : nrAtlas σ) : Type uc := σ.coverType T
private def nrProject.{ua,ub,uc} (σ : NormalRoomSignature.{ua,ub,uc}) (T : nrAtlas σ) (E : nrCover σ T) : Prop := σ.projLaw T E
private def nrMinus.{ua,ub,uc} (σ : NormalRoomSignature.{ua,ub,uc}) (T : nrAtlas σ) (E : nrCover σ T) : Prop := σ.minusLaw T E
private def nrPrimitive.{ua,ub,uc} (σ : NormalRoomSignature.{ua,ub,uc}) (T : nrAtlas σ) (c : nrCoeff σ) (E : nrCover σ T) : Prop := σ.primLaw T c E
private def nrDomain.{ua,ub,uc} (σ : NormalRoomSignature.{ua,ub,uc}) (T : nrAtlas σ) : Prop := σ.domainLaw T
private def nrRead.{ua,ub,uc} (σ : NormalRoomSignature.{ua,ub,uc}) (T : nrAtlas σ) : Prop := σ.readLaw T

section RoomStructure
attribute [local irreducible] normalRoomSignature nrAtlas nrCoeff nrCover nrProject nrMinus nrPrimitive nrDomain nrRead
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000 in
/-- All entries are supplied together by the original regular-energy
generator cover. The last coordinate identity is imposed at each
point of the chart domain. -/
structure FullRoomOrientation where
  atlas : nrAtlas roomSig
  coefficient : nrCoeff roomSig
  cover : nrCover roomSig atlas
  project : nrProject roomSig atlas cover
  minus : nrMinus roomSig atlas cover
  primitive : nrPrimitive roomSig atlas coefficient cover
  domain : nrDomain roomSig atlas
  read : nrRead roomSig atlas

end RoomStructure
attribute [reducible] normalRoomSignature nrAtlas nrCoeff nrCover nrProject nrMinus nrPrimitive nrDomain nrRead

local notation:max "Orients" L:max => FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames L

set_option maxHeartbeats 1400000 in
theorem exists_fullRoomOrientation : ∃ L : (t : Disc) → Patch (At t) (PolAt t),Nonempty (Orients L) := by
  have supply := retained_energy_generator_cover (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
    x s c b R hR hf hs metric hn inj η frames
  refine Exists.elim supply ?_
  intro L hT
  refine Exists.elim hT ?_
  intro T hξ
  refine Exists.elim hξ ?_
  intro ξ hE
  refine Exists.elim hE ?_
  intro E facts
  have rows := facts.2.2.2.2
  exact ⟨L,⟨⟨T,ξ,E,facts.2.1,facts.2.2.1,facts.2.2.2.1,
    (fun i t ht hp => (rows i t ht hp).1),
    (fun i t ht hp => (rows i t ht hp).2.2)⟩⟩⟩

variable (S : FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H)

include S in
def fullEnergyPrimitive (w : Lift) : costalk trueGood w.val.1.val cDim :=
  S.coefficient w.val.1 (roomPrimitive w)

local notation "prim" => fullEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S
-- A room on the cover is the full preimage of its base rectangle.
-- Keep the order-homomorphism projection out of the sheet computations.
local notation:max "liftedRoom" i:max => (Set.preimage foot (inside i))
local notation:max "X₀" i:max => TopCat.of (liftedRoom i)
local notation:max "π₀" i:max => (fun w : X₀ i => Prod.fst (Subtype.val (Subtype.val w)))
local notation:max "τ₀" i:max => SignedSubspaceChains.deck deckFull (liftedRoom i) (Subtype.property (carrier i))

include S in
def fullRoomSheet (i : Idx) : C(X₀ i,Sheet) :=
  normalSheetOn (X := Lift) (B := Disc) (I := Disc) S.atlas S.cover
    (fun w : Lift => w.val.1) S.project i.index (liftedRoom i)
    (fun w => S.domain i.index w.val.val.1 w.property.1 (i.guard_inside w.property.2).1)

local notation "χ" => fullRoomSheet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S

theorem fullRoomSheet_at (i : Idx) (w : X₀ i) :
    ((χ i) w).val=S.atlas.read i.index (π₀ i w) (prim w.val) :=
  normalSheetReadAt (B := ↥Disc) (I := ↥Disc)
    (L := fun t : Disc => ↥(costalk trueGood t.val cDim))
    S.atlas i.index (S.cover w.val) (π₀ i w) (prim w.val) (S.primitive w.val)

theorem fullRoomSheet_deck (i : Idx) (w : X₀ i) : χ i (τ₀ i w)=IntegralOrientationCover.flip (χ i w) :=
  normalSheetFlipAt (B := ↥Disc) (I := ↥Disc)
    (L := fun t : Disc => ↥(costalk trueGood t.val cDim))
    S.atlas i.index (S.cover w.val) (S.cover (deckFull w.val)) (S.minus w.val)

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

-- Transfer nonmembership along the chart equality in an arbitrary space.
private theorem normalLossAtInverse {B : Type} (G : Set B) {u v : B} {P : Prop}
    (same : u = v) (loss : v ∉ G) (agrees : u ∈ G ↔ P) : ¬ P :=
  fun h => loss ((congrArg (fun y => y ∈ G) same).mp (agrees.mpr h))

theorem fullRoomNumeric_value (t : Disc) (hit : t.val∈V₀) (v : costalk trueGood t.val cDim) :
    roomNum (v.val ⟨V₀,nearZ i t hit⟩)=S.atlas.read j₀ t v := by
  let p := place j₀ t
  have hp : p∈A₀' := hit.2
  have ht := hit.1
  have eq : E₀' p=t.val.val := (E₀').right_inv ht
  have keep : E₀' p∈remaining := i.keep hp
  have bad : p∉U₀ :=
    normalLossAtInverse ambientGood eq t.property (match₀ p hp keep)
  let hg := chart_to_physical_germ (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR (At j₀) p t.val eq
  exact (RealizedRoomReadings.rectangle_numeric
    (P := ModelAt j₀) (Y := ↥((H j₀).germ.read.toLinearMap.ker)) (B := Sphere × Pol)
    (F := (H j₀).germ.residual) (a := origin j₀) (O := (H j₀).environment)
    H₀' U₀ (H j₀).good E₀' remaining i.radii
    i.source i.keep t.val hit ambientGood hg.choose hg.choose_spec.1 match₀ t.property
    keptOpen cDim (hg.choose_spec.2 cDim) num₀ v).trans
    (S.read j₀ t ht (i.guard_inside hp).1 bad v).symm

private theorem normalRoomSheetNumber (w : X₀ i) :
    roomNum ((prim w.val).val ⟨V₀,nearZ i (π₀ i w) w.property⟩) = ((χ i) w).val :=
  (fullRoomNumeric_value (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i
    (π₀ i w) w.property (prim w.val)).trans
    (fullRoomSheet_at (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i w).symm

def fullRoomTangent : X₀ i ⟶ TopCat.of (ResidualHomologyPatch.Base (F := (H j₀).germ.residual) (a := origin j₀) i.radii.s) :=
  normalBaseOn (X := TopCat.of Lift) (B := Sphere × Pol) (P := ModelAt j₀)
    (Y := ↥((H j₀).germ.read.toLinearMap.ker)) H₀' i.radii E₀' remaining foot
    (liftedRoom i) (fun w => w.property)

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

-- Compare the moved vertex with a prescribed local class before
-- specializing the rectangle to the energy chart and its coefficient group.
section
open FlagStarRows.ClosedIncidence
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

private theorem normalVertexOfOriginal
    {P Y B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace B]
    {F : P → Y} {a : P} {O : Set P} {G V : Set B} {X : TopCat.{0}}
    (D₀ : ResidualCoordinates F a O) (U : Set P)
    (ok : ∀ p ∈ D₀.chart.source, p ∈ U ↔ (D₀.chart p).2 ≠ 0)
    (r : RadiusPair D₀) (k : ℕ)
    (pos : 0 < k) (dim : Module.finrank ℝ Y = k)
    (box : originalPair D₀ U r.s r.r ≅ neighborhoodPair G V)
    (number : (integral k).obj (normalPair Y) ≃+ ℤ)
    (τ : X ⟶ X) (base : X ⟶ TopCat.of (ResidualHomologyPatch.Base (F := F) (a := a) r.s))
    (sheet : C(X,Sheet)) (fixed : ∀ w : X, base (τ w) = base w)
    (neg : ∀ w : X, sheet (τ w) = IntegralOrientationCover.flip (sheet w))
    (σ : Simplex X 0) (v : localGroup G V k)
    (signed₀ : ((NormalOrientationClass.underlyingGroup ((integral k).mapIso box.symm ≪≫
      fullIso D₀ U ok r.s r.r r.hs r.hr r.box k)).trans number) v =
        (sheet (CostalkFlagProducts.vertexPoint σ)).val) :
    let A := OriginalNormalProductComparison.original D₀ U ok τ base sheet fixed neg
      k pos dim (number.symm 1) r.hr r.box
    classOf _ k (atVertex (move box.hom A) σ) = v := by
  intro A
  exact normalVertexOnRectangle D₀ U ok r k box number τ A σ v _
    (OriginalNormalProductComparison.read_vertex D₀ U ok τ base sheet fixed neg
      k pos dim (number.symm 1) r.hr r.box σ) signed₀

end

theorem fullEnergyRoom_vertex_read (σ : Simplex (X₀ i) 0) :
    let w := CostalkFlagProducts.vertexPoint σ
    classOf _ cDim (atVertex (entry i) σ)=(prim w.val).val ⟨V₀,nearZ i (π₀ i w) w.property⟩ := by
  intro w
  exact normalVertexOfOriginal
    (P := ModelAt j₀) (Y := ↥((H j₀).germ.read.toLinearMap.ker)) (B := ↥remaining)
    (F := (H j₀).germ.residual) (a := origin j₀) (O := (H j₀).environment)
    (G := trueGood) (V := V₀) (X := X₀ i)
    H₀' U₀ (H j₀).good i.radii cDim
    (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20))) (H j₀).dim
    actualIso num₀ (τ₀ i) base₀ (χ i) tangentDeck negχ σ
    ((prim w.val).val ⟨V₀,nearZ i (π₀ i w) w.property⟩)
    (normalRoomSheetNumber (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i w)

theorem fullRoom_off_degree (k : ℕ) (neq : k≠cDim) :
    IsZero (NormalChains.Group (NestedNormalFlags.region deckFull trueGood (carrier i)) k) :=
  RealizedRoomReadings.rectangle_off_at
    (P := ModelAt j₀) (Y := ↥((H j₀).germ.read.toLinearMap.ker))
    (F := (H j₀).germ.residual) (a := origin j₀) (O := (H j₀).environment)
    (Q := neighborhoodPair trueGood V₀)
    H₀' U₀ (H j₀).good i.radii actualIso cDim
    (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20))) (H j₀).dim k neq

theorem fullRoom_off (k : ℕ) (high : cDim<k) :
    IsZero (NormalChains.Group (NestedNormalFlags.region deckFull trueGood (carrier i)) k) :=
  fullRoom_off_degree (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H i k high.ne'

local notation "off" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H
local notation "nr" => (fun (j : Idx) (w : liftedRoom j) => nearZ j (π₀ j w) (Subtype.property w))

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
#print axioms normalSheetReadAt
#print axioms normalSheetFlipAt
#print axioms normalVertexOfOriginal
#print axioms normalRoomReadLaw
#print axioms normalRoomSignature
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
