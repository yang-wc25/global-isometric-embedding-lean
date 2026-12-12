import CriticalEmbedding.Coefficients.NativeMatchedFlagCarriers
import CriticalEmbedding.Coefficients.CarrierBasisAugmentation

/-! Finite common refinements in the true pair of parameter diagrams.
At a retained root the normal coordinate vanishes, so the original
closed normal disk contains an open ambient neighborhood. The mark
charts are open on the discriminant and lift to ambient neighborhoods.
These two facts pay all four old inclusions at once. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 48000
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

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

section AbstractRefinement

open CategoryTheory FlagStarRows.ClosedIncidence NormalHomologyCostalk NormalSlicePatches

private theorem inside_open_box {P Y X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace X]
    {K₁ : P → Y} {v : P} {O : Set P} (coord : ResidualCoordinates K₁ v O)
    (A : Set P) (punctured : ∀ u∈coord.chart.source,u∈A ↔ (coord.chart u).2≠0) (i : RadiusPair coord)
    (e : OpenPartialHomeomorph P X) (W G : Set X)
    (matchGood : ∀ u∈(neighborhood coord i).val,u∈A ↔ e u∈G)
    (w : W) (bad : w.val∉G) (here : w∈realized e W (neighborhood coord i).val) :
    realized e W (neighborhood coord i).val∈𝓝 w := by
  let u : P := e.symm w.val
  have inside : u∈(neighborhood coord i).val := here.2
  have chartPoint : e u=w.val := e.right_inv here.1
  have outside : e u∉G := by rwa [chartPoint]
  have zero : (coord.chart u).2=0 := by
    by_contra h
    exact outside ((matchGood u inside).mp ((punctured u inside.1).mpr h))
  have center : w∈realized e W (openPatch coord i) := by
    refine ⟨here.1,inside.1,inside.2.1,?_⟩
    change (coord.chart u).2∈Metric.ball (0:Y) i.r
    rw [zero]
    exact Metric.mem_ball_self i.hr
  exact mem_of_superset ((realized_open e W _ (openPatch_open coord i)).mem_nhds center)
    (fun _ h => ⟨h.1,openPatch_subset coord i h.2⟩)

private theorem lift_neighborhood {X : Type*} [TopologicalSpace X] {W : Set X} (w : W)
    (V : Set W) (h : V∈𝓝 w) : ∃ A ∈ 𝓝 w.val,(Subtype.val : W → X) ⁻¹' A⊆V :=
  (mem_nhds_induced (Subtype.val : W → X) w V).mp h

private theorem interiorOfTwoTests {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : X → Y) (m : X → Z) (cp : Continuous p) (cm : Continuous m)
    (A : Set Y) (D₀ : Set Z) (op : IsOpen D₀) (x : X)
    (nearA : A ∈ 𝓝 (p x)) (inside : m x ∈ D₀) :
    x ∈ interior {t | p t ∈ A ∧ m t ∈ D₀} :=
  mem_interior_iff_mem_nhds.mpr (inter_mem (cp.continuousAt nearA)
    (cm.continuousAt (op.mem_nhds inside)))

private theorem pairedFiniteLower {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {W : Set X} {V : Set Y} {E : TopCat.{0}} {I : Type} [Preorder I]
    (proj : E ⟶ TopCat.of W) (j : W → V)
    (foot : I → Set W) (small : I → Set X) (large : I → Set Y) (marks : I → Set V)
    (opened : ∀ i, IsOpen (marks i))
    (markAt : ∀ i v, v ∈ foot i → j v ∈ marks i)
    (smallAt : ∀ i v, v ∈ foot i → v.val ∈ small i)
    (regions : ∀ i v, v ∈ foot i → small i ∈ 𝓝 v.val ∧ large i ∈ 𝓝 (j v).val)
    (inner : ∀ i v, v ∈ foot i → v ∈ interior (foot i))
    (refineAt : ∀ w : E, ∀ N : Neighborhood (proj w).val, ∀ M : Neighborhood (j (proj w)).val,
      ∃ i, proj w ∈ foot i ∧ small i ⊆ N.val ∧ large i ⊆ M.val)
    (order : ∀ i k, small i ⊆ small k → large i ⊆ large k →
      (∀ t : V, t.val ∈ large i → t ∈ marks k) → i ≤ k) :
    NestedCarrierResolution.AmbientBasis.FiniteLower proj foot := by
  classical
  intro labels w U hU hits
  let v : W := proj w
  have old (l : ↥labels) : small l.val ∈ 𝓝 v.val ∧ large l.val ∈ 𝓝 (j v).val :=
    regions l.val v (hits _ l.property)
  let marker : Set V := ⋂ l : ↥labels, marks l.val
  have nearMarker : marker ∈ 𝓝 (j v) :=
    (isOpen_iInter_of_finite fun l : ↥labels => opened l.val).mem_nhds
      (mem_iInter.mpr fun l => markAt _ v (hits _ l.property))
  obtain ⟨sm,hsm,smIn⟩ := lift_neighborhood v U hU
  obtain ⟨lg,hlg,lgIn⟩ := lift_neighborhood (j v) marker nearMarker
  let N : Neighborhood v.val :=
    ⟨sm ∩ ⋂ l : ↥labels, interior (small l.val),
      inter_mem hsm ((isOpen_iInter_of_finite fun l : ↥labels =>
        (isOpen_interior : IsOpen (interior (small l.val)))).mem_nhds
          (mem_iInter.mpr fun l => mem_interior_iff_mem_nhds.mpr (old l).1))⟩
  let M : Neighborhood (j v).val :=
    ⟨lg ∩ ⋂ l : ↥labels, interior (large l.val),
      inter_mem hlg ((isOpen_iInter_of_finite fun l : ↥labels =>
        (isOpen_interior : IsOpen (interior (large l.val)))).mem_nhds
          (mem_iInter.mpr fun l => mem_interior_iff_mem_nhds.mpr (old l).2))⟩
  obtain ⟨i,inside,inS,inL⟩ := refineAt w N M
  refine ⟨i,inner i v inside,?_,?_⟩
  · intro t ht
    exact @smIn t (inS (smallAt i t ht)).1
  · intro k hk
    let l : ↥labels := ⟨k,hk⟩
    apply order i k
    · exact fun _ hy => interior_subset (mem_iInter.mp (inS hy).2 l)
    · exact fun _ hy => interior_subset (mem_iInter.mp (inL hy).2 l)
    · intro t ht
      have allMarks : t ∈ marker := @lgIn t (inL ht).1
      exact mem_iInter.mp allMarks l

section MarkedRefinement

open IntegralOrientationCover MarkedRectangleRestrictions MatchedNormalCarriers

variable {B I : Type} [TopologicalSpace B] {L : B → Type} [∀ b, AddCommGroup (L b)]
  (S : Atlas (ι := I) L)

private abbrev pairedSheet {D₁ : Type} [TopologicalSpace D₁] (m : C(D₁,B)) :
    TopCat.of (Atlas.PullbackTotal S m) ⟶ TopCat.of D₁ :=
  TopCat.ofHom (⟨fun w : Atlas.PullbackTotal S m => w.val.1,
    continuous_fst.comp continuous_subtype_val⟩ : C(Atlas.PullbackTotal S m,D₁))

private abbrev pairedFoot {X : Type} [TopologicalSpace X] (W : Set X)
    (m : C(W,B)) (U : Set X) (i : I) : Set W :=
  {w | w.val ∈ U ∧ m w ∈ S.domain i}

private theorem pairedFootInterior {X : Type} [TopologicalSpace X] (W : Set X)
    (m : C(W,B)) (U : Set X) (i : I) (w : W) (h : w ∈ pairedFoot S W m U i)
    (around : U ∈ 𝓝 w.val) : w ∈ interior (pairedFoot S W m U i) :=
  interiorOfTwoTests (Subtype.val : W → X) m continuous_subtype_val m.continuous
    U (S.domain i) (S.opens i) w around h.2

variable {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y] {W : Set X} {V : Set Y}
  (j : C(W,V)) (m : C(V,B)) (f : TopCat.of X ⟶ TopCat.of Y)
  (liftMap : TopCat.of (Atlas.PullbackTotal S (m.comp j)) ⟶ TopCat.of (Atlas.PullbackTotal S m))
  (rooms₀ : A → Rooms (fullFlip S (m.comp j)) (fullFlip S m) liftMap f)
  (chart : A → I)

local notation "roomIndex" => MatchedNormalCarriers.Index (fullFlip S (m.comp j))
  (fullFlip S m) liftMap f rooms₀
local notation "markFoot" => (fun i : roomIndex =>
  pairedFoot S W (m.comp j) (rooms₀ i).small.val.2 (chart i))

-- The two support identities contain the entire dependence on the chosen
-- charts. The inclusions in the lifted preorder only use these identities.
private theorem pairedMarkedLower
    (comp : ∀ w : W, f w.val = (j w).val)
    (small : ∀ i : A, (rooms₀ i).small.val.1 =
      pairedSheet S (m.comp j) ⁻¹' pairedFoot S W (m.comp j) (rooms₀ i).small.val.2 (chart i))
    (large : ∀ i : A, (rooms₀ i).large.val.1 =
      pairedSheet S m ⁻¹' pairedFoot S V m (rooms₀ i).large.val.2 (chart i))
    (regions : ∀ (i : A) (v : W),
      v ∈ pairedFoot S W (m.comp j) (rooms₀ i).small.val.2 (chart i) →
      (rooms₀ i).small.val.2 ∈ 𝓝 v.val ∧ (rooms₀ i).large.val.2 ∈ 𝓝 (f v.val))
    (cofinal : ∀ w : Atlas.PullbackTotal S (m.comp j), ∀ U : Neighborhood w.val.1.val,
      ∀ N : Neighborhood (f w.val.1.val),
        ∃ i : A, (rooms₀ i).small.val.1 ∈ 𝓝 w ∧ (rooms₀ i).large.val.1 ∈ 𝓝 (liftMap w) ∧
          (rooms₀ i).small.val.2 ⊆ U.val ∧ (rooms₀ i).large.val.2 ⊆ N.val) :
    NestedCarrierResolution.AmbientBasis.FiniteLower (pairedSheet S (m.comp j)) markFoot := by
  refine pairedFiniteLower (W := W) (V := V) (I := roomIndex) (pairedSheet S (m.comp j)) j
    markFoot (fun i => (rooms₀ i).small.val.2) (fun i => (rooms₀ i).large.val.2)
    (fun i => m ⁻¹' S.domain (chart i)) (fun i => (S.opens (chart i)).preimage m.continuous)
    (fun _ _ h => h.2) (fun _ _ h => h.1) ?_ ?_ ?_ ?_
  · intro i v h
    rw [← comp v]
    exact regions i v h
  · intro i v h
    exact pairedFootInterior S W (m.comp j) (rooms₀ i).small.val.2 (chart i) v h (regions i v h).1
  · intro w U N
    have bound : ∀ M : Neighborhood (f w.val.1.val),
        ∃ i : A, w.val.1 ∈ pairedFoot S W (m.comp j) (rooms₀ i).small.val.2 (chart i) ∧
          (rooms₀ i).small.val.2 ⊆ U.val ∧ (rooms₀ i).large.val.2 ⊆ M.val := by
      intro M
      obtain ⟨i,here,_,inS,inL⟩ := cofinal w U M
      rw [small i] at here
      have hit := mem_of_mem_nhds here
      exact ⟨i,hit,inS,inL⟩
    rw [comp w.val.1] at bound
    exact bound N
  · intro i k inS inL hit
    change (rooms₀ i).small ≤ (rooms₀ k).small ∧ (rooms₀ i).large ≤ (rooms₀ k).large
    refine ⟨⟨?_,inS⟩,⟨?_,inL⟩⟩
    · rw [small i,small k]
      intro w h
      have mapped : (j w.val.1).val ∈ (rooms₀ i).large.val.2 := by
        rw [← comp w.val.1]
        exact (rooms₀ i).parameter_maps h.1
      exact ⟨inS h.1,hit (j w.val.1) mapped⟩
    · rw [large i,large k]
      exact fun w h => ⟨inL h.1,hit w.val.1 h.1⟩

private theorem pairedSeparated {D₁ : Type} [TopologicalSpace D₁] (U : Set D₁) (D₂ : Set U)
    (sep : T2Space D₁) : T2Space ↥D₂ := by
  letI : T2Space D₁ := sep
  infer_instance

private theorem pairedMarkedIso {D₁ : Type} [TopologicalSpace D₁] (mark : C(D₁,B))
    {P : TopCat.{0}} {K : Type} [Preorder K] (sep : T2Space D₁) (foot : K → Set D₁)
    (nodes : K →o NestedNormalFlags.Carrier (fullFlip S mark) P)
    (read : ∀ i, (nodes i).val.1 = pairedSheet S mark ⁻¹' foot i)
    (lower : NestedCarrierResolution.AmbientBasis.FiniteLower (pairedSheet S mark) foot)
    (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (NestedCarrierResolution.augmentation (fullFlip S mark) nodes) k) := by
  letI : T2Space D₁ := sep
  exact NestedCarrierResolution.AmbientBasis.ambient_augmentation_of_lower
    (fullFlip S mark) (pairedSheet S mark) (fun _ => rfl) foot nodes read lower k

end MarkedRefinement

end AbstractRefinement

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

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


local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Mark" => (Ang × Nrm x)


open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol)
  «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => rectangleAmbientGood (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation (E := Nrm x) (V := Old x) (SparseIntegerCharacters.oldRows z) K (Fin mDim) (Fin cDim)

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

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "retainedZeroSet" => ((smallBad)ᶜ : Set Sphere)
local notation "smallG" => rectangleZeroGood (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : ↥retainedZeroSet → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set ↥retainedZeroSet)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => rectangleZeroInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "fDisc" => retainedDiscriminantInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
private abbrev refinementInclusion : C(smallDisc,Disc) :=
  ⟨fDisc,Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (Continuous.comp continuous_subtype_val continuous_subtype_val) continuous_const) _) _⟩
local notation "inclD" => refinementInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "Charts" q:max => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R q
local notation "Real" q:max B:max U:max V:max => EnergySliceProductCharts.Realization (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε
  x s c b R hR q B U V

local notation "Z" => MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f finrank_euclideanSpace_fin x inj)
private abbrev refinementMark : C(Disc,Mk) :=
  EnergySliceProductCharts.fullMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "μ" => refinementMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

variable (T : MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
local notation "p" => T.center
local notation "H" => T.physical
local notation "a" => T.center.val.val
local notation "eS" => energyProductHemisphere R hR a
local notation "eL" => hemi a
local notation "j₀" => T.boxes.target
local notation "N₀" => T.boxes.sourceBound
local notation "f₀" => EnergySliceProductCharts.inclusionGerm (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R p
local notation "src" => carrier T.physical.small T.physical.big f₀ j₀ N₀
local notation "Bs" => Subtype.val (neighborhood T.physical.small src)
local notation "Bl" => Subtype.val (neighborhood T.physical.big j₀)
local notation "rS" => realized eS (retainedZeroSet) Bs
local notation "rL" => realized eL remaining Bl
local notation "locS" => ((Subtype.val : smallDisc → ↥retainedZeroSet) ⁻¹' rS)
local notation "locL" => ((Subtype.val : Disc → remaining) ⁻¹' rL)
local notation "sS" => markedSet full T.markChart locS ν
local notation "sL" => markedSet full T.markChart locL μ
local notation "maps" => EnergySliceProductCharts.maps_rooms (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR
  p H T.first T.second T.boxes

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "Idx" => MatchedNormalCarriers.Index τ υ φ inclP F


local notation "Γ" => MatchedNormalCarriers.mixedNodes τ υ φ inclP F
local notation "sheetPoint" => pairedSheet full ν

def footprint : Set smallDisc := pairedFoot full smallDisc ν (F T).small.val.2 T.markChart
local notation "feet" => footprint (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

theorem exact_foot (i : Idx) : (Γ i).val.1=sheetPoint ⁻¹' feet i := rfl

private theorem smallBoxNear (v : smallDisc) (hit : v.val ∈ rS) : rS ∈ 𝓝 v.val :=
  inside_open_box (H).small
    {u | ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (a).val u) (0 : Pol) α)}
    (H).source_good src eS retainedZeroSet smallG
    (fun y hy => ⟨fun h => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R ((eS) y) 0 (T.boxes.keepSmall hy)).1,h⟩,And.right⟩)
    v.val v.property hit

private theorem largeBoxNear (v : smallDisc) (hit : v.val ∈ rS) : rL ∈ 𝓝 (inclP v.val) :=
  inside_open_box (H).big (good a) (H).target_good j₀ eL remaining ambientGood
    (fun y hy => ⟨fun h => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R ((eL) y).1 ((eL) y).2 (T.boxes.keepLarge hy)).1,h⟩,And.right⟩)
    (inclP v.val) v.property (maps hit)

theorem regions_near (v : smallDisc) (inside : v∈feet T) :
    (F T).small.val.2∈𝓝 v.val ∧ (F T).large.val.2∈𝓝 (inclP v.val) :=
  ⟨smallBoxNear (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T v inside.1,
   largeBoxNear (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T v inside.1⟩

local notation "regions" => regions_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

theorem foot_interior (v : smallDisc) (inside : v∈feet T) : v∈interior (feet T) :=
  pairedFootInterior full smallDisc ν (F T).small.val.2 T.markChart v inside (regions T v inside).1

/-- Each finite family of labels containing the current small
discriminant point has a common lower bound in the full paired order.
The new small footprint is also contained in the prescribed open germ. -/
theorem finite_lower : NestedCarrierResolution.AmbientBasis.FiniteLower sheetPoint (fun i : Idx => feet i) :=
  pairedMarkedLower (X := ↥retainedZeroSet) (Y := ↥remaining) (W := smallDisc) (V := Disc) (A := Z)
    full inclD μ inclP φ F (fun i => i.markChart) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) regions
    (MatchedEnergyRoom.cofinal (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)

private theorem separatedDiscriminant : T2Space ↥smallDisc :=
  pairedSeparated retainedZeroSet smallDisc (inferInstanceAs (T2Space Sphere))

theorem matched_augmentation_isIso (j : ℕ) :
    IsIso (HomologicalComplex.homologyMap (NestedCarrierResolution.augmentation τ Γ) j) :=
  pairedMarkedIso (D₁ := ↥smallDisc) (P := TopCat.of remaining) («K» := Idx) full ν
    (separatedDiscriminant (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    (fun i : Idx => feet i) Γ (exact_foot (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
    (finite_lower (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames) j

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.finite_lower
#print axioms MatchedEnergyRoom.matched_augmentation_isIso
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
