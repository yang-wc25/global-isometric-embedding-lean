import CriticalEmbedding.Coefficients.FullEnergyRoomOperators
import CriticalEmbedding.Coefficients.SplitRoomHomology

/-! Homology of the actual signed product over each retained energy rectangle. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 48000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.SplitRoomHomology
open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open IntegralOrientationCover NormalHomologyCostalk FlagStarRows.ClosedIncidence
open NormalProductHomology NormalCycleTruncation NormalThomCoverCone
open SignedNormalChainComparison SignedSingular SingularSubdivision.Realization
open LocalRelativeHomology SingularChainComparison OriginalNormalProductComparison
open ResidualHomologyPatch ResidualPatchOrientation
open scoped Topology Classical Simplicial
section
variable {X Y B T : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace T]
  (e : X ≃ₜ Y) (p : X → B) (q : Y → B) (projects : ∀ x,q (e x)=p x)
  (V : Set B) (a : Bundle.Trivialization Sheet q) (sub : V ⊆ a.baseSet)
  (h : V ≃ₜ T)

/-- Lift the base coordinate chart through the same trivialization as the sheet. -/
private def liftedBaseChart : {x : X // p x ∈ V} ≃ₜ T × Sheet :=
  (restrictedCover e p q projects V).trans
    ((a.preimageHomeomorph sub).trans (h.prodCongr (Homeomorph.refl Sheet)))

private theorem liftedBaseChart_read (w : {x : X // p x ∈ V}) :
    liftedBaseChart e p q projects V a sub h w =
      (h ⟨p w.val,w.property⟩,(a (e w.val)).2) := by
  let u := restrictedCover e p q projects V w
  change (h (a.preimageHomeomorph sub u).1,(a.preimageHomeomorph sub u).2) = _
  rw [a.preimageHomeomorph_apply]
  refine Prod.ext (congrArg (fun z : V => h z) (Subtype.ext ?_)) rfl
  exact projects w.val

end

-- Compose a genuine atlas chart with its base coordinates while the
-- atlas and the projection are still arbitrary.  The same homeomorphism
-- supplies both components of the formula used on the zero stratum.
section
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

private structure LiftedRoomCoordinates {X T : Type}
    [TopologicalSpace X] [TopologicalSpace T] (base : X → T) (sheet : X → Sheet) where
  chart : X ≃ₜ T × Sheet
  reads : ∀ x, chart x = (base x,sheet x)

private def coordinatesOfAtlas {X B I T : Type} [TopologicalSpace X]
    [TopologicalSpace B] [TopologicalSpace T]
    {L : B → Type} [gL : ∀ t, AddCommGroup (L t)]
    (D₀ : Atlas (ι := I) L) (e : X ≃ₜ D₀.Total)
    (p : X → B) (project : ∀ x, D₀.proj (e x) = p x)
    (j : I) (V : Set B) (sub : V ⊆ D₀.domain j) (h : V ≃ₜ T) :
    LiftedRoomCoordinates (X := {x : X // p x ∈ V}) (T := T)
      (fun w => h ⟨p w.val,w.property⟩)
      (fun w => (D₀.core.localTriv j (e w.val)).2) where
  chart := liftedBaseChart e p D₀.proj project V (D₀.core.localTriv j) sub h
  reads := liftedBaseChart_read e p D₀.proj project V (D₀.core.localTriv j) sub h

open NormalSlicePatches MarkedRectangleRestrictions

private def realizedZeroBase {P Y B : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [TopologicalSpace B] {F : P → Y} {a : P} {O : Set P}
    (D₀ : ResidualCoordinates F a O) (U : Set P)
    (ok : ∀ v ∈ D₀.chart.source, v ∈ U ↔ (D₀.chart v).2 ≠ 0)
    (e : OpenPartialHomeomorph P B) (W : Set B) (G : Set W) (r : RadiusPair D₀)
    (src : (NormalHomologyCostalk.neighborhood D₀ r).val ⊆ e.source)
    (kept : MapsTo e (NormalHomologyCostalk.neighborhood D₀ r).val W)
    (agrees : ∀ p ∈ (NormalHomologyCostalk.neighborhood D₀ r).val,
      ∀ h : e p ∈ W, (⟨e p,h⟩ : W) ∈ G ↔ p ∈ U) :
    {t : (Gᶜ : Set W) // t.val ∈ realized e W (NormalHomologyCostalk.neighborhood D₀ r).val} ≃ₜ
      Base (F := F) (a := a) r.s :=
  let A := (NormalHomologyCostalk.neighborhood D₀ r).val
  let change := realizeChart e W A src kept
  let toRoom := badCoordinates U G A (realized e W A) change
    (fun u => (agrees u.val u.property (kept u.property)).symm)
  toRoom.symm.trans (zeroBase D₀ U ok r)

end

private theorem induced_moved_iso {X : TopCat.{0}} {τ : X ⟶ X} {c : ℕ} {P Q : TopPair.{0}}
    (j : P ≅ Q) (A : Operator τ c P) (k : ℕ) (h : IsIso (induced A k)) :
    IsIso (induced (move j.hom A) k) := by
  letI := h
  rw [OriginalRectangleThom.induced_move j.hom A k]
  infer_instance

-- Identify the generator on the residual kernel before inserting the
-- energy chart.  Its sign is fixed by the actual chart basis.
private theorem chart_moved_isIso {X : TopCat.{0}} (τ : X ⟶ X)
    {P Q Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {a : P} {U : Set P} {c : ℕ}
    (D₀ : ResidualOrientationCover.Chart Q Y U a c) (pos : 0 < c)
    (r : RadiusPair D₀.coordinates) {Z : TopPair.{0}}
    (j : originalPair D₀.coordinates U r.s r.r ≅ Z)
    (p : X ⟶ TopCat.of (Base (F := D₀.residual) (a := a) r.s)) (χ : C(X,Sheet))
    (same : ∀ x, p (τ x) = p x) (opposite : ∀ x, χ (τ x) = flip (χ x))
    (e : X ≃ₜ Base (F := D₀.residual) (a := a) r.s × Sheet)
    (reads : ∀ x, e x = (p x,χ x)) (k : ℕ) :
    IsIso (induced (move j.hom (original D₀.coordinates U D₀.good τ p χ same opposite
      c pos D₀.dim ((D₀.numeric pos).symm 1) r.hr r.box)) k) :=
  induced_moved_iso j
    (original D₀.coordinates U D₀.good τ p χ same opposite c pos D₀.dim
      ((D₀.numeric pos).symm 1) r.hr r.box) k
    (split_rectangle_isIso τ D₀.coordinates U D₀.good r.hs r.hr r.box p χ same opposite
      c pos D₀.basis e reads k)

end CriticalEmbedding.Coefficients.SplitRoomHomology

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
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation:max "good" a:max => operatorChartGood
  (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a
local notation "remaining" => remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "ambientGood" => normalRoomAmbientGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (normalRoomRestriction (X := Sphere × Pol) remaining ambientGood)
local notation:max "hemi" a:max => operatorProductChart (topW := Pi.topologicalSpace) R hR a Pol
open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => normalRoomDomain (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "cDim" => (n+1-n/20)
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
local notation "full" => normalRoomAtlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s b hf hs metric hn inj η frames
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MarkedRectangleRestrictions NormalSlicePatches NestedCarrierResolution
local notation "At" => (fun t : Disc => Prod.fst (Subtype.val (Subtype.val t)))
local notation "PolAt" => (fun t : Disc => Prod.snd (Subtype.val (Subtype.val t)))
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
local notation "ModelAt" => (fun t : Disc => EnergyTangentProduct (Subtype.val (At t)) × Pol)
local notation "chartAtMark" => (fun t : Disc => hemi (At t))
local notation "origin" => (fun t : Disc => ((0,PolAt t) : ModelAt t))
local notation "μ" => normalRoomChosenMark (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "Lift" => normalRoomLift (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "deckFull" => normalRoomDeck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "foot" => normalRoomFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
variable (H : normalRoomPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R)
local notation "keptOpen" => normalRoomOpen (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "Idx" => FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "normalRooms" => normalRoomSets (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "carrier" => normalRoomCarrier (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
open IntegralOrientationCover IncidenceOrientation NormalDisk NormalHomologyDegrees
open ResidualHomologyPatch NormalHomologyCostalk DiscriminantCostalkTransport SignedNormalChainComparison
open SingularChainComparison LocalRelativeHomology OriginalNormalProductComparison SignedSubspaceChains
open SingularSubdivision.Realization NestedNormalFlags NormalCostalkEvaluation SignedSingular NormalChains
local notation:max "NChart" j:max => normalChart (At j) (PolAt j) (H j)
local notation:max "place" i:max t:max => OpenPartialHomeomorph.symm (chartAtMark (i : Disc)) (Subtype.val (Subtype.val (t : Disc)))
local notation:max "nearZ" i:max t:max h:max => normalRoomNear (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i t h
variable (S : FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H)
local notation "prim" => fullEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S
local notation:max "liftedRoom" i:max => (Set.preimage foot (normalRooms i))
local notation:max "X₀" i:max => TopCat.of (liftedRoom i)
local notation:max "π₀" i:max => (fun w : X₀ i => Prod.fst (Subtype.val (Subtype.val w)))
local notation:max "τ₀" i:max => SignedSubspaceChains.deck deckFull (liftedRoom i) (Subtype.property (carrier i))
attribute [local instance 2300] operatorColumnInner
set_option synthInstance.maxHeartbeats 165000
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
local notation:max "baseIndex" j:max => normalRoomBase (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H j
local notation:max "domainAt" j:max => normalRoomInside (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S j
local notation:max "chartData" j:max => normalRoomSignedSheet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S j
local notation "χ" => fullRoomSheet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S

variable (i : FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H)
local notation "j₀" => (baseIndex i)
local notation "E₀'" => chartAtMark j₀
local notation "H₀'" => EnergyOrientationPatch.coord (H j₀)
local notation "U₀" => good (At j₀)
local notation "V₀" => normalRooms i
local notation "A₀'" => Subtype.val (NormalHomologyCostalk.neighborhood H₀' i.radii)

local notation "roomData" => normalEnergyRectangle (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

local notation "roomNum" => fullRoomNumeric (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

local notation "nr" => (fun (j : Idx) (w : liftedRoom j) => nearZ j (π₀ j w) (Subtype.property w))
local notation "point₀" => (fun u : Lift => u.val.1.val)

open FlagStarRows.ClosedIncidence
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
local notation "base₀" => fullRoomTangent (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i
local notation "negχ" => fullRoomSheet_deck (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S i
local notation "entry" => fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S

local notation "baseDisc" => {t : Disc // Subtype.val t∈V₀}
local notation "tan" => (ResidualHomologyPatch.Base (F := RegularProjectionGerm.residual (EnergyOrientationPatch.germ (H j₀))) (a := origin j₀) i.radii.s)

def fullRoomBaseChart : baseDisc ≃ₜ tan :=
  SplitRoomHomology.realizedZeroBase
    (P := ModelAt j₀) (Y := ↥((H j₀).germ.read.toLinearMap.ker)) (B := Sphere × Pol)
    (F := (H j₀).germ.residual) (a := origin j₀) (O := (H j₀).environment)
    H₀' U₀ (H j₀).good E₀' remaining trueGood i.radii i.source i.keep match₀

local notation "baseChart" => fullRoomBaseChart (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

local notation "roomWindow" => ({t : Disc | t.val ∈ V₀} : Set Disc)
local notation "roomProjection" => (fun w : Lift => w.val.1)

-- Use the dependent coefficient group of the actual atlas.  Passing
-- this family explicitly avoids inferring it from a projected field.
include S in
private def roomCoordinateData :=
  SplitRoomHomology.coordinatesOfAtlas
    (X := Lift) (B := ↥Disc) (I := ↥Disc) (T := tan)
    (L := fun t : Disc => ↥(costalk trueGood t.val cDim))
    (gL := fun t => AddSubgroup.toAddCommGroup (costalk trueGood t.val cDim))
    S.atlas S.cover roomProjection S.project j₀ roomWindow
    (fun t ht => S.domain j₀ t ht.1 (i.guard_inside ht.2).1) baseChart

local notation "coordinates₀" => roomCoordinateData (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i

include S in
def fullRoomCoordinates : X₀ i ≃ₜ tan × Sheet :=
  (coordinates₀).chart

local notation "roomChart" => fullRoomCoordinates (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i

theorem fullRoomCoordinates_read (w : X₀ i) : roomChart w=(base₀ w,χ i w) :=
  (coordinates₀).reads w

theorem fullRoomOperator_homology_isIso (k : ℕ) : IsIso (NormalProductHomology.induced (entry i) k) :=
  SplitRoomHomology.chart_moved_isIso
    (X := X₀ i) (Z := neighborhoodPair trueGood V₀)
    (P := ModelAt j₀) (Q := FC) (Y := Mod)
    (a := origin j₀) (U := U₀) (c := cDim)
    (τ₀ i) (NChart j₀)
    (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20)))
    i.radii actualIso base₀ (χ i) (fun _ => rfl) negχ roomChart
    (fullRoomCoordinates_read (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i) k

theorem fullRoomOperator_chain_isIso (k : ℕ) :
    IsIso (homologyMap (NormalCycleTruncation.chainMap (entry i)) k) :=
  NormalCycleTruncation.chainMap_isIso (entry i) k
    (fullRoomOperator_homology_isIso (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i k)

#print axioms fullRoomBaseChart
#print axioms fullRoomCoordinates
#print axioms fullRoomCoordinates_read
#print axioms fullRoomOperator_homology_isIso
#print axioms fullRoomOperator_chain_isIso
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
