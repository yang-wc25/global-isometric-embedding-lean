import CriticalEmbedding.Coefficients.EnergyPatchCostalkNaturality
import CriticalEmbedding.Coefficients.NormalGermChainCarriers

/-! A signed product-chain homotopy for the same physical marked
class in two original sphere charts. The target rectangle and the extra
source neighborhood can be prescribed independently. -/

noncomputable section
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

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192

section ChainComparison

open CategoryTheory NormalGermChainCarriers IntegralOrientationCover ResidualHomologyPatch
open SignedNormalChainComparison OriginalNormalProductComparison
open NormalHomologyCostalk CostalkMapGerms FlagStarRows.ClosedIncidence

private theorem overlap_codimension_pos (k : ℕ) : 0 < k+1-k/20 := by omega

variable {P Q Y Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {F : P → Y} {G : Q → Z} {a : P} {b : Q} {U O : Set P} {V O' : Set Q}

private def centerAtFailure {D₀ : Set P} {p : P} (H : ResidualCoordinates F p D₀)
    (good : ∀ q∈H.chart.source,q∈U ↔ (H.chart q).2≠0)
    (op : IsOpen O) (sub : O ⊆ H.chart.source) (ha : a ∈ O) (bad : a ∉ U) :
    Centered F a U O := by
  have zero : (H.chart a).2 = 0 := by
    by_contra ne
    exact bad ((good a (sub ha)).mpr ne)
  exact centeredIn H good O op sub ⟨a,sub ha,zero⟩ ha

variable {W : Type*} (S : Centered F a U O) (T : Centered G b V O')
  (f₀ : CostalkMapGerms.Germ U V a b) (k : ℕ) (positive : 0 < k)
  (dim : Module.finrank ℝ Y = k) (dim' : Module.finrank ℝ Z = k)
  (left : W → costalk U a k) (right : W → costalk V b k)

/-- Keep the full rectangle statement reducible. The chain operators are
formed in abstract residual spaces before specializing the two charts. -/
private abbrev markedRectangles : Prop :=
  ∀ (j : RadiusPair T.coord) (N : Neighborhood a),
  let i := carrier S.coord T.coord f₀ j N
  (neighborhood S.coord i).val⊆N.val ∧
    (neighborhood S.coord i).val⊆O ∧
    (neighborhood T.coord j).val⊆O' ∧
    MapsTo f₀.f (neighborhood S.coord i).val (neighborhood T.coord j).val ∧
    ∀ (X : TopCat.{0}) (τ : X ⟶ X) (sq : τ ≫ τ=𝟙 X) (free : ∀ y : X,τ y≠y)
      (χ : C(X,Sheet)) (anti : ∀ y,χ (τ y)=IntegralOrientationCover.flip (χ y))
      («π» : X ⟶ TopCat.of (Base (F := F) (a := a) i.s))
      (π' : X ⟶ TopCat.of (Base (F := G) (a := b) j.s))
      (fixed : ∀ y,«π» (τ y)=«π» y) (fixed' : ∀ y,π' (τ y)=π' y) (w : W),
      Nonempty (Comparison (move (actualMap S.coord T.coord f₀ j N)
        (fromClass S.coord S.good τ χ anti k positive dim i «π» fixed (left w)))
        (fromClass T.coord T.good τ χ anti k positive dim' j π' fixed' (right w)))

private theorem marked_rectangles_of_push (law : ∀ w, f₀.push k (left w) = right w) :
    markedRectangles S T f₀ k positive dim dim' left right := by
  intro j N i
  have bound := carrier_bounds S.coord T.coord f₀ j N
  refine ⟨fun y hy => (bound hy).1,fun y hy => S.coord.source_le hy.1,
    fun y hy => T.coord.source_le hy.1,fun y hy => (bound hy).2.2,?_⟩
  intro X τ sq free χ anti «π» π' fixed fixed' w
  exact ⟨NormalGermChainCarriers.compare S.coord T.coord S.good T.good f₀ τ sq free χ χ
    anti anti k positive dim dim' j N «π» π' fixed fixed' (left w) (right w)
    (fun y => congrArg (fun t : costalk V b k => (χ y).val • t) (law w))⟩

/-- Choose the residual charts after both failures are established. -/
private abbrev markedComparisonAt {O : Set P} {O' : Set Q} (F : P → Y) (G : Q → Z)
    (hitL : a ∉ U → W → costalk U a k) (hitR : b ∉ V → W → costalk V b k) : Prop :=
  ∃ (bad : a ∉ U) (bad' : b ∉ V),
  ∃ (s₁ : Centered F a U O) (s₂ : Centered G b V O'),
    markedRectangles s₁ s₂ f₀ k positive dim dim' (hitL bad) (hitR bad')

private theorem marked_comparison_at
    (s₁ : a ∉ U → Centered F a U O) (s₂ : b ∉ V → Centered G b V O')
    (hitL : a ∉ U → W → costalk U a k) (hitR : b ∉ V → W → costalk V b k)
    (law : ∃ (bad : a ∉ U) (bad' : b ∉ V), ∀ w, f₀.push k (hitL bad w) = hitR bad' w) :
    markedComparisonAt (O:=O) (O':=O') f₀ k positive dim dim' F G hitL hitR := by
  obtain ⟨bad,bad',push⟩ := law
  exact ⟨bad,bad',s₁ bad,s₂ bad',
    marked_rectangles_of_push (s₁ bad) (s₂ bad') f₀ k positive dim dim' (hitL bad) (hitR bad') push⟩

end ChainComparison

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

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
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,Subtype.val s) : Host))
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
variable (a₁ a₂ : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
  (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))
local notation "P₁" => (EnergyTangentProduct (Subtype.val a₁) × Pol)
local notation "φ" => polynomialChartChange (Z := Pol) R a₁ a₂
local notation "dom" => polynomialOverlap (Z := Pol) R a₁ a₂
local notation "A₀" => (SparseIntegerCharacters.oldRows z)
open CostalkMapGerms NormalHomologyCostalk DiscriminantCostalkTransport ResidualMarkedGerm
open MarkedSplittingChange ResidualMarkedSplitting

local notation "compAt" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "AtHit" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation:max "good" a:arg => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compAt (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation:max "patch" a:arg u:arg => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation:max "ch" a:arg u:arg => EnergyOrientationPatch.normChart (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation:max "mat" a:arg u:arg => EnergyOrientationPatch.held_basis (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs
local notation:max "coef" a:arg u:arg => EnergyOrientationPatch.coefficient (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))


open CategoryTheory NormalGermChainCarriers IntegralOrientationCover ResidualHomologyPatch
open SignedNormalChainComparison OriginalNormalProductComparison

local notation "changeG" => energyCostalkChange (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR a₁ a₂
local notation:max "centered" F:arg p:arg U:arg O:arg => NormalGermChainCarriers.Centered F p U O

/-- The two recentered charts are fixed before selecting a rectangle,
the domain of any simplex, a sheet, or a marked coefficient. Each
comparison takes values in the specified original target rectangle. -/
theorem energy_marked_chain_overlap (u₁ u₂ : Pol) (H : patch a₁ u₁) (J₀ : patch a₂ u₂)
    (p : P₁) (hp : p∈dom) (h₁ : p∈H.domain) (h₂ : φ p∈J₀.domain)
    (μ : Mk) (hit : AtHit (energyHemisphereFamily R a₁.val p.1) p.2 μ) :
    let f₀ := changeG p hp
    let hit' := hemisphere_hit (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR a₁ a₂ p hp μ hit
    markedComparisonAt (O:=H.domain) (O':=J₀.domain)
      (W:=markOrientation A₀ K (Fin mDim) (Fin cDim) μ)
      f₀ cDim (overlap_codimension_pos n) H.dim J₀.dim H.germ.residual J₀.germ.residual
      (fun bad w => coef a₁ u₁ H p h₁ μ hit bad w)
      (fun bad' w => coef a₂ u₂ J₀ (φ p) h₂ μ hit' bad' w) := by
  intro f₀ hit'
  exact marked_comparison_at (W:=markOrientation A₀ K (Fin mDim) (Fin cDim) μ)
    f₀ cDim (overlap_codimension_pos n) H.dim J₀.dim
    (fun bad => centerAtFailure H.coord H.good H.opens H.inside h₁ bad)
    (fun bad' => centerAtFailure J₀.coord J₀.good J₀.opens J₀.inside h₂ bad')
    (fun bad w => coef a₁ u₁ H p h₁ μ hit bad w)
    (fun bad' w => coef a₂ u₂ J₀ (φ p) h₂ μ hit' bad' w)
    (energy_patch_costalk_change (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR a₁ a₂ hf hs u₁ u₂ H J₀ p hp h₁ h₂ μ hit)

#print axioms energy_marked_chain_overlap

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
