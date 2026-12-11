import CriticalEmbedding.Coefficients.NativeGoodRelativeRange
import CriticalEmbedding.Coefficients.NativeDeletedAmbientHomology

/-! The exact original pairs for the zero-polynomial inclusion. Surjectivity
of the physical compression excludes every nonzero nominated left root.
The pair sequence consequently needs only the relative Thom comparison. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open CategoryTheory CategoryTheory.Limits HomologicalComplex ColorCarrier ColorCarrier.RelativeDisks
  ColorCarrier.SingularCone SingularChainComparison SupportedSingular SingularSubdivision.Realization
open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open ColorCarrier.SingularCone SingularSubdivision
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi)
  {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => (fun α : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,α,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

variable (R : OldLine n → ℝ)
local notation "SphereFam" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) z.oldRows K Rows c R
local notation "SmallInc" => {y : EnergyInc // Prod.snd (Prod.snd (Subtype.val y))=0}
local notation "Bad" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

local notation "SmallBad" => ({a : SphereFam | (Subtype.val a,(0:Pol))∈Bad IdP})
local notation "LargeBad" => ({p : SphereFam×Pol | (Subtype.val (Prod.fst p),Prod.snd p)∈Bad IdP})

local notation "Compression" => fullEnergyCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "SmallG" => prescribedSmallGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "LargeG" => prescribedEnergyGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R IdP
local notation "ZeroG" => ({v : LargeG | Prod.snd (Subtype.val v)=0})

theorem large_good_retained : LargeG ⊆ LargeBadᶜ := by
  intro y hy exc
  rcases exc.2 with low | ⟨v,l,hl,root,_⟩
  · obtain ⟨i,small⟩ := low.2
    exact (show ¬ (3 : ℕ) ≤ 2 by decide) ((hy.1 i).trans small)
  · let angle : Torus (n/20) := fun i => (v i : Real.Angle)
    obtain ⟨Q,hQ⟩ := hy.2 angle l
    have first : inner ℝ l (Compression y.1.val y.2 angle Q)=0 :=
      root Q.val Q.property
    have read : Compression y.1.val y.2 angle Q = l := hQ
    rw [read] at first
    exact (real_inner_self_pos.mpr hl).ne' first

theorem small_good_retained : SmallG ⊆ SmallBadᶜ := by
  intro y hy
  exact large_good_retained (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R (show (y,0)∈LargeG from hy)

local notation "largeKeeps" => large_good_retained (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallKeeps" => small_good_retained (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

/-- Present the original small good subspace by the identical zero slice
inside the enlarged good space. Its embedding records the energy coefficient. -/
def smallGoodIntoRetained : TopCat.of ZeroG ⟶ TopCat.of SmallBadᶜ :=
  TopCat.ofHom ⟨fun q => (⟨q.val.val.1,smallKeeps ((RelativeDisks.zeroSlice LargeG).symm q).property⟩ : SmallBadᶜ),
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩

theorem smallGoodIntoRetained_embedding : Topology.IsEmbedding
    (smallGoodIntoRetained (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R) := by
  let e : SmallG ≃ₜ ZeroG := RelativeDisks.zeroSlice LargeG
  let forget : TopCat.of ZeroG ⟶ TopCat.of SmallBadᶜ := smallGoodIntoRetained (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
  have embedding : Topology.IsEmbedding ((Subtype.val : SmallBadᶜ → SphereFam) ∘ forget) := by
    change Topology.IsEmbedding ((Subtype.val : SmallG → SphereFam) ∘ e.symm)
    exact Topology.IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  exact Topology.IsEmbedding.of_comp (f := (forget : ZeroG → SmallBadᶜ))
    (g := (Subtype.val : SmallBadᶜ → SphereFam)) forget.hom.continuous continuous_subtype_val embedding

/-- The first component includes the original energy parameters at zero
polynomial. The second component is literally the inclusion of the
zero slice in the enlarged good space used by the disk induction. -/
def nativeGoodPairArrow :
    TopPair.of (smallGoodIntoRetained (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
      (smallGoodIntoRetained_embedding (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R) ⟶
      SupportedSingular.actualPair (X := TopCat.of (SphereFam×Pol)) largeKeeps :=
  TopPair.ofHom (deletedAmbientInclusion (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    (SupportedSingular.embed (X := TopCat.of LargeG) ZeroG) (by
      apply ConcreteCategory.hom_ext
      intro q
      exact Subtype.ext (Prod.ext rfl q.property.symm))

local notation "Fpair" => nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

/-- Relative vanishing for the literal zero-polynomial good inclusion once
the original codimension-shifted Thom comparison holds. The ambient groups
and both one-disk hypotheses are supplied on the same physical fiber. -/
theorem original_good_pair_vanishing_of_relative_comparison
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (compare : ∀ k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map Fpair)) :
    ∀ k,k≤n+1 → IsZero ((LocalRelativeHomology.integral k).obj (TopPair.ofSubset (X := TopCat.of LargeG) ZeroG)) := by
  let P := Fpair
  have emb : Topology.IsEmbedding (TopPair.Hom.snd P) := Topology.IsEmbedding.subtypeVal
  obtain ⟨small,large,_,_⟩ := original_good_fiber_disk_extensions (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol
  let eqv : SmallG ≃ₜ ZeroG := RelativeDisks.zeroSlice LargeG
  have bound : 1 ≤ n - n/20 := by omega
  have smallOne : DiskExtensions 1 ZeroG :=
    SingularCone.transport_extensions eqv (fun k hk => small k (hk.trans bound))
  have largeOne : DiskExtensions 1 LargeG := fun k hk => large k (hk.trans bound)
  obtain ⟨_,vanish,_⟩ := original_deleted_ambient_homology (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol
  exact ComplementHomologyComparison.original_relative_vanishing P emb (n+1) smallOne largeOne
    (fun k h₁ h₂ => (vanish k h₁ (by omega)).1) (fun k h₁ h₂ => (vanish k h₁ (by omega)).2) compare

#print axioms large_good_retained
#print axioms smallGoodIntoRetained_embedding
#print axioms original_good_pair_vanishing_of_relative_comparison

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

