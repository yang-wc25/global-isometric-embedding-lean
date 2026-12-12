import CriticalEmbedding.Coefficients.RealizedSlicePatches
import CriticalEmbedding.Coefficients.NativeSubcriticalThom
import CriticalEmbedding.Coefficients.NativeGoodPathHurewicz

/-!
# The original retained pair presentations

The native good-pair sequence represents the small good space by the
zero-polynomial slice of the large good space. Costalks instead use the
literal good subset of each retained ambient space. These are isomorphic
pairs, and the square contains exactly the original zero-polynomial map.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.RetainedPairPresentation

open CategoryTheory Set Function

variable {X B : TopCat.{0}}

def presentation (f : B ⟶ X) (hf : Topology.IsEmbedding f) (A : Set X)
    (e : B ≃ₜ A) (overBase : ∀ b,(e b).val=f b) :
    TopPair.of f hf ≅ TopPair.ofSubset A where
  hom := TopPair.ofHom (𝟙 X) (TopCat.ofHom ⟨e,e.continuous_toFun⟩) (by
    apply TopCat.ext
    exact overBase)
  inv := TopPair.ofHom (𝟙 X) (TopCat.ofHom ⟨e.symm,e.symm.continuous_toFun⟩) (by
    apply TopCat.ext
    intro a
    exact (overBase (e.symm a)).symm.trans (congrArg Subtype.val (e.apply_symm_apply a)))
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · apply TopCat.ext
      exact e.symm_apply_apply
    · apply TopCat.ext
      intro x
      rfl
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · apply TopCat.ext
      exact e.apply_symm_apply
    · apply TopCat.ext
      intro x
      rfl

def subspaceHomeomorph (A U : Set X) (h : A⊆U) :
    A ≃ₜ ((Subtype.val : U → X) ⁻¹' A) where
  toFun a := ⟨⟨a.val,h a.property⟩,a.property⟩
  invFun a := ⟨a.val.val,a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def retainedIso (A U : Set X) (h : A⊆U) :
    SupportedSingular.actualPair h ≅ TopPair.ofSubset (X := TopCat.of U) ((Subtype.val : U → X) ⁻¹' A) :=
  presentation (SupportedSingular.nested h) (SupportedSingular.actualPair h).isEmbedding_map
    ((Subtype.val : U → X) ⁻¹' A) (subspaceHomeomorph A U h) (fun _ => rfl)

theorem map_isIso_of_square {P Q S T : TopPair.{0}} (i : P ⟶ Q) (j : S ⟶ T)
    (e : P ≅ S) (f : Q ≅ T) (square : i ≫ f.hom=e.hom ≫ j) (k : ℕ)
    (iso : IsIso ((LocalRelativeHomology.integral k).map j)) :
    IsIso ((LocalRelativeHomology.integral k).map i) := by
  letI := iso
  have eq : i=e.hom ≫ j ≫ f.inv := by
    apply (cancel_mono f.hom).mp
    calc
      _ = e.hom ≫ j := square
      _ = _ := by simp only [Category.assoc,f.inv_hom_id,Category.comp_id]
  rw [eq]
  simp only [Functor.map_comp]
  infer_instance

#print axioms presentation
#print axioms subspaceHomeomorph
#print axioms retainedIso
#print axioms map_isIso_of_square

end CriticalEmbedding.Coefficients.RetainedPairPresentation

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open CategoryTheory CategoryTheory.Limits HomologicalComplex ColorCarrier ColorCarrier.RelativeDisks
  ColorCarrier.SingularCone SingularChainComparison SupportedSingular SingularSubdivision.Realization
open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open ColorCarrier.SingularCone SingularSubdivision
open NormalHomologyCostalk CostalkMapGerms NormalSlicePatches LocalRelativeHomology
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
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

variable (R : OldLine n → ℝ)
local notation "SphereFam" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Marks" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) (SparseIntegerCharacters.oldRows z) K Rows c R
local notation "SmallInc" => {y : EnergyInc // Prod.snd (Prod.snd (Subtype.val y))=0}
local notation "Bad" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

local notation "SmallBad" => ({a : SphereFam | (Subtype.val a,(0:Pol))∈Bad IdP})
local notation "LargeBad" => ({p : SphereFam×Pol | (Subtype.val (Prod.fst p),Prod.snd p)∈Bad IdP})


local notation "RetainedSmall" => ((SmallBad)ᶜ : Set SphereFam)
local notation "RetainedLarge" => ((LargeBad)ᶜ : Set (SphereFam × Pol))

local notation "SmallG" => prescribedSmallGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "LargeG" => prescribedEnergyGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R IdP
local notation "ZeroG" => ({v : LargeG | Prod.snd (Subtype.val v)=0})

local notation "SmG" => ((Subtype.val : ↥RetainedSmall → SphereFam) ⁻¹' SmallG)
local notation "LgG" => ((Subtype.val : ↥RetainedLarge → SphereFam×Pol) ⁻¹' LargeG)
local notation "smallToBig" => deletedAmbientInclusion (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "AtMark" => fullEnergyMarkedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Compression" => fullEnergyCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c

local notation "oldPair" => TopPair.of (smallGoodIntoRetained (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
  (smallGoodIntoRetained_embedding (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
local notation "largeKeeps" => large_good_retained (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "newPair" => SupportedSingular.actualPair (X := TopCat.of (SphereFam×Pol)) largeKeeps
local notation "Fpair" => nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

/-- The source presentation keeps the original small energy point,
while its good-subspace coordinate is the actual polynomial-zero slice. -/
def sourceRetainedPairIso : oldPair ≅ TopPair.ofSubset (X := TopCat.of ↥RetainedSmall) SmG := by
  let e : ZeroG ≃ₜ SmG := (RelativeDisks.zeroSlice LargeG).symm.trans
    (RetainedPairPresentation.subspaceHomeomorph (X := TopCat.of SphereFam) SmallG RetainedSmall
      (small_good_retained (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R))
  exact RetainedPairPresentation.presentation
    (smallGoodIntoRetained (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    (smallGoodIntoRetained_embedding (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    SmG e (fun _ => rfl)

/-- The target presentation uses exactly the same retained energy
parameter and exactly its original good-subspace membership. -/
def targetRetainedPairIso : newPair ≅ TopPair.ofSubset (X := TopCat.of ↥RetainedLarge) LgG :=
  RetainedPairPresentation.retainedIso (X := TopCat.of (SphereFam × Pol)) LargeG RetainedLarge largeKeeps

/-- The literal map on the two good subsets used to define costalks. -/
def retainedSubsetPairArrow : TopPair.ofSubset (X := TopCat.of ↥RetainedSmall) SmG ⟶ TopPair.ofSubset (X := TopCat.of ↥RetainedLarge) LgG :=
  TopPair.ofHom smallToBig
    (TopCat.ofHom ⟨fun q => ⟨smallToBig q.val,q.property⟩,
      ((smallToBig).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

local notation "sIso" => sourceRetainedPairIso (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "tIso" => targetRetainedPairIso (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "subsetArrow" => retainedSubsetPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

/-- The square is an equality of the original topological pair maps,
before taking chains, homology or local generators. -/
theorem retained_pair_presentation_square : Fpair ≫ (tIso).hom=(sIso).hom ≫ subsetArrow := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply TopCat.ext
    intro q
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl q.property
  · apply TopCat.ext
    intro q
    rfl

theorem retained_pair_homology_square (k : ℕ) :
    (integral k).map Fpair ≫ ((integral k).mapIso tIso).hom=
      ((integral k).mapIso sIso).hom ≫ (integral k).map subsetArrow := by
  change (integral k).map Fpair ≫ (integral k).map (tIso).hom=
    (integral k).map (sIso).hom ≫ (integral k).map subsetArrow
  rw [← Functor.map_comp,← Functor.map_comp]
  exact congrArg (fun q : oldPair ⟶ TopPair.ofSubset (X := TopCat.of ↥RetainedLarge) LgG => (integral k).map q)
    (retained_pair_presentation_square (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)

/-- A Thom comparison for the literal retained subsets transfers to
exactly the native good-pair arrow consumed by the original sequence. -/
theorem native_good_pair_of_retained_subset (k : ℕ)
    (compare : IsIso ((integral k).map subsetArrow)) : IsIso ((integral k).map Fpair) :=
  RetainedPairPresentation.map_isIso_of_square Fpair subsetArrow sIso tIso
    (retained_pair_presentation_square (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R) k compare

/-- After paying the already proved subcritical degrees, only signed
degrees zero through p+1 are needed by the original path-space argument. -/
theorem original_good_path_spheres_of_shifted_thom
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (compare : ∀ k,k≤n/20+1 →
      IsIso ((integral ((n+1-n/20)+k)).map subsetArrow)) :
    RelativeDiskContractions (n+1) ZeroG ∧
      ∀ endpoint : LargeG,SphereNullhomotopies (n+1) (PathFiber ZeroG endpoint) := by
  apply original_good_path_spheres_of_comparison (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol
  intro j _ high
  by_cases low : j<n+1-n/20
  · exact (native_subcritical_relative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol j low).2.2
  · apply native_good_pair_of_retained_subset (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R j
    have divBound : n/20≤n := Nat.div_le_self n 20
    have offset : j-(n+1-n/20)≤n/20+1 := by omega
    have restored : (n+1-n/20)+(j-(n+1-n/20))=j := by omega
    have h := compare (j-(n+1-n/20)) offset
    simpa only [restored] using h

#print axioms sourceRetainedPairIso
#print axioms targetRetainedPairIso
#print axioms retainedSubsetPairArrow
#print axioms retained_pair_presentation_square
#print axioms retained_pair_homology_square
#print axioms native_good_pair_of_retained_subset
#print axioms original_good_path_spheres_of_shifted_thom

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
