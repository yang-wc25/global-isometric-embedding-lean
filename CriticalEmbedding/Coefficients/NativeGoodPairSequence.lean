import CriticalEmbedding.Coefficients.NativeGoodRelativeRange
import CriticalEmbedding.Coefficients.NativeDeletedAmbientHomology

/-! The exact original pairs for the zero-polynomial inclusion. Surjectivity
of the physical compression excludes every nonzero nominated left root.
The pair sequence consequently needs only the relative Thom comparison. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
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

private theorem rankExcludesLow {ι : Type*} {r : ι → ℕ}
    (good : ∀ i, 3 ≤ r i) (low : ∃ i, r i ≤ 2) : False := by
  obtain ⟨i,hi⟩ := low
  exact (show ¬ (3 : ℕ) ≤ 2 by decide) ((good i).trans hi)

private theorem ontoExcludesLeftRoot {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : X → V} (onto : Surjective T) {v : V} (hv : v ≠ 0)
    (root : ∀ q, inner ℝ v (T q) = 0) : False := by
  obtain ⟨q,hq⟩ := onto v
  have h := root q
  rw [hq] at h
  exact (real_inner_self_pos.mpr hv).ne' h

private theorem keepZeroByRestriction {X P : Type*} [Zero P] (G B : Set (X × P)) (keep : G ⊆ Bᶜ) :
    {a : X | (a,0) ∈ G} ⊆ ({a : X | (a,0) ∈ B}ᶜ : Set X) :=
  fun a ha => keep (show (a,0) ∈ G from ha)

private def goodSliceProjection {X P : Type} [TopologicalSpace X] [TopologicalSpace P] [Zero P]
    (G : Set (X × P)) (U : Set X) (keep : {x : X | (x,0) ∈ G} ⊆ U) :
    TopCat.of {q : G // q.val.2 = 0} ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun q => (⟨q.val.val.1, keep ((RelativeDisks.zeroSlice G).symm q).property⟩ : U),
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩

private theorem goodSliceProjection_embedding {X P : Type} [TopologicalSpace X] [TopologicalSpace P] [Zero P]
    (G : Set (X × P)) (U : Set X) (keep : {x : X | (x,0) ∈ G} ⊆ U) :
    Topology.IsEmbedding (goodSliceProjection G U keep) := by
  refine Topology.IsEmbedding.of_comp (f := (goodSliceProjection G U keep : {q : G // q.val.2 = 0} → U))
    (g := (Subtype.val : U → X)) (goodSliceProjection G U keep).hom.continuous continuous_subtype_val ?_
  change Topology.IsEmbedding ((Subtype.val : {x : X // (x,0) ∈ G} → X) ∘ (RelativeDisks.zeroSlice G).symm)
  exact Topology.IsEmbedding.subtypeVal.comp (RelativeDisks.zeroSlice G).symm.isEmbedding

private def goodSliceArrow {X P : Type} [TopologicalSpace X] [TopologicalSpace P] [Zero P]
    (G V : Set (X × P)) (U : Set X) (keep : {x : X | (x,0) ∈ G} ⊆ U) (incl : G ⊆ V)
    (i : TopCat.of U ⟶ TopCat.of V) (zero : ∀ x : U, (i x).val = (x.val,0)) :
    TopPair.of (goodSliceProjection G U keep) (goodSliceProjection_embedding G U keep) ⟶
      SupportedSingular.actualPair (X := TopCat.of (X × P)) incl :=
  TopPair.ofHom i (SupportedSingular.embed (X := TopCat.of G) {q : G | q.val.2 = 0}) (by
    apply ConcreteCategory.hom_ext
    intro q
    apply Subtype.ext
    change q.val.val = (i (goodSliceProjection G U keep q)).val
    rw [zero]
    exact Prod.ext rfl q.property)

private def goodSliceArrowZero {X P : Type} [TopologicalSpace X] [TopologicalSpace P] [Zero P]
    (G B : Set (X × P)) (incl : G ⊆ Bᶜ) :=
  goodSliceArrow G (Bᶜ : Set (X × P)) ({a : X | (a,0) ∈ B}ᶜ : Set X)
    (keepZeroByRestriction G B incl) incl
    (TopCat.ofHom ⟨fun a => ⟨(a.val,0),a.property⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩) (fun _ => rfl)

private theorem vanishViaGoodSlice {A B : TopPair.{0}} {S : Type} [TopologicalSpace S]
    (i : A ⟶ B) (emb : Topology.IsEmbedding (TopPair.Hom.snd i)) (e : S ≃ₜ A.snd)
    {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (small : DiskExtensions d S) (large : DiskExtensions d B.snd)
    (vanish : ∀ k, 1 ≤ k → k ≤ N+1 → IsZero ((TopCat.toSSet.obj A.fst).homology IntObject k) ∧
      IsZero ((TopCat.toSSet.obj B.fst).homology IntObject k))
    (cmp : ∀ k, 2 ≤ k → k ≤ N+1 → IsIso ((LocalRelativeHomology.integral k).map i)) :
    ∀ k, k ≤ N → IsZero ((LocalRelativeHomology.integral k).obj
      (ComplementHomologyComparison.complementPair i emb)) :=
  ComplementHomologyComparison.original_relative_vanishing i emb N
    (SingularCone.transport_extensions e (fun j h => small j (h.trans hd)))
    (fun j h => large j (h.trans hd)) (fun k a b => (vanish k a b).1)
    (fun k a b => (vanish k a b).2) cmp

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
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

local notation "SmallBad" => ({a : SphereFam | (Subtype.val a,(0:Pol))∈Bad IdP})
local notation "LargeBad" => ({p : SphereFam×Pol | (Subtype.val (Prod.fst p),Prod.snd p)∈Bad IdP})

local notation "SmallG" => prescribedSmallGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "LargeG" => prescribedEnergyGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R IdP
local notation "ZeroG" => ({v : LargeG | Prod.snd (Subtype.val v)=0})

theorem large_good_retained : LargeG ⊆ ((LargeBad)ᶜ : Set (SphereFam × Pol)) := by
  intro y hy exc
  rcases exc.2 with low | ⟨v,l,hl,root,_⟩
  · exact rankExcludesLow hy.1 low.2
  · exact ontoExcludesLeftRoot (hy.2 (fun i => (v i : Real.Angle))) hl
      (fun q => root q.val q.property)

theorem small_good_retained : SmallG ⊆ ((SmallBad)ᶜ : Set SphereFam) := by
  exact keepZeroByRestriction LargeG LargeBad
    (large_good_retained (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)

local notation "largeKeeps" => large_good_retained (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallKeeps" => small_good_retained (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

/-- Present the original small good subspace by the identical zero slice
inside the enlarged good space. Its embedding records the energy coefficient. -/
def smallGoodIntoRetained : TopCat.of ZeroG ⟶ TopCat.of ↥((SmallBad)ᶜ : Set SphereFam) :=
  goodSliceProjection LargeG ((SmallBad)ᶜ : Set SphereFam) smallKeeps

theorem smallGoodIntoRetained_embedding : Topology.IsEmbedding
    (smallGoodIntoRetained (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R) := by
  exact goodSliceProjection_embedding LargeG ((SmallBad)ᶜ : Set SphereFam) smallKeeps

/-- The first component includes the original energy parameters at zero
polynomial. The second component is literally the inclusion of the
zero slice in the enlarged good space used by the disk induction. -/
def nativeGoodPairArrow :
    TopPair.of (smallGoodIntoRetained (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
      (smallGoodIntoRetained_embedding (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R) ⟶
      SupportedSingular.actualPair (X := TopCat.of (SphereFam×Pol)) largeKeeps :=
  goodSliceArrowZero LargeG LargeBad largeKeeps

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
  have disks := original_good_fiber_disk_extensions (J := J) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol
  have ambient := original_deleted_ambient_homology (J := J) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol
  exact vanishViaGoodSlice Fpair Topology.IsEmbedding.subtypeVal (RelativeDisks.zeroSlice LargeG)
    (by omega : 1 ≤ n-n/20) (n+1) disks.1 disks.2.1 ambient.2.1 compare

#print axioms large_good_retained
#print axioms small_good_retained
#print axioms smallGoodIntoRetained
#print axioms nativeGoodPairArrow
#print axioms smallGoodIntoRetained_embedding
#print axioms original_good_pair_vanishing_of_relative_comparison

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

