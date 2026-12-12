import CriticalEmbedding.Coefficients.NativeGoodPairSequence

/-! Subcritical relative homology for the retained physical parameter pairs. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.ComplementHomologyComparison

open CategoryTheory CategoryTheory.Limits ColorCarrier ColorCarrier.SingularCone
open LocalRelativeHomology SingularChainComparison

/-- An ambient filling in one higher dimension suffices at the upper
end. Only injectivity in the preceding degree is needed for the source. -/
theorem relative_below_normal_degree (P : TopPair.{0}) {d : ℕ} (positive : 1≤d)
    (small : DiskExtensions d P.snd) (large : DiskExtensions (d+1) P.fst)
    (k : ℕ) (bound : k≤d) : IsZero ((integral k).obj P) := by
  have smallOne : DiskExtensions 1 P.snd := fun j h => small j (h.trans positive)
  have largeOne : DiskExtensions 1 P.fst := fun j h => large j (by omega)
  have zeroMap : IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) IntObject 0) :=
    zero_native_map_isIso P.map smallOne largeOne
  apply relative_zero_of_maps P k
  · cases k with
    | zero => letI := zeroMap; infer_instance
    | succ j =>
      have fee : j+1+1≤d+1 := by omega
      have vanish : IsZero ((TopCat.toSSet.obj P.fst).homology IntObject (j+1)) :=
        singularHomology_zero_of_disks P.fst large j fee
      exact ⟨fun g h _ => vanish.eq_of_src g h⟩
  · intro j hj
    cases j with
    | zero => letI := zeroMap; infer_instance
    | succ j =>
      have fee : j+1+1≤d := by omega
      have vanish : IsZero ((TopCat.toSSet.obj P.snd).homology IntObject (j+1)) :=
        singularHomology_zero_of_disks P.snd small j fee
      exact ⟨fun g h _ => vanish.eq_of_tgt g h⟩

end CriticalEmbedding.Coefficients.ComplementHomologyComparison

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

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

-- Keep all disk truncation and zero-object arguments on abstract pairs.
private theorem subcriticalPairOfDisks {n : ℕ} (hn : 100 ≤ n)
    (S L : TopPair.{0}) (arrow : S ⟶ L) {X : Type} [TopologicalSpace X]
    (slice : X ≃ₜ S.snd) {rest : Prop}
    (good : DiskExtensions (n-n/20) X ∧ DiskExtensions (n-n/20) L.snd ∧ rest)
    (ambient : DiskExtensions (n+5) S.fst ∧ DiskExtensions (n+5) L.fst)
    (k : ℕ) (subcritical : k < n+1-n/20) :
    IsZero ((LocalRelativeHomology.integral k).obj S) ∧ IsZero ((LocalRelativeHomology.integral k).obj L) ∧
      IsIso ((LocalRelativeHomology.integral k).map arrow) := by
  let d₀ := n-n/20
  have bound : k≤d₀ := by dsimp [d₀]; omega
  have pos₀ : 1≤d₀ := by dsimp [d₀]; omega
  have room : d₀+1≤n+5 := by dsimp [d₀]; omega
  have smallZero : DiskExtensions d₀ S.snd := transport_extensions slice good.1
  have largeGood : DiskExtensions d₀ L.snd := good.2.1
  have smallRetained : DiskExtensions (d₀+1) S.fst := fun j hj => ambient.1 j (hj.trans room)
  have largeRetained : DiskExtensions (d₀+1) L.fst := fun j hj => ambient.2 j (hj.trans room)
  have src : IsZero ((LocalRelativeHomology.integral k).obj S) :=
    ComplementHomologyComparison.relative_below_normal_degree S pos₀ smallZero smallRetained k bound
  have trg : IsZero ((LocalRelativeHomology.integral k).obj L) :=
    ComplementHomologyComparison.relative_below_normal_degree L pos₀ largeGood largeRetained k bound
  have iso : IsIso ((LocalRelativeHomology.integral k).map arrow) :=
    ⟨⟨0,src.eq_of_src _ _,trg.eq_of_src _ _⟩⟩
  exact ⟨src,trg,iso⟩

private theorem combineComparisonRanges {n : ℕ} {S L : TopPair.{0}} (arrow : S ⟶ L)
    (initial : ∀ k, k < n+1-n/20 →
      IsZero ((LocalRelativeHomology.integral k).obj S) ∧
      IsZero ((LocalRelativeHomology.integral k).obj L) ∧
      IsIso ((LocalRelativeHomology.integral k).map arrow))
    (finalRange : ∀ k, n+1-n/20 ≤ k → k ≤ n+2 →
      IsIso ((LocalRelativeHomology.integral k).map arrow)) :
    ∀ k, 2 ≤ k → k ≤ n+2 → IsIso ((LocalRelativeHomology.integral k).map arrow) :=
  fun k _ high => (lt_or_ge k (n+1-n/20)).elim
    (fun h => (initial k h).2.2) (fun h => finalRange k h high)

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


local notation "SmallG" => prescribedSmallGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "LargeG" => prescribedEnergyGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R IdP
local notation "ZeroG" => ({v : LargeG | Prod.snd (Subtype.val v)=0})

local notation "Fpair" => nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

/-- Both retained physical pairs have zero relative integral homology
below the original normal dimension. The resulting comparison is the
map of the actual zero-polynomial inclusion. -/
theorem native_subcritical_relative
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (k : ℕ) (subcritical : k < n+1-n/20) :
    let S := TopPair.of (smallGoodIntoRetained (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
      (smallGoodIntoRetained_embedding (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    let L := SupportedSingular.actualPair (X := TopCat.of (SphereFam×Pol))
      (large_good_retained (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    IsZero ((LocalRelativeHomology.integral k).obj S) ∧ IsZero ((LocalRelativeHomology.integral k).obj L) ∧
      IsIso ((LocalRelativeHomology.integral k).map Fpair) := by
  intro S L
  exact subcriticalPairOfDisks (n := n) hn S L Fpair (X := ↥SmallG) (RelativeDisks.zeroSlice LargeG)
    (original_good_fiber_disk_extensions (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol)
    (original_deleted_ambient_extensions (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol) k subcritical

/-- Only the degrees from the normal dimension through n+2 still
require the global Thom comparison. -/
theorem original_good_pair_vanishing_of_critical_comparison
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (compare : ∀ k,n+1-n/20≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map Fpair)) :
    ∀ k,k≤n+1 → IsZero ((LocalRelativeHomology.integral k).obj (TopPair.ofSubset (X := TopCat.of LargeG) ZeroG)) := by
  exact original_good_pair_vanishing_of_relative_comparison (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol
    (combineComparisonRanges (n := n) Fpair
      (native_subcritical_relative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol) compare)

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

#print axioms CriticalEmbedding.Coefficients.ComplementHomologyComparison.relative_below_normal_degree
#print axioms CriticalEmbedding.Coefficients.FlagStarRows.Equatorial.native_subcritical_relative
#print axioms CriticalEmbedding.Coefficients.FlagStarRows.Equatorial.original_good_pair_vanishing_of_critical_comparison

