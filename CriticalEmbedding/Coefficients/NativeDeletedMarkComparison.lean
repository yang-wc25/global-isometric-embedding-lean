import CriticalEmbedding.Coefficients.EquatorialSignedHomology
import CriticalEmbedding.Coefficients.MarkedDeletionTracks
import CriticalEmbedding.Coefficients.DeletedSignedInclusion

/-! The polynomial-zero inclusion on the retained nonpolar incidence,
with the original integral orientation generator at each mark. Both
vertical maps delete the inverse image of the same exceptional set,
and the bottom inclusion is induced by the original equatorial map. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function CategoryTheory HomologicalComplex Stress AngularPolynomial Incidence.OldRows Incidence.FundedGraph
  ColorCarrier.RelativeDisks ColorCarrier.SingularCone SupportedSingular
open scoped Classical Topology InnerProductSpace

section Marked

variable {n : ℕ} {E V J O : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J] [TopologicalSpace O]
variable (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
  (kernel : Torus (n/20) → Submodule ℝ V) (row : Torus (n/20) → OldLine n → V →L[ℝ] ℝ)
  (c : J → Frequency (n/20) →₀ ℂ) (radius : OldLine n → ℝ)

local notation "Inc" => NonpolarIncidence (E := E) A kernel row c radius
local notation "Mk" => ProjectiveMark (E := E) A
local notation "SInc" => {u : Inc // Small A kernel row c radius u}

variable («π» : C(O,ProjectiveMark (E := E) A)) (flip : C(O,O)) (overBase : ∀ o,«π» (flip o)=«π» o)
local notation "L" => MarkedPullback A kernel row c radius «π»
local notation "S" => {v : L // PullbackSmall A kernel row c radius «π» v}
local notation "σ" => smallPullbackDeck A kernel row c radius «π» flip overBase
local notation "τ" => pullbackDeck A kernel row c radius «π» flip overBase
local notation "incl" => TopCat.ofHom ((pullbackSmallEquiv A kernel row c radius «π»).toFun)
local notation "deckEq" => pullbackDeck_forward A kernel row c radius «π» flip overBase

/-- The actual map on retained generators is the lifted equatorial
inclusion. The two vertical isomorphisms identify its square with the
undeleted inclusion in each allowed degree. -/
theorem signed_marked_inclusion_after_removal (bad : Set Inc) {b : ℕ} (cover : IsCoveringMap «π»)
    (small : SimplexRemoval ((Subtype.val : SInc → Inc) ⁻¹' bad) b) (large : SimplexRemoval bad b)
    (k : ℕ) (fee : k+1<b) :
    let U : Set S := {v | v.val.val.1∉bad}
    let W : Set L := {v | v.val.1∉bad}
    let iU : SignedExcision.Invariant σ U := fun _ => Iff.rfl
    let iW : SignedExcision.Invariant τ W := fun _ => Iff.rfl
    let keep : MapsTo incl U W := fun _ h => h
    IsIso (signedEmbedding σ U iU k) ∧ IsIso (signedEmbedding τ W iW k) ∧
      IsIso (homologyMap (retainedSignedMap σ τ incl deckEq U W iU iW keep) k) := by
  intro U W iU iW keep
  let mark : C(Inc,Mk) := ⟨fun v => v.val.1,continuous_fst.comp continuous_subtype_val⟩
  let smark : C(SInc,Mk) := ⟨fun v => v.val.val.1,mark.continuous.comp continuous_subtype_val⟩
  let core : Set Inc := {v | Small A kernel row c radius v}
  let restricted : S ≃ₜ MarkFiber smark «π» := restrictMarkFiber mark «π» core
  have equivSmall (v : S) : restricted (σ v) = sheetAction smark «π» flip overBase (restricted v) := rfl
  let smallBad : Set SInc := (Subtype.val : SInc → Inc) ⁻¹' bad
  have hU : IsIso (signedEmbedding σ U iU k) :=
    marked_deletion_isIso (X := TopCat.of S) smark «π» cover flip overBase restricted σ equivSmall
      smallBad small k fee
  have hW : IsIso (signedEmbedding τ W iW k) :=
    marked_deletion_isIso (X := TopCat.of L) mark «π» cover flip overBase (Homeomorph.refl L) τ
      (fun _ => rfl) bad large k fee
  have whole : IsIso (homologyMap (SignedChainComplex.mapComplex σ τ incl deckEq) k) :=
    inferInstanceAs (IsIso (signedPullbackHomologyIso A kernel row c radius «π» flip overBase k).hom)
  exact ⟨hU,hW,retainedSigned_isIso σ τ incl deckEq U W iU iW keep k hU hW whole⟩

private theorem signed_marked_of_four
    (BadSet : Set ((OldLine n → EnergyColumnSpace E) × (J → V →L[ℝ] E)))
    {b : ℕ} (cover : IsCoveringMap «π») {P Q : Prop}
    (h : P ∧ Q ∧
      SimplexRemoval {p : {y : Inc // y.val.2.2=0} | (p.val.val.2.1,p.val.val.2.2)∈BadSet} b ∧
      SimplexRemoval {p : Inc | (p.val.2.1,p.val.2.2)∈BadSet} b)
    (k : ℕ) (fee : k+1<b) :
    let U : Set S := {v | (v.val.val.1.val.2.1,v.val.val.1.val.2.2)∉BadSet}
    let W : Set L := {v | (v.val.1.val.2.1,v.val.1.val.2.2)∉BadSet}
    let iU : SignedExcision.Invariant σ U := fun _ => Iff.rfl
    let iW : SignedExcision.Invariant τ W := fun _ => Iff.rfl
    let keep : MapsTo incl U W := fun _ h => h
    IsIso (signedEmbedding σ U iU k) ∧ IsIso (signedEmbedding τ W iW k) ∧
      IsIso (homologyMap (retainedSignedMap σ τ incl deckEq U W iU iW keep) k) :=
  signed_marked_inclusion_after_removal A kernel row c radius «π» flip overBase
    {p : Inc | (p.val.2.1,p.val.2.2)∈BadSet} cover h.2.2.1 h.2.2.2 k fee

end Marked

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

abbrev integralDeletionIsIso {Y : Type} [TopologicalSpace Y] (bad : Set Y) (k : ℕ) :=
  IsIso (homologyMap (SingularChainComparison.mapComplex (SupportedSingular.embed (X := TopCat.of Y) badᶜ)) k)

private theorem deletionAt_of_removal {Y : Type} [TopologicalSpace Y] (bad : Set Y) {b : ℕ}
    (remove : SimplexRemoval bad b) (k : ℕ) (fee : k+1<b) : integralDeletionIsIso bad k :=
  integral_deletion_isIso (Y := TopCat.of Y) badᶜ (by simpa only [compl_compl] using remove) k fee

private theorem four_integral_of_removals {X Y Z W : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {A : Set X} {B : Set Y} {C₀ : Set Z} {D₀ : Set W} {r s : ℕ}
    (h : SimplexRemoval A r ∧ SimplexRemoval B r ∧ SimplexRemoval C₀ s ∧ SimplexRemoval D₀ s) :
    (∀ k,k+1<r → integralDeletionIsIso A k ∧ integralDeletionIsIso B k) ∧
      (∀ k,k+1<s → integralDeletionIsIso C₀ k ∧ integralDeletionIsIso D₀ k) :=
  ⟨fun k e => ⟨deletionAt_of_removal A h.1 k e, deletionAt_of_removal B h.2.1 k e⟩,
   fun k e => ⟨deletionAt_of_removal C₀ h.2.2.1 k e, deletionAt_of_removal D₀ h.2.2.2 k e⟩⟩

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
local notation "Marks" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) (SparseIntegerCharacters.oldRows z) K Rows c R
local notation "SmallInc" => {y : EnergyInc // Prod.snd (Prod.snd (Subtype.val y))=0}
local notation "Bad" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

/-- All four inclusions of the retained original spaces on integral homology,
at their respective physical codimension thresholds. -/
theorem original_four_integral_deletions
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) :
    let smallH : Set SphereFam := {a | (a.val,(0:Pol))∈Bad IdP}
    let largeH : Set (SphereFam×Pol) := {p | (p.1.val,p.2)∈Bad IdP}
    let smallJ : Set SmallInc := {p | (p.val.val.2.1,p.val.val.2.2)∈Bad IdP}
    let largeJ : Set EnergyInc := {p | (p.val.2.1,p.val.2.2)∈Bad IdP}
    (∀ k,k+1<n+6 → integralDeletionIsIso smallH k ∧ integralDeletionIsIso largeH k) ∧
      (∀ k,k+1<n+6-(n+1-n/20) → integralDeletionIsIso smallJ k ∧ integralDeletionIsIso largeJ k) := by
  intro smallH largeH smallJ largeJ
  exact four_integral_of_removals (A := smallH) (B := largeH) (C₀ := smallJ) (D₀ := largeJ)
    (r := n+6) (s := n+6-(n+1-n/20))
    (original_four_simplex_removals (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol)

/-- The signed homology comparison uses the actual primitive flip over
each mark, the same material and pulse, and the actual exceptional set. -/
theorem original_retained_orientation_homology
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) (k : ℕ) (fee : k+1<n+6-(n+1-n/20)) :
    let T := NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj κ frames hf hsol
    let «π» : C(T.Total,Marks) := ⟨T.proj,T.isCoveringMap.continuous⟩
    let flip : C(T.Total,T.Total) := ⟨T.deck,T.continuous_deck⟩
    let overBase : ∀ o,«π» (flip o)=«π» o := fun _ => rfl
    let S := smallPullbackDeck (SparseIntegerCharacters.oldRows z) K Rows c R «π» flip overBase
    let L := pullbackDeck (SparseIntegerCharacters.oldRows z) K Rows c R «π» flip overBase
    let f₀ := TopCat.ofHom (pullbackSmallEquiv (SparseIntegerCharacters.oldRows z) K Rows c R «π»).toFun
    let hf₀ := pullbackDeck_forward (SparseIntegerCharacters.oldRows z) K Rows c R «π» flip overBase
    let U : Set {v : MarkedPullback (SparseIntegerCharacters.oldRows z) K Rows c R «π» // PullbackSmall (SparseIntegerCharacters.oldRows z) K Rows c R «π» v} :=
      {v | (v.val.val.1.val.2.1,v.val.val.1.val.2.2)∉Bad IdP}
    let W : Set (MarkedPullback (SparseIntegerCharacters.oldRows z) K Rows c R «π») := {v | (v.val.1.val.2.1,v.val.1.val.2.2)∉Bad IdP}
    let iU : SignedExcision.Invariant S U := fun _ => Iff.rfl
    let iW : SignedExcision.Invariant L W := fun _ => Iff.rfl
    let keep : MapsTo f₀ U W := fun _ h => h
    IsIso (signedEmbedding S U iU k) ∧ IsIso (signedEmbedding L W iW k) ∧
      IsIso (homologyMap (retainedSignedMap S L f₀ hf₀ U W iU iW keep) k) := by
  intro T «π» flip overBase
  exact signed_marked_of_four (E := Nrm x) (V := Old x) (J := J)
    (SparseIntegerCharacters.oldRows z) K Rows c R «π» flip overBase (Bad IdP) (b := n+6-(n+1-n/20)) T.isCoveringMap
    (original_four_simplex_removals (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol) k fee

#print axioms signed_marked_inclusion_after_removal
#print axioms integralDeletionIsIso
#print axioms original_four_integral_deletions
#print axioms original_retained_orientation_homology

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

