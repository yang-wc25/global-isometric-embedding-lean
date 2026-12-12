import CriticalEmbedding.Coefficients.NativeEnergyDiscriminant
import CriticalEmbedding.Coefficients.EquatorialMarkedHomology
import CriticalEmbedding.Coefficients.OrientationRestrictionArrow
import CriticalEmbedding.Coefficients.SignedCoverArrows

/-! Reassociation of the original retained, marked incidence lifts on
both sides of the zero-polynomial inclusion. The cover point over the
unchanged projective mark stays fixed in every component. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open scoped ContDiff Topology BigOperators Classical InnerProductSpace
open IntegralOrientationCover

section RestrictTotal

variable {Y X I : Type} [TopologicalSpace Y] [TopologicalSpace X]
  {F : X → Type} [∀ v,AddCommGroup (F v)] (S : IntegralOrientationCover.Atlas (ι := I) F)
  (p : Y → X) (U W : Set Y)

-- Pulling the cover back commutes with restricting its base.  The
-- second version keeps both the zero-section and retention proofs.
private def retainTotal :
    {v : Atlas.PullbackTotal S p // v.val.1 ∈ W} ≃ₜ
      Atlas.PullbackTotal S (fun y : W => p y.val) where
  toFun y := ⟨(⟨y.val.val.1,y.property⟩,y.val.val.2),y.val.property⟩
  invFun y := ⟨⟨(y.val.1.val,y.val.2),y.property⟩,y.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

private def retainRestrictedTotal :
    {v : {u : Atlas.PullbackTotal S p // u.val.1 ∈ U} // v.val.val.1 ∈ W} ≃ₜ
      Atlas.PullbackTotal S (fun y : {u : U // u.val ∈ W} => p y.val.val) where
  toFun y := ⟨(⟨⟨y.val.val.val.1,y.val.property⟩,y.property⟩,y.val.val.val.2),y.val.val.property⟩
  invFun y := ⟨⟨⟨(y.val.1.val.val,y.val.2),y.property⟩,y.val.1.val.property⟩,y.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have c : Continuous (fun v : {v : {u : Atlas.PullbackTotal S p // u.val.1 ∈ U} // v.val.val.1 ∈ W} =>
        v.val.val.val) := continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (((c.fst.subtype_mk _).subtype_mk _).prodMk c.snd).subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun v : Atlas.PullbackTotal S (fun y : {u : U // u.val ∈ W} => p y.val.val) =>
        v.val.1.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    exact (((c.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _).subtype_mk _).subtype_mk _

end RestrictTotal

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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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

local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "SphereFam" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Marks" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) (SparseIntegerCharacters.oldRows z) K Rows c R
local notation "SmallInc" => {y : EnergyInc // Prod.snd (Prod.snd (Subtype.val y))=0}
local notation "Bad" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

local notation "SmallBad" => ({a : SphereFam | (Subtype.val a,(0:Pol))∈Bad IdP})
local notation "LargeBad" => ({p : SphereFam×Pol | (Subtype.val (Prod.fst p),Prod.snd p)∈Bad IdP})

local notation "Compression" => fullEnergyCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "SmallG" => ({a : SphereFam |
  (∀ i, 3 ≤ Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (a.val i)).range) ∧
  ∀ angle : Torus (n/20), Surjective (Compression a.val (0 : Pol) angle)} : Set SphereFam)
local notation "LargeG" => ({q : SphereFam × Pol |
  (∀ i, 3 ≤ Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (q.1.val i)).range) ∧
  ∀ angle : Torus (n/20), Surjective (Compression q.1.val (IdP q.2) angle)} : Set (SphereFam × Pol))

local notation "SmG" => ((Subtype.val : ↥((SmallBad)ᶜ : Set SphereFam) → SphereFam) ⁻¹' SmallG)
local notation "LgG" => ((Subtype.val : ↥((LargeBad)ᶜ : Set (SphereFam × Pol)) → SphereFam×Pol) ⁻¹' LargeG)

local notation "BigJ" => ({y : EnergyInc | Prod.snd (Subtype.val y)∉Bad IdP})
local notation "SmallJ" => ({y : SmallInc | Prod.snd (Subtype.val (Subtype.val y))∉Bad IdP})
local notation "BigΔ" => ((LgG)ᶜ : Set ↥((LargeBad)ᶜ : Set (SphereFam × Pol)))
local notation "SmallΔ" => ((SmG)ᶜ : Set ↥((SmallBad)ᶜ : Set SphereFam))

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))) ds (fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε η)

local notation "fDisc" => retainedDiscriminantInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "fInc" => retainedIncidenceInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "bigMark" => (fun a : BigJ => Prod.fst (Subtype.val (Subtype.val a)))
local notation "smMark" => (fun a : SmallJ => Prod.fst (Subtype.val (Subtype.val (Subtype.val a))))

section Reordering

variable {I : Type}
  {F : ProjectiveMark (E := normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
    (SparseIntegerCharacters.oldRows z) → Type}
  [∀ v,AddCommGroup (F v)] (S : IntegralOrientationCover.Atlas (ι := I) F)

local notation "coverMap₀" => (⟨S.proj,S.isCoveringMap.continuous⟩ : C(S.Total,Marks))
local notation "lift₀" => MarkedPullback (E := Nrm x) (V := Old x) (SparseIntegerCharacters.oldRows z) K Rows c R coverMap₀
local notation "little₀" => {y : lift₀ // PullbackSmall (SparseIntegerCharacters.oldRows z) K Rows c R coverMap₀ y}
local notation "W₀" => ({y : lift₀ | Prod.snd (Subtype.val (Prod.fst (Subtype.val y)))∉Bad IdP} : Set lift₀)
local notation "U₀" => ({y : little₀ | Prod.snd (Subtype.val (Prod.fst (Subtype.val (Subtype.val y))))∉Bad IdP} : Set little₀)

def largeRetainedLift : W₀ ≃ₜ Atlas.PullbackTotal S bigMark :=
  retainTotal S (fun y : EnergyInc => y.val.1) {y | y.val.2 ∉ Bad IdP}

def smallRetainedLift : U₀ ≃ₜ Atlas.PullbackTotal S smMark :=
  retainRestrictedTotal S (fun y : EnergyInc => y.val.1) {y | y.val.2.2 = 0} {y | y.val.2 ∉ Bad IdP}

variable (basis : Module.Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
local notation "μ" => discriminantMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R basis
local notation "incl" => (⟨fDisc,by exact Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (Continuous.comp continuous_subtype_val continuous_subtype_val) continuous_const) _) _⟩ :
  C(↥SmallΔ,↥BigΔ))
local notation "largeL" => largeRetainedLift (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R S
local notation "smallL" => smallRetainedLift (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R S
local notation "keep" => (fun t : U₀ => (⟨Subtype.val (Subtype.val t),Subtype.property t⟩ : W₀))
local notation "bigFlip" => (fun t : W₀ => (⟨⟨(Prod.fst (Subtype.val (Subtype.val t)),S.deck (Prod.snd (Subtype.val (Subtype.val t)))),Subtype.property (Subtype.val t)⟩,Subtype.property t⟩ : W₀))
local notation "smFlip" => (fun t : U₀ => (⟨⟨⟨(Prod.fst (Subtype.val (Subtype.val (Subtype.val t))),S.deck (Prod.snd (Subtype.val (Subtype.val (Subtype.val t))))),Subtype.property (Subtype.val (Subtype.val t))⟩,
  Subtype.property (Subtype.val t)⟩,Subtype.property t⟩ : U₀))

include hR hf hs frames in
/-- The very two retained lifts of the marked deformation and deletion
calculation are homeomorphic to the fiber products on the physical
discriminants. Both vertical maps retain each individual cover point. -/
theorem retained_mark_arrow_square :
    ∃ (small : U₀ ≃ₜ Atlas.PullbackTotal S (μ ∘ fDisc))
      (big : W₀ ≃ₜ Atlas.PullbackTotal S μ),
      (∀ t,small (smFlip t)=Atlas.pullbackNeg S (μ ∘ fDisc) (small t)) ∧
      (∀ t,big (bigFlip t)=Atlas.pullbackNeg S μ (big t)) ∧
      (∀ t,(small t).val.2=t.val.val.val.2) ∧
      (∀ t,(big t).val.2=t.val.val.2) ∧
      ∀ t,big (keep t)=Atlas.markInclusion fDisc (incl).continuous S μ (small t) := by
  have rel := retained_discriminant_square (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric η frames hR hf hs basis
  refine Exists.elim rel ?_
  intro a both
  refine Exists.elim both ?_
  intro b' facts
  let h := retainedEnergyDiscriminantEquiv (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric η frames hR hf hs basis
  have reads (p : BigΔ) : bigMark (h.symm p) = μ p := rfl
  have markB (v : BigJ) : bigMark v = μ (b' v) := by
    have eq : b' v = h v := Subtype.ext (Subtype.ext (facts.1 v))
    exact (congrArg bigMark (h.symm_apply_apply v)).symm.trans
      ((reads (h v)).trans (congrArg μ eq.symm))
  have markA (v : SmallJ) : smMark v = μ (fDisc (a v)) :=
    (markB (fInc v)).trans (congrArg μ (facts.2.2 v))
  let small := (smallL).trans (Atlas.reindexBase S smMark (μ ∘ fDisc) a markA)
  let big := (largeL).trans (Atlas.reindexBase S bigMark μ b' markB)
  refine ⟨small,big,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro t
  exact Subtype.ext (Prod.ext (facts.2.2 (smallL t).val.1) rfl)

end Reordering

#print axioms largeRetainedLift
#print axioms smallRetainedLift
#print axioms retained_mark_arrow_square
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
