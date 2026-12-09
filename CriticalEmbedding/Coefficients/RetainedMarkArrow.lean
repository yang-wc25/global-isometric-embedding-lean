import CriticalEmbedding.Coefficients.RetainedEnergyGeneratorCover
import CriticalEmbedding.Coefficients.OrientationRestrictionArrow
import CriticalEmbedding.Coefficients.NativeDeletedMarkComparison
import CriticalEmbedding.Coefficients.SignedCoverArrows

/-! Reassociation of the original retained, marked incidence lifts on
both sides of the zero-polynomial inclusion. The cover point over the
unchanged projective mark stays fixed in every component. -/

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

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Angles => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Angles => originalMaskedOptional (I := I₀) D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => (extChartAt I₀ x x,v,s.val : Host))
local notation "Row" => frameOptionalRow D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) z.oldRows
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "A₀" => z.oldRows
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
local notation "good" a => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => prescribedEnergyGood (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation z.oldRows K (Fin mDim) (Fin cDim)
local notation "Tangent" a => (EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol)
local notation "Patch" a u => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation "normalChart" a u H => EnergyOrientationPatch.normChart (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a u H

variable (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  x D raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs
local notation "coordinate" a u H => EnergyOrientationPatch.coefficient (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs H
local notation "ambient" a p q eq op => retainedChart (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R hR a p q eq op cDim
local notation "qAt" => (fun t : Disc => Subtype.val (Subtype.val t))
local notation "centerAt" => (fun t : Disc => Prod.fst (Subtype.val (Subtype.val t)))
local notation "polAt" => (fun t : Disc => Prod.snd (Subtype.val (Subtype.val t)))
local notation "markAt" basis => discriminantMark (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R basis

open CategoryTheory ColorCarrier.RelativeDisks HomologicalComplex
local notation "Inc" => NonpolarIncidence (E := Nrm x) z.oldRows K Rows c R
local notation "Little" => {y : Inc // Prod.snd (Prod.snd (Subtype.val y))=0}
local notation "bigJ" => ({y : Inc | Prod.snd (Subtype.val y)∉except} : Set Inc)
local notation "smJ" => ({y : Little | Prod.snd (Subtype.val (Subtype.val y))∉except} : Set Little)
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "smallG" => prescribedSmallGood (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : smallBadᶜ → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set smallBadᶜ)
local notation "fDisc" => retainedDiscriminantInclusion (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
local notation "fInc" => retainedIncidenceInclusion (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
local notation "foot" => incidenceEnergyParameter (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
local notation "bigMark" => (fun a : bigJ => Prod.fst (Subtype.val (Subtype.val a)))
local notation "smMark" => (fun a : smJ => Prod.fst (Subtype.val (Subtype.val (Subtype.val a))))

section Reordering
variable {I : Type} {F : Mk → Type} [∀ v,AddCommGroup (F v)] (S : Atlas (ι := I) F)
local notation "π" => (⟨S.proj,S.isCoveringMap.continuous⟩ : C(S.Total,Mk))
local notation "lift₀" => MarkedPullback z.oldRows K Rows c R π
local notation "little₀" => {y : lift₀ // PullbackSmall z.oldRows K Rows c R π y}
local notation "W₀" => ({y : lift₀ | Prod.snd (Subtype.val (Prod.fst (Subtype.val y)))∉except} : Set lift₀)
local notation "U₀" => ({y : little₀ | Prod.snd (Subtype.val (Prod.fst (Subtype.val (Subtype.val y))))∉except} : Set little₀)

def largeRetainedLift : W₀ ≃ₜ Atlas.PullbackTotal S bigMark where
  toFun y := ⟨(⟨y.val.val.1,y.property⟩,y.val.val.2),y.val.property⟩
  invFun y := ⟨⟨(y.val.1.val,y.val.2),y.property⟩,y.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _
  continuous_invFun := ((((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _

def smallRetainedLift : U₀ ≃ₜ Atlas.PullbackTotal S smMark where
  toFun y := ⟨(⟨⟨y.val.val.val.1,y.val.property⟩,y.property⟩,y.val.val.val.2),y.val.val.property⟩
  invFun y := ⟨⟨⟨(y.val.1.val.val,y.val.2),y.property⟩,y.val.1.val.property⟩,y.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    let a : C(U₀,lift₀) := ⟨fun z => z.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
    let b : C(U₀,Inc) := ⟨fun z => z.val.val.val.1,(continuous_fst.comp continuous_subtype_val).comp a.continuous⟩
    exact (((b.continuous.subtype_mk _).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).comp a.continuous)).subtype_mk _
  continuous_invFun := by
    let a : C(Atlas.PullbackTotal S smMark,smJ) := ⟨fun z => z.val.1,continuous_fst.comp continuous_subtype_val⟩
    let b : C(Atlas.PullbackTotal S smMark,Inc) := ⟨fun z => z.val.1.val.val,
      (continuous_subtype_val.comp continuous_subtype_val).comp a.continuous⟩
    exact (((b.continuous.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _).subtype_mk _).subtype_mk _

variable (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x))
local notation "μ" => markAt basis
local notation "incl" => (⟨fDisc,Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (continuous_subtype_val.comp continuous_subtype_val) continuous_const) _) _⟩ :
  C(smallDisc,Disc))
local notation "largeL" => largeRetainedLift (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R S
local notation "smallL" => smallRetainedLift (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R S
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
  obtain ⟨a,b',bproj,_,square⟩ := retained_discriminant_square (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
    metric η frames hR hf hs basis
  let h := retainedEnergyDiscriminantEquiv (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R metric η frames hR hf hs basis
  have bco (v : bigJ) : b' v=h v := Subtype.ext (Subtype.ext (bproj v))
  have markB (v : bigJ) : bigMark v=μ (b' v) := by
    rw [bco]
    exact (congrArg bigMark (h.symm_apply_apply v)).symm
  have markA (v : smJ) : smMark v=μ (fDisc (a v)) := (markB (fInc v)).trans (congrArg μ (square v))
  let small := (smallL).trans (Atlas.reindexBase S smMark (μ ∘ fDisc) a markA)
  let big := (largeL).trans (Atlas.reindexBase S bigMark μ b' markB)
  refine ⟨small,big,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro t
  exact Subtype.ext (Prod.ext (square (smallL t).val.1) rfl)

end Reordering

#print axioms retained_mark_arrow_square
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
