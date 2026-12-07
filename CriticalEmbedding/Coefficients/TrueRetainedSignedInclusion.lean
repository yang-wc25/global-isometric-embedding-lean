import CriticalEmbedding.Coefficients.RetainedMarkArrow

/-! Signed homology of the true integral normal-generator covers on
the retained discriminants, with the horizontal map induced by the
original inclusion at zero polynomial. -/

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

variable (D : NativeInventory I₀ M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → Amb} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Freq →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "K" => (fun a : Angles => (Hold (x,a,s)).ker)
local notation "Rows" => (fun _ : Angles => originalMaskedOptional D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ E₀)


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => (extChartAt I₀ x x,v,s.val : Host))
local notation "Row" => frameOptionalRow D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Dir" => originalNominatedDirection D raw z m ρ sf θ d ds δ C code ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) z.oldRows
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "A₀" => z.oldRows
local notation "compression" => fullEnergyCompression D raw z m ρ sf θ d ds δ C code ε x s c
local notation "good" a => {p : EnergyTangentProduct (a : Sphere).val × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (a : Sphere).val p.1) p.2 α)}
local notation "except" => exceptionalOriginalSet D raw z m ρ sf θ d ds δ C code ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (q.1.val,q.2)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => prescribedEnergyGood D raw z m ρ sf θ d ds δ C code ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a => (energyProductHemisphere R hR a).prod (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot D raw z m ρ sf θ d ds δ C code ε x s c

open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation z.oldRows K (Fin mDim) (Fin cDim)
local notation "Tangent" a => (EnergyTangentProduct (a : Sphere).val × Pol)
local notation "Patch" a u => EnergyOrientationPatch D raw z m ρ sf θ d ds δ C code ε x s c b R a u
local notation "normalChart" a u H => EnergyOrientationPatch.normChart D raw z m ρ sf θ d ds δ C code ε x s c b R a u H

variable (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
  (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas x D raw z m ρ sf θ d ds b metric
  lo hi ε δ C code s hn inj η frames hf hs
local notation "coordinate" a u H => EnergyOrientationPatch.coefficient D raw z m ρ sf θ d ds δ C code ε x s c b R a u hf hs H
local notation "ambient" a p q eq op => retainedChart D raw z m ρ sf θ d ds δ C code ε x s c R hR a p q eq op cDim
local notation "qAt" => (fun t : Disc => t.val.val)
local notation "centerAt" => (fun t : Disc => t.val.val.1)
local notation "polAt" => (fun t : Disc => t.val.val.2)
local notation "markAt" basis => discriminantMark D raw z m ρ sf θ d ds δ C code ε x s c R basis

open CategoryTheory ColorCarrier.RelativeDisks HomologicalComplex
local notation "Inc" => NonpolarIncidence (E := Nrm x) z.oldRows K Rows c R
local notation "Little" => {y : Inc // y.val.2.2=0}
local notation "bigJ" => ({y : Inc | (y.val.2.1,y.val.2.2)∉except} : Set Inc)
local notation "smJ" => ({y : Little | (y.val.val.2.1,y.val.val.2.2)∉except} : Set Little)
local notation "smallBad" => ({v : Sphere | (v.val,(0 : Pol))∈except} : Set Sphere)
local notation "smallG" => prescribedSmallGood D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "smallGood" => ((Subtype.val : smallBadᶜ → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set smallBadᶜ)
local notation "fDisc" => retainedDiscriminantInclusion D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "fInc" => retainedIncidenceInclusion D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "foot" => incidenceEnergyParameter D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "bigMark" => (fun a : bigJ => a.val.val.1)
local notation "smMark" => (fun a : smJ => a.val.val.val.1)

local notation "G₀" => energySliceGerm D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "incl" => (⟨fDisc,by
  exact ((((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _).subtype_mk _)⟩ :
  C(smallDisc,Disc))
local notation "liftDeck" T => (⟨(T).deck,(T).continuous_deck⟩ : C((T).Total,(T).Total))

/-- The homology isomorphism belongs to the actual push of integral
normal generators at zero polynomial. The two cover topologies use
the sphere charts of the retained discriminant, and every large local
read acts on the original ambient costalk. -/
theorem true_retained_signed_inclusion :
    let op := (isClosed_energyExceptional D raw z m ρ sf θ d ds δ C code ε x s c b R metric
      hn inj η frames hR hf hs).isOpen_compl
    ∃ (patch : ∀ t : Disc,Patch (centerAt t) (polAt t))
      (U : Atlas (ι := Disc) (fun t : smallDisc => costalk smallGood t.val cDim))
      (T : Atlas (ι := Disc) (fun t : Disc => costalk trueGood t.val cDim))
      (l : C(U.Total,T.Total)) (equivariance : ∀ a,l (U.deck a)=T.deck (l a)),
      IsCoveringMap U.proj ∧ IsCoveringMap T.proj ∧
      (∀ (a : U.Total), (⟨T.proj (l a),(T.primitive (l a)).val⟩ : Σ t : Disc,costalk trueGood t.val cDim)=
        ⟨fDisc (U.proj a),(G₀ (U.proj a).val).push cDim (U.primitive a).val⟩) ∧
      (∀ i t,t∈U.domain i ↔ fDisc t∈T.domain i) ∧
      (∀ i t v,U.read i t v=T.read i (fDisc t) ((G₀ t.val).push cDim v)) ∧
      (∀ (i t : Disc),
        let E := hemi (centerAt i)
        let p := E.symm (qAt t)
        ∀ (ht : qAt t∈E.target) (hp : p∈(patch i).domain),t∈T.domain i ∧ ∀ (bad : p∉good (centerAt i)) v,
          T.read i t v=(normalChart (centerAt i) (polAt i) (patch i)).reading (by omega)
            p ((patch i).inside hp) bad ((ambient (centerAt i) p t.val (E.right_inv ht) op).symm v)) ∧
      ∀ k : ℕ,k+1<n+6-cDim → IsIso (homologyMap (SignedCoverArrows.chainMap (liftDeck U) (liftDeck T) l equivariance) k) := by
  intro op
  let basis := Module.finBasisOfFinrankEq ℝ (Nrm x)
    (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
  let S := full
  let μ := markAt basis
  let π : C(S.Total,Mk) := ⟨S.proj,S.isCoveringMap.continuous⟩
  let flips := liftDeck S
  let fb : ∀ o,π (flips o)=π o := fun _ => rfl
  let g (t : smallDisc) := AddEquiv.ofBijective ((G₀ t.val).push cDim)
    (retained_energy_slice_bijective D raw z m ρ sf θ d ds δ C code ε x s c b R metric
      hn inj η frames hR hf hs t.val t.property cDim)
  obtain ⟨patch,T,ξ,e,cover,proj,deck,_,chart⟩ :=
    retained_energy_generator_cover D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames
  let U := Atlas.restricted T fDisc (incl).continuous g
  let l := Atlas.restrictionLift T fDisc (incl).continuous g
  let eqd := Atlas.restriction_deck T fDisc (incl).continuous g
  refine ⟨patch,U,T,l,eqd,U.isCoveringMap,cover,?_,fun _ _ => Iff.rfl,fun _ _ _ => rfl,?_,?_⟩
  · intro a
    exact congrArg (fun v : costalk trueGood (fDisc (U.proj a)).val cDim => Sigma.mk (fDisc (U.proj a)) v)
      (Atlas.restriction_primitive T fDisc (incl).continuous g a)
  · intro i t E₀ p tar hp
    exact ⟨(chart i t tar hp).1,(chart i t tar hp).2.2⟩
  · let σ₀ := smallPullbackDeck z.oldRows K Rows c R π flips fb
    let τ₀ := pullbackDeck z.oldRows K Rows c R π flips fb
    let f₀ := TopCat.ofHom (pullbackSmallEquiv z.oldRows K Rows c R π).toFun
    let lift₀ := MarkedPullback z.oldRows K Rows c R π
    let little₀ := {t : lift₀ // PullbackSmall z.oldRows K Rows c R π t}
    let A : Set little₀ := {t | (t.val.val.1.val.2.1,t.val.val.1.val.2.2)∉except}
    let B : Set lift₀ := {t | (t.val.1.val.2.1,t.val.1.val.2.2)∉except}
    let iA : SignedExcision.Invariant σ₀ A := fun _ => Iff.rfl
    let iB : SignedExcision.Invariant τ₀ B := fun _ => Iff.rfl
    let keep : MapsTo f₀ A B := fun _ h => h
    let σ := (SignedSubspaceChains.deck σ₀ A iA).hom
    let τ := (SignedSubspaceChains.deck τ₀ B iB).hom
    let map := (retainedMap f₀ A B keep).hom
    obtain ⟨es,eb,esFlip,ebFlip,_,_,square⟩ :=
      retained_mark_arrow_square D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric η frames S basis
    let h₀ := Atlas.littleEquiv T fDisc (incl).continuous g S μ e proj
    let e₀ := es.trans h₀
    let e₁ := eb.trans e
    have h₁ (a : A) : e₀ (σ a)=U.deck (e₀ a) :=
      (congrArg h₀ (esFlip a)).trans (Atlas.little_deck T fDisc (incl).continuous g S μ e proj deck (es a))
    have h₂ (a : B) : e₁ (τ a)=T.deck (e₁ a) := (congrArg e (ebFlip a)).trans (deck _)
    have comm (a : A) : e₁ (map a)=l (e₀ a) := (congrArg e (square a)).trans
      (Atlas.little_square T fDisc (incl).continuous g S μ e proj (es a)).symm
    intro k fee
    exact SignedCoverArrows.transfer σ τ (liftDeck U) (liftDeck T) map l e₀ e₁ (fun _ => rfl) eqd h₁ h₂ comm k
      (original_retained_orientation_homology D raw z m ρ sf θ d ds δ C code ε x s c b R metric hn inj η frames
        hR hf hs k fee).2.2

#print axioms true_retained_signed_inclusion

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
