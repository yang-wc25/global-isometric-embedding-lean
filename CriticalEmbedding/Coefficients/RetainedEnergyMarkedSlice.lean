import CriticalEmbedding.Coefficients.EnergyMarkedOrientation
import CriticalEmbedding.Coefficients.NativeEnergySliceCostalk

/-!
# The marked determinant under the removed-locus polynomial-zero inclusion

The small and large costalks are evaluated with the same actual
hemisphere residual and held-stress frame. The true normal basis of
that residual, the projective chart tangent, and the original held
equations determine the marked integral coefficient. The original
map of pairs carries its small value to its large value, including
for a primitive class of either sign.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open CategoryTheory CategoryTheory.Limits HomologicalComplex ColorCarrier ColorCarrier.RelativeDisks
  ColorCarrier.SingularCone SingularChainComparison SupportedSingular SingularSubdivision.Realization
open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open ColorCarrier.SingularCone SingularSubdivision
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk LocalRelativeHomology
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

variable (D : NativeInventory I₀ M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → Amb} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Freq →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "K" => (fun a : Angles => (Hold (x,a,s)).ker)
local notation "Rows" => (fun _ : Angles => originalMaskedOptional D raw z sf ds x)

local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ E₀)

variable (R : OldLine n → ℝ)
local notation "SphereFam" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) z.oldRows K Rows c R
local notation "SmallInc" => {y : EnergyInc // y.val.2.2=0}
local notation "Bad" => exceptionalOriginalSet D raw z m ρ sf θ d ds δ C code ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

local notation "SmallBad" => ({a : SphereFam | (a.val,(0:Pol))∈Bad IdP})
local notation "LargeBad" => ({p : SphereFam×Pol | (p.1.val,p.2)∈Bad IdP})


local notation "SmallG" => prescribedSmallGood D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "LargeG" => prescribedEnergyGood D raw z m ρ sf θ d ds δ C code ε x s c R IdP
local notation "ZeroG" => ({v : LargeG | v.val.2=0})

local notation "SmG" => ((Subtype.val : SmallBadᶜ → SphereFam) ⁻¹' SmallG)
local notation "LgG" => ((Subtype.val : LargeBadᶜ → SphereFam×Pol) ⁻¹' LargeG)
local notation "smallToBig" => deletedAmbientInclusion D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "AtMark" => fullEnergyMarkedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Compression" => fullEnergyCompression D raw z m ρ sf θ d ds δ C code ε x s c

open IncidenceOrientation IntegralOrientationCover ResidualMarkedSplitting MarkedNormalFrameReading

local notation "Mod" => ProjectorModel n (n-1)
local notation "Fr" => (Fin (2*n-1) → HeldChartMark E₀ (n/20) → StressCoordinateModel n)
local notation "atRow" => originalReadAt x b lo hi s
local notation "ι" => Fin (n/20+(n-1-1))
local notation "deg" => (n+1-n/20)
local notation "κ₀" => Fin (n+1-n/20)
local notation "Germ₀" => energySliceGerm D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "actual" => energyEquationFiber D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Eqn" a basis pivot fr => spherePolynomialEquation D raw z sf ds x s c b R a basis pivot fr
local notation "Normal" a basis pivot fr k Z mark eq W dim =>
  energyNormalCoefficient D raw z m ρ sf θ d ds δ C code ε x s c b R a basis pivot fr (0:Pol) k Z mark eq W dim

theorem retained_energy_marked_slice
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (η : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε η)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (q : SmallBadᶜ) (bad : q∉SmG) :
    ∃ (mark : Marks) (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (idx : ProjectorChartIndex n (n-1) (Nrm x))
      (k : Mod) (fr : Fr) (Z : RegularProjectionGerm (Eqn q.val basis idx.pivot fr) (0,(0:Pol)) k)
      (eq : chartMark z.oldRows basis idx.pivot k=mark) (W : Module.Basis (Fin (2*n-1)) ℝ (K mark.val.1))
      (dim : Module.finrank ℝ Z.read.ker=deg),
      AtMark q.val.val 0 mark ∧ k∈(originalProjectorChart z.oldRows basis idx).source ∧
      (∀ i,(W i : Old x)=atRow fr k.1 i) ∧
      (∀ t : EnergyTangentProduct q.val.val × Pol,equationAtRecord z.oldRows K basis idx.pivot k mark eq W
        (actual (energyHemisphereFamily R q.val.val t.1) t.2 mark) = Eqn q.val basis idx.pivot fr (t,k)) ∧
      ∃ (smallRead : costalk SmG q deg ≃+ (integral deg).obj (normalPair Z.read.ker))
        (largeRead : costalk LgG (smallToBig q) deg ≃+ (integral deg).obj (normalPair Z.read.ker))
        (smallClass : markOrientation z.oldRows K ι κ₀ mark ≃+ costalk SmG q deg)
        (largeClass : markOrientation z.oldRows K ι κ₀ mark ≃+ costalk LgG (smallToBig q) deg),
        let basisQ := (Module.finBasis ℝ Z.read.ker).reindex (finCongr dim)
        let canon := NormalOrientationClass.positiveClassIso (show 0<deg by omega) basisQ
        ∀ f₀ : markOrientation z.oldRows K ι κ₀ mark,
          canon (smallRead (smallClass f₀))=Normal q.val basis idx.pivot fr k Z mark eq W dim f₀ ∧
          canon (largeRead (largeClass f₀))=Normal q.val basis idx.pivot fr k Z mark eq W dim f₀ ∧
          (Germ₀ q).push deg (smallClass f₀)=largeClass f₀ := by
  obtain ⟨mark,basis,idx,k,fr,Z,hit,src,record,⟨U,_,here,_,ker,_⟩,dim,read⟩ :=
    retained_energy_slice_read_with_frame D raw z m ρ sf θ d ds δ C code ε x s c b R
      metric hn inj η frames hR hf hsol q bad
  obtain ⟨W,wh⟩ := physical_basis_at_record x D raw z m ρ θ d ds b lo hi ε δ C code s hf hsol
    fr basis idx.pivot k mark record (ker _ here).1 (ker _ here).2
  obtain ⟨smallRead,largeRead,comm⟩ := read deg
  let basisQ := (Module.finBasis ℝ Z.read.ker).reindex (finCongr dim)
  let canon := NormalOrientationClass.positiveClassIso (show 0<deg by omega) basisQ
  let N := Normal q.val basis idx.pivot fr k Z mark record W dim
  let smallClass := (N.trans canon.symm).trans smallRead.symm
  let largeClass := (N.trans canon.symm).trans largeRead.symm
  refine ⟨mark,basis,idx,k,fr,Z,record,W,dim,hit,src,wh,?_,
    smallRead,largeRead,smallClass,largeClass,?_⟩
  · intro t
    exact energy_equation_coordinates D raw z m ρ sf θ d ds δ C code ε x s c b R q.val basis idx.pivot
      hf fr t k mark record W wh
  · intro _ _ f₀
    have sRead : smallRead (smallClass f₀)=canon.symm (N f₀) := smallRead.apply_symm_apply _
    have lRead : largeRead (largeClass f₀)=canon.symm (N f₀) := largeRead.apply_symm_apply _
    refine ⟨(congrArg canon sRead).trans (canon.apply_symm_apply _),
      (congrArg canon lRead).trans (canon.apply_symm_apply _),largeRead.injective ?_⟩
    exact (comm _).trans (sRead.trans lRead.symm)

#print axioms retained_energy_marked_slice

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
