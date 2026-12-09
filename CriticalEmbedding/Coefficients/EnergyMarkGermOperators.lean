import CriticalEmbedding.Coefficients.EnergyMarkedChainOverlap
import CriticalEmbedding.Coefficients.NormalSheetTransition
import CriticalEmbedding.Coefficients.NativeMarkOrientationCover

/-! Original signed transition on the actual orientation cover over
retained full-energy parameters. Both base readings are obtained by
projecting the original residual coordinates. The changes in the two
sheet readings and in the two positive normal classes cancel. -/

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
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "K" => (fun a : Torus (n/20) =>
  LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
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
local notation "Root" => originalNominatedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Dir" => originalNominatedDirection D raw z m ρ sf θ d ds δ C code ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) z.oldRows
variable (a₁ a₂ : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
  (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
local notation "P₁" => (EnergyTangentProduct a₁.val × Pol)
local notation "φ" => polynomialChartChange (Z := Pol) R a₁ a₂
local notation "dom" => polynomialOverlap (Z := Pol) R a₁ a₂
local notation "A₀" => z.oldRows
open CostalkMapGerms NormalHomologyCostalk DiscriminantCostalkTransport ResidualMarkedGerm
open MarkedSplittingChange ResidualMarkedSplitting

local notation "compAt" => fullEnergyCompression D raw z m ρ sf θ d ds δ C code ε x s c
local notation "AtHit" => fullEnergyMarkedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "good" a => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compAt (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "patch" a:max u:max => EnergyOrientationPatch D raw z m ρ sf θ d ds δ C code ε x s c b R a u
local notation "ch" a:max u:max => EnergyOrientationPatch.normChart D raw z m ρ sf θ d ds δ C code ε x s c b R a u
local notation "mat" a u => EnergyOrientationPatch.held_basis D raw z m ρ sf θ d ds δ C code ε x s c b R a u hf hs
local notation "coef" a:max u:max => EnergyOrientationPatch.coefficient D raw z m ρ sf θ d ds δ C code ε x s c b R a u hf hs
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))


open CategoryTheory NormalGermChainCarriers IntegralOrientationCover ResidualHomologyPatch
open SignedNormalChainComparison OriginalNormalProductComparison

local notation "changeG" => energyCostalkChange D raw z m ρ sf θ d ds δ C code ε x s c R hR a₁ a₂
local notation "centered" F p U O => NormalGermChainCarriers.Centered F p U O

namespace EnergyOrientationPatch

variable (a : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
  (u : J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ]
    normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) (H : patch a u)
local notation "Par" => (EnergyTangentProduct a.val × Pol)

def atParameter (p : Par) (inH : p∈H.domain) (bad : p∉good a) :=
  centeredIn H.coord H.good H.domain H.opens H.inside ((ch a u H).point p (H.inside inH) bad) inH

local notation "atP" => atParameter D raw z m ρ sf θ d ds δ C code ε x s c b R a u H

def markOnBox (p : Par) (inH : p∈H.domain) (bad : p∉good a) (i : RadiusPair (atP p inH bad).coord) :
    C({v : (neighborhood (atP p inH bad).coord i).val // v.val∉good a},Mk) where
  toFun v := chartMark A₀ H.basis H.idx.pivot (H.germ.mark v.val.val)
  continuous_toFun := (chartMark_continuous A₀ H.basis H.idx.pivot).comp
    (H.mark_smooth.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun v => (atP p inH bad).coord.source_le v.val.property.1))

/-- Each mark in the source cover is a root for the original matrix
there. The local section is defined on the full original zero locus. -/
theorem markOnBox_hit (p : Par) (inH : p∈H.domain) (bad : p∉good a) (i : RadiusPair (atP p inH bad).coord)
    (v : {v : (neighborhood (atP p inH bad).coord i).val // v.val∉good a}) :
    AtHit (energyHemisphereFamily R a.val v.val.val.1) v.val.val.2
      (markOnBox D raw z m ρ sf θ d ds δ C code ε x s c b R a u H p inH bad i v) := by
  have someRoot : ∃ α : Angles,¬Surjective (compAt (energyHemisphereFamily R a.val v.val.val.1) v.val.val.2 α) := by
    by_contra! none
    exact v.property none
  obtain ⟨t,ht⟩ := (fullEnergy_failure_iff D raw z m ρ sf θ d ds δ C code ε x s c H.basis
    (energyHemisphereFamily R a.val v.val.val.1) v.val.val.2).mpr someRoot
  have eq := H.records v.val.val ((atP p inH bad).coord.source_le v.val.property.1) t ht
  change AtHit _ _ (chartMark A₀ H.basis H.idx.pivot (H.germ.mark v.val.val))
  rwa [eq]

def centerInBox (p : Par) (inH : p∈H.domain) (bad : p∉good a) (i : RadiusPair (atP p inH bad).coord) :
    {v : (neighborhood (atP p inH bad).coord i).val // v.val∉good a} :=
  ⟨⟨p,mem_of_mem_nhds (neighborhood (atP p inH bad).coord i).property⟩,bad⟩

theorem markOnBox_center (p : Par) (inH : p∈H.domain) (bad : p∉good a) (i : RadiusPair (atP p inH bad).coord)
    (μ : Mk) (hit : AtHit (energyHemisphereFamily R a.val p.1) p.2 μ) :
    markOnBox D raw z m ρ sf θ d ds δ C code ε x s c b R a u H p inH bad i
      (centerInBox D raw z m ρ sf θ d ds δ C code ε x s c b R a u H p inH bad i)=μ :=
  H.records p inH μ hit

end EnergyOrientationPatch

open NormalSheetTransition SignedNormalCharts

variable (u₁ u₂ : J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ]
    normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
  (H : patch a₁ u₁) (J₀ : patch a₂ u₂) (p : P₁) (hp : p∈dom)
  (h₁ : p∈H.domain) (h₂ : φ p∈J₀.domain) (μ : Mk) (hit : AtHit (energyHemisphereFamily R a₁.val p.1) p.2 μ)

local notation "compatible" => energy_patch_costalk_change D raw z m ρ sf θ d ds δ C code ε x s c b R hR a₁ a₂
  hf hs u₁ u₂ H J₀ p hp h₁ h₂ μ hit
local notation "bad₁" => Exists.choose compatible
local notation "bad₂" => Exists.choose (Exists.choose_spec compatible)
local notation "hit₂" => hemisphere_hit D raw z m ρ sf θ d ds δ C code ε x s c R hR a₁ a₂ p hp μ hit
local notation "S" => EnergyOrientationPatch.atParameter D raw z m ρ sf θ d ds δ C code ε x s c b R a₁ u₁ H p h₁ bad₁
local notation "T" => EnergyOrientationPatch.atParameter D raw z m ρ sf θ d ds δ C code ε x s c b R a₂ u₂ J₀ (φ p) h₂ bad₂
local notation "φ₀" => changeG p hp

variable (target : RadiusPair (T).coord) (N : Neighborhood p)
local notation "idx" => carrier (NormalGermChainCarriers.Centered.coord S)
  (NormalGermChainCarriers.Centered.coord T) φ₀ target N
local notation "μ₀" => EnergyOrientationPatch.markOnBox D raw z m ρ sf θ d ds δ C code ε x s c b R a₁ u₁ H p h₁ bad₁ idx
local notation "ctr" => EnergyOrientationPatch.centerInBox D raw z m ρ sf θ d ds δ C code ε x s c b R a₁ u₁ H p h₁ bad₁ idx
local notation "ξ₁" => coef a₁ u₁ H p h₁ μ hit bad₁
local notation "ξ₂" => coef a₂ u₂ J₀ (φ p) h₂ μ hit₂ bad₂

variable (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε η)
local notation "orient" => NativeOptionalFramesOn.mark_orientation_atlas x D raw z m ρ sf θ d ds b metric
  lo hi ε δ C code s hn inj η frames hf hs

variable (i j : Mk) (inside : μ∈(orient).domain i∩(orient).domain j)

/-- Local chain homotopy of the two positively read products. Its
domain is the actual double cover pulled back by the physical root map.
Both transitions act before passing to homology. -/
def energy_marked_sheet_comparison :=
  NormalSheetTransition.originalComparison orient i j μ inside (S).coord (T).coord (S).good (T).good φ₀
    cDim (show 0<cDim by omega) H.dim J₀.dim target N μ₀ ξ₁ ξ₂ (compatible).choose_spec.choose_spec

/-- The open sign domain used by the chain comparison contains the
specified original parameter, including when the two readings have
opposite signs there. -/
theorem energy_sheet_domain_center : ctr ∈ μ₀ ⁻¹' window orient i j μ inside := by
  change μ₀ ctr ∈ window orient i j μ inside
  rw [EnergyOrientationPatch.markOnBox_center D raw z m ρ sf θ d ds δ C code ε x s c b R a₁ u₁
    H p h₁ bad₁ idx μ hit]
  exact window_center orient i j μ inside

#print axioms EnergyOrientationPatch.markOnBox_hit
#print axioms energy_marked_sheet_comparison
#print axioms energy_sheet_domain_center

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
