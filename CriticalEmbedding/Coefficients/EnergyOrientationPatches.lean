import CriticalEmbedding.Coefficients.EnergyMarkedChartTransition
import CriticalEmbedding.Coefficients.ResidualMarkedGerm
import CriticalEmbedding.Coefficients.ResidualOrientationCover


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

open ResidualMarkedGerm ResidualMarkedSplitting IncidenceOrientation
open DiscriminantCostalkTransport NormalHomologyCostalk ResidualOrientationCover
variable (a : Sphere) (u : Pol)

local notation "Par" => (EnergyTangentProduct a.val × Pol)
local notation "cent" => ((0,u) : Par)
local notation "Good" => ({p : Par | ∀ angle : Angles,Surjective (fullEnergyCompression D raw z m ρ sf θ d ds δ C code ε x s c
  (energyHemisphereFamily R a.val p.1) p.2 angle)} : Set Par)
local notation "exceptional" => exceptionalOriginalSet D raw z m ρ sf θ d ds δ C code ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "AtMark" => fullEnergyMarkedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Eqs" basis idx fr => spherePolynomialEquation D raw z sf ds x s c b R a basis idx fr
local notation "win" => heldWindow x D raw z m ρ θ d ds b lo hi ε δ C code s
local notation "atRow" => originalReadAt x b lo hi s
local notation "mDim" => (n/20+(n-1-1))
local notation "cDim" => (n+1-n/20)

structure EnergyOrientationPatch where
  basis : Basis (Fin (n-1)) ℝ (Nrm x)
  idx : ProjectorChartIndex n (n-1) (Nrm x)
  fr : Fr
  k : Mod
  germ : RegularProjectionGerm (Eqs basis idx.pivot fr) cent k
  environment : Set Par
  coord : ClosedIncidence.ResidualCoordinates germ.residual cent environment
  dim : Module.finrank ℝ germ.read.ker=cDim
  good : ∀ p∈coord.chart.source,p∈Good ↔ (coord.chart p).2≠0
  domain : Set Par
  opens : IsOpen domain
  contains : cent∈domain
  inside : domain⊆coord.chart.source
  marks : ∀ p∈domain,germ.mark p∈(originalProjectorChart z.oldRows basis idx).source
  mark_smooth : ContDiffOn ℝ ∞ germ.mark domain
  records : ∀ p∈domain,∀ μ : Mk,AtMark (energyHemisphereFamily R a.val p.1) p.2 μ →
    chartMark z.oldRows basis idx.pivot (germ.mark p)=μ
  material : ∀ p∈domain,win fr (germ.mark p).1
  section_C1 : ∀ p∈domain,ContDiffAt ℝ 1 (Eqs basis idx.pivot fr) (p,germ.mark p)
  sm : ∀ p∈domain,DifferentiableAt ℝ (Eqs basis idx.pivot fr) (p,germ.mark p)
  eqn : ∀ p∈domain,(germ.residual p).val=(Eqs basis idx.pivot fr) (p,germ.mark p)
  reg : ∀ p∈domain,Bijective (germ.read.comp (markD germ p))
  quotient : ∀ (p : Par) (hp : p∈domain) v,trueQuotient germ.read (markD germ p) (reg p hp)
    ((markD germ p).toLinearMap.range.mkQ (parameterD germ p v))=fderiv ℝ germ.residual p v

local notation "Patch" => EnergyOrientationPatch D raw z m ρ sf θ d ds δ C code ε x s c b R a u

variable (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)

include hR hf hs in
theorem energy_orientation_patches
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (η : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε η)
    (retained : (a.val,u)∉exceptional) (μ : Mk) (hit : AtMark a.val u μ) :
    Nonempty Patch := by
  obtain ⟨basis,idx,k,fr,G,O,H,_,kin,⟨W,oW,kW,smW,kerW,_⟩,_,_,mSmooth,_,dim,_,records,_,big,_⟩ :=
    full_energy_discriminant_slice_with_frame D raw z m ρ sf θ d ds δ C code ε x s c b R a
      metric hn inj η frames hR hf hs u retained μ hit
  have good (p) (hp : p∈H.chart.source) : p∈Good ↔ (H.chart p).2≠0 := by
    simpa only [not_exists,not_not] using not_congr (big p hp)
  let foot (p : Par) : Host := yAt (G.mark p).1
  have fCont : ContinuousAt foot cent := continuousAt_const.prodMk (G.mark_smooth.continuousAt.fst.prodMk continuousAt_const)
  have inW : foot cent∈W := by change yAt (G.mark cent).1∈W; rwa [G.mark_at]
  have nearW := fCont.preimage_mem_nhds (oW.mem_nhds inW)
  let e := originalProjectorChart z.oldRows basis idx
  have inChart : G.mark cent∈e.source := by
    rw [G.mark_at]
    exact kin
  have nearChart := G.mark_smooth.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds inChart)
  let graph (p : Par) := (p,G.mark p)
  let S := Eqs basis idx.pivot fr
  have ct : ContinuousAt graph cent := continuousAt_id.prodMk G.mark_smooth.continuousAt
  have cs : ContDiffAt ℝ ∞ S (graph cent) := by
    change ContDiffAt ℝ ∞ S (cent,G.mark cent)
    rw [G.mark_at]
    exact G.section_smooth
  have nearS := ct ((cs.of_le (m := 1) (by simp)).eventually (by simp))
  have all := (H.chart.open_source.mem_nhds H.center).and
    (nearChart.and (nearW.and (nearS.and (G.equation_on_graph.and (derivatives_near G)))))
  obtain ⟨V,valid,op,center⟩ := mem_nhds_iff.mp all
  let inv (p : Par) (hp : p∈V) := (valid hp).2.2.2.2.2.choose
  refine ⟨⟨basis,idx,fr,k,G,O,H,dim,good,V,op,center,fun _ hp => (valid hp).1,
    fun _ hp => (valid hp).2.1,
    mSmooth.mono (fun _ hp => H.source_le (valid hp).1),?_,?_,fun _ hp => (valid hp).2.2.2.1,?_,?_,inv,?_⟩⟩
  · intro p hp μ hμ
    exact ((records p (H.source_le (valid hp).1)).2 μ hμ).symm
  · intro p hp
    exact ⟨W,oW,(valid hp).2.2.1,smW,kerW⟩
  · intro p hp
    exact (valid hp).2.2.2.1.differentiableAt (by simp)
  · intro p hp
    exact (valid hp).2.2.2.2.1
  · intro p hp
    exact (valid hp).2.2.2.2.2.choose_spec

namespace EnergyOrientationPatch

variable (H : Patch)

def normChart : ResidualOrientationCover.Chart FC Mod Good cent cDim := ⟨H.germ.read,H.germ.residual,H.environment,H.coord,H.dim,H.good⟩

include hf hs in
theorem held_basis (p : Par) (hp : p∈H.domain) (μ : Mk)
    (hit : AtMark (energyHemisphereFamily R a.val p.1) p.2 μ) :
    ∃ W : Basis (Fin (2*n-1)) ℝ (K μ.val.1),∀ i,(W i : Old x)=atRow H.fr (H.germ.mark p).1 i := by
  obtain ⟨U,_,here,_,ker⟩ := H.material p hp
  exact physical_basis_at_record x D raw z m ρ θ d ds b lo hi ε δ C code s hf hs H.fr H.basis H.idx.pivot
    (H.germ.mark p) μ (H.records p hp μ hit) (ker _ here).1 (ker _ here).2

def coefficient (p : Par) (hp : p∈H.domain) (μ : Mk)
    (hit : AtMark (energyHemisphereFamily R a.val p.1) p.2 μ) (bad : p∉Good) :
    markOrientation z.oldRows K (Fin mDim) (Fin cDim) μ ≃+ costalk Good p cDim :=
  let W := (held_basis D raw z m ρ sf θ d ds δ C code ε x s c b R a u hf hs H p hp μ hit).choose
  let t := tangentAtRecord z.oldRows H.basis H.idx.pivot (H.germ.mark p) μ (H.records p hp μ hit)
  let e := equationAtRecord z.oldRows K H.basis H.idx.pivot (H.germ.mark p) μ (H.records p hp μ hit) W
  let z₀ := (Module.finBasis ℝ Mod).reindex (finCongr (projector_model_dimension n (n-1)))
  let r₀ := (Module.finBasis ℝ H.germ.read.ker).reindex (finCongr H.dim)
  let ch := normChart D raw z m ρ sf θ d ds δ C code ε x s c b R a u H
  (relativeTransport t.symm e).trans ((determinant H.germ.read (markD H.germ p) (H.reg p hp) z₀ r₀).trans
    (orientation H.coord Good H.good cDim (by omega) H.dim (ch.point p (H.inside hp) bad)).symm)

end EnergyOrientationPatch

#print axioms energy_orientation_patches
#print axioms EnergyOrientationPatch.coefficient

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
