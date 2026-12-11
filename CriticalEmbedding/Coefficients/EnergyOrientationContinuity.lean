import CriticalEmbedding.Coefficients.EnergyOrientationPatches
import CriticalEmbedding.Coefficients.MarkedOrientationReadings

/-! Local constancy of the relative marked determinant throughout an
actual original energy chart. The parameter, marked line and the
basis of its held kernel vary simultaneously. -/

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

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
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
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,Subtype.val s) : Host))
local notation "Row" => frameOptionalRow «D» raw z sf ds b x
local notation "Read" => originalNominatedRead «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)

open ResidualMarkedGerm ResidualMarkedSplitting IncidenceOrientation
open DiscriminantCostalkTransport NormalHomologyCostalk ResidualOrientationCover
variable (a : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
  (u : J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ]
    normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)

local notation "Par" => (EnergyTangentProduct (Subtype.val a) × Pol)
local notation "cent" => ((0,u) : Par)
local notation "Good" => ({p : Par | ∀ angle : Torus (n/20),Surjective (fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
  (energyHemisphereFamily R a.val (Prod.fst p)) (Prod.snd p) angle)} : Set Par)
local notation "exceptional" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "AtMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation:max "Eqs" basis:arg idx:arg fr:arg => spherePolynomialEquation (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) «D» raw z sf ds x s c b R a basis idx fr
local notation "win" => heldWindow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) x «D» raw z m ρ θ d ds b ε δ C s
local notation "atRow" => originalReadAt (n := n) (M := M) (lo := lo) (hi := hi) x b s
local notation "mDim" => (n/20+(n-1-1))
local notation "cDim" => (n+1-n/20)

local notation "Patch" => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u

namespace EnergyOrientationPatch

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))
  (H : EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R a u)

private theorem continuousAt_restrict_second
    {P Z F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : P → (P × Z) →L[ℝ] F) (p : P) (hc : ContinuousAt L p) :
    ContinuousAt (fun v : P => (L v).comp (ContinuousLinearMap.inr ℝ P Z)) p := by
  let restrict : ((P × Z) →L[ℝ] F) →L[ℝ] Z →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ Z (P × Z) F).flip (ContinuousLinearMap.inr ℝ P Z)
  exact restrict.continuous.continuousAt.comp hc

private theorem derivative_second_at
    {P Z F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : P × Z → F) (v : P) (z : Z) (h : DifferentiableAt ℝ S (v,z)) :
    fderiv ℝ (fun w => S (v,w)) z =
      (fderiv ℝ S (v,z)).comp (ContinuousLinearMap.inr ℝ P Z) := by
  let insert : Z → P × Z := fun w => (v,w)
  have di : HasFDerivAt insert (ContinuousLinearMap.inr ℝ P Z) z :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) v z
  have ds : HasFDerivAt S (fderiv ℝ S (v,z)) (insert z) := h.hasFDerivAt
  exact (ds.comp z di).fderiv

theorem graph_mark_derivative_continuous (p : Par) (hp : p∈H.domain) :
    ContinuousAt (markD H.germ) p := by
  let S := Eqs H.basis H.idx.pivot H.fr
  let gr := fun v : Par => (v,H.germ.mark v)
  have mg : ContinuousAt H.germ.mark p := H.mark_smooth.continuousOn.continuousAt (H.opens.mem_nhds hp)
  have g : ContinuousAt gr p := continuousAt_id.prodMk mg
  have cs : ContinuousAt (fderiv ℝ S) (gr p) :=
    (H.section_C1 p hp).continuousAt_fderiv (by simp)
  have c : ContinuousAt (fun v : Par => fderiv ℝ S (gr v)) p := cs.comp g
  have joint := continuousAt_restrict_second (P := Par) (Z := Mod) (F := FC)
    (fun v : Par => fderiv ℝ S (gr v)) p c
  apply joint.congr_of_eventuallyEq
  filter_upwards [H.opens.mem_nhds hp] with v hv
  exact derivative_second_at (P := Par) (Z := Mod) (F := FC) S v (H.germ.mark v) (H.sm v hv)

variable {X : Type} [TopologicalSpace X]
  (y : X → EnergyTangentProduct a.val ×
    (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ]
      normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) (p : X)
  (inside : ∀ v,y v∈H.domain) (bad : ∀ v, ¬ ∀ angle : Torus (n/20), Surjective (fullEnergyCompression
      (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
      (energyHemisphereFamily R a.val (y v).1) (y v).2 angle)) (cy : ContinuousAt y p)
  (μ : X → ProjectiveMark (E := normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) (SparseIntegerCharacters.oldRows z))
  (hits : ∀ v,fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c (energyHemisphereFamily R a.val (y v).1) (y v).2 (μ v))
  (b₀ : Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
  (localFrames : ∀ m₀ : ProjectiveMark (E := normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) (SparseIntegerCharacters.oldRows z),
    HeldFrameAt (SparseIntegerCharacters.oldRows z) (physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
      (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)) m₀ (2*n-1))
  (size : (n/20+(n-1-1))+(n+1-n/20)=2*n-1)

local notation "full" => markOrientationAtlas (SparseIntegerCharacters.oldRows z) K b₀ localFrames cDim size
local notation "ch" => normChart (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H
local notation "coef" => coefficient (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs H
local notation "chosen" => held_basis (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs H

include cy in
theorem sign_locally_constant (i : Mk) (loc : μ p∈(full).domain i) :
    let read (v : X) := ((full).read i (μ v)).symm.trans
      ((coef (y v) (inside v) (μ v) (hits v) (bad v)).trans
        ((ch).reading (by omega) (y v) (H.inside (inside v)) (bad v)))
    ∀ᶠ v in 𝓝 p,read v=read p := by
  intro read
  let k (v : X) := H.germ.mark (y v)
  let eq (v : X) := H.records (y v) (inside v) (μ v) (hits v)
  let W (v : X) := (chosen (y v) (inside v) (μ v) (hits v)).choose
  let B (v : X) := markD H.germ (y v)
  let T := H.germ.read
  let ok (v : X) := H.reg (y v) (inside v)
  let zT := (Module.finBasis ℝ (ProjectorModel n (n-1))).reindex (finCongr (projector_model_dimension n (n-1)))
  let qT := (Module.finBasis ℝ (LinearMap.ker T.toLinearMap)).reindex (finCongr H.dim)
  have ck : ContinuousAt k p := (H.mark_smooth.continuousOn.continuousAt (H.opens.mem_nhds (inside p))).comp cy
  have cm : ContinuousAt μ p := ((chartMark_continuous (SparseIntegerCharacters.oldRows z) H.basis H.idx.pivot).continuousAt.comp ck).congr_of_eventuallyEq
    (Eventually.of_forall fun v => (eq v).symm)
  have cb : ContinuousAt B p := (graph_mark_derivative_continuous (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
    H (y p) (inside p)).comp cy
  have cr := (heldWindow_reads (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) x «D» raw z m ρ θ d ds b ε δ C s H.fr (k p).1 (H.material _ (inside p))).1
  have cw (j : Fin (2*n-1)) : ContinuousAt (fun v => (W v j : Old x)) p := by
    let u : X → Ang := fun v => (k v).1
    let field : Ang → Old x := fun q => atRow H.fr q j
    have cu : ContinuousAt u p := ck.fst
    have fieldAt : ContinuousAt field (u p) := cr j
    have readAt : ContinuousAt (field ∘ u) p := fieldAt.comp cu
    apply readAt.congr_of_eventuallyEq
    exact Eventually.of_forall fun v : X => (chosen (y v) (inside v) (μ v) (hits v)).choose_spec j
  have stable := read_locally_constant (SparseIntegerCharacters.oldRows z) K H.basis b₀ H.idx.pivot localFrames size
    μ k eq W T B ok zT qT p cm ck cb cw i loc
  have identify (v : X) (r : ℤ) : read v r=
      chartSignedRead (SparseIntegerCharacters.oldRows z) K H.basis b₀ H.idx.pivot localFrames size μ k eq W T B ok zT qT i v r := by
    let pt := (ch).point (y v) (H.inside (inside v)) (bad v)
    let normal := orientation H.coord Good H.good cDim (by omega) H.dim pt
    let origin := ((full).read i (μ v)).symm r
    let src := relativeTransport (ι := Fin mDim) (κ := Fin cDim)
      (U := tangentFiber (SparseIntegerCharacters.oldRows z) (μ v)) (V := equationFiber (SparseIntegerCharacters.oldRows z) K (μ v))
      (X := Mod) (Y := FC) (tangentAtRecord (SparseIntegerCharacters.oldRows z) H.basis H.idx.pivot (k v) (μ v) (eq v)).symm
      (equationAtRecord (SparseIntegerCharacters.oldRows z) K H.basis H.idx.pivot (k v) (μ v) (eq v) (W v)) origin
    let result := determinant T (B v) (ok v) zT qT src
    change (normal (normal.symm result)).val qT=result.val qT
    rw [normal.apply_symm_apply]
  filter_upwards [stable] with v hv
  exact AddEquiv.ext fun r => (identify v r).trans ((hv r).trans (identify p r).symm)

end EnergyOrientationPatch

#print axioms EnergyOrientationPatch.graph_mark_derivative_continuous
#print axioms EnergyOrientationPatch.sign_locally_constant

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

