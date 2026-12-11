import CriticalEmbedding.Coefficients.EnergyOrientationPatches
import CriticalEmbedding.Coefficients.TransverseMarkedDeterminant

/-! The original change of sphere coordinates transports a marked
integral class between actual normal costalks in two independently
selected energy charts. -/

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
variable (a₁ a₂ : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
  (b₁ b₂ : Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) (i₁ : Fin (n-1))
  (i₂ : ProjectorChartIndex n (n-1) (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
  (fr₁ fr₂ : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n)
  (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))

local notation "P₁" => (EnergyTangentProduct (Subtype.val a₁) × Pol)
local notation "P₂" => (EnergyTangentProduct (Subtype.val a₂) × Pol)
local notation "φ" => polynomialChartChange (Z := Pol) R a₁ a₂
local notation "dom" => polynomialOverlap (Z := Pol) R a₁ a₂
local notation "S₁" => spherePolynomialEquation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) «D» raw z sf ds x s c b R a₁ b₁ i₁ fr₁
local notation "S₂" => spherePolynomialEquation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) «D» raw z sf ds x s c b R a₂ b₂ i₂.pivot fr₂
local notation "A₀" => (SparseIntegerCharacters.oldRows z)
local notation "sw" => switchChart A₀ b₁ i₁ b₂ i₂
local notation:max "mk₁" k:arg => chartMark A₀ b₁ i₁ k
local notation:max "mk₂" k:arg => chartMark A₀ b₂ i₂.pivot k
local notation "readEq" => energy_equation_coordinates (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
local notation "energy" => energyEquationFiber (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "win" => heldWindow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) x «D» raw z m ρ θ d ds b ε δ C s
local notation "row" => originalReadAt (n := n) (M := M) (lo := lo) (hi := hi) x b s
local notation "bases" => physical_basis_at_record (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) x «D» raw z m ρ θ d ds b ε δ C s hf hs
local notation "windowRead" => heldWindow_reads (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) x «D» raw z m ρ θ d ds b ε δ C s

include hR hf hs in
/-- Both original charts read the same actual mark. The comparison
retains the commutation on each parameter and mark differential and
on every integral marked coefficient. -/
theorem energy_marked_determinant_change {l e : ℕ} (p : P₁) (hp : p∈dom) (k k' : Mod) (m₀ : Mk)
    (eq₁ : mk₁ k=m₀) (eq₂ : mk₂ k'=m₀) (in₂ : k'∈(originalProjectorChart A₀ b₂ i₂).source)
    (w₁ : win fr₁ k.1) (w₂ : win fr₂ k'.1)
    (a a' : Basis (Fin (2*n-1)) ℝ (K m₀.val.1))
    (hA : ∀ i,(a i : Old x)=row fr₁ k.1 i) (hA' : ∀ i,(a' i : Old x)=row fr₂ k'.1 i)
    (h₁ : DifferentiableAt ℝ S₁ (p,k)) (h₂ : DifferentiableAt ℝ S₂ (φ p,k')) (zero : S₁ (p,k)=0) :
    ∃ (t : Mod ≃L[ℝ] Mod) (d₀ : FC ≃L[ℝ] FC),
       (∀ h,d₀ (fderiv ℝ (fun r => S₁ (r,k)) p h)=fderiv ℝ (fun r => S₂ (r,k')) (φ p) (fderiv ℝ φ p h)) ∧
       (∀ v,d₀ (fderiv ℝ (fun u => S₁ (p,u)) k v)=fderiv ℝ (fun u => S₂ (φ p,u)) k' (t v)) ∧
       ∀ f₀ : markOrientation A₀ K (Fin l) (Fin e) m₀,
       relativeTransport (ι := Fin l) (κ := Fin e) (U := Mod) (V := FC) (X := Mod) (Y := FC) t.toLinearEquiv d₀.toLinearEquiv
           (relativeTransport (ι := Fin l) (κ := Fin e) (U := tangentFiber A₀ m₀) (V := equationFiber A₀ K m₀) (X := Mod) (Y := FC) (tangentAtRecord A₀ b₁ i₁ k m₀ eq₁).symm (equationAtRecord A₀ K b₁ i₁ k m₀ eq₁ a) f₀)=
         relativeTransport (ι := Fin l) (κ := Fin e) (U := tangentFiber A₀ m₀) (V := equationFiber A₀ K m₀) (X := Mod) (Y := FC) (tangentAtRecord A₀ b₂ i₂.pivot k' m₀ eq₂).symm
           (equationAtRecord A₀ K b₂ i₂.pivot k' m₀ eq₂ a') f₀ := by
  cases eq₁
  have target : mk₁ k∈chartMarkTarget A₀ b₂ i₂ := by rw [← eq₂]; exact (originalProjectorChart A₀ b₂ i₂).map_source in₂
  let chart₂ := originalProjectorChart A₀ b₂ i₂
  have rev : sw k=k' := (congrArg chart₂.symm eq₂).symm.trans (chart₂.left_inv in₂)
  subst k'
  let t : Mod ≃L[ℝ] Mod := switchChartDerivative A₀ b₁ i₁ b₂ i₂ k target
  obtain ⟨B₁,B₂,D₀,basis₁,basis₂,equations,_,para,mark⟩ :=
    energy_marked_change (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR a₁ a₂
      b₁ b₂ i₁ i₂ fr₁ fr₂ hf hs k target w₁ w₂ p hp h₁ h₂ zero
  have old : B₁=a := DFunLike.ext _ _ fun i => Subtype.ext ((basis₁ i).trans (hA i).symm)
  have other : B₂=a' := DFunLike.ext _ _ fun i => Subtype.ext ((basis₂ i).trans (hA' i).symm)
  subst B₁
  subst B₂
  refine ⟨t,D₀,para,mark,?_⟩
  let tz := chartTangentEquiv A₀ b₁ i₁ k
  let tz' := tangentAtRecord A₀ b₂ i₂.pivot (sw k) (mk₁ k) eq₂
  let ed := chartEquationEquiv A₀ b₁ i₁ k K a
  let ed' := equationAtRecord A₀ K b₂ i₂.pivot (sw k) (mk₁ k) eq₂ a'
  have tangents : tz.symm.trans t.toLinearEquiv=tz'.symm := by
    apply LinearEquiv.ext
    intro u
    exact congrArg tz'.symm (tz.apply_symm_apply u)
  have measured : ed.trans D₀.toLinearEquiv=ed' := DFunLike.ext _ _ equations
  intro f₀
  change relativeTransport (ι := Fin l) (κ := Fin e) (U := Mod) (V := FC) (X := Mod) (Y := FC) t.toLinearEquiv D₀.toLinearEquiv (relativeTransport (ι := Fin l) (κ := Fin e) (U := tangentFiber A₀ (mk₁ k)) (V := equationFiber A₀ K (mk₁ k)) (X := Mod) (Y := FC) tz.symm ed f₀)=
    relativeTransport (ι := Fin l) (κ := Fin e) (U := tangentFiber A₀ (mk₁ k)) (V := equationFiber A₀ K (mk₁ k)) (X := Mod) (Y := FC) tz'.symm ed' f₀
  calc
    relativeTransport (ι := Fin l) (κ := Fin e) (U := Mod) (V := FC) (X := Mod) (Y := FC) t.toLinearEquiv D₀.toLinearEquiv (relativeTransport (ι := Fin l) (κ := Fin e) (U := tangentFiber A₀ (mk₁ k)) (V := equationFiber A₀ K (mk₁ k)) (X := Mod) (Y := FC) tz.symm ed f₀) =
        relativeTransport (ι := Fin l) (κ := Fin e) (U := tangentFiber A₀ (mk₁ k)) (V := equationFiber A₀ K (mk₁ k)) (X := Mod) (Y := FC) (tz.symm.trans t.toLinearEquiv) (ed.trans D₀.toLinearEquiv) f₀ := by
      apply Subtype.ext
      funext h
      apply congrArg f₀.val
      exact Prod.ext (DFunLike.ext _ _ fun _ => rfl) (DFunLike.ext _ _ fun _ => rfl)
    _ = relativeTransport (ι := Fin l) (κ := Fin e) (U := tangentFiber A₀ (mk₁ k)) (V := equationFiber A₀ K (mk₁ k)) (X := Mod) (Y := FC) tz'.symm ed' f₀ := by rw [tangents,measured]

open CostalkMapGerms NormalHomologyCostalk DiscriminantCostalkTransport ResidualMarkedGerm
open MarkedSplittingChange ResidualMarkedSplitting

local notation "compAt" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "AtHit" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation:max "good" a:arg => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compAt (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation:max "patch" a:arg u:arg => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation:max "ch" a:arg u:arg => EnergyOrientationPatch.normChart (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation:max "mat" a:arg u:arg => EnergyOrientationPatch.held_basis (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs
local notation:max "coef" a:arg u:arg => EnergyOrientationPatch.coefficient (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))

include hR in
lemma hemisphere_good (p : P₁) (hp : p∈dom) : φ p∈good a₂ ↔ p∈good a₁ := by
  change (∀ α,Surjective (compAt (energyHemisphereFamily R a₂.val (hemisphereChange R a₁ a₂ p.1)) p.2 α)) ↔ _
  rw [hemisphereChange_same R hR a₁ a₂ hp]

/-- The original parameter change preserves the good set throughout
its entire open overlap. -/
def energyCostalkChange (p : P₁) (hp : p∈dom) : Germ (good a₁) (good a₂) p (φ p) where
  f := φ
  domain := dom
  «near» := (polynomialOverlap_open (Z := Pol) R hR a₁ a₂).mem_nhds hp
  continuousOn := (polynomialChange_smooth (Z := Pol) R hR a₁ a₂).continuousOn
  center := rfl
  preserves q hq := (hemisphere_good (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR a₁ a₂ q hq).mpr

local notation "chg" => energyCostalkChange (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR a₁ a₂

include hR in
lemma hemisphere_hit (p : P₁) (hp : p∈dom) (μ : Mk)
    (hit : AtHit (energyHemisphereFamily R a₁.val p.1) p.2 μ) :
    AtHit (energyHemisphereFamily R a₂.val (φ p).1) (φ p).2 μ := by
  change AtHit (energyHemisphereFamily R a₂.val (hemisphereChange R a₁ a₂ p.1)) p.2 μ
  rwa [hemisphereChange_same R hR a₁ a₂ hp]

/-- Each integral marked coefficient reads the same actual local
homology germ after a change of parameter chart and marked frame. -/
theorem energy_patch_costalk_change (u₁ u₂ : Pol) (H : patch a₁ u₁) (J₀ : patch a₂ u₂)
    (p : P₁) (hp : p∈dom) (h₁ : p∈H.domain) (h₂ : φ p∈J₀.domain)
    (μ : Mk) (hit : AtHit (energyHemisphereFamily R a₁.val p.1) p.2 μ) :
    let hit' := hemisphere_hit (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR a₁ a₂ p hp μ hit
    ∃ (bad : p∉good a₁) (bad' : φ p∉good a₂),∀ w : markOrientation A₀ K (Fin mDim) (Fin cDim) μ,
      (chg p hp).push cDim (coef a₁ u₁ H p h₁ μ hit bad w)=coef a₂ u₂ J₀ (φ p) h₂ μ hit' bad' w := by
  intro hit'
  have bad : p∉good a₁ := by
    obtain ⟨α,ha⟩ := (fullEnergy_failure_iff (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c H.basis
      (energyHemisphereFamily R a₁.val p.1) p.2).mp ⟨μ,hit⟩
    exact fun all => ha (all α)
  have same (q : P₁) (hq : q∈dom) : φ q∈good a₂ ↔ q∈good a₁ :=
    hemisphere_good (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR a₁ a₂ q hq
  have bad' : φ p∉good a₂ := fun h => bad ((same p hp).mp h)
  let pt : Locus H.coord := (ch a₁ u₁ H).point p (H.inside h₁) bad
  let pt' : Locus J₀.coord := (ch a₂ u₂ J₀).point (φ p) (J₀.inside h₂) bad'
  have zero : H.germ.residual p=0 := (H.coord.normal_coordinate p).symm.trans pt.property.2
  let B := mat a₁ u₁ H p h₁ μ hit
  let B' := mat a₂ u₂ J₀ (φ p) h₂ μ hit'
  obtain ⟨t,T,para,dirs,integral⟩ := energy_marked_determinant_change (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR a₁ a₂
    H.basis J₀.basis H.idx.pivot J₀.idx H.fr J₀.fr hf hs (l := mDim) (e := cDim) p hp (H.germ.mark p)
    (J₀.germ.mark (φ p)) μ (H.records p h₁ μ hit) (J₀.records (φ p) h₂ μ hit') (J₀.marks _ h₂)
    (H.material _ h₁) (J₀.material _ h₂) B.choose B'.choose B.choose_spec B'.choose_spec
    (H.sm _ h₁) (J₀.sm _ h₂) ((H.eqn p h₁).symm.trans (congrArg Subtype.val zero))
  let T₁ : FC →L[ℝ] Mod := H.germ.read
  let M₁ : Mod →L[ℝ] FC := markD H.germ p
  let T₂ : FC →L[ℝ] Mod := J₀.germ.read
  let M₂ : Mod →L[ℝ] FC := markD J₀.germ (φ p)
  have markComm (v : Mod) : T (M₁ v) = M₂ (t v) := dirs v
  have parameterComm (v : P₁) :
      T (parameterD H.germ p v) = parameterD J₀.germ (φ p) (fderiv ℝ φ p v) := para v
  let q : T₁.toLinearMap.ker ≃L[ℝ] T₂.toLinearMap.ker :=
    normalChange T₁ M₁ (H.reg p h₁) T₂ M₂ (J₀.reg (φ p) h₂) t T markComm
  have op : IsOpen dom := polynomialOverlap_open (Z := Pol) R hR a₁ a₂
  have sm : ContDiffOn ℝ ∞ φ dom := polynomialChange_smooth (Z := Pol) R hR a₁ a₂
  have df : DifferentiableAt ℝ J₀.germ.residual (φ p) :=
    ((TransverseResidualCostalk.residual_smooth J₀.coord).contDiffAt
      (J₀.coord.chart.open_source.mem_nhds (J₀.inside h₂))).differentiableAt (by simp)
  have dφ : DifferentiableAt ℝ φ p := (sm.contDiffAt (op.mem_nhds hp)).differentiableAt (by simp)
  have chain := (df.hasFDerivAt.comp p dφ.hasFDerivAt).fderiv
  let project (y : FC) := trueQuotient T₂ M₂ (J₀.reg (φ p) h₂) (M₂.toLinearMap.range.mkQ y)
  have der (v : P₁) : q (fderiv ℝ H.germ.residual p v)=fderiv ℝ (J₀.germ.residual ∘ φ) p v := calc
    q (fderiv ℝ H.germ.residual p v) =
        q (trueQuotient T₁ M₁ (H.reg p h₁) (M₁.toLinearMap.range.mkQ (parameterD H.germ p v))) :=
      congrArg q (H.quotient p h₁ v).symm
    _ = project (T (parameterD H.germ p v)) :=
      quotient_commutes T₁ M₁ (H.reg p h₁) T₂ M₂ (J₀.reg (φ p) h₂) t T markComm (parameterD H.germ p v)
    _ = project (parameterD J₀.germ (φ p) (fderiv ℝ φ p v)) := congrArg project (parameterComm v)
    _ = fderiv ℝ J₀.germ.residual (φ p) (fderiv ℝ φ p v) := J₀.quotient (φ p) h₂ _
    _ = fderiv ℝ (J₀.germ.residual ∘ φ) p v := (DFunLike.congr_fun chain v).symm
  let z₀ := (Module.finBasis ℝ Mod).reindex (finCongr (projector_model_dimension n (n-1)))
  let bH := (Module.finBasis ℝ T₁.toLinearMap.ker).reindex (finCongr H.dim)
  let bJ := (Module.finBasis ℝ T₂.toLinearMap.ker).reindex (finCongr J₀.dim)
  refine ⟨bad,bad',?_⟩
  intro w
  let fH := relativeTransport (ι := Fin mDim) (κ := Fin cDim) (U := tangentFiber A₀ μ) (V := equationFiber A₀ K μ) (X := Mod) (Y := FC)
    (tangentAtRecord A₀ H.basis H.idx.pivot (H.germ.mark p) μ (H.records p h₁ μ hit)).symm
    (equationAtRecord A₀ K H.basis H.idx.pivot (H.germ.mark p) μ (H.records p h₁ μ hit) B.choose) w
  have h := TransverseMarkedDeterminant.marked_push T₁ M₁ (H.reg p h₁) T₂ M₂ (J₀.reg (φ p) h₂)
    t T markComm H.coord J₀.coord H.good J₀.good pt pt' (chg p hp) cDim (by omega) H.dim J₀.dim z₀ z₀ bH bJ
    der (by filter_upwards [op.mem_nhds hp] with v hv; exact same v hv) op hp sm fH
  let fJ := relativeTransport (ι := Fin mDim) (κ := Fin cDim) (U := tangentFiber A₀ μ) (V := equationFiber A₀ K μ) (X := Mod) (Y := FC)
    (tangentAtRecord A₀ J₀.basis J₀.idx.pivot (J₀.germ.mark (φ p)) μ (J₀.records (φ p) h₂ μ hit')).symm
    (equationAtRecord A₀ K J₀.basis J₀.idx.pivot (J₀.germ.mark (φ p)) μ (J₀.records (φ p) h₂ μ hit') B'.choose) w
  have frameEq : relativeTransport (ι := Fin mDim) (κ := Fin cDim) (U := Mod) (V := FC) (X := Mod) (Y := FC) t.toLinearEquiv T.toLinearEquiv fH = fJ := integral w
  rw [frameEq] at h
  exact h

#print axioms energy_marked_determinant_change
#print axioms energy_patch_costalk_change

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

