import CriticalEmbedding.Coefficients.GlobalEnergyAvoidance
import CriticalEmbedding.Coefficients.NativeAmbientSphereConnectivity

/-! Disk fillings in the actual small and enlarged good fibers. The same
metric, original coefficients, polynomial family and prescribed incoming
boundary are retained throughout every radial correction. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ColorCarrier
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
  (ε : ℝ) {lo hi : ℝ} {f : M → Amb} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J] (c : J → Freq →₀ ℂ)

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


variable (R : OldLine n → ℝ)
local notation "SphereFamily" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Compression" => fullEnergyCompression D raw z m ρ sf θ d ds δ C code ε x s c

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The two tests in the actual good parameter fiber. -/
def prescribedEnergyGood (pol : P →L[ℝ] Pol) : Set (SphereFamily×P) :=
  {q | (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (q.1.val i)).range) ∧
    ∀ angle,Surjective (Compression q.1.val (pol q.2) angle)}

local notation "Good" => prescribedEnergyGood D raw z m ρ sf θ d ds δ C code ε x s c R

/-- An ambient disk filling through the original energy sphere product
can be moved off the full failure set without changing its sphere trace. -/
theorem good_disk_extensions_of_ambient (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (pol : P →L[ℝ] Pol) (ambient : DiskExtensions (n+3) (SphereFamily×P)) :
    DiskExtensions (n-n/20) (Good pol) := by
  let basis : Module.Basis (Fin (n-1)) ℝ (Nrm x) := Module.finBasisOfFinrankEq ℝ (Nrm x)
    (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
  let pivot : Fin (n-1) := ⟨0,by omega⟩
  let idx : ProjectorChartIndex n (n-1) (Nrm x) := ⟨pivot,basis pivot,0⟩
  let bad : Set (SphereFamily×P) := (Good pol)ᶜ
  let cod := n+1-n/20
  let chartBad (a : SphereFamily) := badEnergyFiber D raw z m ρ sf θ d ds δ C code ε x s c R a pol
  have eq (a : SphereFamily) : {v : EnergyTangentProduct a.val×P | (energyProductHemisphere R hR a v.1,v.2)∈bad}=chartBad a := by
    ext v
    exact (true_bad_fiber_iff D raw z m ρ sf θ d ds δ C code ε x s c R a pol (q := v)).symm
  have closed : IsClosed bad := isClosed_of_energy_chart_closed R hR bad (fun a => by
    rw [eq]
    exact isClosed_badEnergyFiber D raw z m ρ sf θ d ds δ C code ε x s c b R a basis pol metric κ frames hR hf hsol)
  have charts (a : SphereFamily) :
      smoothImagesIn {v : EnergyTangentProduct a.val×P | (energyProductHemisphere R hR a v.1,v.2)∈bad}
        univ (fun k => k+cod≤Module.finrank ℝ (EnergyTangentProduct a.val×P)) := by
    rw [eq]
    exact actual_bad_energy_cover D raw z m ρ sf θ d ds δ C code ε x s c b R a basis pol idx metric hn κ frames hR hf hsol
  intro j dim u
  let boundary : C(Sphere j,SphereFamily×P) := ⟨fun z => (u z).val,continuous_subtype_val.comp u.continuous⟩
  obtain ⟨F,fixed⟩ := ambient j (by omega) boundary
  let K := Metric.closedBall (0:CriticalEmbedding.E j) 1
  let B : Set (Disk j) := range diskPoint
  have compB : IsCompact B := isCompact_range (continuous_subtype_val.subtype_mk _ : Continuous (diskPoint (m := j)))
  have source : smoothImagesIn K univ (fun d => d<cod) := smoothImagesIn.of_domain_dimension K (by
    change Module.finrank ℝ (CriticalEmbedding.E j)<n+1-n/20
    have dj : Module.finrank ℝ (CriticalEmbedding.E j)=j := by simp [CriticalEmbedding.E]
    rw [dj]
    omega)
  have clean : ∀ t∈B,F t∉bad := by
    rintro _ ⟨v,rfl⟩
    rw [fixed v]
    exact fun h => h (u v).property
  obtain ⟨H,W,_,onB,_,held,done⟩ := global_relative_energy_avoidance R hR bad closed cod charts
    K (isCompact_closedBall _ _) source B compB F clean
  let E : C(Disk j,Good pol) := ⟨fun t => ⟨H (1,t),not_not.mp (done t)⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨E,fun v => Subtype.ext ?_⟩
  exact (held 1 (diskPoint v) (onB (mem_range_self v))).trans (fixed v)

def prescribedSmallGood : Set SphereFamily :=
  {a | (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (a.val i)).range) ∧
    ∀ angle,Surjective (Compression a.val (0:Pol) angle)}

local notation "Small" => prescribedSmallGood D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "Large" => Good (ContinuousLinearMap.id ℝ Pol)

/-- True source and target of the small-to-large good-fiber comparison.
Both have disk extensions through c-1 and therefore both have ordinary
sphere contractions in all those disk dimensions, with the original
unparametrized physical sphere on the small side. -/
theorem original_good_fiber_disk_extensions
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    DiskExtensions (n-n/20) Small ∧ DiskExtensions (n-n/20) Large ∧
      SphereNullhomotopies (n-n/20) Small ∧ SphereNullhomotopies (n-n/20) Large := by
  have ambient := (original_ambient_extensions (J := J) x (by omega : 3≤n) inj R hR).2.1
  let zeros : Pol →L[ℝ] Pol := 0
  have ignores := good_disk_extensions_of_ambient D raw z m ρ sf θ d ds δ C code ε x s c b R metric
    hn inj κ frames hR hf hsol zeros ambient
  have large := good_disk_extensions_of_ambient D raw z m ρ sf θ d ds δ C code ε x s c b R metric
    hn inj κ frames hR hf hsol (ContinuousLinearMap.id ℝ Pol) ambient
  have atZero (a : Small) : (a.val,(0:Pol))∈Good zeros := a.property
  let inc : C(Small,Good zeros) := ⟨fun a => ⟨(a.val,0),atZero a⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  let drop : C(Good zeros,Small) := ⟨fun q => ⟨q.val.1,q.property⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  have small : DiskExtensions (n-n/20) Small := by
    intro j hj f₀
    obtain ⟨F,h⟩ := ignores j hj (inc.comp f₀)
    exact ⟨drop.comp F,fun v => congrArg drop (h v)⟩
  exact ⟨small,large,sphereNullhomotopies_of_diskExtensions small,sphereNullhomotopies_of_diskExtensions large⟩

#print axioms good_disk_extensions_of_ambient
#print axioms original_good_fiber_disk_extensions

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
