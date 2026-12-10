import CriticalEmbedding.Coefficients.SingularChartAvoidance

/-! Relative general position on the original energy and incidence charts.
The compactly prescribed marks and all previously chosen simplex faces
remain fixed during each local deformation. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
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
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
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
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Dir" => originalNominatedDirection D raw z m ρ sf θ d ds δ C code ε x s c

variable (R : OldLine n → ℝ) (a : EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R)
local notation "Tg" => EnergyTangentProduct a.val
local notation "Par" => (Tg × Pol)
variable (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x))

local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (pol : P →L[ℝ] Pol) (idx : ProjectorChartIndex n (n-1) (Nrm x))
local notation "Bad" => exceptionalOriginalSet D raw z m ρ sf θ d ds δ C code ε x s c R pol
local notation "AtMark" => fullEnergyMarkedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Chart" => originalProjectorChart z.oldRows basis idx
local notation "Rep" => energyHemisphereFamily R a.val

local notation "InChart" => chartNonpolarIncidence D raw z m ρ sf θ d ds δ C code ε x s c R a basis pol idx
local notation "Joint" => ((Tg×P)×Model)


local notation "Eqn" => nonpolarChartEquations D raw z sf ds x s c b R a basis pol idx
local notation "Exc" => ({p : Tg×P | (Rep p.1,p.2)∈Bad} : Set (Tg×P))

/-- Closedness on every affine-polynomial inclusion follows by pulling back
the same full bad set. Low-rank tests ignore the polynomial component;
the two-root and singular-root tests use its image under the chosen map. -/
theorem isClosed_actualChartExceptional (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) : IsClosed Exc := by
  let sphere := energyProductHemisphere R hR a
  let param (q : Tg×P) := (sphere q.1,pol q.2)
  have spCont : Continuous (fun v : Tg => sphere v) := (energyHemisphere_smooth R hR a.val).continuous.subtype_mk _
  have cont : Continuous param := (spCont.comp continuous_fst).prodMk (pol.continuous.comp continuous_snd)
  exact (isClosed_energyExceptional D raw z m ρ sf θ d ds δ C code ε x s c b R metric hn inj κ frames hR hf hsol).preimage cont

/-- Actual small and enlarged energy parameters have simplex avoidance
up to domain dimension strictly less than n+6. On the entire nonpolar
incidence the model dimension drops by c and the guaranteed range is
strictly less than n+6-c. The bad set upstairs is the whole inverse image
of the same parameter deletion. -/
theorem original_energy_and_incidence_general_position
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    relativeSimplexAvoidance Exc univ (n+6) ∧
    ∀ (p : P) (k : Model),((0,p),k)∈InChart →
      let q₀ : Joint := ((0,p),k)
      let cod := n+1-n/20
      ∃ (fr : Fr) (O : Set Joint) (H : ResidualCoordinates (Eqn fr) q₀ O),
        let L := (fderiv ℝ (Eqn fr) q₀).ker
        let V : Set L := {t | (t,0)∈H.chart.target}
        let T : Set L := {t | t∈V ∧ (H.chart.symm (t,0)).1∈Exc}
        IsOpen V ∧ 0∈V ∧ Module.finrank ℝ L+cod=Module.finrank ℝ (Tg×P) ∧
        (∀ q∈H.chart.source,q∈InChart ↔ (H.chart q).2=0) ∧ relativeSimplexAvoidance T V (n+6-cod) := by
  have closed := isClosed_actualChartExceptional D raw z m ρ sf θ d ds δ C code ε x s c b R a pol
    metric hn inj κ frames hR hf hsol
  have cov := (exceptional_in_real_coordinates D raw z m ρ sf θ d ds δ C code ε x s c b R a basis pol idx
    metric hn hR κ frames hf hsol).1
  constructor
  · exact cov.relative_singular_simplex isOpen_univ (by simpa only [univ_diff] using closed.isOpen_compl)
  · intro p k hit q₀ cod
    obtain ⟨fr,O,H,openV,atV,dim,root,covers⟩ := nonpolar_exceptional_chart_cover D raw z m ρ sf θ d ds δ C code ε
      x s c b R a basis pol idx metric hn hR κ frames hf hsol p k hit
    let L := (fderiv ℝ (Eqn fr) q₀).ker
    let V : Set L := {t | (t,0)∈H.chart.target}
    let pull (t : L) : Tg×P := (H.chart.symm (t,0)).1
    have cp : ContinuousOn pull V := continuous_fst.continuousOn.comp (H.chart.symm.continuousOn.comp
      ((continuous_id.prodMk continuous_const).continuousOn) (fun _ h => h)) (mapsTo_univ _ _)
    have openGood : IsOpen (V ∩ pull ⁻¹' Excᶜ) := cp.isOpen_inter_preimage openV closed.isOpen_compl
    have eq : V \ {t : L | t∈V ∧ pull t∈Exc}=V ∩ pull ⁻¹' Excᶜ := by
      ext t
      change (_ ∧ ¬(_ ∧ _)) ↔ (_ ∧ ¬_)
      tauto
    exact ⟨fr,O,H,openV,atV,dim,root,covers.relative_singular_simplex openV (by rw [eq]; exact openGood)⟩

#print axioms isClosed_actualChartExceptional
#print axioms original_energy_and_incidence_general_position

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
