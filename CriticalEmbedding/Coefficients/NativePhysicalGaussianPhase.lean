import CriticalEmbedding.Coefficients.NativePhysicalCubicCoordinates
import CriticalEmbedding.Coefficients.NativePaidCubicMinors

/-! Positive scalar phases for the position and angular derivative of the
original material Fourier packet, with the marked tensor rows held fixed. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)


open SignedPencils.P04
open scoped Matrix.Norms.Elementwise

local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd y))) : M×ℝ)
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)


section TangentCoordinates

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- Linear assembly of the two nominated physical directions. -/
def physicalPairMap (w : Fin 2 → A) : (Fin 2 → ℝ) →ₗ[ℝ] A :=
  (Pi.basisFun ℝ (Fin 2)).constr ℝ w

theorem physicalPairMap_single (w : Fin 2 → A) (i : Fin 2) :
    physicalPairMap w (Pi.single i 1) = w i := by
  simpa only [physicalPairMap, Pi.basisFun_apply] using
    (Pi.basisFun ℝ (Fin 2)).constr_basis ℝ w i

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Apply the scalar phase and Hermite correction to the matrix of actual
covectors evaluated on actual tangent directions. -/
theorem positive_phase_of_tangent_readings (b : Basis I ℝ A)
    (pos : Fin 2 → Fin 96 → A) (vel : Fin 2 → Fin 96 → Module.Dual ℝ A)
    (ξ : (I → ℝ) →L[ℝ] ℝ) (J : Fin 2 → Fin 2 → Matrix (Fin 96) (Fin 96) ℝ)
    (entry : ∀ ν σ c a,J ν σ c a=vel σ a (pos ν c))
    (minors : let w := contractionReadings J
      (w.2.map Complex.re).det≠0 ∧ (physicalEvaluationMinor w).det≠0) :
    HasMarkedPhysicalPhase (physicalPairMap (fun ν => positionColumns b (pos ν)))
      (physicalPairMap (fun σ => covectorColumns b (vel σ))) (Pi.single 0 1) (Pi.single 1 1) ξ := by
  let X := fun ν => positionColumns b (pos ν)
  let F := fun σ => covectorColumns b (vel σ)
  have eq (ν σ : Fin 2) : J ν σ = (X ν).transpose * F σ := by
    ext c a
    exact (entry ν σ c a).trans (position_covector_matrix b (pos ν) (vel σ) c a).symm
  have all : J = ![![(X 0).transpose*F 0,(X 0).transpose*F 1],
      ![(X 1).transpose*F 0,(X 1).transpose*F 1]] := by
    funext ν σ
    fin_cases ν <;> fin_cases σ <;> exact eq _ _
  rw [all] at minors
  obtain ⟨hr,hw⟩ := physical_compatibility_of_contraction_minors (X 0) (X 1) (F 0) (F 1) minors
  apply exists_elected_scalar_phase_and_correction (physicalPairMap X) (physicalPairMap F)
    (Pi.single 0 1) (Pi.single 1 1) ξ
  · simpa only [physicalPairMap_single] using hr
  · simpa only [physicalPairMap_single] using hw

end TangentCoordinates
section MaterialPatchProofs

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Vel" => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd P.center)))))
local notation "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)
local notation "Table" => (Fin 2 → Matrix (Fin 96) (Fin 96) ℝ)
local notation "C₀" q:arg s:arg hs:arg inj:arg => P.cubicCompression b q s hs inj
local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- In every neighborhood of the chosen raw parameter there is one
rotation preserving the entire marked frame. At that rotation the
actual fast derivative and the physical position have a positive
scalar phase, for each of the nominated signed groups. -/
theorem MaterialKernelPatch.fixed_mark_physical_gaussians (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (width : lo<hi) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (s : ChartSpace × Vel)
    (hs : s.1∈P.support) (regular : MaterialPairRegular z (f := f) ord radius B q)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (onto : Surjective (C₀ q s hs imm)) (gonto : Surjective (Hold (Kmark s)))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ s.1).1.1)
    (τ : (C₀ q s hs imm).ker) (sign : ℝ) (S : Set Cov) {N : ℕ}
    (group : Fin N → SignedGroupMark (Forms s) (C₀ q s hs imm) τ sign S (P.cubicBeta s) (P.cubicMask s) 96)
    (free : LinearIndependent ℝ (fun i : Fin N × Fin 2 => (group i.1).reading onto i.2))
    (coords : Basis (Fin n) ℝ (TangentSpace IM (μ s.1).1.1))
    (U : Set Parameter) (hU : U∈𝓝 q) :
    let v := μ s.1
    let x := v.1.1
    let A := materialMarkColumn (f := f) ord radius B v
    let F := fun p a => completePacketOperator names basis (Hold (x,a,(Kmark s).2.2)).toLinearMap
      (originalFourierResidual «D» raw z sf ds x (fun l => (A p l).toLinearMap) a)
    let Y := fun i k => P.heldTensor b s hs ((group i).leftVector k).val
    let ξ := fun i => P.cotangentReindex s hs (group i).u
    let η := fun i ν => P.cotangentReindex s hs ((group i).rightPair ν).val
    let direction := fun i ν c => originalStressTangent x (Y i c) (η i ν)
    ∃ p∈U,F p v.2=F q v.2 ∧
      ∃ e : Fin N × Fin 2 → Fin h → ℝ,
        (∀ i t,∑ j,e i j*F p v.2 t j=originalPolarRow x (ξ i.1) (η i.1 i.2) t) ∧
        (∀ i,weakNormalCovector names basis (e i)=
          P.physicalWeakReading b q s hs imm onto (group i.1).u ((group i.1).rightPair i.2)) ∧
        ∀ i : Fin N,
          let velocities := fun σ a => physicalFastCovector «D» raw z sf d ds δ C code
            x (Y i a) v.2 (A p) names basis (e (i,σ))
          HasMarkedPhysicalPhase (physicalPairMap (fun ν => positionColumns coords (direction i ν)))
            (physicalPairMap (fun σ => covectorColumns coords (velocities σ)))
            (Pi.single 0 1) (Pi.single 1 1)
            ((ξ i).comp coords.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  intro v x A F Y ξ η direction
  obtain ⟨p,hp,same,e,J,polar,weak,derivative,minors⟩ :=
    P.paid_fast_cubic_minors b hf width imm q s hs regular spray onto gonto names basis τ sign S group free U hU
  refine ⟨p,hp,same,e,polar,weak,?_⟩
  intro i velocities
  apply positive_phase_of_tangent_readings coords (direction i) velocities _
    (fun ν σ => J (i,σ) ν) _ (minors i)
  intro ν σ c a
  exact (derivative (i,σ) ν c a).unique
    (physicalFastCovector_hasDerivAt «D» raw z m ρ sf θ d ds ε δ C code hf ord x (Kmark s).2.2
      (direction i ν c) v.2 (Y i a) (A p) names basis (e (i,σ)))

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
