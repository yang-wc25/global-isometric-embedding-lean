import CriticalEmbedding.ThirdBatch06.ContractionCoordinates
import CriticalEmbedding.Coefficients.NativePhysicalCubicCoordinates
import CriticalEmbedding.Coefficients.NativePaidCubicMinors
import CriticalEmbedding.SignedPencils.P04.PhysicalCubicElection

/-! Positive scalar phases for the position and angular derivative of the
original material Fourier packet, with the marked tensor rows held fixed. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

open SmallEndpoint Equatorial GlobalPolynomialEndpoint AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction
open Endpoint CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open SignedPencils.P04 CriticalEmbedding.ThirdBatch06
open scoped MeasureTheory Matrix.Norms.Elementwise

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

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

private theorem phase_of_agreeing_derivatives (b : Basis I ℝ A)
    (pos : Fin 2 → Fin 96 → A) (vel : Fin 2 → Fin 96 → Module.Dual ℝ A)
    (ξ : (I → ℝ) →L[ℝ] ℝ) (J : Fin 2 → Fin 2 → Matrix (Fin 96) (Fin 96) ℝ)
    (minors : let w := contractionReadings J
      (w.2.map Complex.re).det ≠ 0 ∧ (physicalEvaluationMinor w).det ≠ 0)
    (reads : ∀ ν σ c a, ∃ γ : ℝ → ℝ,
      HasDerivAt γ (J ν σ c a) 0 ∧ HasDerivAt γ (vel σ a (pos ν c)) 0) :
    HasMarkedPhysicalPhase (physicalPairMap (fun ν => positionColumns b (pos ν)))
      (physicalPairMap (fun σ => covectorColumns b (vel σ))) (Pi.single 0 1) (Pi.single 1 1) ξ := by
  refine positive_phase_of_tangent_readings b pos vel ξ J ?_ minors
  intro ν σ c a
  obtain ⟨γ, h₁, h₂⟩ := reads ν σ c a
  exact h₁.unique h₂

/-- The measured tables and the physical covectors differentiate the
same curves. Keep the elected point and its coefficients unchanged. -/
private theorem phases_of_measured_tables {X L G : Type*}
    (b : Basis I ℝ A) (U : Set X) (same : X → Prop)
    (polar : X → L → Prop) (weak : L → Prop)
    (pos : G → Fin 2 → Fin 96 → A)
    (vel : X → L → G → Fin 2 → Fin 96 → Module.Dual ℝ A)
    (ξ : G → (I → ℝ) →L[ℝ] ℝ)
    (curve : X → L → G × Fin 2 → Fin 2 → Fin 96 → Fin 96 → ℝ → ℝ)
    (elect : ∃ p ∈ U, same p ∧
      ∃ (e : L) (J : G × Fin 2 → Fin 2 → Matrix (Fin 96) (Fin 96) ℝ),
        polar p e ∧ weak e ∧
        (∀ i ν c a, HasDerivAt (curve p e i ν c a) (J i ν c a) 0) ∧
        ∀ i : G, let w := contractionReadings (fun ν σ => J (i,σ) ν)
          (w.2.map Complex.re).det ≠ 0 ∧ (physicalEvaluationMinor w).det ≠ 0)
    (actual : ∀ p e i ν σ c a,
      HasDerivAt (curve p e (i,σ) ν c a) (vel p e i σ a (pos i ν c)) 0) :
    ∃ p ∈ U, same p ∧ ∃ e : L, polar p e ∧ weak e ∧
      ∀ i : G, HasMarkedPhysicalPhase (physicalPairMap (fun ν => positionColumns b (pos i ν)))
        (physicalPairMap (fun σ => covectorColumns b (vel p e i σ))) (Pi.single 0 1) (Pi.single 1 1) (ξ i) := by
  obtain ⟨p,hp,kept,e,J,rep,read,deriv,minors⟩ := elect
  refine ⟨p,hp,kept,e,rep,read,?_⟩
  intro i
  exact phase_of_agreeing_derivatives b (pos i) (vel p e i) (ξ i) (fun ν σ => J (i,σ) ν)
    (minors i) (fun ν σ c a => ⟨curve p e (i,σ) ν c a,deriv (i,σ) ν c a,actual p e i ν σ c a⟩)

end TangentCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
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
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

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
    let F := fun p a => packetStratumRows names basis (Hold (x,a,(Kmark s).2.2)).toLinearMap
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
  exact phases_of_measured_tables (L := Fin N × Fin 2 → Fin h → ℝ) (G := Fin N) coords U
    (fun p => F p v.2 = F q v.2)
    (fun p e => ∀ i t, ∑ j, e i j * F p v.2 t j = originalPolarRow x (ξ i.1) (η i.1 i.2) t)
    (fun e => ∀ i, weakNormalCovector names basis (e i) =
      P.physicalWeakReading b q s hs imm onto (group i.1).u ((group i.1).rightPair i.2))
    direction (fun p e i σ a => physicalFastCovector «D» raw z sf d ds δ C code
      x (Y i a) v.2 (A p) names basis (e (i,σ)))
    (fun i => (ξ i).comp coords.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (fun p e i ν c a t =>
      let speed := mvfderiv IM (masterSlowMap (fundedTorusAxis n) raw) x (direction i.1 ν c)
      ∑ j, e i j * F p (torusLine v.2 speed t) (Y i.1 a) j)
    (P.paid_fast_cubic_minors b hf width imm q s hs regular spray onto gonto names basis
      τ sign S group free U hU)
    (fun p e i ν σ c a => physicalFastCovector_hasDerivAt «D» raw z m ρ sf θ d ds ε δ C code hf ord
      x (Kmark s).2.2 (direction i ν c) v.2 (Y i a) (A p) names basis (e (i,σ)))

end MaterialPatchProofs
#print axioms physicalPairMap_single
#print axioms positive_phase_of_tangent_readings
#print axioms MaterialKernelPatch.fixed_mark_physical_gaussians

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
