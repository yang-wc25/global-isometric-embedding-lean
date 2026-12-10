import CriticalEmbedding.Coefficients.OriginalProjectiveMarks
import CriticalEmbedding.Coefficients.CompactProjectiveRoots
import CriticalEmbedding.Incidence.GoodCopyPartition
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set Bundle Function Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

variable {n : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def allFourRankThree (a : FourColumnFamily n V) : Prop := ∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := V)).symm (a i)).range

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
end

noncomputable section
open Bundle Matrix Set Function Filter Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace Bundle TensorProduct

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint

open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.BaselineBlocks Incidence.FundedBaseline Incidence.SharpBaseline Incidence.DetectorElection
  Continuation DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation
  Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Equatorial NativeStress HeldHomotopy KernelTransport ProbeRetraction EnlargedEndpoint Stress
open scoped AtlasParameterInstances

section Normalization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Ordered Hilbert four-column coordinates of an ambient continuous operator. -/
def columnCoordinates : (FourEnergy →L[ℝ] V) →L[ℝ] EnergyColumnSpace V :=
  (energyColumnEquiv.toLinearMap.comp LinearMap.toContinuousLinearMap.symm.toLinearMap).toContinuousLinearMap

@[simp] theorem columnCoordinates_eval (B : FourEnergy →L[ℝ] V) :
    columnCoordinates B=fourEnergyColumns B.toLinearMap := rfl

@[simp] theorem operator_coordinates (B : FourEnergy →L[ℝ] V) : energyColumnOperator (columnCoordinates B)=B := by
  apply ContinuousLinearMap.ext
  intro v
  exact energyColumnOperator_apply B.toLinearMap v

@[simp] theorem coordinates_operator (a : EnergyColumnSpace V) : columnCoordinates (energyColumnOperator a)=a :=
  energyColumnEquiv.apply_symm_apply a

end Normalization

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Array" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (f : M → ReferenceAmbient n)

local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "G" => Probe D.atlas → ℝ
local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε

/-- The actual Fourier compression of a slow ambient coefficient array.
The target projection is the original normal projection at this material point. -/
def weak (a : Array) (k : Marks) : (Hold k).ker →L[ℝ] Nrm k.1 :=
  ((originalFourierResidual D raw z sf ds k.1 (fun i => ((Nrm k.1).orthogonalProjectionOnto.comp
    (energyColumnOperator (a i))).toLinearMap) k.2.1).toContinuousLinearMap.comp (Hold k).ker.subtypeL

#print axioms columnCoordinates_eval
#print axioms operator_coordinates
#print axioms coordinates_operator
#print axioms weak

end CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
