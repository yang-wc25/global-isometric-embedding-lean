import CriticalEmbedding.Coefficients.NativeFastPencilVariation
import CriticalEmbedding.Coefficients.NativeSprayPhysicalRows

/-! Material position and derivative matrices in a single true tangent
basis. Their product recovers the actual four contractions of each
elected group. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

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

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Speeds" => (Fin (n/20) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "detector" => restoredMasterCode z «D».name recv (rowCode code)
local notation "Brow" => sprayMasterRow z
local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "Hold" => originalIntegerHeld (I:=IM) «D» raw z m ρ θ d ds δ C code ε

/-- A master mode has a linear covector of material speeds, using the
integer label of this mode on the original master map. -/
def physicalModeCovector (x : M) (Q : Old x) (a : Angles) (r : Fin (n/20) → ℤ) :
    TangentSpace IM x →ₗ[ℝ] ℝ :=
  let obs := fun y => dotProduct (fun j => (r j : ℝ)) (masterSlowMap axis raw y)
  (-(integerRowCharacter r a).sin * sourceSquare x obs Q) • (mvfderiv IM obs x).toLinearMap

theorem physicalModeCovector_apply (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (x : M) (Q : Old x) (a : Angles) (r : Fin (n/20) → ℤ) (v : TangentSpace IM x) :
    physicalModeCovector «D» raw x Q a r v =
      fastMasterMode «D» raw x Q a (mvfderiv IM (masterSlowMap axis raw) x v) r := by
  have rate : mvfderiv IM (fun y => dotProduct (fun j => (r j : ℝ)) (masterSlowMap axis raw y)) x v =
      markedIntegerRate r (mvfderiv IM (masterSlowMap axis raw) x v) :=
    mfderiv_integerSlowReading r (masterSlowMap axis raw) x
      ((masterSlowMap_smooth axis raw hf).mdifferentiable (by simp) x) v
  simp only [physicalModeCovector,fastMasterMode,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,smul_eq_mul]
  rw [rate]
  ring

def physicalHeldCovectors (x : M) (Q : Old x) (a : Angles) :
    TangentSpace IM x →ₗ[ℝ] (Fin («D».beforePulse+1) → ℝ) :=
  LinearMap.pi fun j => (-(δ*siteAmplitude target₀ d j x)) • ∑ l,C.mulVec (detector j) l •
    (physicalModeCovector «D» raw x Q a (Brow (recv j) l 0) +
      physicalModeCovector «D» raw x Q a (Brow (recv j) l 1) +
      physicalModeCovector «D» raw x Q a (Brow (recv j) l 0+Brow (recv j) l 1))

theorem physicalHeldCovectors_apply (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (x : M) (Q : Old x) (a : Angles) (v : TangentSpace IM x) :
    physicalHeldCovectors «D» raw z d δ C code x Q a v =
      fastHeldRows «D» raw z d δ C code x Q a (mvfderiv IM (masterSlowMap axis raw) x v) := by
  funext j
  simp only [physicalHeldCovectors,fastHeldRows,LinearMap.pi_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,LinearMap.add_apply,smul_eq_mul,physicalModeCovector_apply «D» raw hf]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The complete observed angular derivative is a material covector.
The paid part uses both master blocks and the weak part all four modes. -/
def physicalFastCovector (x : M) (Q : Old x) (a : Angles)
    (columns : OldLine n → FourEnergy →L[ℝ] W) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) (e : Fin h → ℝ) : TangentSpace IM x →ₗ[ℝ] ℝ :=
  (paidNormalCovector names e).comp (physicalHeldCovectors «D» raw z d δ C code x Q a) +
    ∑ j,(installedOptionalMask «D» sf ds j x * weakNormalCovector names basis e (fastFourierColumn z columns a j) *
      originalSquare (I := IM) x (terminalCovector «D» raw z x j) Q) • (terminalCovector «D» raw z x j).toLinearMap

theorem physicalFastCovector_hasDerivAt (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    {lo hi : ℝ} (ord : lo≤hi) (x : M) (p : Icc lo hi) (v : TangentSpace IM x)
    (a : Angles) (Q : Old x) (columns : OldLine n → FourEnergy →L[ℝ] W) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) (e : Fin h → ℝ) :
    let speed := mvfderiv IM (masterSlowMap axis raw) x v
    let F := fun a => packetStratumRows names basis (Hold (x,a,p)).toLinearMap
      (originalFourierResidual «D» raw z sf ds x (fun j => (columns j).toLinearMap) a)
    HasDerivAt (fun t => ∑ i,e i*F (torusLine a speed t) Q i)
      (physicalFastCovector «D» raw z sf d ds δ C code x Q a columns names basis e v) 0 := by
  simp only [physicalFastCovector,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,ContinuousLinearMap.coe_coe,smul_eq_mul,physicalHeldCovectors_apply «D» raw z d δ C code hf]
  exact (original_fast_normal_read «D» raw z m ρ sf θ d ds ε δ C code hf ord x p v a Q columns names basis e)

section Coordinates

variable {κ I A : Type*} [Fintype I] [AddCommGroup A] [Module ℝ A]

def positionColumns (b : Basis I ℝ A) (v : κ → A) : Matrix I κ ℝ := fun i j => b.repr (v j) i

def covectorColumns (b : Basis I ℝ A) (f : κ → Module.Dual ℝ A) : Matrix I κ ℝ := fun i j => f j (b i)

theorem position_covector_matrix (b : Basis I ℝ A) (v : κ → A) (f : κ → Module.Dual ℝ A) (i j : κ) :
    ((positionColumns b v).transpose * covectorColumns b f) i j = f j (v i) := by
  rw [Matrix.mul_apply]
  change ∑ k,b.repr (v i) k*f j (b k)=_
  calc
    _ = f j (∑ k,b.repr (v i) k • b k) := by simp only [map_sum,map_smul,smul_eq_mul]
    _ = _ := congrArg (f j) (b.sum_repr (v i))

end Coordinates
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
