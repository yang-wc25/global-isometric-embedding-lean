import CriticalEmbedding.Feedback.HarmonicRotation
import CriticalEmbedding.Convergence.PhysicalPrimaryGrowingProfiles

/-! Pay the uncorrected amplitude before choosing any mark whose
frequency, ground vectors and forms are in the stated price range. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 2100000



local notation "Model" => CriticalEmbedding.E n




open Endpoint GaussianPrimary CriticalEmbedding.Convergence Metric

/-- Width, scalar weight, frequency, the two Hessian forms, and the
two original ground positions on one physical sheet. -/
abbrev GroundParameterSpace (n:ℕ) :=
  (ℝ×ℝ) × (StrongDual ℝ (CriticalEmbedding.E n) ×
    (ChartForm (CriticalEmbedding.E n) × (ChartForm (CriticalEmbedding.E n) ×
      (CriticalEmbedding.E (criticalDim n) × CriticalEmbedding.E (criticalDim n)))))

def parameterMark (p:GroundParameterSpace n) : PolynomialMark (Fin 1) n (criticalDim n) :=
  ⟨p.1.1,p.1.2,p.2.1,p.2.2.1,p.2.2.2.1,fun _=>p.2.2.2.2.1,fun _=>p.2.2.2.2.2⟩

def groundParameterBody (n:ℕ) (rate cap:ℝ) : Set (GroundParameterSpace n) :=
  closedBall 0 (max 1 cap) ∩ ⋂ y:CriticalEmbedding.E n,
    {p | rate*‖y‖^2≤(parameterMark p).damping y y}

theorem groundParameterBody_compact (rate cap:ℝ) :
    IsCompact (groundParameterBody n rate cap) := by
  apply (isCompact_closedBall _ _).inter_right
  apply isClosed_iInter
  intro y
  apply isClosed_le continuous_const
  change Continuous (fun p:GroundParameterSpace n=>p.2.2.1 y y)
  fun_prop

/-- This fixed menu can be bought before selecting the material
parameters. Its subset is defined by the same least quadratic damping
and the same size bound for the two Hessians and ground vectors. -/
def physicalGroundCutoff (n:ℕ) : CriticalEmbedding.E n→ℝ :=
  (⟨1,2,one_pos,by norm_num⟩:ContDiffBump (0:CriticalEmbedding.E n))

def groundParameterMenu (n:ℕ) (rate cap:ℝ) (positive:0<rate) :
    GrowingPrimaryMenu (Fin 1) (GroundParameterSpace n) n where
  mark := parameterMark
  smoothMark := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [parameterMark] <;> first | fun_prop | intro j; fun_prop
  cutoff := physicalGroundCutoff n
  compactCutoff := (⟨1,2,one_pos,by norm_num⟩ : ContDiffBump (0:CriticalEmbedding.E n)).hasCompactSupport
  smoothCutoff := (⟨1,2,one_pos,by norm_num⟩ : ContDiffBump (0:CriticalEmbedding.E n)).contDiff
  coordinate k := (ContinuousLinearMap.proj k).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  grade := fun _=>0
  powers := fun _ _=>0
  parameters := groundParameterBody n rate cap
  compactParameters := groundParameterBody_compact rate cap
  dampingFloor := rate
  positive := positive
  coercive := fun p hp y=>(Set.mem_iInter.mp hp.2 y)

theorem groundParameterMenu_plateau (rate cap:ℝ) (positive:0<rate) :
    ∀ y:Model,‖y‖<1→(groundParameterMenu n rate cap positive).cutoff y=1 := by
  let cut:ContDiffBump (0:Model):=⟨1,2,one_pos,by norm_num⟩
  intro y hy
  apply cut.one_of_mem_closedBall
  simpa only [Metric.mem_closedBall,dist_zero_right] using hy.le


#print axioms groundParameterBody_compact
#print axioms groundParameterMenu
#print axioms groundParameterMenu_plateau

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
