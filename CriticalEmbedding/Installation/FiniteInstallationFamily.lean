import CriticalEmbedding.Installation.H1FixedCoverTransport
import CriticalEmbedding.Installation.NativeCircleStage
import CriticalEmbedding.Installation.NativeShapePhysicalization
import CriticalEmbedding.Installation.PulseWindowGlobalBudget
import CriticalEmbedding.Installation.PulseWindowRotation
import CriticalEmbedding.Installation.UniformPolar
import CriticalEmbedding.Installation.NativeJointFrameJets
import CriticalEmbedding.Installation.PulseRotationBudget
import CriticalEmbedding.Installation.NativePhaseJets
import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.Installation.NativePhysicalShapeJets
import CriticalEmbedding.Installation.NativePhysicalCircleJets
import CriticalEmbedding.Installation.PulseStageMetricBudget
import CriticalEmbedding.Installation.NativeCircleProfilePrice
import CriticalEmbedding.Installation.NativeJets
import CriticalEmbedding.Convergence.Smoothing.PhysicalTransport
import CriticalEmbedding.Installation.SlowDebit
import CriticalEmbedding.Installation.FourPartDebit
import CriticalEmbedding.Installation.FourPartMeanInitialGraph
import CriticalEmbedding.Installation.ActualMetricHistory
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates
import CriticalEmbedding.Installation.PulseTransport
import CriticalEmbedding.Installation.PulseStageShapeBudget
import CriticalEmbedding.Reference.NormalGraphBounds
import CriticalEmbedding.Stress.ReferenceNormalSprayH2Graph
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import GlobalEmbedding.Paper.SmoothPositiveMatrixRoot
import GlobalEmbedding.Paper.SmoothImmersionNormalProjection
import Mathlib.Analysis.InnerProductSpace.Calculus
import CriticalEmbedding.Installation.FiniteStageMetricBudget
import CriticalEmbedding.Installation.NativeEllipticity
import CriticalEmbedding.Installation.InitialShapeScale
import CriticalEmbedding.Reference.HeightCharts
import CriticalEmbedding.Reference.HeightPathControl
import CriticalEmbedding.Installation.TerminalMetricBudget
import CriticalEmbedding.Installation.NativeMetricBounds
import CriticalEmbedding.Installation.PulseChartConsistency
import CriticalEmbedding.Installation.TerminalShapeBudget
import CriticalEmbedding.Installation.PulseReceiverBounds
import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds


/-! # Actual finite ordinary and pulse installations

The same recursively constructed maps carry the initial normal materials
through each actual working rotation and adjacent normal polar. The held
shape model and physical metric debit use those same columns and phases.
The analytic producers choose prices before the later maps and widths;
initial positive derivatives are paid by shrinking one common base width.
-/

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set Filter GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped Topology ContDiff InnerProductSpace BigOperators

namespace CriticalEmbedding.Installation.FiniteInstallationFamily

abbrev Scale := {r : ℝ // 0 < r}

/-- Scalar data on the fixed source. Each ordinary angle is read at its own width. -/
structure Recipe (M : Type*) (m k : ℕ) where
  amplitude : Fin m → M → ℝ
  phase : Fin m → M → ℝ
  weight : Fin k → M → ℝ
  pulseAmplitude : M → ℝ
  pulsePhase : M → ℝ

/-- Columns after the reference normal has been identified with the normal of the
actual initial graph. Only the active part of each local weak column is used. -/
structure InitialColumns (M : Type*) (N m k : ℕ) where
  measured : Fin m → M → E N
  spare : M → E N
  weak : Fin k → M → E N

structure State (M : Type*) (N : ℕ) where
  F : M → E N
  G : M → E N →L[ℝ] E N

variable {M : Type*} {n N m k : ℕ}
local notation "X" => E n
local notation "Y" => E N
local notation "IY" => 𝓘(ℝ,E N)
local notation "IR" => 𝓘(ℝ,ℝ)

def State.read (h : State M N) (v : M → Y) (x : M) : Y := h.G x (v x)

def start (F : M → Y) : State M N := ⟨F,fun _ => ContinuousLinearMap.id ℝ Y⟩

/-- Rotate an orthonormal pair through the actual phase, including the antipodal
phase. The formula fixes every vector perpendicular to both columns. -/
def circleRotation (e p : Y) (θ : ℝ) : Y →L[ℝ] Y :=
  ContinuousLinearMap.id ℝ Y +
    (innerSL ℝ e).smulRight (Reference.primitiveCircle θ e p - e) +
    (innerSL ℝ p).smulRight (Reference.primitiveTangent θ e p - p)

theorem circleRotation_apply (e p : Y) (θ : ℝ) (v : Y) :
    circleRotation e p θ v = v + inner ℝ e v • (Reference.primitiveCircle θ e p-e) +
      inner ℝ p v • (Reference.primitiveTangent θ e p-p) := rfl

theorem circleRotation_measured (e p : Y) (θ : ℝ)
    (he : inner ℝ e e = 1) (hp : inner ℝ e p = 0) :
    circleRotation e p θ e = Reference.primitiveCircle θ e p := by
  have hpe : inner ℝ p e = 0 := (real_inner_comm _ _).trans hp
  rw [circleRotation_apply,he,hpe,one_smul,zero_smul,add_zero]
  abel

theorem circleRotation_spare (e p : Y) (θ : ℝ)
    (hp : inner ℝ p p = 1) (he : inner ℝ e p = 0) :
    circleRotation e p θ p = Reference.primitiveTangent θ e p := by
  rw [circleRotation_apply,hp,he,one_smul,zero_smul,add_zero]
  abel

theorem circleRotation_fixes (e p z : Y) (θ : ℝ) (he : inner ℝ e z = 0)
    (hp : inner ℝ p z = 0) : circleRotation e p θ z = z := by
  simp only [circleRotation_apply,he,hp,zero_smul,add_zero]

private theorem circleRotation_two_terms (e p : Y) (θ : ℝ) (v : Y) :
    circleRotation e p θ v = v +
      ((Real.cos θ-1)*inner ℝ e v-Real.sin θ*inner ℝ p v) • e +
      (Real.sin θ*inner ℝ e v+(Real.cos θ-1)*inner ℝ p v) • p := by
  rw [circleRotation_apply,Reference.primitiveCircle,Reference.primitiveTangent]
  module

theorem circleRotation_inner (e p : Y) (θ : ℝ)
    (he : inner ℝ e e = 1) (hp : inner ℝ p p = 1) (hep : inner ℝ e p = 0) (z w : Y) :
    inner ℝ (circleRotation e p θ z) (circleRotation e p θ w) = inner ℝ z w := by
  have hpe : inner ℝ p e = 0 := (real_inner_comm _ _).trans hep
  rw [circleRotation_two_terms e p θ z,circleRotation_two_terms e p θ w]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    he,hp,hep,hpe]
  have ze : inner ℝ z e = inner ℝ e z := real_inner_comm _ _
  have zp : inner ℝ z p = inner ℝ p z := real_inner_comm _ _
  rw [ze,zp]
  linear_combination (inner ℝ e z*inner ℝ e w+inner ℝ p z*inner ℝ p w) *
    (Real.sin_sq_add_cos_sq θ)

private theorem circleRotation_mem (S : Submodule ℝ Y) (e p z : Y) (θ : ℝ)
    (he : e∈S) (hp : p∈S) (hz : z∈S) : circleRotation e p θ z ∈ S := by
  rw [circleRotation_two_terms]
  exact S.add_mem (S.add_mem hz (S.smul_mem _ he)) (S.smul_mem _ hp)

variable [TopologicalSpace M] [ChartedSpace (E n) M]
/-- The ambient extension of the very polar used for the genuine old and new
global maps. Its isometry assertions below are on the old normal. -/
def normalTransport (F F' : M → Y) (x : M) : Y →L[ℝ] Y :=
  actualPolarOperator (normalSpace (I := 𝓘(ℝ,E n)) F' x).starProjection
    (normalSpace (I := 𝓘(ℝ,E n)) F x).starProjection

def ProjectionDoor (F F' : M → Y) : Prop :=
  ∀ x, ‖(normalSpace (I := 𝓘(ℝ,E n)) F' x).starProjection -
    (normalSpace (I := 𝓘(ℝ,E n)) F x).starProjection‖ < 1

private theorem normalTransport_on (F F' : M → Y) (door : ProjectionDoor (n:=n) F F') (x : M)
    (v : normalSpace (I := 𝓘(ℝ,E n)) F x) :
    normalTransport (n:=n) F F' x v =
      (actualNormalPolarEquiv (normalSpace (I := 𝓘(ℝ,E n)) F' x) (normalSpace (I := 𝓘(ℝ,E n)) F x)
        (door x) v : Y) := by
  unfold normalTransport
  rw [← actualNormalPolarEquiv_operator _ _ (door x)]
  simp [ContinuousLinearMap.comp_apply]

theorem normalTransport_mem (F F' : M → Y) (door : ProjectionDoor (n:=n) F F') (x : M)
    (v : Y) (hv : v∈normalSpace (I := 𝓘(ℝ,E n)) F x) :
    normalTransport (n:=n) F F' x v ∈ normalSpace (I := 𝓘(ℝ,E n)) F' x := by
  rw [normalTransport_on F F' door x ⟨v,hv⟩]
  exact Subtype.coe_prop _

theorem normalTransport_inner (F F' : M → Y) (door : ProjectionDoor (n:=n) F F') (x : M)
    (v w : Y) (hv : v∈normalSpace (I := 𝓘(ℝ,E n)) F x) (hw : w∈normalSpace (I := 𝓘(ℝ,E n)) F x) :
    inner ℝ (normalTransport (n:=n) F F' x v) (normalTransport (n:=n) F F' x w) = inner ℝ v w := by
  rw [normalTransport_on F F' door x ⟨v,hv⟩,normalTransport_on F F' door x ⟨w,hw⟩]
  exact (actualNormalPolarEquiv _ _ (door x)).inner_map_map (⟨v,hv⟩ : normalSpace (I := 𝓘(ℝ,E n)) F x) ⟨w,hw⟩

def ordinaryMap (data : Recipe M m k) (cols : InitialColumns M N m k) (h : State M N)
    (i : Fin m) (r : Scale) (μ : ℝ) : M → Y :=
  h.F + Reference.primitiveCorrection (r:ℝ)⁻¹ (fun x => -μ*data.amplitude i x) (data.phase i)
    (h.read (cols.measured i)) (h.read cols.spare)

def ordinaryStep (data : Recipe M m k) (cols : InitialColumns M N m k) (h : State M N)
    (i : Fin m) (r : Scale) (μ : ℝ) : State M N :=
  let F' := ordinaryMap data cols h i r μ
  ⟨F',fun x => (normalTransport (n:=n) h.F F' x).comp
    ((circleRotation (h.read (cols.measured i) x) (h.read cols.spare x)
      ((r:ℝ)⁻¹ * data.phase i x)).comp (h.G x))⟩

def pulseK (data : Recipe M m k) (cols : InitialColumns M N m k) (h : State M N)
    (z : M × ℝ) : Y :=
  PulseWindowAcceleration.acceleration (h.read cols.spare z.1) (fun i => data.weight i z.1)
    (fun i => h.read (cols.weak i) z.1) z.2

def pulseUnit (data : Recipe M m k) (cols : InitialColumns M N m k) (h : State M N)
    (r : Scale) (x : M) : Y :=
  PulseWindowRotation.unitDirection (pulseK data cols h (x,(r:ℝ)⁻¹*data.pulsePhase x))

variable [IsManifold 𝓘(ℝ,E n) ∞ M]

def pulseStep (data : Recipe M m k) (cols : InitialColumns M N m k) (h : State M N)
    (r : Scale) (μ : ℝ) : State M N :=
  let F' := PulseGlobalRegularity.globalMap (n:=n) h.F (2*Real.pi) (pulseK data cols h)
    data.pulseAmplitude data.pulsePhase r μ
  ⟨F',fun x => (normalTransport (n:=n) h.F F' x).comp
    ((PulseRotation.rotation (h.read cols.spare x) (pulseUnit data cols h r x)).comp (h.G x))⟩

def ordinaryPrefix (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) : ℕ → State M N
  | 0 => start F
  | j+1 =>
    let prev := ordinaryPrefix data cols F r μ j
    if hj : j < m then ordinaryStep (n:=n) data cols prev ⟨j,hj⟩ (r ⟨j,hj⟩) (μ ⟨j,hj⟩) else prev

/-- All initial segments, followed by the single pulse. The constant tail
allows the direct use of the original natural-number-indexed stageError. -/
def realize (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ)
    (pulseWidth : Scale) (pulseSlope : ℝ) (j : ℕ) : State M N :=
  if j ≤ m then ordinaryPrefix (n:=n) data cols F r μ j
  else pulseStep (n:=n) data cols (ordinaryPrefix (n:=n) data cols F r μ m) pulseWidth pulseSlope

theorem realize_zero (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ) :
    realize (n:=n) data cols F r μ rp up 0 = start F := by simp [realize,ordinaryPrefix]

theorem realize_ordinary (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ) (i : Fin m) :
    realize (n:=n) data cols F r μ rp up (i.val+1) =
      ordinaryStep (n:=n) data cols (realize (n:=n) data cols F r μ rp up i.val) i (r i) (μ i) := by
  simp only [realize,if_pos (Nat.succ_le_of_lt i.isLt),if_pos i.isLt.le,
    ordinaryPrefix,dif_pos i.isLt]

theorem realize_pulse (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ) :
    realize (n:=n) data cols F r μ rp up (m+1) =
      pulseStep (n:=n) data cols (realize (n:=n) data cols F r μ rp up m) rp up := by
  simp only [realize,if_neg (Nat.not_succ_le_self m),if_pos le_rfl]

/-- The initial graph supplies the distinguished trivial summand and a family
of local weak units. No mutual orthogonality of the local units is required. -/
structure InitialColumns.Valid (cols : InitialColumns M N m k) (data : Recipe M m k)
    (F : M → Y) : Prop where
  measured_mem : ∀ i x, cols.measured i x ∈ normalSpace (I := 𝓘(ℝ,E n)) F x
  spare_mem : ∀ x, cols.spare x ∈ normalSpace (I := 𝓘(ℝ,E n)) F x
  weak_mem : ∀ i x, data.weight i x ≠ 0 → cols.weak i x ∈ normalSpace (I := 𝓘(ℝ,E n)) F x
  measured_inner : ∀ i j x, inner ℝ (cols.measured i x) (cols.measured j x) = if i=j then 1 else 0
  spare_inner : ∀ x, inner ℝ (cols.spare x) (cols.spare x) = 1
  measured_spare : ∀ i x, inner ℝ (cols.measured i x) (cols.spare x) = 0
  weight_abs : ∀ i x, |data.weight i x| ≤ 1
  spare_weak : ∀ i x, data.weight i x ≠ 0 → inner ℝ (cols.spare x) (cols.weak i x) = 0
  measured_weak : ∀ j i x, data.weight i x ≠ 0 → inner ℝ (cols.measured j x) (cols.weak i x) = 0
  weak_inner : ∀ i x, data.weight i x ≠ 0 → inner ℝ (cols.weak i x) (cols.weak i x) = 1

/-- Fiberwise preservation on every vector of the initial normal, including
vectors outside the chosen column list. -/
structure Carries (F : M → Y) (h : State M N) : Prop where
  mem : ∀ x (v : Y), v ∈ normalSpace (I := 𝓘(ℝ,E n)) F x → h.G x v ∈ normalSpace (I := 𝓘(ℝ,E n)) h.F x
  inner_eq : ∀ x (v w : Y), v ∈ normalSpace (I := 𝓘(ℝ,E n)) F x → w ∈ normalSpace (I := 𝓘(ℝ,E n)) F x →
    inner ℝ (h.G x v) (h.G x w) = inner ℝ v w

theorem start_carries (F : M → Y) : Carries (n:=n) F (start F) :=
  ⟨fun _ _ hv => hv,fun _ _ _ _ _ => rfl⟩

theorem ordinary_carries (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → Y)
    (h : State M N) (i : Fin m) (r : Scale) (μ : ℝ)
    (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h)
    (door : ProjectionDoor (n:=n) h.F (ordinaryStep (n:=n) data cols h i r μ).F) :
    Carries (n:=n) F (ordinaryStep (n:=n) data cols h i r μ) := by
  constructor
  · intro x v hv
    apply normalTransport_mem _ _ door
    exact circleRotation_mem _ _ _ _ _
      (hold.mem x _ (hcols.measured_mem i x)) (hold.mem x _ (hcols.spare_mem x)) (hold.mem x v hv)
  · intro x v w hv hw
    let e := h.read (cols.measured i) x
    let p := h.read cols.spare x
    let θ := (r:ℝ)⁻¹*data.phase i x
    have he := hold.mem x _ (hcols.measured_mem i x)
    have hp := hold.mem x _ (hcols.spare_mem x)
    have hee : inner ℝ e e = 1 :=
      (hold.inner_eq x _ _ (hcols.measured_mem i x) (hcols.measured_mem i x)).trans
        (by simpa using hcols.measured_inner i i x)
    have hpp : inner ℝ p p = 1 :=
      (hold.inner_eq x _ _ (hcols.spare_mem x) (hcols.spare_mem x)).trans (hcols.spare_inner x)
    have hep : inner ℝ e p = 0 :=
      (hold.inner_eq x _ _ (hcols.measured_mem i x) (hcols.spare_mem x)).trans (hcols.measured_spare i x)
    exact (normalTransport_inner h.F (ordinaryStep (n:=n) data cols h i r μ).F door x _ _
      (circleRotation_mem _ e p _ θ he hp (hold.mem x v hv))
      (circleRotation_mem _ e p _ θ he hp (hold.mem x w hw))).trans
        ((circleRotation_inner e p θ hee hpp hep (h.G x v) (h.G x w)).trans
          (hold.inner_eq x v w hv hw))

theorem ordinary_read_measured (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (h : State M N) (i : Fin m) (r : Scale) (μ : ℝ)
    (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h) (x : M) :
    (ordinaryStep (n:=n) data cols h i r μ).read (cols.measured i) x =
      normalTransport (n:=n) h.F (ordinaryStep (n:=n) data cols h i r μ).F x
        (Reference.primitiveCircle ((r:ℝ)⁻¹*data.phase i x) (h.read (cols.measured i) x)
          (h.read cols.spare x)) := by
  apply congrArg (normalTransport (n:=n) h.F (ordinaryStep (n:=n) data cols h i r μ).F x)
  apply circleRotation_measured
  · exact (hold.inner_eq x _ _ (hcols.measured_mem i x) (hcols.measured_mem i x)).trans
      (by simpa using hcols.measured_inner i i x)
  · exact (hold.inner_eq x _ _ (hcols.measured_mem i x) (hcols.spare_mem x)).trans
      (hcols.measured_spare i x)

theorem ordinary_read_spare (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (h : State M N) (i : Fin m) (r : Scale) (μ : ℝ)
    (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h) (x : M) :
    (ordinaryStep (n:=n) data cols h i r μ).read cols.spare x =
      normalTransport (n:=n) h.F (ordinaryStep (n:=n) data cols h i r μ).F x
        (Reference.primitiveTangent ((r:ℝ)⁻¹*data.phase i x) (h.read (cols.measured i) x)
          (h.read cols.spare x)) := by
  apply congrArg (normalTransport (n:=n) h.F (ordinaryStep (n:=n) data cols h i r μ).F x)
  apply circleRotation_spare
  · exact (hold.inner_eq x _ _ (hcols.spare_mem x) (hcols.spare_mem x)).trans (hcols.spare_inner x)
  · exact (hold.inner_eq x _ _ (hcols.measured_mem i x) (hcols.spare_mem x)).trans
      (hcols.measured_spare i x)

theorem ordinary_read_other (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (h : State M N) (i j : Fin m) (hij : i≠j) (r : Scale) (μ : ℝ)
    (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h) (x : M) :
    (ordinaryStep (n:=n) data cols h i r μ).read (cols.measured j) x =
      normalTransport (n:=n) h.F (ordinaryStep (n:=n) data cols h i r μ).F x (h.read (cols.measured j) x) := by
  apply congrArg (normalTransport (n:=n) h.F (ordinaryStep (n:=n) data cols h i r μ).F x)
  apply circleRotation_fixes
  · exact (hold.inner_eq x _ _ (hcols.measured_mem i x) (hcols.measured_mem j x)).trans
      (by simpa [hij] using hcols.measured_inner i j x)
  · rw [real_inner_comm]
    exact (hold.inner_eq x _ _ (hcols.measured_mem j x) (hcols.spare_mem x)).trans (hcols.measured_spare j x)

private theorem pulseK_mem (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → Y)
    (h : State M N) (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h) (x : M) (θ : ℝ) :
    pulseK data cols h (x,θ) ∈ normalSpace (I := 𝓘(ℝ,E n)) h.F x := by
  let S := normalSpace (I := 𝓘(ℝ,E n)) h.F x
  have hp : h.read cols.spare x ∈ S := hold.mem x _ (hcols.spare_mem x)
  unfold pulseK
  rw [← PulseRotationBudget.modelAcceleration_actual]
  apply S.add_mem hp
  apply Submodule.sum_mem
  intro j _
  apply S.add_mem (S.smul_mem _ hp)
  apply S.smul_mem
  by_cases hj : data.weight j x = 0
  · simp [hj]
  · exact S.smul_mem _ (hold.mem x _ (hcols.weak_mem j x hj))

private theorem pulse_geometry (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (h : State M N) (r : Scale) (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h) (x : M) :
    ‖h.read cols.spare x‖ = 1 ∧ ‖pulseUnit data cols h r x‖ = 1 ∧
    0 < 1 + inner ℝ (h.read cols.spare x) (pulseUnit data cols h r x) := by
  let p := h.read cols.spare x
  let w := fun j => data.weight j x
  let v := fun j => h.read (cols.weak j) x
  let θ := (r:ℝ)⁻¹*data.pulsePhase x
  let K := PulseWindowAcceleration.acceleration p w v θ
  have hp : inner ℝ p p = 1 :=
    (hold.inner_eq x _ _ (hcols.spare_mem x) (hcols.spare_mem x)).trans (hcols.spare_inner x)
  have hv (j : Fin k) (hj : w j≠0) : inner ℝ p (v j)=0 ∧ inner ℝ (v j) (v j)=1 :=
    ⟨(hold.inner_eq x _ _ (hcols.spare_mem x) (hcols.weak_mem j x hj)).trans (hcols.spare_weak j x hj),
     (hold.inner_eq x _ _ (hcols.weak_mem j x hj) (hcols.weak_mem j x hj)).trans
       (hcols.weak_inner j x hj)⟩
  obtain ⟨c,hc,_,_,η,hη,model⟩ := PulseWindowReserve.exists_uniform_reserves k
  have bounds := model Y p w v hp (fun j => hcols.weight_abs j x) hv θ
  have hK : 0 < ‖K‖ := hc.trans_le (by simpa only [zero_smul,sub_zero] using bounds.1 0 le_rfl)
  refine ⟨?_,PulseWindowRotation.norm_unitDirection (norm_pos_iff.mp hK),?_⟩
  · rw [real_inner_self_eq_norm_sq] at hp
    nlinarith [norm_nonneg p]
  · change 0 < 1+inner ℝ p (‖K‖⁻¹ • K)
    simpa only [real_inner_smul_right,div_eq_inv_mul] using hη.trans_le bounds.2.2

private theorem pulseRotation_mem (S : Submodule ℝ Y) (p k z : Y)
    (hp : p∈S) (hk : k∈S) (hz : z∈S) : PulseRotation.rotation p k z ∈ S := by
  have skewMem (v : Y) : PulseRotation.skew p k v ∈ S := by
    have eqv : PulseRotation.skew p k v = inner ℝ p v • k - inner ℝ k v • p := by
      simp [PulseRotation.skew]
    rw [eqv]
    exact S.sub_mem (S.smul_mem _ hk) (S.smul_mem _ hp)
  change z + PulseRotation.skew p k z +
    (1 + inner ℝ p k)⁻¹ • PulseRotation.skew p k (PulseRotation.skew p k z) ∈ S
  exact S.add_mem (S.add_mem hz (skewMem _)) (S.smul_mem _ (skewMem _))

theorem pulse_carries (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → Y)
    (h : State M N) (r : Scale) (μ : ℝ) (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h)
    (door : ProjectionDoor (n:=n) h.F (pulseStep (n:=n) data cols h r μ).F) : Carries (n:=n) F (pulseStep (n:=n) data cols h r μ) := by
  constructor
  · intro x z hz
    apply normalTransport_mem _ _ door
    exact pulseRotation_mem _ _ _ _ (hold.mem x _ (hcols.spare_mem x))
      ((normalSpace (I := 𝓘(ℝ,E n)) h.F x).smul_mem _ (pulseK_mem data cols F h hcols hold x _)) (hold.mem x z hz)
  · intro x v w hv hw
    let p := h.read cols.spare x
    let u := pulseUnit data cols h r x
    let S := normalSpace (I := 𝓘(ℝ,E n)) h.F x
    let rot := PulseRotation.rotation p u
    have geo := pulse_geometry data cols F h r hcols hold x
    have eqRot := PulseRotation.rotation_eq_lineRotation p u geo.1 geo.2.1 geo.2.2.ne'
    have rp (z : Y) : rot z = (PulseRotation.lineRotation p u) z := DFunLike.congr_fun eqRot z
    have closed (z : Y) (hz : z∈S) : rot z ∈ S :=
      pulseRotation_mem S p u z (hold.mem x _ (hcols.spare_mem x))
        (S.smul_mem _ (pulseK_mem data cols F h hcols hold x _)) hz
    refine (normalTransport_inner h.F (pulseStep (n:=n) data cols h r μ).F door x _ _
      (closed _ (hold.mem x v hv)) (closed _ (hold.mem x w hw))).trans ?_
    rw [rp (h.G x v),rp (h.G x w),(PulseRotation.lineRotation p u).inner_map_map]
    exact hold.inner_eq x v w hv hw

theorem pulse_read_spare (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → Y)
    (h : State M N) (r : Scale) (μ : ℝ) (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h) (x : M) :
    (pulseStep (n:=n) data cols h r μ).read cols.spare x =
      normalTransport (n:=n) h.F (pulseStep (n:=n) data cols h r μ).F x (pulseUnit data cols h r x) := by
  have g := pulse_geometry data cols F h r hcols hold x
  exact congrArg (normalTransport (n:=n) _ _ x) (PulseRotation.rotation_sends_held _ _ g.1 g.2.1 g.2.2.ne')

private theorem weightedAcceleration_mem (S : Submodule ℝ Y) (p : Y)
    (w : Fin k → ℝ) (v : Fin k → Y) (θ : ℝ) (hp : p∈S)
    (hv : ∀ j, w j ≠ 0 → v j ∈ S) : PulseWindowAcceleration.acceleration p w v θ ∈ S := by
  rw [← PulseRotationBudget.modelAcceleration_actual]
  apply S.add_mem hp
  apply Submodule.sum_mem
  intro j _
  apply S.add_mem (S.smul_mem _ hp)
  apply S.smul_mem
  by_cases hj : w j = 0
  · simp only [hj,zero_smul,Submodule.zero_mem]
  · exact S.smul_mem _ (hv j hj)

theorem pulse_read_measured (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → Y)
    (h : State M N) (r : Scale) (μ : ℝ) (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h)
    (i : Fin m) (x : M) :
    (pulseStep (n:=n) data cols h r μ).read (cols.measured i) x =
      normalTransport (n:=n) h.F (pulseStep (n:=n) data cols h r μ).F x (h.read (cols.measured i) x) := by
  let e := h.read (cols.measured i) x
  let p := h.read cols.spare x
  let row := (innerSL ℝ e).toLinearMap.ker
  have hp : inner ℝ e p = 0 :=
    (hold.inner_eq x _ _ (hcols.measured_mem i x) (hcols.spare_mem x)).trans (hcols.measured_spare i x)
  have hweak (j : Fin k) (hj : data.weight j x ≠ 0) : h.read (cols.weak j) x ∈ row :=
    (hold.inner_eq x _ _ (hcols.measured_mem i x) (hcols.weak_mem j x hj)).trans
      (hcols.measured_weak i j x hj)
  have hu : pulseUnit data cols h r x ∈ row :=
    row.smul_mem _ (weightedAcceleration_mem row p (fun j => data.weight j x)
      (fun j => h.read (cols.weak j) x) _ hp hweak)
  apply congrArg (normalTransport (n:=n) h.F (pulseStep (n:=n) data cols h r μ).F x)
  exact PulseRotation.rotation_fixes_common_orthogonal p _ e ((real_inner_comm _ _).trans hp)
    ((real_inner_comm _ _).trans (show inner ℝ e (pulseUnit data cols h r x) = 0 from hu))

/-- The only geometric doors are actual gaps of consecutive maps in the
calculated earlier. They suffice simultaneously for its entire normal inventory. -/
theorem realize_carries (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ)
    (hcols : cols.Valid (n:=n) data F)
    (doors : ∀ j ≤ m, ProjectionDoor (n:=n) (realize (n:=n) data cols F r μ rp up j).F
      (realize (n:=n) data cols F r μ rp up (j+1)).F) (j : ℕ) :
    Carries (n:=n) F (realize (n:=n) data cols F r μ rp up j) := by
  have earlier : ∀ j ≤ m, Carries (n:=n) F (realize (n:=n) data cols F r μ rp up j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [realize_zero]
      exact start_carries F
    | succ j ih =>
      intro hj
      let i : Fin m := ⟨j,Nat.lt_of_succ_le hj⟩
      have hstep : realize (n:=n) data cols F r μ rp up (j+1) =
          ordinaryStep (n:=n) data cols (realize (n:=n) data cols F r μ rp up j) i (r i) (μ i) :=
        realize_ordinary (n:=n) data cols F r μ rp up i
      have gap := doors j (Nat.le_of_lt i.isLt)
      rw [hstep] at gap ⊢
      exact ordinary_carries data cols F _ i _ _ hcols (ih i.isLt.le) gap
  by_cases h : j ≤ m
  · exact earlier j h
  · have gap := doors m le_rfl
    rw [realize_pulse] at gap
    have last := pulse_carries data cols F (realize (n:=n) data cols F r μ rp up m) rp up hcols
      (earlier m le_rfl) gap
    simpa only [realize,if_neg h,if_pos le_rfl] using last

theorem ordinaryMap_apply (data : Recipe M m k) (cols : InitialColumns M N m k)
    (h : State M N) (i : Fin m) (r : Scale) (μ : ℝ) (x : M) :
    ordinaryMap data cols h i r μ x = h.F x + (-((r:ℝ)*μ*data.amplitude i x)) •
      Reference.primitiveCircle ((r:ℝ)⁻¹*data.phase i x)
        (h.read (cols.measured i) x) (h.read cols.spare x) := by
  change h.F x + ((-μ*data.amplitude i x)/(r:ℝ)⁻¹) • _ = _
  rw [div_eq_mul_inv,inv_inv]
  have eq : -μ*data.amplitude i x*(r:ℝ) = -((r:ℝ)*μ*data.amplitude i x) := by ring
  rw [eq]

theorem ordinaryStep_smooth_of_support (data : Recipe M m k) (cols : InitialColumns M N m k)
    (h : State M N) (i : Fin m) (r : Scale) (μ : ℝ) (hF : ContMDiff 𝓘(ℝ,E n) IY ∞ h.F)
    (ha : ∀ x ∈ tsupport (fun y => -μ*data.amplitude i y),
      ContMDiffAt 𝓘(ℝ,E n) IR ∞ (fun y => -μ*data.amplitude i y) x)
    (hφ : ∀ x ∈ tsupport (fun y => -μ*data.amplitude i y), ContMDiffAt 𝓘(ℝ,E n) IR ∞ (data.phase i) x)
    (he : ∀ x ∈ tsupport (fun y => -μ*data.amplitude i y), ContMDiffAt 𝓘(ℝ,E n) IY ∞ (h.read (cols.measured i)) x)
    (hp : ∀ x ∈ tsupport (fun y => -μ*data.amplitude i y), ContMDiffAt 𝓘(ℝ,E n) IY ∞ (h.read cols.spare) x) :
    ContMDiff 𝓘(ℝ,E n) IY ∞ (ordinaryStep (n:=n) data cols h i r μ).F :=
  hF.add (Reference.contMDiff_primitiveCorrection_of_tsupport _ _ _ _ _ ha hφ he hp)

theorem pulseStep_smooth (data : Recipe M m k) (cols : InitialColumns M N m k) (h : State M N)
    (r : Scale) (μ : ℝ) (hF : ContMDiff 𝓘(ℝ,E n) IY ∞ h.F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) IY h.F x))
    (hp : ContMDiff 𝓘(ℝ,E n) IY ∞ (h.read cols.spare)) (hw : ∀ j, ContMDiff 𝓘(ℝ,E n) IR ∞ (data.weight j))
    (hv : ∀ j, ContMDiff 𝓘(ℝ,E n) IY ∞ (fun y => data.weight j y • h.read (cols.weak j) y))
    (ha : ContMDiff 𝓘(ℝ,E n) IR ∞ data.pulseAmplitude) (hψ : ContMDiff 𝓘(ℝ,E n) IR ∞ data.pulsePhase) :
    ContMDiff 𝓘(ℝ,E n) IY ∞ (pulseStep (n:=n) data cols h r μ).F :=
  PulseGlobalRegularity.globalMap_smooth h.F (2*Real.pi) (by positivity) (pulseK data cols h)
    data.pulseAmplitude data.pulsePhase r μ hF
    (PulseWindowGlobalBudget.acceleration_smooth _ _ _ hp hw hv) ha hψ hi

/-- The unit-amplitude native circle of this very chart and stage. -/
def chartCircle (data : Recipe M m k) (cols : InitialColumns M N m k) (h : State M N)
    (i : Fin m) (e : OpenPartialHomeomorph M X) (c : X) (r : Scale) : X → Y :=
  let point := fun y : X => e.symm (c+(r:ℝ) • y)
  NativeCircleStage.circlePosition (data.amplitude i ∘ point)
    (nativePhase (data.phase i ∘ (e.symm : X → M)) c r)
    (h.read (cols.measured i) ∘ point) (h.read cols.spare ∘ point) 1

theorem ordinaryStep_chart (data : Recipe M m k) (cols : InitialColumns M N m k)
    (h : State M N) (i : Fin m) (r : Scale) (μ : ℝ) (e : OpenPartialHomeomorph M X) (c : X) :
    (ordinaryStep (n:=n) data cols h i r μ).F ∘ (e.symm : X → M) =
      NativeShapePhysicalization.physicalUpdate (h.F ∘ (e.symm : X → M))
        (chartCircle data cols h i e c r) c r μ := by
  funext z
  change ordinaryMap data cols h i r μ (e.symm z) = _
  rw [ordinaryMap_apply]
  have arg : c + (r:ℝ) • ((r:ℝ)⁻¹ • (z-c)) = z := by
    rw [smul_smul,mul_inv_cancel₀ r.property.ne',one_smul]
    abel
  have arg' : c + ((r:ℝ)*(r:ℝ)⁻¹) • (z-c) = z := by
    rw [mul_inv_cancel₀ r.property.ne',one_smul]
    abel
  simp only [NativeShapePhysicalization.physicalUpdate,chartCircle,NativeCircleStage.circlePosition,
    nativePhase,Function.comp_apply,arg,arg',smul_eq_mul,smul_smul,neg_one_mul,mul_neg] <;> congr 2 <;> ring

theorem ordinaryStep_native (data : Recipe M m k) (cols : InitialColumns M N m k)
    (h : State M N) (i : Fin m) (r : Scale) (μ : ℝ) (e : OpenPartialHomeomorph M X) (c y : X) :
    nativePosition ((ordinaryStep (n:=n) data cols h i r μ).F ∘ (e.symm : X → M)) c r y =
      (nativePosition (h.F ∘ (e.symm : X → M)) c r + μ • chartCircle data cols h i e c r) y -
        μ • chartCircle data cols h i e c r 0 := by
  rw [ordinaryStep_chart data cols h i r μ e c]
  exact NativeShapePhysicalization.recenter_physicalUpdate _ _ c r μ y

theorem pulseStep_chart (data : Recipe M m k) (cols : InitialColumns M N m k)
    (h : State M N) (r : Scale) (μ : ℝ) (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) (hF : ContMDiff 𝓘(ℝ,E n) IY ∞ h.F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) IY h.F x)) (hψ : ContMDiff 𝓘(ℝ,E n) IR ∞ data.pulsePhase) :
    EqOn ((pulseStep (n:=n) data cols h r μ).F ∘ (e.symm : X → M))
      (PulsePhysicalStage.physicalMap (h.F ∘ (e.symm : X → M)) (2*Real.pi)
        (fun z => pulseK data cols h (e.symm z.1,z.2))
        (data.pulseAmplitude ∘ (e.symm : X → M)) (data.pulsePhase ∘ (e.symm : X → M)) r μ) e.target := by
  intro z hz
  have eq := PulseGlobalRegularity.globalMap_in_chart h.F (2*Real.pi) (pulseK data cols h)
    data.pulseAmplitude data.pulsePhase r μ (e.symm z) e he (e.map_target hz)
    ((hF _).mdifferentiableAt (by simp)) ((hψ _).mdifferentiableAt (by simp)) (hi _)
  rw [e.right_inv hz] at eq
  exact eq

theorem pulseStep_native (data : Recipe M m k) (cols : InitialColumns M N m k)
    (h : State M N) (r : Scale) (μ : ℝ) (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) (hF : ContMDiff 𝓘(ℝ,E n) IY ∞ h.F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) IY h.F x)) (hψ : ContMDiff 𝓘(ℝ,E n) IR ∞ data.pulsePhase)
    (c y : X) (hc : c∈e.target) (hy : c+(r:ℝ) • y ∈ e.target) :
    let localPulse := PulsePhysicalStage.localMap (h.F ∘ (e.symm : X → M)) (2*Real.pi)
      (fun z => pulseK data cols h (e.symm z.1,z.2))
      (data.pulseAmplitude ∘ (e.symm : X → M)) (data.pulsePhase ∘ (e.symm : X → M)) c r μ
    nativePosition ((pulseStep (n:=n) data cols h r μ).F ∘ (e.symm : X → M)) c r y = localPulse y-localPulse 0 := by
  intro loc
  have actual := pulseStep_chart data cols h r μ e he hF hi hψ
  have same := PulsePhysicalStage.native_new_center
    (h.F ∘ (e.symm : X → M)) (2*Real.pi) (fun z => pulseK data cols h (e.symm z.1,z.2))
    (data.pulseAmplitude ∘ (e.symm : X → M)) (data.pulsePhase ∘ (e.symm : X → M)) c r μ
  have atY := congrFun same y
  change (r:ℝ)⁻¹ • (_-_) = _
  rw [actual hy,actual hc]
  exact atY

/-- The actual covector and the signed amplitude of the bought ordinary shape row. -/
def ordinaryRow (data : Recipe M m k) (i : Fin m) (x : M) (z w : TangentSpace 𝓘(ℝ,E n) x) : ℝ :=
  data.amplitude i x * mvfderiv 𝓘(ℝ,E n) (data.phase i) x z * mvfderiv 𝓘(ℝ,E n) (data.phase i) x w

def heldModel (data : Recipe M m k) (cols : InitialColumns M N m k) (h : State M N)
    (j : ℕ) (x : M) (z w : TangentSpace 𝓘(ℝ,E n) x) : Y :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j),
    ordinaryRow data i x z w • h.read (cols.measured i) x

theorem heldModel_zero (data : Recipe M m k) (cols : InitialColumns M N m k)
    (h : State M N) (x : M) (z w : TangentSpace 𝓘(ℝ,E n) x) : heldModel data cols h 0 x z w = 0 := by
  simp [heldModel]

/-- At birth the signed radial slot is added on the preceding normal. All
previously bought slots are carried through the actual same polar. -/
theorem heldModel_ordinary_succ (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (h : State M N) (i : Fin m) (r : Scale) (μ : ℝ)
    (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h) (x : M) (z w : TangentSpace 𝓘(ℝ,E n) x) :
    let next := ordinaryStep (n:=n) data cols h i r μ
    let radial := Reference.primitiveCircle ((r:ℝ)⁻¹*data.phase i x)
      (h.read (cols.measured i) x) (h.read cols.spare x)
    heldModel data cols next (i.val+1) x z w = normalTransport (n:=n) h.F next.F x
      (heldModel data cols h i.val x z w + ordinaryRow data i x z w • radial) := by
  intro next radial
  let earlier := Finset.univ.filter (fun j : Fin m => j.val < i.val)
  have fresh : i∉earlier := by simp [earlier]
  have plus : Finset.univ.filter (fun j : Fin m => j.val < i.val+1) = insert i earlier := by
    ext j
    simp only [earlier,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]
    omega
  have carried : (∑ j ∈ earlier, ordinaryRow data j x z w • next.read (cols.measured j) x) =
      normalTransport (n:=n) h.F next.F x (∑ j ∈ earlier, ordinaryRow data j x z w • h.read (cols.measured j) x) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
    have hij : i≠j := by intro eq; subst j; exact (Nat.lt_irrefl _ hji)
    rw [map_smul,ordinary_read_other data cols F h i j hij r μ hcols hold x]
  unfold heldModel
  rw [plus,Finset.sum_insert fresh,carried,ordinary_read_measured data cols F h i r μ hcols hold x,
    map_add,map_smul]
  exact add_comm _ _


def pulseRow (data : Recipe M m k) (x : M) (z w : TangentSpace 𝓘(ℝ,E n) x) : ℝ :=
  data.pulseAmplitude x * mvfderiv 𝓘(ℝ,E n) data.pulsePhase x z * mvfderiv 𝓘(ℝ,E n) data.pulsePhase x w

/-- The held pulse column is the rotated unit; its coefficient retains the
length of the actual acceleration before transport. -/
def pulseHeldModel (data : Recipe M m k) (cols : InitialColumns M N m k)
    (h : State M N) (r : Scale) (μ : ℝ) (x : M) (z w : TangentSpace 𝓘(ℝ,E n) x) : Y :=
  let next := pulseStep (n:=n) data cols h r μ
  heldModel data cols next m x z w +
    (pulseRow data x z w * ‖pulseK data cols h (x,(r:ℝ)⁻¹*data.pulsePhase x)‖) • next.read cols.spare x

theorem pulseHeldModel_eq (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (h : State M N) (r : Scale) (μ : ℝ)
    (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h) (x : M) (z w : TangentSpace 𝓘(ℝ,E n) x) :
    pulseHeldModel data cols h r μ x z w =
      normalTransport (n:=n) h.F (pulseStep (n:=n) data cols h r μ).F x
        (heldModel data cols h m x z w +
          pulseRow data x z w • pulseK data cols h (x,(r:ℝ)⁻¹*data.pulsePhase x)) := by
  let K := pulseK data cols h (x,(r:ℝ)⁻¹*data.pulsePhase x)
  let T := normalTransport (n:=n) h.F (pulseStep (n:=n) data cols h r μ).F x
  have old : heldModel data cols (pulseStep (n:=n) data cols h r μ) m x z w =
      T (heldModel data cols h m x z w) := by
    unfold heldModel
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,pulse_read_measured data cols F h r μ hcols hold j x]
  have radial : (pulseRow data x z w*‖K‖) • pulseUnit data cols h r x = pulseRow data x z w • K := by
    change (pulseRow data x z w*‖K‖) • (‖K‖⁻¹ • K) = _
    by_cases hK : K=0
    · simp [hK]
    · rw [smul_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hK),mul_one]
  change heldModel data cols (pulseStep (n:=n) data cols h r μ) m x z w +
    (pulseRow data x z w * ‖K‖) • (pulseStep (n:=n) data cols h r μ).read cols.spare x =
      T (heldModel data cols h m x z w + pulseRow data x z w • K)
  rw [old,pulse_read_spare data cols F h r μ hcols hold x]
  change T _ + (pulseRow data x z w*‖K‖) • T _ = T (_ + pulseRow data x z w • K)
  rw [← map_smul,radial,map_add]

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set GlobalEmbedding.Paper
open scoped Topology ContDiff InnerProductSpace BigOperators

namespace CriticalEmbedding.Installation.FiniteInstallationFamily

variable {M : Type*} {n N m k : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "Y" => E N

/-- Orthogonality is checked label by label at the original normal fiber.
The scalar row can have either sign. -/
private theorem heldModel_orthogonal (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (h : State M N) (j : ℕ) (x : M) (u w : TangentSpace 𝓘(ℝ,E n) x)
    (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h) (z : Y)
    (hz : z ∈ normalSpace (I:=𝓘(ℝ,E n)) F x)
    (hperp : ∀ i : Fin m, i.val < j → inner ℝ (cols.measured i x) z = 0) :
    inner ℝ (heldModel data cols h j x u w) (h.G x z) = 0 := by
  classical
  unfold heldModel
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro i hi
  rw [real_inner_smul_left,State.read,hold.inner_eq x _ _ (hcols.measured_mem i x) hz,
    hperp i (Finset.mem_filter.mp hi).2,mul_zero]

/-- The held model of the very same preceding map annihilates both next
ordinary columns and every active local weak direction of the spare pulse. -/
theorem heldModel_unused_slots (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (h : State M N) (j : ℕ) (x : M) (u w : TangentSpace 𝓘(ℝ,E n) x)
    (hcols : cols.Valid (n:=n) data F) (hold : Carries (n:=n) F h) :
    (∀ i : Fin m, j ≤ i.val → inner ℝ (heldModel data cols h j x u w) (h.read (cols.measured i) x) = 0) ∧
    inner ℝ (heldModel data cols h j x u w) (h.read cols.spare x) = 0 ∧
    ∀ i : Fin k, data.weight i x ≠ 0 →
      inner ℝ (heldModel data cols h j x u w) (h.read (cols.weak i) x) = 0 := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    apply heldModel_orthogonal data cols F h j x u w hcols hold _ (hcols.measured_mem i x)
    intro l hl
    have hli : l≠i := by
      intro eq
      subst l
      omega
    simpa [hli] using hcols.measured_inner l i x
  · exact heldModel_orthogonal data cols F h j x u w hcols hold _ (hcols.spare_mem x)
      (fun i _ => hcols.measured_spare i x)
  · intro i hi
    exact heldModel_orthogonal data cols F h j x u w hcols hold _ (hcols.weak_mem i x hi)
      (fun l _ => hcols.measured_weak l i x hi)

/-- The current-angle mean vanishes for the acceleration actually used by
globalMap. The material partition and the current pulse angle are independent arguments. -/
theorem pulseK_zero_mean (data : Recipe M m k) (cols : InitialColumns M N m k) (h : State M N)
    (x : M) (partition : ∑ i, data.weight i x = 1) :
    PulsePrimitive.periodMean (2*Real.pi) (fun θ => pulseK data cols h (x,θ)) = 0 :=
  PulseWindowAcceleration.acceleration_mean_zero (h.read cols.spare x) (fun i => data.weight i x)
    (fun i => h.read (cols.weak i) x) partition

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section

open Set GlobalEmbedding.Paper
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Installation.FiniteInstallationFamily

open NativeAccelerationJets

/-- The initial fields are already fixed when the radius is chosen. Their
zero order ceiling, and hence the output price `R + ε`, can have been fixed
before those fields. One radius works for the whole finite chart bank and
every smaller radius, without selecting a second initial graph or columns.
The positive derivative estimate is retained separately for the initial
shape and slow material entrances. Empty chart banks are allowed. -/
theorem exists_initial_material_width {n : ℕ} {«ι» W : Type*} [Finite «ι»]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : ℕ) (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε)
    (K Ω : «ι» → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hΩ : ∀ i, IsOpen (Ω i)) (hKΩ : ∀ i, K i ⊆ Ω i)
    (f : «ι» → E n → W) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Ω i))
    (hval : ∀ i, ∀ x ∈ K i, ‖f i x‖ ≤ R) :
    ∃ rmax > (0 : ℝ), rmax ≤ 1 ∧ ∀ (r : Scale), (r : ℝ) ≤ rmax →
      ∀ i, JetBudget J r (Ω i) (K i) (f i) (R + ε) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x ∈ K i,
          (r : ℝ)^j * ‖iteratedFDeriv ℝ j (f i) x‖ ≤ ε := by
  classical
  letI := Fintype.ofFinite «ι»
  have prices (i : «ι») :=
    GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
      (hK i) (hΩ i) (hKΩ i) (f i) (hf i)
  choose c hc hbound using prices
  let «D» := ∑ i : «ι», ∑ j ∈ Finset.range (J + 1), c i j
  have hrow (i : «ι») : 0 ≤ ∑ j ∈ Finset.range (J + 1), c i j :=
    Finset.sum_nonneg (fun j _ => hc i j)
  have hD : 0 ≤ «D» := Finset.sum_nonneg (fun i _ => hrow i)
  have ceiling (i : «ι») (j : ℕ) (hj : j ≤ J) : c i j ≤ «D» := calc
    _ ≤ ∑ k ∈ Finset.range (J + 1), c i k :=
      Finset.single_le_sum (fun k _ => hc i k)
        (Finset.mem_range.mpr (by omega))
    _ ≤ «D» := Finset.single_le_sum (fun i _ => hrow i) (Finset.mem_univ i)
  have hd : 0 < «D» + 1 := by linarith
  refine ⟨min 1 (ε / («D» + 1)), lt_min zero_lt_one (div_pos hε hd),
    min_le_left _ _, ?_⟩
  intro r hr i
  have hr1 : (r : ℝ) ≤ 1 := hr.trans (min_le_left _ _)
  have small : (r : ℝ) * «D» ≤ ε := calc
    _ ≤ (r : ℝ) * («D» + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) r.property.le
    _ ≤ ε := (le_div_iff₀ hd).mp (hr.trans (min_le_right _ _))
  have positive (j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) (x : E n) (hx : x ∈ K i) :
      (r : ℝ)^j * ‖iteratedFDeriv ℝ j (f i) x‖ ≤ ε := by
    have hp : (r : ℝ)^j ≤ r := by
      simpa only [pow_one] using pow_le_pow_of_le_one r.property.le hr1 hj
    calc
      _ ≤ (r : ℝ) * c i j :=
        mul_le_mul hp (hbound i j x hx) (norm_nonneg _) r.property.le
      _ ≤ (r : ℝ) * «D» := mul_le_mul_of_nonneg_left (ceiling i j hjJ) r.property.le
      _ ≤ ε := small
  refine ⟨⟨(hf i).of_le (by simp), by positivity, ?_⟩, positive⟩
  intro j hj x hx
  by_cases hz : j = 0
  · subst j
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      (hval i x hx).trans (show R ≤ R + ε by linarith)
  · exact (positive j (by omega) hj x hx).trans (by linarith)

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section AdjacentMaterials

open Set Metric Filter GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open NativeAccelerationJets PolarGap
open scoped ContDiff Topology BigOperators
variable {n N : ℕ}
local notation "Xm" => EuclideanSpace ℝ (Fin n)
local notation "Ym" => EuclideanSpace ℝ (Fin N)
local notation "Fm" => Xm →L[ℝ] Ym
local notation "Om" => Ym →L[ℝ] Ym

/-- Composition at a sampled point in physical units; the radius cancels at
each positive order. The outer function only needs to be regular at this input. -/
private theorem material_comp_at {X E V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : ℕ) (r : Scale)
    (g : E → V) (f : X → E) (x : X) (C «D» : ℝ)
    (hg : ContDiffAt ℝ j g (f x)) (hf : ContDiffAt ℝ j f x)
    (hc : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hb : ∀ i, 1 ≤ i → i ≤ j → (r:ℝ)^i * ‖iteratedFDeriv ℝ i f x‖ ≤ «D»^i) :
    (r:ℝ)^j * ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ (j.factorial:ℝ)*C*«D»^j := by
  have inside (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDeriv ℝ i f x‖ ≤ («D»/(r:ℝ))^i := by
    rw [div_pow, le_div_iff₀ (pow_pos r.property _)]
    simpa only [mul_comm] using hb i hi hij
  have h := NativeJointFrameJets.local_comp_bound j g f x C («D»/r) hg hf hc inside
  calc
    _ ≤ (r:ℝ)^j * ((j.factorial:ℝ)*C*(«D»/r)^j) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg r.property.le j)
    _ = _ := by rw [div_pow]; field_simp [r.property.ne'] <;> ring

private theorem material_eval_le : ‖ContinuousLinearMap.id ℝ Om‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  simp

/-- A price for one actual adjacent polar applied to every old normal
material. The frame reserve and the small gap hold throughout the open
buffer. The three derivative prices are required only on the sample. -/
theorem exists_adjacent_normal_material_prices (J : ℕ) (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ C > (0:ℝ), ∀ (r : Scale) (O S : Set Xm), IsOpen O → S ⊆ O →
    ∀ (A A' : Xm → Fm) (X : Xm → Ym),
      ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ A' O → ContDiffOn ℝ ∞ X O →
      (∀ x ∈ O, A x ∈ FirstJetClass.firstJets B a) →
      (∀ x ∈ O, ‖A' x-A x‖ ≤ a/6) → (∀ x ∈ O, X x ∈ firstJetNormal (A x)) →
      WeightedJetBound J r S A R → WeightedJetBound J r S A' R → WeightedJetBound J r S X R →
      let moved := fun x => actualPolarOperator (firstJetNormal (A' x)).starProjection
        (firstJetNormal (A x)).starProjection (X x)
      ContDiffOn ℝ ∞ moved O ∧ WeightedJetBound J r S moved C := by
  classical
  obtain ⟨c,hc,price⟩ := UniformPolar.exists_uniform_transport_jet_bounds
    (E:=Xm) (F:=Ym) B a ha
  let K := ∑ i ∈ Finset.range (J+1), c i
  let «D» := 1+2*R
  let H := (J.factorial:ℝ)*K*«D»^J
  have hK : 0≤K := Finset.sum_nonneg (fun i _ => (hc i).le)
  have hD : 1≤«D» := by dsimp [«D»]; linarith
  have hH : 0≤H := mul_nonneg (mul_nonneg (by positivity) hK) (pow_nonneg (zero_le_one.trans hD) _)
  refine ⟨1+(R+2^J*H*R),by positivity,?_⟩
  intro r O S hO hSO A A' X hA hA' hX cls gap normal bA bA' bX moved
  let F := fun x => (A x, A' x-A x)
  let G : (Fm × Fm) → Om := UniformPolar.transportRemainder
  have hF : ContDiffOn ℝ ∞ F O := hA.prodMk (hA'.sub hA)
  have hG x (hx : x∈O) : ContDiffAt ℝ ∞ G (F x) :=
    UniformPolar.contDiffAt_transportRemainder _ _ a ha (cls x hx).2 (gap x hx)
  have reg : ContDiffOn ℝ ∞ (G ∘ F) O :=
    fun x hx => (hG x hx).comp_contDiffWithinAt x (hF x hx)
  have bF (j : ℕ) (hj : j ≤ J) (x : Xm) (hx : x∈S) :
      (r:ℝ)^j * ‖iteratedFDeriv ℝ j F x‖ ≤ 2*R := by
    have nh := hO.mem_nhds (hSO hx)
    have hj' : (j : ℕ∞ω) ≤ ∞ := by simp
    have ha' := (hA'.contDiffAt nh).of_le hj'
    have ha₀ := (hA.contDiffAt nh).of_le hj'
    have hdiff : ContDiffAt ℝ ∞ (A' - A) x := (hA'.sub hA).contDiffAt nh
    change (r:ℝ)^j * ‖iteratedFDeriv ℝ j (fun y => (A y,(A'-A) y)) x‖ ≤ _
    rw [iteratedFDeriv_prodMk (f := A) (g := A' - A) (hA.contDiffAt nh) hdiff hj',
      ContinuousMultilinearMap.opNorm_prod, mul_max_of_nonneg _ _ (pow_nonneg r.property.le _)]
    refine max_le ((bA.2 j hj x hx).trans (by linarith)) ?_
    rw [iteratedFDeriv_sub_apply ha' ha₀]
    calc
      _ ≤ (r:ℝ)^j * (‖iteratedFDeriv ℝ j A' x‖ + ‖iteratedFDeriv ℝ j A x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg r.property.le j)
      _ ≤ _ := by rw [mul_add]; linarith [bA'.2 j hj x hx, bA.2 j hj x hx]
  have paid : JetBudget J r O S (G ∘ F) H := by
    refine ⟨reg.of_le (by simp), hH, ?_⟩
    intro j hj x hx
    have nh := hO.mem_nhds (hSO hx)
    have inClass : F x ∈ UniformPolar.transportClass B a :=
      ⟨cls x (hSO hx),by simpa only [mem_closedBall,dist_zero_right] using gap x (hSO hx)⟩
    have b := material_comp_at j r G F x K «D»
      ((hG x (hSO hx)).of_le (by simp)) ((hF.contDiffAt nh).of_le (by simp))
      (fun i hi => (price i _ inClass).trans
        (Finset.single_le_sum (fun l _ => (hc l).le)
          (Finset.mem_range.mpr (by omega : i<J+1))))
      (fun i hi hij => (bF i (hij.trans hj) x hx).trans
        ((show 2*R≤«D» by dsimp [«D»]; linarith).trans (le_self_pow₀ hD (by omega))))
    exact b.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hK)
      (pow_le_pow_right₀ hD hj) (pow_nonneg (zero_le_one.trans hD) _)
      (mul_nonneg (by positivity) hK))
  let error := fun x => G (F x) (X x)
  have same : EqOn moved (X+error) O := by
    intro x hx
    have fix := (firstJetNormal (A x)).starProjection_eq_self_iff.mpr (normal x hx)
    let read (U : Fm) : Ym := actualPolarOperator (firstJetNormal U).starProjection
      (firstJetNormal (A x)).starProjection (X x)
    change read (A' x) = X x + (read (A x + (A' x - A x)) - (firstJetNormal (A x)).starProjection (X x))
    have frames : A x + (A' x - A x) = A' x := by abel
    rw [congrArg read frames, fix]
    abel
  have regSum : ContDiffOn ℝ ∞ (X+error) O := hX.add (reg.clm_apply hX)
  have cost := JetBudget.add hO hSO (show JetBudget J r O S X R from ⟨hX.of_le (by simp),bX⟩)
    (JetBudget.bilinear hO hSO (ContinuousLinearMap.id ℝ Om) (material_eval_le (N:=N))
      paid (show JetBudget J r O S X R from ⟨hX.of_le (by simp),bX⟩))
  refine ⟨regSum.congr (fun _ hx => same hx),by positivity,?_⟩
  intro j hj x hx
  rw [((same.eventuallyEq_of_mem (hO.mem_nhds (hSO hx))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact (cost.2.2 j hj x hx).trans (by linarith)

end AdjacentMaterials

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section WorkingMaterialRotation

open Set Filter GlobalEmbedding.Paper NativeAccelerationJets
open scoped ContDiff Topology BigOperators InnerProductSpace
variable {rn rv : ℕ}
local notation "Xᵣ" => EuclideanSpace ℝ (Fin rn)
local notation "Vᵣ" => EuclideanSpace ℝ (Fin rv)

private theorem working_scale_norm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Xᵣ → Y) (x : Xᵣ) (r : Scale) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f (x + (r:ℝ) • y)) 0‖ =
      (r:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖ := by
  have e := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    f x (inv_ne_zero r.property.ne') j 0
  simp only [inv_inv,smul_zero,add_zero] at e
  rw [e,norm_smul,Real.norm_of_nonneg (pow_nonneg r.property.le j)]

private theorem fixed_working_profile (J : ℕ) (ψ : Xᵣ → ℝ) (K O : Set Xᵣ)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hψ : ContDiffOn ℝ ∞ ψ O)
    (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (per : Function.Periodic p (2*Real.pi)) :
    ∃ H > (0:ℝ), ∀ (r : Scale) (hr : (r:ℝ)≤1) (S : Set Xᵣ), S ⊆ K →
      JetBudget J r O S (fun x => p ((r:ℝ)⁻¹ * ψ x)) H := by
  obtain ⟨H,hH,bound⟩ := exists_native_periodic_profile_jet_bound
    ψ hK hO hKO hψ p hp (period:=2*Real.pi) (by positivity) per J
  refine ⟨H,hH,?_⟩
  intro r hr S hSK
  have reg : ContDiffOn ℝ ∞ (fun x => (r:ℝ)⁻¹ * ψ x) O := contDiffOn_const.mul hψ
  refine ⟨(hp.comp_contDiffOn reg).of_le (by simp),hH.le,?_⟩
  intro j hj x hx
  rw [← working_scale_norm (fun z => p ((r:ℝ)⁻¹ * ψ z)) x r j]
  have at_zero : x + (r:ℝ) • (0:Xᵣ) ∈ K := by simpa using hSK hx
  simpa only [zero_add,nativePhase,smul_eq_mul] using bound 0 x r hr 0 at_zero j hj

private theorem working_neg {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {r : Scale} {O S : Set Xᵣ} (hO : IsOpen O) (hSO : S ⊆ O)
    {u : Xᵣ → Y} {H : ℝ} (b : JetBudget J r O S u H) : JetBudget J r O S (-u) H := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using
    JetBudget.const_smul hO hSO (-1) b

/-- The rank-two rotation from the actual ordinary update, at its physical
phase width. Its price precedes the width and all three moving column fields. -/
theorem exists_circle_working_material_prices (J : ℕ) (ψ : Xᵣ → ℝ) (K O : Set Xᵣ)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hψ : ContDiffOn ℝ ∞ ψ O)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > (0:ℝ), ∀ (r : Scale) (_ : (r:ℝ)≤1) (S : Set Xᵣ) (_ : S ⊆ K)
      (e p Z : Xᵣ → Vᵣ), ContDiffOn ℝ ∞ e O → ContDiffOn ℝ ∞ p O → ContDiffOn ℝ ∞ Z O →
      WeightedJetBound J r S e R → WeightedJetBound J r S p R → WeightedJetBound J r S Z R →
      let moved := fun x => circleRotation (e x) (p x) ((r:ℝ)⁻¹ * ψ x) (Z x)
      ContDiffOn ℝ ∞ moved O ∧ WeightedJetBound J r S moved C := by
  obtain ⟨c,hc,bc⟩ := fixed_working_profile J ψ K O hK hO hKO hψ Real.cos Real.contDiff_cos Real.cos_periodic
  obtain ⟨d,hd,bd⟩ := fixed_working_profile J ψ K O hK hO hKO hψ Real.sin Real.contDiff_sin Real.sin_periodic
  let «D» := (2:ℝ)^J
  let A := «D»*c*R + «D»*d*R + R
  let B := «D»*R*R
  refine ⟨1+(R+«D»*B*A+«D»*B*A),by dsimp [«D»,A,B]; positivity,?_⟩
  intro r hr S hSK e p Z he hp hZ be bp bZ moved
  let θ := fun x => (r:ℝ)⁻¹ * ψ x
  have hθ : ContDiffOn ℝ ∞ θ O := contDiffOn_const.mul hψ
  have cs := Real.contDiff_cos.comp_contDiffOn hθ
  have sn := Real.contDiff_sin.comp_contDiffOn hθ
  have hSO := hSK.trans hKO
  have e' : JetBudget J r O S e R := ⟨he.of_le (by simp),be⟩
  have p' : JetBudget J r O S p R := ⟨hp.of_le (by simp),bp⟩
  have z' : JetBudget J r O S Z R := ⟨hZ.of_le (by simp),bZ⟩
  have c' := bc r hr S hSK
  have d' := bd r hr S hSK
  have u := JetBudget.add hO hSO (JetBudget.add hO hSO
    (JetBudget.smul hO hSO c' e') (JetBudget.smul hO hSO d' p')) (working_neg hO hSO e')
  have v := JetBudget.add hO hSO (JetBudget.add hO hSO
    (JetBudget.smul hO hSO (working_neg hO hSO d') e') (JetBudget.smul hO hSO c' p'))
    (working_neg hO hSO p')
  have ez := JetBudget.bilinear hO hSO (innerSL ℝ) (norm_innerSL_le ℝ) e' z'
  have pz := JetBudget.bilinear hO hSO (innerSL ℝ) (norm_innerSL_le ℝ) p' z'
  have out := JetBudget.add hO hSO (JetBudget.add hO hSO z' (JetBudget.smul hO hSO ez u))
    (JetBudget.smul hO hSO pz v)
  have reg : ContDiffOn ℝ ∞ moved O := by
    change ContDiffOn ℝ ∞ (fun x => Z x + inner ℝ (e x) (Z x) •
      (Reference.primitiveCircle (θ x) (e x) (p x)-e x) + inner ℝ (p x) (Z x) •
      (Reference.primitiveTangent (θ x) (e x) (p x)-p x)) O
    exact (hZ.add ((he.inner ℝ hZ).smul (((cs.smul he).add (sn.smul hp)).sub he))).add
      ((hp.inner ℝ hZ).smul (((sn.neg.smul he).add (cs.smul hp)).sub hp))
  refine ⟨reg,?_⟩
  have shifted := out.le (show _ ≤ 1+(R+«D»*B*A+«D»*B*A) by dsimp [A,B,«D»]; ring_nf <;> linarith)
  let turnE := fun y => innerSL ℝ (e y) (Z y) •
    (Real.cos (θ y) • e y + Real.sin (θ y) • p y + -e y)
  let turnP := fun y => innerSL ℝ (p y) (Z y) •
    (-Real.sin (θ y) • e y + Real.cos (θ y) • p y + -p y)
  have same : moved = (Z + turnE) + turnP := by
    funext y
    simp only [moved,turnE,turnP,θ,Pi.add_apply,innerSL_apply_apply,
      circleRotation_apply,Reference.primitiveCircle,Reference.primitiveTangent,sub_eq_add_neg]
  rw [same]
  simpa only [turnE,turnP,θ,Pi.add_apply,Pi.neg_apply] using shifted.2

private theorem working_prod_deriv_le {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Xᵣ → Y} {g : Xᵣ → Z} {x : Xᵣ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (j : ℕ) (P : ℝ) (bf : ‖iteratedFDeriv ℝ j f x‖ ≤ P)
    (bg : ‖iteratedFDeriv ℝ j g x‖ ≤ P) :
    ‖iteratedFDeriv ℝ j (fun z => (f z,g z)) x‖ ≤ P := by
  rw [iteratedFDeriv_prodMk hf hg (by simp : (j:ℕ∞ω)≤∞),ContinuousMultilinearMap.opNorm_prod]
  exact max_le bf bg

/-- The actual spare-window rotation prices every incoming working vector
using the held column, weights and weighted weak columns. The input angle
uses the very same physical width as the output jets. -/
theorem exists_pulse_working_material_prices (J m : ℕ) (ψ : Xᵣ → ℝ) (K O : Set Xᵣ)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hψ : ContDiffOn ℝ ∞ ψ O)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > (0:ℝ), ∀ (r : Scale) (_ : (r:ℝ)≤1) (S : Set Xᵣ) (_ : S ⊆ K)
      (p : Xᵣ → Vᵣ) (w : Fin m → Xᵣ → ℝ) (v : Fin m → Xᵣ → Vᵣ) (Z : Xᵣ → Vᵣ),
      let weights := fun x i => w i x
      let weak := fun x i => w i x • v i x
      let θ := fun x => (r:ℝ)⁻¹ * ψ x
      let rot := fun x => PulseRotation.rotation (p x) (PulseWindowRotation.unitDirection
        (PulseWindowAcceleration.acceleration (p x) (weights x) (fun i => v i x) (θ x)))
      ContDiffOn ℝ ∞ p O → ContDiffOn ℝ ∞ weights O → ContDiffOn ℝ ∞ weak O →
      ContDiffOn ℝ ∞ Z O →
      (∀ x ∈ O, inner ℝ (p x) (p x)=1 ∧ (∀ i, |w i x| ≤ 1) ∧
        (∀ i, w i x ≠ 0 → inner ℝ (p x) (v i x)=0 ∧ inner ℝ (v i x) (v i x)=1)) →
      WeightedJetBound J r S p R → WeightedJetBound J r S weights R →
      WeightedJetBound J r S weak R → WeightedJetBound J r S Z R →
      ContDiffOn ℝ ∞ (fun x => rot x (Z x)) O ∧
        WeightedJetBound J r S (fun x => rot x (Z x)) C := by
  classical
  obtain ⟨P,hP,bψ⟩ := exists_nativePhase_positive_jet_ceiling ψ hK hO hKO hψ J
  let «D» := max P R
  have hD : 1 ≤ «D» := hP.trans (le_max_left _ _)
  obtain ⟨H,hH,price⟩ := PulseRotationBudget.exists_actual_rotation_budget Vᵣ m J «D» hD
  obtain ⟨_,_,_,_,window⟩ := PulseWindowRotation.exists_uniform_window_rotation m
  refine ⟨1+2^J*H*R,by positivity,?_⟩
  intro r hr S hSK p w v Z weights weak θ rot hp hw hv hZ hval bp bw bv bZ
  have hSO := hSK.trans hKO
  have hθ : ContDiffOn ℝ ∞ θ O := contDiffOn_const.mul hψ
  have reg : ContDiffOn ℝ ∞ rot O := by
    intro x hx
    have nh := hO.mem_nhds hx
    obtain ⟨hx₁,hx₂,hx₃⟩ := hval x hx
    have a := window Xᵣ Vᵣ p w v θ x (⊤:ℕ∞) (hp.contDiffAt nh) (hθ.contDiffAt nh)
      (fun i => ((contDiff_apply ℝ (fun _ : Fin m => ℝ) i).comp_contDiffOn hw).contDiffAt nh)
      (fun i => ((contDiff_apply ℝ (fun _ : Fin m => Vᵣ) i).comp_contDiffOn hv).contDiffAt nh)
      hx₁ hx₂ hx₃
    exact a.2.2.1.contDiffWithinAt
  have paid : JetBudget J r O S rot H := by
    refine ⟨reg.of_le (by simp),hH.le,?_⟩
    intro j hj x hx
    let pt := fun y : Xᵣ => x+(r:ℝ) • y
    let Ω := pt ⁻¹' O
    have aff : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul _)
    have hΩ : IsOpen Ω := hO.preimage aff.continuous
    have hz : (0:Xᵣ) ∈ Ω := by simpa [Ω,pt] using hSO hx
    have hit : x+(r:ℝ) • (0:Xᵣ) ∈ K := by simpa using hSK hx
    have mapPt : MapsTo pt Ω O := fun _ h => h
    have h₁ := hp.comp aff.contDiffOn mapPt
    have h₂ := hw.comp aff.contDiffOn mapPt
    have h₃ := hv.comp aff.contDiffOn mapPt
    have h₄ := hθ.comp aff.contDiffOn mapPt
    let raw' := fun y : Xᵣ => (p (pt y),weights (pt y),weak (pt y),θ (pt y))
    have hraw : ContDiffOn ℝ ∞ raw' Ω := h₁.prodMk (h₂.prodMk (h₃.prodMk h₄))
    have positive (i : ℕ) (hi : 1 ≤ i) (hiJ : i ≤ J) :
        ‖iteratedFDeriv ℝ i raw' 0‖ ≤ «D»^i := by
      have hRD : R ≤ «D»^i := (le_max_right _ _).trans (le_self_pow₀ hD (by omega))
      have p₀ : ‖iteratedFDeriv ℝ i (fun y => p (pt y)) 0‖ ≤ «D»^i := by
        exact (working_scale_norm p x r i).le.trans ((bp.2 i hiJ x hx).trans hRD)
      have w₀ : ‖iteratedFDeriv ℝ i (fun y => weights (pt y)) 0‖ ≤ «D»^i := by
        exact (working_scale_norm weights x r i).le.trans ((bw.2 i hiJ x hx).trans hRD)
      have v₀ : ‖iteratedFDeriv ℝ i (fun y => weak (pt y)) 0‖ ≤ «D»^i := by
        exact (working_scale_norm weak x r i).le.trans ((bv.2 i hiJ x hx).trans hRD)
      have θ₀ : ‖iteratedFDeriv ℝ i (fun y => θ (pt y)) 0‖ ≤ «D»^i :=
        (bψ x r hr 0 hit i hi hiJ).trans (pow_le_pow_left₀ (zero_le_one.trans hP) (le_max_left _ _) _)
      have nh := hΩ.mem_nhds hz
      exact working_prod_deriv_le (h₁.contDiffAt nh) ((h₂.prodMk (h₃.prodMk h₄)).contDiffAt nh)
        i _ p₀ (working_prod_deriv_le (h₂.contDiffAt nh) ((h₃.prodMk h₄).contDiffAt nh)
          i _ w₀ (working_prod_deriv_le (h₃.contDiffAt nh) (h₄.contDiffAt nh) i _ v₀ θ₀))
    have b := price Xᵣ Ω hΩ (p ∘ pt) (fun k => w k ∘ pt) (fun k => v k ∘ pt)
      (θ ∘ pt) (hraw.of_le (by simp)) (fun y hy => hval _ (mapPt hy)) 0 hz positive j hj
    exact (working_scale_norm rot x r j).symm.le.trans b
  have bz : JetBudget J r O S Z R := ⟨hZ.of_le (by simp), bZ⟩
  have product := JetBudget.bilinear hO hSO (ContinuousLinearMap.id ℝ (Vᵣ →L[ℝ] Vᵣ))
    (material_eval_le (N:=rv)) paid bz
  exact ⟨reg.clm_apply hZ,(product.le (by linarith)).2⟩

end WorkingMaterialRotation

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section StepMaterialPrices

open Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar PolarGap
open scoped ContDiff Topology BigOperators InnerProductSpace
variable {ns vs : ℕ}
local notation "Xₛ" => EuclideanSpace ℝ (Fin ns)
local notation "Vₛ" => EuclideanSpace ℝ (Fin vs)
local notation "Fₛ" => Xₛ →L[ℝ] Vₛ

private theorem material_at_smaller_width {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {s r : Scale} {S : Set Xₛ} {f : Xₛ → Y} {P Q : ℝ}
    (hsr : (s:ℝ)≤r) (hPQ : P≤Q) (b : WeightedJetBound J r S f P) :
    WeightedJetBound J s S f Q := by
  refine ⟨b.1.trans hPQ,?_⟩
  intro j hj x hx
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le hsr j)
    (norm_nonneg _)).trans ((b.2 j hj x hx).trans hPQ)

private theorem step_material_mem (A A' : Fₛ) (v : Vₛ) {B a : ℝ} (ha : 0<a)
    (cls : A ∈ FirstJetClass.firstJets B a) (gap : ‖A'-A‖≤a/6) :
    actualPolarOperator (firstJetNormal A').starProjection
      (firstJetNormal A).starProjection v ∈ firstJetNormal A' := by
  have hsmall : (1:ℝ)*‖A'-A‖ ≤ a/2 := by linarith
  have hp := normal_projection_gap A (A'-A) a 1 ha zero_le_one cls.2 hsmall
  have add : A+(1:ℝ) • (A'-A)=A' := by rw [one_smul]; abel
  rw [add,one_mul] at hp
  have hclose : ‖(firstJetNormal A').starProjection-(firstJetNormal A).starProjection‖ < 1 := by
    calc
      _ ≤ ‖A'-A‖*(3/a) := hp
      _ ≤ (a/6)*(3/a) := mul_le_mul_of_nonneg_right gap (by positivity)
      _ = 1/2 := by field_simp [ha.ne'] <;> ring
      _ < 1 := by norm_num
  rw [← actualNormalPolarEquiv_operator _ _ hclose]
  exact Subtype.coe_prop _

/-- All materials of an ordinary step are read by the same rotation and
adjacent polar. The common price is selected before either physical width,
the pair of actual frames, or the index family of columns. -/
theorem exists_ordinary_step_material_prices (J : ℕ) (ψ : Xₛ → ℝ) (K O : Set Xₛ)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hψ : ContDiffOn ℝ ∞ ψ O)
    (B a Rold Rnew : ℝ) (ha : 0<a) (hOld : 0≤Rold) (hNew : 0≤Rnew) :
    ∃ C > (0:ℝ), ∀ (s r : Scale) (_ : (s:ℝ)≤r) (_ : (r:ℝ)≤1)
      (S : Set Xₛ) (_ : S ⊆ K) (A A' : Xₛ → Fₛ) (e p : Xₛ → Vₛ),
      ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ A' O →
      (∀ x ∈ O, A x ∈ FirstJetClass.firstJets B a) → (∀ x ∈ O, ‖A' x-A x‖ ≤ a/6) →
      WeightedJetBound J r S A Rold → WeightedJetBound J s S A' Rnew →
      ContDiffOn ℝ ∞ e O → ContDiffOn ℝ ∞ p O →
      WeightedJetBound J r S e Rold → WeightedJetBound J r S p Rold →
      (∀ x ∈ O, e x ∈ firstJetNormal (A x) ∧ p x ∈ firstJetNormal (A x)) →
      ∀ {«ι» : Type*} (X : «ι» → Xₛ → Vₛ),
      (∀ i, ContDiffOn ℝ ∞ (X i) O ∧ WeightedJetBound J r S (X i) Rold ∧
        ∀ x ∈ O, X i x ∈ firstJetNormal (A x)) →
      let moved := fun i x => actualPolarOperator (firstJetNormal (A' x)).starProjection
        (firstJetNormal (A x)).starProjection (circleRotation (e x) (p x) ((s:ℝ)⁻¹*ψ x) (X i x))
      ∀ i, ContDiffOn ℝ ∞ (moved i) O ∧ WeightedJetBound J s S (moved i) C ∧
        ∀ x ∈ O, moved i x ∈ firstJetNormal (A' x) := by
  obtain ⟨H,hH,rotate⟩ := exists_circle_working_material_prices (rn:=ns) (rv:=vs)
    J ψ K O hK hO hKO hψ Rold hOld
  let Q := max Rold (max Rnew H)
  have qold : Rold≤Q := le_max_left _ _
  have qnew : Rnew≤Q := (le_max_left _ _).trans (le_max_right _ _)
  have qrot : H≤Q := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C,hC,polar⟩ := exists_adjacent_normal_material_prices (n:=ns) (N:=vs)
    J B a Q ha (hNew.trans qnew)
  refine ⟨C,hC,?_⟩
  intro s r hsr hr S hSK A A' e p hA hA' cls gap bA bA' he hp be bp normal «ι» X hX moved i
  obtain ⟨hXi,bXi,nXi⟩ := hX i
  let Y := fun x => circleRotation (e x) (p x) ((s:ℝ)⁻¹*ψ x) (X i x)
  obtain ⟨hY,bY⟩ := rotate s (hsr.trans hr) S hSK e p (X i) he hp hXi
    (material_at_smaller_width hsr le_rfl be) (material_at_smaller_width hsr le_rfl bp)
    (material_at_smaller_width hsr le_rfl bXi)
  have nY (x : Xₛ) (hx : x∈O) : Y x ∈ firstJetNormal (A x) :=
    circleRotation_mem _ _ _ _ _ (normal x hx).1 (normal x hx).2 (nXi x hx)
  have paid := polar s O S hO (hSK.trans hKO) A A' Y hA hA' hY cls gap nY
    (material_at_smaller_width hsr qold bA)
    (material_at_smaller_width (le_rfl : (s:ℝ)≤s) qnew bA')
    (material_at_smaller_width (le_rfl : (s:ℝ)≤s) qrot bY)
  exact ⟨paid.1,paid.2,fun x hx => step_material_mem (A x) (A' x) (Y x) ha (cls x hx) (gap x hx)⟩

/-- The pulse uses the same paid operator on every working column. Its
localized weak entries occur through their weighted smooth representatives;
the unweighted normals are read only at nonzero weight. -/
theorem exists_pulse_step_material_prices (J m : ℕ) (ψ : Xₛ → ℝ) (K O : Set Xₛ)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hψ : ContDiffOn ℝ ∞ ψ O)
    (B a Rold Rnew : ℝ) (ha : 0<a) (hOld : 0≤Rold) (hNew : 0≤Rnew) :
    ∃ C > (0:ℝ), ∀ (s r : Scale) (_ : (s:ℝ)≤r) (_ : (r:ℝ)≤1)
      (S : Set Xₛ) (_ : S ⊆ K) (A A' : Xₛ → Fₛ)
      (p : Xₛ → Vₛ) (w : Fin m → Xₛ → ℝ) (v : Fin m → Xₛ → Vₛ),
      let weights := fun x i => w i x
      let weak := fun x i => w i x • v i x
      let u := fun x => PulseWindowRotation.unitDirection (PulseWindowAcceleration.acceleration
        (p x) (weights x) (fun i => v i x) ((s:ℝ)⁻¹*ψ x))
      ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ A' O →
      (∀ x ∈ O, A x ∈ FirstJetClass.firstJets B a) → (∀ x ∈ O, ‖A' x-A x‖ ≤ a/6) →
      WeightedJetBound J r S A Rold → WeightedJetBound J s S A' Rnew →
      ContDiffOn ℝ ∞ p O → ContDiffOn ℝ ∞ weights O → ContDiffOn ℝ ∞ weak O →
      WeightedJetBound J r S p Rold → WeightedJetBound J r S weights Rold →
      WeightedJetBound J r S weak Rold →
      (∀ x ∈ O, inner ℝ (p x) (p x)=1 ∧ (∀ i, |w i x| ≤ 1) ∧
        (∀ i, w i x ≠ 0 → inner ℝ (p x) (v i x)=0 ∧ inner ℝ (v i x) (v i x)=1)) →
      (∀ x ∈ O, p x ∈ firstJetNormal (A x) ∧
        ∀ i, w i x ≠ 0 → v i x ∈ firstJetNormal (A x)) →
      ∀ {«ι» : Type*} (X : «ι» → Xₛ → Vₛ),
      (∀ i, ContDiffOn ℝ ∞ (X i) O ∧ WeightedJetBound J r S (X i) Rold ∧
        ∀ x ∈ O, X i x ∈ firstJetNormal (A x)) →
      let moved := fun i x => actualPolarOperator (firstJetNormal (A' x)).starProjection
        (firstJetNormal (A x)).starProjection (PulseRotation.rotation (p x) (u x) (X i x))
      ∀ i, ContDiffOn ℝ ∞ (moved i) O ∧ WeightedJetBound J s S (moved i) C ∧
        ∀ x ∈ O, moved i x ∈ firstJetNormal (A' x) := by
  obtain ⟨H,hH,rotate⟩ := exists_pulse_working_material_prices (rn:=ns) (rv:=vs)
    J m ψ K O hK hO hKO hψ Rold hOld
  let Q := max Rold (max Rnew H)
  have qold : Rold≤Q := le_max_left _ _
  have qnew : Rnew≤Q := (le_max_left _ _).trans (le_max_right _ _)
  have qrot : H≤Q := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C,hC,polar⟩ := exists_adjacent_normal_material_prices (n:=ns) (N:=vs)
    J B a Q ha (hNew.trans qnew)
  refine ⟨C,hC,?_⟩
  intro s r hsr hr S hSK A A' p w v weights weak u hA hA' cls gap bA bA' hp hw hv
    bp bw bv geom normal «ι» X hX moved i
  obtain ⟨hXi,bXi,nXi⟩ := hX i
  let Y := fun x => PulseRotation.rotation (p x) (u x) (X i x)
  have bsP := material_at_smaller_width hsr (le_rfl : Rold≤Rold) bp
  have bsW := material_at_smaller_width hsr (le_rfl : Rold≤Rold) bw
  have bsV := material_at_smaller_width hsr (le_rfl : Rold≤Rold) bv
  have bsX := material_at_smaller_width hsr (le_rfl : Rold≤Rold) bXi
  obtain ⟨hY,bY⟩ := rotate s (hsr.trans hr) S hSK p w v (X i) hp hw hv hXi geom bsP bsW bsV bsX
  have nY (x : Xₛ) (hx : x∈O) : Y x ∈ firstJetNormal (A x) := by
    let P := firstJetNormal (A x)
    obtain ⟨hnp,hnv⟩ := normal x hx
    have acc := weightedAcceleration_mem P (p x) (weights x) (fun j => v j x)
      ((s:ℝ)⁻¹*ψ x) hnp hnv
    have unit : u x ∈ P := P.smul_mem _ acc
    exact pulseRotation_mem P (p x) (u x) (X i x) hnp unit (nXi x hx)
  have paid := polar s O S hO (hSK.trans hKO) A A' Y hA hA' hY cls gap nY
    (material_at_smaller_width hsr qold bA)
    (material_at_smaller_width (le_rfl : (s:ℝ)≤s) qnew bA')
    (material_at_smaller_width (le_rfl : (s:ℝ)≤s) qrot bY)
  exact ⟨paid.1,paid.2,fun x hx => step_material_mem (A x) (A' x) (Y x) ha (cls x hx) (gap x hx)⟩

end StepMaterialPrices

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section OrdinaryPhysicalInduction

open Set Filter NativeAccelerationJets DonorGramJets NativeCircleStage NativeCircleJets
open NativeShapeJetIdentity NativeShapePhysicalization NativeTangentialLeakageJets PolarGap
open GlobalEmbedding.NormalPolar PulseStageMetricBudget

variable {an av : ℕ}
local notation "Xₐ" => EuclideanSpace ℝ (Fin an)
local notation "Vₐ" => EuclideanSpace ℝ (Fin av)
local notation "Hₐ" => Xₐ →L[ℝ] Xₐ →L[ℝ] Vₐ

/-- The ordinary H6 update in physical coordinates. -/
def ordinaryPhysical (F : Xₐ → Vₐ) (w φ : Xₐ → ℝ) (e p : Xₐ → Vₐ)
    (s : Scale) (μ : ℝ) (x : Xₐ) : Vₐ :=
  F x + (-((s:ℝ)*μ*w x)) • Reference.primitiveCircle ((s:ℝ)⁻¹*φ x) (e x) (p x)

/-- The old fitted array and its radial purchase undergo the identical normal polar. -/
def ordinaryModel (F : Xₐ → Vₐ) (w φ : Xₐ → ℝ) (e p : Xₐ → Vₐ)
    (s : Scale) (μ : ℝ) (model : Xₐ → Hₐ) (x : Xₐ) : Hₐ :=
  let next := ordinaryPhysical F w φ e p s μ
  let T := actualPolarOperator (firstJetNormal (fderiv ℝ next x)).starProjection
    (firstJetNormal (fderiv ℝ F x)).starProjection
  let ξ := fderiv ℝ φ x
  postTensor T (model x + ξ.smulRight (ξ.smulRight
    (w x • Reference.primitiveCircle ((s:ℝ)⁻¹*φ x) (e x) (p x))))

private theorem ordinary_physical_update (F : Xₐ → Vₐ) (w φ : Xₐ → ℝ) (e p : Xₐ → Vₐ)
    (c : Xₐ) (s : Scale) (μ : ℝ) :
    let pt := fun y : Xₐ => c+(s:ℝ) • y
    let Z := circlePosition (w ∘ pt) (nativePhase φ c s) (e ∘ pt) (p ∘ pt) 1
    ordinaryPhysical F w φ e p s μ = physicalUpdate F Z c s μ := by
  intro pt Z
  funext x
  have at_x : pt ((s:ℝ)⁻¹ • (x-c)) = x := by
    simp only [pt,smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
    abel
  simp only [ordinaryPhysical,physicalUpdate,Z,circlePosition,Function.comp_apply,at_x,smul_smul]
  have angle : nativePhase φ c s ((s:ℝ)⁻¹ • (x-c)) = (s:ℝ)⁻¹ * φ x := by
    change (s:ℝ)⁻¹ * φ (pt _) = _
    rw [at_x]
  simp only [angle,neg_one_mul,mul_neg]

private theorem ordinary_pull_budget {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {Ω O : Set Xₐ} {f : Xₐ → Y} {R : ℝ} (c : Xₐ) (s r : Scale)
    (hsr : (s:ℝ) ≤ r) (hmap : MapsTo (fun y : Xₐ => c+(s:ℝ) • y) O Ω)
    (b : JetBudget J r Ω ((fun y : Xₐ => c+(s:ℝ) • y) '' O) f R) :
    JetBudget J nativeScale O O (f ∘ fun y : Xₐ => c+(s:ℝ) • y) R := by
  have affine : ContDiff ℝ J (fun y : Xₐ => c+(s:ℝ) • y) :=
    contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  refine ⟨b.1.comp affine.contDiffOn hmap,b.2.1,?_⟩
  intro j hj y hy
  have eq := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    f c (inv_ne_zero s.property.ne') j y
  simp only [inv_inv] at eq
  change (1:ℝ)^j * ‖iteratedFDeriv ℝ j (fun z => f (c+(s:ℝ) • z)) y‖ ≤ R
  rw [one_pow,one_mul,eq,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le hsr j) (norm_nonneg _)).trans
    (b.2.2 j hj _ ⟨y,hy,rfl⟩)

end OrdinaryPhysicalInduction

section OrdinaryPhysicalEstimates

open scoped ContDiff

open Set Filter NativeAccelerationJets DonorGramJets NativeCircleStage NativeCircleJets
open NativeShapeJetIdentity NativeShapePhysicalization NativeTangentialLeakageJets PolarGap
open GlobalEmbedding.NormalPolar PulseStageMetricBudget

variable {an av : ℕ}
local notation "Xₐ" => EuclideanSpace ℝ (Fin an)
local notation "Vₐ" => EuclideanSpace ℝ (Fin av)
local notation "Hₐ" => Xₐ →L[ℝ] Xₐ →L[ℝ] Vₐ

private theorem ordinary_budget_congr {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {j : ℕ} {s : Scale} {O : Set Xₐ} (hO : IsOpen O) {f g : Xₐ → Y} {B : ℝ}
    (he : EqOn f g O) (b : JetBudget j s O O g B) : JetBudget j s O O f B := by
  refine ⟨b.1.congr (fun x hx => he hx), b.2.1, ?_⟩
  intro k hk y hy
  rw [((he.eventuallyEq_of_mem (hO.mem_nhds hy)).iteratedFDeriv ℝ k).eq_of_nhds]
  exact b.2.2 k hk y hy

private theorem ordinary_physical_budget {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {j : ℕ} {U : Set Xₐ} (c : Xₐ) (s : Scale) (f : Xₐ → Y) (R : ℝ) :
    let pt := fun y : Xₐ => c+(s:ℝ) • y
    let O := pt ⁻¹' U
    JetBudget j nativeScale O O (f ∘ pt) R → JetBudget j s U U f R := by
  intro pt O b
  let invPt := fun x : Xₐ => (s:ℝ)⁻¹ • (x-c)
  have hit (x : Xₐ) : pt (invPt x) = x := by
    simp only [pt,invPt,smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]; abel
  have hinv : ContDiff ℝ j invPt := (contDiff_id.sub contDiff_const).const_smul _
  have hm : MapsTo invPt U O := by intro x hx; change pt (invPt x) ∈ U; rwa [hit]
  have reg := b.1.comp hinv.contDiffOn hm
  refine ⟨reg.congr (fun x _ => by change f x = f (pt (invPt x)); rw [hit]), b.2.1, ?_⟩
  intro k hk x hx
  have bd := b.2.2 k hk (invPt x) (hm hx)
  have eq := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    f c (inv_ne_zero s.property.ne') k (invPt x)
  simp only [inv_inv] at eq
  change (1:ℝ)^k * ‖iteratedFDeriv ℝ k (fun y => f (c+(s:ℝ) • y)) (invPt x)‖ ≤ R at bd
  rw [one_pow,one_mul,eq,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)] at bd
  change (s:ℝ)^k * ‖iteratedFDeriv ℝ k f (pt (invPt x))‖ ≤ R at bd
  rwa [hit] at bd

/-- The same ordinary position pays the new physical shape, the first-jet
inventory at the performed width, and the pointwise perturbation needed
for the next normal polar. The smallness threshold is uniform before the
previous map, stage width and primitive columns are supplied. -/
theorem exists_ordinary_shape_and_raw_budget (J : ℕ) (φ : Xₐ → ℝ) (K Ω : Set Xₐ)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ (U : Set Xₐ), IsOpen U → U ⊆ K →
    ∀ (F : Xₐ → Vₐ) (w : Xₐ → ℝ) (e p : Xₐ → Vₐ) (model : Xₐ → Hₐ)
      (c : Xₐ) (s r : Scale) (L Eold : ℝ),
      let μ := L*(s:ℝ)
      let next := ordinaryPhysical F w φ e p s μ
      let fitted := ordinaryModel F w φ e p s μ model
      (s:ℝ)≤r → (r:ℝ)≤1 → 0<L → μ≤δ →
      ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ w Ω → ContDiffOn ℝ ∞ e Ω → ContDiffOn ℝ ∞ p Ω →
      (∀ x ∈ U, fderiv ℝ F x ∈ FirstJetClass.firstJets B a) →
      WeightedJetBound (J+2) r U (fderiv ℝ F) R →
      WeightedJetBound (J+2) r U w R → WeightedJetBound (J+2) r U e R →
      WeightedJetBound (J+2) r U p R →
      (∀ j ≤ J+1, ∀ x ∈ U, (r:ℝ)^j * ‖iteratedFDeriv ℝ (j+1) φ x‖ ≤ R) →
      JetBudget J r U U model R → JetBudget J r U U (oldError F L model) Eold →
      JetBudget J s U U (oldError next L fitted) (C*(Eold+(s:ℝ)/(r:ℝ)+μ)) ∧
      WeightedJetBound (J+1) s U (fderiv ℝ next) C ∧ ContDiffOn ℝ ∞ next Ω ∧
      ∀ x∈U, ‖fderiv ℝ next x-fderiv ℝ F x‖ < a/6 ∧
        fderiv ℝ next x ∈ FirstJetClass.firstJets (B+a/6) (a/2) := by
  obtain ⟨C₀,hC₀,δ₀,hδ₀,shape⟩ := NativePhysicalShapeJets.exists_physical_shape_jets
    (N:=av) J φ hK hΩ hKΩ hφ a R ha hR
  obtain ⟨H,hH,unit⟩ := NativeCircleProfilePrice.exists_unit_circle_jets
    (N:=av) (J+2) φ hK hΩ hKΩ hφ R hR
  let C := max C₀ (R+H)
  let δ := min δ₀ (min 1 (a/(12*(1+H))))
  refine ⟨C,hC₀.trans_le (le_max_left _ _),δ,lt_min hδ₀ (lt_min zero_lt_one (by positivity)),?_⟩
  intro U hU hUK F w e p model c s r L Eold μ next fitted hsr hr hL hμ hF hw he hp
    hclass bF bw be bp bφ bM bE
  let pt := fun y : Xₐ => c+(s:ℝ) • y
  let O := pt ⁻¹' U
  let Z := circlePosition (w ∘ pt) (nativePhase φ c s) (e ∘ pt) (p ∘ pt) 1
  let P := nativePosition F c s
  let Q := P+μ • Z
  have aff : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul _)
  have hO : IsOpen O := hU.preimage aff.continuous
  have onto : pt '' O = U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact hy
    · intro hx
      have eq : pt ((s:ℝ)⁻¹ • (x-c)) = x := by
        simp only [pt,smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]; abel
      refine ⟨_,?_,eq⟩
      change pt ((s:ℝ)⁻¹ • (x-c)) ∈ U
      rwa [eq]
  have mapsU : MapsTo pt O U := fun _ hy => hy
  have inK : ∀ y∈O, pt y ∈ K := fun _ hy => hUK (mapsU hy)
  have inΩ : ∀ y∈O, pt y ∈ Ω := fun y hy => hKΩ (inK y hy)
  have μpos : 0<μ := mul_pos hL s.property
  have μsmall := (le_min_iff.mp (show μ≤δ from hμ)).2
  have unitWidth : (s:ℝ)≤1 := hsr.trans hr
  have phys (j : ℕ) (hj : j ≤ J+2) (y : Xₐ) (hy : y ∈ O) :
      (r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) F (pt y)‖ ≤ R := by
    simpa only [norm_iteratedFDeriv_fderiv] using bF.2 j hj (pt y) (mapsU hy)
  have bW : WeightedJetBound (J+2) r (pt '' O) w R := by simpa only [onto] using bw
  have bEcol : WeightedJetBound (J+2) r (pt '' O) e R := by simpa only [onto] using be
  have bPcol : WeightedJetBound (J+2) r (pt '' O) p R := by simpa only [onto] using bp
  obtain ⟨rz,bz⟩ := unit c s r unitWidth hsr O hO w e p inK hw he hp bW bEcol bPcol
  have rZ : ContDiffOn ℝ ∞ Z O := rz
  have rP : ContDiffOn ℝ ∞ P O :=
    ((hF.comp aff.contDiffOn inΩ).sub contDiffOn_const).const_smul _
  have rAngle : ContDiffOn ℝ ∞ (fun x => (s:ℝ)⁻¹*φ x) Ω := contDiffOn_const.mul hφ
  have rn : ContDiffOn ℝ ∞ next Ω := hF.add
    (((contDiffOn_const (c := (s:ℝ)*μ)).mul hw).neg.smul ((rAngle.cos.smul he).add (rAngle.sin.smul hp)))
  have hpjet (y : Xₐ) (hy : y∈O) : fderiv ℝ P y = fderiv ℝ F (pt y) :=
    Convergence.Smoothing.nativePosition_fderiv F c s y
      ((hF.contDiffAt (hΩ.mem_nhds (inΩ y hy))).differentiableAt (by simp))
  have nextEq : next = physicalUpdate F Z c s μ := ordinary_physical_update F w φ e p c s μ
  have njet (y : Xₐ) (hy : y∈O) := native_shape_germ next F Z c s μ y (Filter.Eventually.of_forall (fun x => congrFun nextEq x))
  have nextFirst (y : Xₐ) (hy : y∈O) : fderiv ℝ next (pt y) = fderiv ℝ Q y :=
    (Convergence.Smoothing.nativePosition_fderiv next c s y
      ((rn.contDiffAt (hΩ.mem_nhds (inΩ y hy))).differentiableAt (by simp))).symm.trans (njet y hy).1
  have addFirst (y : Xₐ) (hy : y∈O) :
      fderiv ℝ next (pt y) = fderiv ℝ F (pt y)+μ • fderiv ℝ Z y := by
    have dz := (rZ.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    have dp := (rP.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    rw [nextFirst y hy]
    change fderiv ℝ (P+μ • Z) y = _
    rw [fderiv_add dp (dz.const_smul μ),fderiv_const_smul dz,hpjet y hy]
  have bDn : JetBudget (J+1) nativeScale O O (fderiv ℝ Z) H := by
    refine ⟨(rZ.fderiv_of_isOpen hO (m:=∞) (by simp)).of_le (by simp),hH.le,?_⟩
    intro k hk y hy
    simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_fderiv] using
      bz.2 (k+1) (by omega) y hy
  have bOld : JetBudget (J+1) nativeScale O O (fderiv ℝ F ∘ pt) R := by
    apply ordinary_pull_budget c s r hsr mapsU
    refine ⟨((hF.fderiv_of_isOpen hΩ (m:=∞) (by simp)).mono (hUK.trans hKΩ)).of_le (by simp),hR,?_⟩
    rw [onto]
    exact fun j hj x hx => bF.2 j (by omega) x hx
  have bnew := JetBudget.add hO Subset.rfl bOld (JetBudget.const_smul hO Subset.rfl μ bDn)
  have raw : WeightedJetBound (J+1) s U (fderiv ℝ next) C := by
    refine (ordinary_physical_budget (U:=U) c s (fderiv ℝ next) C ?_).2
    apply ordinary_budget_congr hO addFirst
    apply bnew.le
    rw [abs_of_pos μpos]
    exact (add_le_add_right (mul_le_of_le_one_left hH.le (le_min_iff.mp μsmall).1) R).trans
      (le_max_right _ _)
  have gap (x : Xₐ) (hx : x∈U) : ‖fderiv ℝ next x-fderiv ℝ F x‖ < a/6 := by
    rw [←onto] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have dy : ‖fderiv ℝ Z y‖ ≤ H := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using bDn.2.2 0 (Nat.zero_le _) y hy
    have mul := (le_div_iff₀ (show (0:ℝ)<12*(1+H) by positivity)).mp (le_min_iff.mp μsmall).2
    rw [addFirst y hy,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg μpos.le]
    exact (mul_le_mul_of_nonneg_left dy μpos.le).trans_lt (by nlinarith [mul_pos μpos hH])
  let Mn := model ∘ pt
  let row := Mn + radialPurchase (w ∘ pt) (nativePhase φ c s) (e ∘ pt) (p ∘ pt)
  have bModel : JetBudget J nativeScale O O Mn R :=
    ordinary_pull_budget c s r hsr mapsU (by
      change JetBudget J r U (pt '' O) model R
      rwa [onto])
  have bError := ordinary_pull_budget (f:=oldError F L model) (O:=O) c s r hsr mapsU
    (by
      change JetBudget J r U (pt '' O) (oldError F L model) Eold
      rwa [onto])
  have bOldError : JetBudget J nativeScale O O (oldRowError F c s L Mn) Eold := by
    apply ordinary_budget_congr hO _ bError
    intro y hy
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have measured := shape L hL c s r unitWidth hsr (le_min_iff.mp hμ).1 O hO
    F w e p Mn Eold inK hF hw he hp (fun y hy z => (hclass _ (mapsU hy)).2 z)
    phys bW bEcol bPcol (fun j hj y hy => bφ j hj _ (mapsU hy)) bModel bOldError
  have ratio : μ⁻¹*(s:ℝ) = L⁻¹ := by
    dsimp only [μ]
    field_simp [hL.ne',s.property.ne'] <;> ring
  have forms : EqOn (oldError next L fitted ∘ pt) (shapeError F Z c s L row) O := by
    intro y hy
    have angle := fderiv_nativePhase φ c s y
      ((hφ.contDiffAt (hΩ.mem_nhds (inΩ y hy))).differentiableAt (by simp))
    have read2 (v z : Xₐ) : fderiv ℝ (fderiv ℝ Q) y v z =
          (s:ℝ) • fderiv ℝ (fderiv ℝ next) (pt y) v z := by
      rw [←(njet y hy).2]
      exact native_hessian_apply next c s y v z ((rn.contDiffAt (hΩ.mem_nhds (inΩ y hy))).of_le (by simp))
    let physicalRow : Hₐ := model (pt y)+(fderiv ℝ φ (pt y)).smulRight
      ((fderiv ℝ φ (pt y)).smulRight (w (pt y) • Reference.primitiveCircle
        ((s:ℝ)⁻¹*φ (pt y)) (e (pt y)) (p (pt y))))
    have idRow : row y = physicalRow := by
      change model (pt y) + (fderiv ℝ (nativePhase φ c s) y).smulRight
        ((fderiv ℝ (nativePhase φ c s) y).smulRight (w (pt y) • Reference.primitiveCircle
          (nativePhase φ c s y) (e (pt y)) (p (pt y)))) = physicalRow
      rw [angle] <;> rfl
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro z
    let Np := (firstJetNormal (fderiv ℝ next (pt y))).starProjection
    let Po := (firstJetNormal (fderiv ℝ F (pt y))).starProjection
    change L⁻¹ • Np (fderiv ℝ (fderiv ℝ next) (pt y) v z) -
        actualPolarOperator Np Po (physicalRow v z) =
      μ⁻¹ • (firstJetNormal (fderiv ℝ Q y)).starProjection (fderiv ℝ (fderiv ℝ Q) y v z) -
        actualPolarOperator (firstJetNormal (fderiv ℝ Q y)).starProjection
          (firstJetNormal (fderiv ℝ P y)).starProjection (row y v z)
    rw [←nextFirst y hy,hpjet y hy,read2 v z,map_smul,smul_smul,ratio,idRow]
  have price : JetBudget J nativeScale O O (oldError next L fitted ∘ pt)
      (C*(Eold+(s:ℝ)/(r:ℝ)+μ)) := by
    apply ordinary_budget_congr hO forms
    apply measured.le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (add_nonneg bE.2.1 (div_nonneg s.property.le r.property.le)) μpos.le)
  refine ⟨ordinary_physical_budget c s _ _ price,raw,rn,?_⟩
  intro x hx
  have hg := gap x hx
  have small : ‖fderiv ℝ F x - fderiv ℝ next x‖ ≤ a/6 := by
    rw [norm_sub_rev]; exact hg.le
  have new := FirstJetClass.mem_firstJets_of_perturbation (hclass x hx) small
  exact ⟨hg,new.1,fun z => (mul_le_mul_of_nonneg_right (show a/2 ≤ a-a/6 by linarith)
    (norm_nonneg z)).trans (new.2 z)⟩

end OrdinaryPhysicalEstimates

section OrdinaryPhysicalMetric

open scoped ContDiff

open Set Filter NativeAccelerationJets DonorGramJets NativeCircleStage NativeCircleJets NativeCircleRowJets
open NativeShapeJetIdentity NativeShapePhysicalization NativeTangentialLeakageJets PolarGap NativeCircleTensor
open PulseStageMetricBudget

variable {mn mv : ℕ}
local notation "Xₒ" => EuclideanSpace ℝ (Fin mn)
local notation "Vₒ" => EuclideanSpace ℝ (Fin mv)
local notation "Hₒ" => Xₒ →L[ℝ] Xₒ →L[ℝ] Vₒ
local notation "Gₒ" => Xₒ →L[ℝ] Xₒ →L[ℝ] ℝ

private local instance metricColumnNorm : NormedAddCommGroup (Xₒ →L[ℝ] Vₒ) := inferInstance
private local instance metricColumnSpace : NormedSpace ℝ (Xₒ →L[ℝ] Vₒ) := inferInstance
private local instance metricArrayNorm : NormedAddCommGroup Hₒ := ContinuousLinearMap.toNormedAddCommGroup
private local instance metricArraySpace : NormedSpace ℝ Hₒ := inferInstance

/-- The actual ordinary debit before multiplication by the stage slope squared. -/
def ordinaryDebit (w φ : Xₒ → ℝ) (x : Xₒ) : Gₒ :=
  (w x)^2 • (fderiv ℝ φ x).smulRight (fderiv ℝ φ x)

private theorem unit_array_read {J : ℕ} {O : Set Xₒ} (hO : IsOpen O) {f : Xₒ → Hₒ} {Eold : ℝ}
    (hf : JetBudget J nativeScale O O f Eold) (v z : Xₒ) (hv : ‖v‖≤1) (hz : ‖z‖≤1) :
    JetBudget J nativeScale O O (fun y => f y v z) Eold := by
  let ev : Hₒ →L[ℝ] Vₒ := (ContinuousLinearMap.apply ℝ Vₒ z).comp
    (ContinuousLinearMap.apply ℝ (Xₒ →L[ℝ] Vₒ) v)
  have hn : ‖ev‖ ≤ 1 := by
    apply ev.opNorm_le_bound zero_le_one
    intro T
    change ‖T v z‖ ≤ 1*‖T‖
    rw [one_mul]
    exact ((T v).le_opNorm z).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans
      ((T.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)))
  change JetBudget J nativeScale O O (ev ∘ f) Eold
  refine ⟨ev.contDiff.comp_contDiffOn hf.1,hf.2.1,?_⟩
  intro j hj y hy
  have hj' : (j:ℕ∞ω) ≤ J := by exact_mod_cast hj
  have read := ev.norm_iteratedFDeriv_comp_left (hf.1.contDiffAt (hO.mem_nhds hy)) hj'
  exact (mul_le_mul_of_nonneg_left (read.trans (mul_le_of_le_one_left (norm_nonneg _) hn))
    (pow_nonneg nativeScale.property.le _)).trans (hf.2.2 j hj y hy)

/-- True ordinary metric error from the old full shape error. In particular
the two unused scalar row errors are proved here from their annihilation of
the same fitted array, rather than supplied by a separate stage certificate. -/
theorem exists_ordinary_metric_budget (J : ℕ) (φ : Xₒ → ℝ) (K Ω : Set Xₒ)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K⊆Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (R : ℝ) (hR : 0≤R) :
    ∃ C > (0:ℝ), ∀ (U : Set Xₒ), IsOpen U → U⊆K →
    ∀ (F : Xₒ → Vₒ) (w : Xₒ → ℝ) (e p : Xₒ → Vₒ) (model : Xₒ → Hₒ)
      (c : Xₒ) (s r : Scale) (L Eold : ℝ),
      let μ := L*(s:ℝ)
      let next := ordinaryPhysical F w φ e p s μ
      (s:ℝ)≤r → (r:ℝ)≤1 → 0<L →
      ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ w Ω → ContDiffOn ℝ ∞ e Ω → ContDiffOn ℝ ∞ p Ω →
      WeightedJetBound (J+1) r U w R → WeightedJetBound (J+1) r U e R →
      WeightedJetBound (J+1) r U p R →
      (∀ x∈U, e x∈firstJetNormal (fderiv ℝ F x) ∧ p x∈firstJetNormal (fderiv ℝ F x)) →
      (∀ x∈U, inner ℝ (e x) (e x)=1 ∧ inner ℝ (p x) (p x)=1 ∧ inner ℝ (e x) (p x)=0) →
      (∀ x∈U, ∀ v z, inner ℝ (model x v z) (e x)=0 ∧ inner ℝ (model x v z) (p x)=0) →
      JetBudget J r U U (oldError F L model) Eold →
      JetBudget J s U U (fun x => (μ^2)⁻¹ • (nativeChartGramForm (fderiv ℝ next x) -
        nativeChartGramForm (fderiv ℝ F x)) - ordinaryDebit w φ x) (C*(Eold+(s:ℝ)/(r:ℝ)+μ)) := by
  obtain ⟨K₀,hK₀,use⟩ := NativePhysicalCircleJets.exists_uniform_physical_circle_jet_bound
    (N:=mv) J φ hK hΩ hKΩ hφ R hR
  let H := (2:ℝ)^J*R
  have hH : 0≤H := mul_nonneg (by positivity) hR
  refine ⟨K₀*(1+H),mul_pos hK₀ (by linarith),?_⟩
  intro U hU hUK F w e p model c s r L Eold μ next hsr hr hL hF hw he hp
    bw be bp normal orth unused bOld
  let pt := fun y : Xₒ => c+(s:ℝ) • y
  let O := pt ⁻¹' U
  let P := nativePosition F c s
  let θ := nativePhase φ c s
  let Z := circlePosition (w ∘ pt) θ (e ∘ pt) (p ∘ pt) 1
  have affine : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul _)
  have hO : IsOpen O := hU.preimage affine.continuous
  have onto : pt '' O = U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact hy
    · intro hx
      have eq : pt ((s:ℝ)⁻¹ • (x-c)) = x := by
        simp only [pt,smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]; abel
      refine ⟨_,?_,eq⟩
      change pt ((s:ℝ)⁻¹ • (x-c)) ∈ U
      rwa [eq]
  have mapsU : MapsTo pt O U := fun _ hy => hy
  have inK (y : Xₒ) (hy : y∈O) := hUK (mapsU hy)
  have inΩ (y : Xₒ) (hy : y∈O) := hKΩ (inK y hy)
  have rP : ContDiffOn ℝ ∞ P O := ((hF.comp affine.contDiffOn inΩ).sub contDiffOn_const).const_smul _
  have first (y : Xₒ) (hy : y∈O) : fderiv ℝ P y = fderiv ℝ F (pt y) :=
    Convergence.Smoothing.nativePosition_fderiv F c s y
      ((hF.contDiffAt (hΩ.mem_nhds (inΩ y hy))).differentiableAt (by simp))
  have old := ordinary_pull_budget (f:=oldError F L model) (O:=O) c s r hsr mapsU
    (by
      change JetBudget J r U (pt '' O) (oldError F L model) Eold
      rwa [onto])
  have hμ : 0<μ := mul_pos hL s.property
  have row (u : Xₒ → Vₒ) (hu : ContDiffOn ℝ ∞ u Ω) (bu : WeightedJetBound (J+1) r U u R)
      (hu0 : ∀ x∈U, ∀ v z, inner ℝ (model x v z) (u x)=0)
      (v z : Xₒ) (hv : ‖v‖≤1) (hz : ‖z‖≤1) :
      WeightedJetBound J nativeScale O (pairedRow P (u ∘ pt) v z) (|μ| * (H*Eold)) := by
    have field : JetBudget J nativeScale O O (u ∘ pt) R := by
      apply ordinary_pull_budget c s r hsr mapsU
      refine ⟨(hu.mono (hUK.trans hKΩ)).of_le (by simp),bu.1,?_⟩
      rw [onto]
      exact fun j hj x hx => bu.2 j (by omega) x hx
    have pair := JetBudget.bilinear hO Subset.rfl (innerSL ℝ) (norm_innerSL_le ℝ)
      (unit_array_read hO old v z hv hz) field
    have scaled := JetBudget.const_smul hO Subset.rfl μ pair
    have eq : EqOn (pairedRow P (u ∘ pt) v z)
        (μ • (fun y => inner ℝ ((oldError F L model (pt y)) v z) (u (pt y)))) O := by
      intro y hy
      have second := native_hessian_apply F c s y v z ((hF.contDiffAt (hΩ.mem_nhds (inΩ y hy))).of_le (by simp))
      let projOld : Vₒ →L[ℝ] Vₒ := (firstJetNormal (fderiv ℝ F (pt y))).starProjection
      change inner ℝ (oldProjected P y v z) (u (pt y)) =
        μ*(inner ℝ (L⁻¹ • projOld (fderiv ℝ (fderiv ℝ F) (pt y) v z)-model (pt y) v z) (u (pt y)))
      have pr : oldProjected P y v z = (s:ℝ) • projOld (fderiv ℝ (fderiv ℝ F) (pt y) v z) := by
        change (firstJetNormal (fderiv ℝ P y)).starProjection
          (fderiv ℝ (fderiv ℝ (nativePosition F c s)) y v z) = _
        rw [first y hy,second,map_smul]
      rw [pr,inner_sub_left,hu0 _ (mapsU hy),sub_zero,real_inner_smul_left,real_inner_smul_left]
      dsimp only [μ]
      field_simp [hL.ne'] <;> ring
    have bounded := ordinary_budget_congr hO eq scaled
    dsimp only [H]
    convert bounded.2 using 1 <;> ring
  have paid := use μ (H*Eold) (mul_nonneg hH bOld.2.1) c s r (hsr.trans hr) hsr O O hO
    Subset.rfl P w e p inK (rP.of_le (by simp)) (hw.of_le (by simp)) (he.of_le (by simp))
    (hp.of_le (by simp)) (by change WeightedJetBound (J+1) r (pt '' O) w R; rwa [onto])
    (by change WeightedJetBound (J+1) r (pt '' O) e R; rwa [onto])
    (by change WeightedJetBound (J+1) r (pt '' O) p R; rwa [onto])
    (fun y hy => by rw [first y hy]; exact normal _ (mapsU hy))
    (fun y hy => orth _ (mapsU hy)) (fun v z hv hz =>
      ⟨row e he be (fun x hx v z => (unused x hx v z).1) v z hv hz,
        row p hp bp (fun x hx v z => (unused x hx v z).2) v z hv hz⟩)
  let cost := K₀*(H*Eold+(s:ℝ)/(r:ℝ))
  have tensor : JetBudget J nativeScale O O (metricError P (w ∘ pt) θ (e ∘ pt) (p ∘ pt) μ)
      (μ^2*cost) := by
    refine ⟨paid.1,?_⟩
    dsimp only [cost]
    convert paid.2 using 1 <;> ring
  have nextEq : next = physicalUpdate F Z c s μ := ordinary_physical_update F w φ e p c s μ
  have regθ : ContDiffOn ℝ ∞ (fun x => (s:ℝ)⁻¹*φ x) Ω := contDiffOn_const.mul hφ
  have rn : ContDiffOn ℝ ∞ next Ω := hF.add
    (((contDiffOn_const (c := (s:ℝ)*μ)).mul hw).neg.smul ((regθ.cos.smul he).add (regθ.sin.smul hp)))
  have amp : μ • Z = circlePosition (w ∘ pt) θ (e ∘ pt) (p ∘ pt) μ := by
    funext x
    simp only [Z,Pi.smul_apply,circlePosition,smul_smul]
    congr 1 <;> ring
  have nonsing := pow_ne_zero 2 hμ.ne'
  apply ordinary_physical_budget c s
  apply ordinary_budget_congr hO
    (g := (μ^2)⁻¹ • metricError P (w ∘ pt) θ (e ∘ pt) (p ∘ pt) μ)
  · intro y hy
    have G := (NativeShapePhysicalization.native_shape_germ next F Z c s μ y
      (Filter.Eventually.of_forall (fun x => congrFun nextEq x))).1
    rw [amp] at G
    have dnew := Convergence.Smoothing.nativePosition_fderiv next c s y
      ((rn.contDiffAt (hΩ.mem_nhds (inΩ y hy))).differentiableAt (by simp))
    rw [dnew] at G
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro z
    change (μ^2)⁻¹ * (_-_) - (w (pt y))^2*(fderiv ℝ φ (pt y) v * fderiv ℝ φ (pt y) z) =
      (μ^2)⁻¹ * metricError P (w ∘ pt) θ (e ∘ pt) (p ∘ pt) μ y v z
    rw [NativePhysicalCircleJets.physical_metricError_apply P w φ e p c s μ y v z
      ((hφ.contDiffAt (hΩ.mem_nhds (inΩ y hy))).differentiableAt (by simp))]
    change (μ^2)⁻¹ * (inner ℝ (fderiv ℝ next (pt y) v) (fderiv ℝ next (pt y) z) -
      inner ℝ (fderiv ℝ F (pt y) v) (fderiv ℝ F (pt y) z)) - _ = _
    rw [G,←first y hy]
    have readGram (f : Xₒ → Vₒ) : NormalStrain.coordinateGram f y v z =
        inner ℝ (fderiv ℝ f y v) (fderiv ℝ f y z) := by
      rw [NormalStrain.coordinateGram, GlobalEmbedding.Paper.inducedMetric_apply, mfderiv_eq_fderiv]
      rfl
    simp only [readGram]
    let newJet := fderiv ℝ (P + circlePosition (w ∘ pt) θ (e ∘ pt) (p ∘ pt) μ) y
    let newGram := inner ℝ (newJet v) (newJet z)
    let oldGram := inner ℝ (fderiv ℝ P y v) (fderiv ℝ P y z)
    let a₂ := (w (pt y))^2
    let dv := fderiv ℝ φ (pt y) v
    let dz := fderiv ℝ φ (pt y) z
    change (μ^2)⁻¹*(newGram-oldGram) - a₂*(dv*dz) =
      (μ^2)⁻¹*((newGram-oldGram) - μ^2*a₂*dv*dz)
    field_simp [nonsing] <;> ring
  · apply (JetBudget.const_smul hO Subset.rfl ((μ^2)⁻¹) tensor).le
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos hμ)),←mul_assoc,inv_mul_cancel₀ nonsing,one_mul]
    have ht : 0≤(s:ℝ)/(r:ℝ) := div_nonneg s.property.le r.property.le
    dsimp only [cost]
    have bound : H*Eold+(s:ℝ)/(r:ℝ) ≤ (1+H)*(Eold+(s:ℝ)/(r:ℝ)+μ) := by
      nlinarith [bOld.2.1,mul_nonneg hH ht,mul_nonneg hH hμ.le]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left bound hK₀.le

end OrdinaryPhysicalMetric

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set GlobalEmbedding.Paper
open scoped ContDiff BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing

variable {M : Type*} {n N m k : ℕ}
local notation "X" => E n
local notation "Y" => E N
local notation "IY" => 𝓘(ℝ,E N)
local notation "IR" => 𝓘(ℝ,ℝ)
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The global slow debit of one ordinary step, on the original tangent bundle. -/
def stageOrdinaryDebit (data : Recipe M m k) (i : Fin m) (u : ℝ) :
    Phase1.CovariantTwoTensorField n M := fun x =>
  (u^2 * (data.amplitude i x)^2) • SlowDebit.phaseSquare (n:=n) (data.phase i) x

/-- Angular energy uses the acceleration built from the actual incoming
state, including its spare and all active weak columns. -/
def stagePulseDebit (data : Recipe M m k) (cols : InitialColumns M N m k)
    (h : State M N) (u : ℝ) : Phase1.CovariantTwoTensorField n M := fun x =>
  (u^2 * ((data.pulseAmplitude x)^2 * PulseCompanion.energy (2*Real.pi)
    (fun θ => pulseK data cols h (x,θ)))) • SlowDebit.phaseSquare (n:=n) data.pulsePhase x

/-- The maps and slopes for the natural-number-indexed actual history. -/
def historyMap (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ)
    (j : ℕ) : M → Y := (realize (n:=n) data cols F r μ rp up j).F

def historySlope (μ : Fin m → ℝ) (up : ℝ) (j : ℕ) : ℝ :=
  if hj : j<m then μ ⟨j,hj⟩ else if j=m then up else 0

def historyDebit (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ)
    (j : ℕ) : Phase1.CovariantTwoTensorField n M :=
  if hj : j<m then stageOrdinaryDebit (n:=n) data ⟨j,hj⟩ (μ ⟨j,hj⟩)
  else if j=m then stagePulseDebit (n:=n) data cols (realize (n:=n) data cols F r μ rp up m) up
  else 0

theorem history_ordinary (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ) (i : Fin m) :
    historyMap (n:=n) data cols F r μ rp up (i.val+1) =
        ordinaryMap data cols (realize (n:=n) data cols F r μ rp up i.val) i (r i) (μ i) ∧
      historySlope μ up i.val = μ i ∧
      historyDebit (n:=n) data cols F r μ rp up i.val = stageOrdinaryDebit (n:=n) data i (μ i) := by
  refine ⟨congrArg State.F (realize_ordinary (n:=n) data cols F r μ rp up i),?_,?_⟩ <;>
    simp only [historySlope,historyDebit,dif_pos i.isLt]

theorem history_pulse (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ) :
    let h := realize (n:=n) data cols F r μ rp up m
    historyMap (n:=n) data cols F r μ rp up (m+1) =
        PulseGlobalRegularity.globalMap (n:=n) h.F (2*Real.pi) (pulseK data cols h)
          data.pulseAmplitude data.pulsePhase rp up ∧
      historySlope μ up m = up ∧
      historyDebit (n:=n) data cols F r μ rp up m = stagePulseDebit (n:=n) data cols h up := by
  intro h
  refine ⟨congrArg State.F (realize_pulse (n:=n) data cols F r μ rp up),?_,?_⟩ <;>
    simp [historySlope,historyDebit,h]

theorem history_after_pulse (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ)
    {j : ℕ} (hj : m<j) :
    historyMap (n:=n) data cols F r μ rp up (j+1) = historyMap (n:=n) data cols F r μ rp up j ∧
      historySlope μ up j = 0 ∧ historyDebit (n:=n) data cols F r μ rp up j = 0 := by
  have hs : ¬j+1≤m := by omega
  refine ⟨?_,?_,?_⟩
  · simp only [historyMap,realize,if_neg hs,if_neg (Nat.not_le_of_gt hj)]
  · simp only [historySlope,dif_neg (Nat.not_lt_of_ge hj.le),if_neg hj.ne']
  · simp only [historyDebit,dif_neg (Nat.not_lt_of_ge hj.le),if_neg hj.ne']

/-- Both tangent slots of a phase square use the actual inverse chart differential. -/
theorem chartPhase_apply (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ,E n) IR ∞ φ) (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) (z : X) (hz : z∈e.target) (v : X) :
    mvfderiv 𝓘(ℝ,E n) φ (e.symm z) (inverseChartTangent e z v) =
      fderiv ℝ (φ ∘ (e.symm : X → M)) z v := by
  have d := mvfderiv_comp_apply z ((hφ _).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas he hz).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm v)
  rw [mvfderiv_eq_fderiv] at d
  exact d.symm

theorem historyDebit_ordinary_chart (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ) (i : Fin m)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (z : X) (hz : z∈e.target) (hφ : ContMDiff 𝓘(ℝ,E n) IR ∞ (data.phase i)) (v w : X) :
    chartTensorField e (fun x => (historyDebit (n:=n) data cols F r μ rp up i.val x).toLinearMap₁₂)
        z v w = (μ i)^2 * ordinaryDebit (data.amplitude i ∘ (e.symm : X → M))
          (data.phase i ∘ (e.symm : X → M)) z v w := by
  rw [(history_ordinary (n:=n) data cols F r μ rp up i).2.2]
  change ((μ i)^2 * (data.amplitude i (e.symm z))^2) *
      (mvfderiv 𝓘(ℝ,E n) (data.phase i) (e.symm z) (inverseChartTangent e z v) *
       mvfderiv 𝓘(ℝ,E n) (data.phase i) (e.symm z) (inverseChartTangent e z w)) =
    (μ i)^2 * ((data.amplitude i (e.symm z))^2 *
      (fderiv ℝ (data.phase i ∘ (e.symm : X → M)) z v *
       fderiv ℝ (data.phase i ∘ (e.symm : X → M)) z w))
  rw [chartPhase_apply _ hφ e he z hz v,chartPhase_apply _ hφ e he z hz w,mul_assoc]

theorem historyDebit_pulse_chart (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (z : X) (hz : z∈e.target) (hψ : ContMDiff 𝓘(ℝ,E n) IR ∞ data.pulsePhase) (v w : X) :
    let h := realize (n:=n) data cols F r μ rp up m
    let kphys := fun q : X × ℝ => pulseK data cols h (e.symm q.1,q.2)
    chartTensorField e (fun x => (historyDebit (n:=n) data cols F r μ rp up m x).toLinearMap₁₂)
        z v w = up^2 * PulseStageMetricBudget.debit kphys
          (data.pulseAmplitude ∘ (e.symm : X → M)) (data.pulsePhase ∘ (e.symm : X → M)) z v w := by
  intro h kphys
  rw [(history_pulse (n:=n) data cols F r μ rp up).2.2]
  let cost := (data.pulseAmplitude (e.symm z))^2 * PulseCompanion.energy (2*Real.pi)
    (fun θ => pulseK data cols h (e.symm z,θ))
  change (up^2 * cost) * (mvfderiv 𝓘(ℝ,E n) data.pulsePhase (e.symm z) (inverseChartTangent e z v) *
      mvfderiv 𝓘(ℝ,E n) data.pulsePhase (e.symm z) (inverseChartTangent e z w)) =
    up^2 * (cost * (fderiv ℝ (data.pulsePhase ∘ (e.symm : X → M)) z v *
      fderiv ℝ (data.pulsePhase ∘ (e.symm : X → M)) z w))
  rw [chartPhase_apply _ hψ e he z hz v,chartPhase_apply _ hψ e he z hz w,mul_assoc]

section ActualHistory
local notation "Target" => E (criticalDim n)

/-- Read the actual history in native coordinates. The same inverse chart and
affine point are used in both derivatives and the slow debit. -/
theorem historyError_native_apply (data : Recipe M m k) (cols : InitialColumns M (criticalDim n) m k)
    (F : M → Target) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ) (j : ℕ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (c : X) (s : Scale) (y : X) (hy : c+(s:ℝ) • y∈e.target)
    (h0 : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Target) ∞ (historyMap (n:=n) data cols F r μ rp up j))
    (h1 : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Target) ∞ (historyMap (n:=n) data cols F r μ rp up (j+1)))
    (v w : X) :
    let maps := historyMap (n:=n) data cols F r μ rp up
    let H := historyDebit (n:=n) data cols F r μ rp up
    let σ := historySlope μ up
    let z := c+(s:ℝ) • y
    let «D» := fun i => fderiv ℝ (nativePosition (maps i ∘ (e.symm : X → M)) c s) y
    chartTensorField e (ActualMetricHistory.stageError maps H σ j) z v w =
      ((σ j)^2)⁻¹ * (inner ℝ («D» (j+1) v) («D» (j+1) w) - inner ℝ («D» j v) («D» j w) -
        chartTensorField e (fun x => (H j x).toLinearMap₁₂) z v w) := by
  intro maps H σ z «D»
  change ((σ j)^2)⁻¹ *
    (inducedMetric (I:=𝓘(ℝ,E n)) (maps (j+1)) (e.symm z) (inverseChartTangent e z v) (inverseChartTangent e z w) -
     inducedMetric (I:=𝓘(ℝ,E n)) (maps j) (e.symm z) (inverseChartTangent e z v) (inverseChartTangent e z w) -
     H j (e.symm z) (inverseChartTangent e z v) (inverseChartTangent e z w)) = _
  have old := native_inducedMetric_apply (maps j) h0 e he c s y hy v w
  have next := native_inducedMetric_apply (maps (j+1)) h1 e he c s y hy v w
  change inner ℝ («D» j v) («D» j w) = inducedMetric (I:=𝓘(ℝ,E n)) (maps j) (e.symm z)
    (inverseChartTangent e z v) (inverseChartTangent e z w) at old
  change inner ℝ («D» (j+1) v) («D» (j+1) w) = inducedMetric (I:=𝓘(ℝ,E n)) (maps (j+1)) (e.symm z)
    (inverseChartTangent e z v) (inverseChartTangent e z w) at next
  rw [next,old] <;> rfl

/-- The finite sum contains exactly the ordinary prefix and its one final pulse. -/
theorem history_original_balance (data : Recipe M m k) (cols : InitialColumns M (criticalDim n) m k)
    (F : M → Target) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ)
    (g : Reference.Draft.Metric n M) (terminal : ℝ) (hT : 0<terminal)
    (hμ : ∀ i, 0<μ i) (hp : 0<up) (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x) :
    let maps := historyMap (n:=n) data cols F r μ rp up
    let H := historyDebit (n:=n) data cols F r μ rp up
    let σ := historySlope μ up
    originalResidual g (maps (m+1)) x v w / terminal^2 =
      (originalResidual g (maps 0) x v w - ∑ j ∈ Finset.range (m+1), H j x v w) / terminal^2 -
        ∑ j ∈ Finset.range (m+1), (σ j / terminal)^2 *
          ActualMetricHistory.stageError maps H σ j x v w := by
  intro maps H σ
  refine ActualMetricHistory.normalized_original_residual g maps H σ (m+1) terminal hT ?_ x v w
  intro j hj
  by_cases h : j<m
  · simpa only [σ,historySlope,dif_pos h] using hμ ⟨j,h⟩
  · have heq : j=m := by omega
    subst j
    simpa [σ,historySlope] using hp

end ActualHistory
end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section HeldChartPrice
open Set Filter NativeAccelerationJets
open scoped ContDiff BigOperators

variable {hn hN : ℕ} {«ι» : Type*}
local notation "Xₕ" => EuclideanSpace ℝ (Fin hn)
local notation "Vₕ" => EuclideanSpace ℝ (Fin hN)
local notation "Hₕ" => Xₕ →L[ℝ] Xₕ →L[ℝ] Vₕ

private local instance heldColumnNorm : NormedAddCommGroup (Xₕ →L[ℝ] Vₕ) := inferInstance
private local instance heldColumnSpace : NormedSpace ℝ (Xₕ →L[ℝ] Vₕ) := inferInstance
private local instance heldArrayNorm : NormedAddCommGroup Hₕ := ContinuousLinearMap.toNormedAddCommGroup
private local instance heldArraySpace : NormedSpace ℝ Hₕ := inferInstance

/-- Finite physical representative of precisely the axes already purchased. -/
def heldChart (rows : Finset «ι») (amp phase : «ι» → Xₕ → ℝ) (column : «ι» → Xₕ → Vₕ)
    (x : Xₕ) : Hₕ :=
  ∑ i ∈ rows, (fderiv ℝ (phase i) x).smulRight
    ((fderiv ℝ (phase i) x).smulRight (amp i x • column i x))

theorem heldChart_apply (rows : Finset «ι») (amp phase : «ι» → Xₕ → ℝ)
    (column : «ι» → Xₕ → Vₕ) (x v z : Xₕ) :
    heldChart rows amp phase column x v z =
      ∑ i ∈ rows, (amp i x*fderiv ℝ (phase i) x v*fderiv ℝ (phase i) x z) • column i x := by
  classical
  simp only [heldChart,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1 <;> ring

/-- The prior model's bound is purchased from its finite coefficients and
transported axes. The estimate has no dependence on the already realized
slope or on the inverse of the product of preceding ratios. -/
theorem heldChart_budget (J : ℕ) (r : Scale) (Ω S : Set Xₕ) (hΩ : IsOpen Ω) (hS : S⊆Ω)
    (rows : Finset «ι») (amp phase : «ι» → Xₕ → ℝ) (column : «ι» → Xₕ → Vₕ)
    (A Φ R : «ι» → ℝ)
    (ha : ∀ i∈rows, JetBudget J r Ω S (amp i) (A i))
    (hφ : ∀ i∈rows, JetBudget J r Ω S (fderiv ℝ (phase i)) (Φ i))
    (hc : ∀ i∈rows, JetBudget J r Ω S (column i) (R i)) :
    JetBudget J r Ω S (heldChart rows amp phase column)
      (∑ i∈rows, ((2:ℝ)^J)^3*(Φ i)^2*A i*R i) := by
  classical
  let row (i : «ι») (x : Xₕ) := (fderiv ℝ (phase i) x).smulRight
    ((fderiv ℝ (phase i) x).smulRight (amp i x • column i x))
  have one (i : «ι») (hi : i ∈ rows) : JetBudget J r Ω S (row i)
      (((2:ℝ)^J)^3*(Φ i)^2*A i*R i) := by
    have av := JetBudget.smul hΩ hS (ha i hi) (hc i hi)
    have once := JetBudget.bilinear hΩ hS (ContinuousLinearMap.smulRightL ℝ Xₕ Vₕ)
      ContinuousLinearMap.norm_smulRightL_le (hφ i hi) av
    have twice := JetBudget.bilinear hΩ hS (ContinuousLinearMap.smulRightL ℝ Xₕ (Xₕ →L[ℝ] Vₕ))
      ContinuousLinearMap.norm_smulRightL_le (hφ i hi) once
    apply twice.le
    exact le_of_eq (by ring)
  refine ⟨ContDiffOn.sum (fun i hi => (one i hi).1),
    Finset.sum_nonneg (fun i hi => (one i hi).2.1),?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  change (r:ℝ)^j * ‖iteratedFDeriv ℝ j (fun y => ∑ i∈rows, row i y) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun i hi =>
    ((one i hi).1.contDiffAt (hΩ.mem_nhds (hS hx))).of_le hj')]
  calc
    _ ≤ (r:ℝ)^j * ∑ i∈rows, ‖iteratedFDeriv ℝ j (row i) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg r.property.le _)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => (one i hi).2.2 j hj x hx

end HeldChartPrice

section GlobalHeldChart
open Manifold Convergence.Smoothing
open Set
open scoped ContDiff BigOperators

variable {M : Type*} {n N m k : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

theorem heldModel_chart_apply (data : Recipe M m k) (cols : InitialColumns M N m k)
    (st : State M N) (j : ℕ) (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (hphase : ∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (x : E n) (hx : x∈e.target) (v z : E n) :
    let active := Finset.univ.filter (fun i : Fin m => i.val<j)
    let chart := fun y : E n => e.symm y
    heldChart active (fun i => data.amplitude i ∘ chart) (fun i => data.phase i ∘ chart)
      (fun i => st.read (cols.measured i) ∘ chart) x v z =
      heldModel data cols st j (e.symm x) (CriticalEmbedding.Convergence.inverseChartTangent e x v) (CriticalEmbedding.Convergence.inverseChartTangent e x z) := by
  classical
  intro active chart
  rw [heldChart_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (_*_*_) • _ =
    (data.amplitude i (e.symm x) * mvfderiv 𝓘(ℝ,E n) (data.phase i) (e.symm x)
      (CriticalEmbedding.Convergence.inverseChartTangent e x v) * mvfderiv 𝓘(ℝ,E n) (data.phase i) (e.symm x)
        (CriticalEmbedding.Convergence.inverseChartTangent e x z)) • _
  rw [chartPhase_apply (data.phase i) (hphase i) e he x hx v,
    chartPhase_apply (data.phase i) (hphase i) e he x hx z]
  rfl

end GlobalHeldChart

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff BigOperators InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

variable {M : Type*} {n N m k : ℕ}
local notation "Y" => E N
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The working reader has an isometric restriction on the actual initial
normal. The extension to the entire ambient space can have a kernel. -/
def Carries.normalIsometry {F : M → Y} {h : State M N}
    (held : Carries (n:=n) F h) (x : M) : normalSpace (I:=𝓘(ℝ,E n)) F x →ₗᵢ[ℝ] Y :=
  ((h.G x).toLinearMap.comp (normalSpace (I:=𝓘(ℝ,E n)) F x).subtype).isometryOfInner
    (fun v w => held.inner_eq x v w v.property w.property)

/-- At a fixed material point the entire angle curve is the image under one
linear map. Inactive weak vectors enter only through their zero weight. -/
theorem pulseK_from_initial (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (h : State M N) (x : M) (θ : ℝ) :
    pulseK data cols h (x,θ) = h.G x (pulseK data cols (start F) (x,θ)) := by
  change PulseWindowAcceleration.acceleration (h.G x (cols.spare x)) (fun i => data.weight i x)
    (fun i => h.G x (cols.weak i x)) θ =
    h.G x (PulseWindowAcceleration.acceleration (cols.spare x) (fun i => data.weight i x)
      (fun i => cols.weak i x) θ)
  simp only [← PulseRotationBudget.modelAcceleration_actual,PulseRotationBudget.modelAcceleration,
    map_add,map_sum,map_smul]

/-- The angular energy entering the final pulse debit is exactly that of its
initial profile, before any ordinary amplitude, physical width or working
rotation is supplied. -/
theorem pulseEnergy_from_initial (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (h : State M N) (hcols : cols.Valid (n:=n) data F)
    (held : Carries (n:=n) F h) (x : M) (period : ℝ) :
    PulseCompanion.energy period (fun θ => pulseK data cols h (x,θ)) =
      PulseCompanion.energy period (fun θ => pulseK data cols (start F) (x,θ)) := by
  let S := normalSpace (I:=𝓘(ℝ,E n)) F x
  letI : CompleteSpace S := FiniteDimensional.complete ℝ S
  let K₀ : ℝ → S := fun θ => ⟨pulseK data cols (start F) (x,θ),
    pulseK_mem data cols F (start F) hcols (start_carries (n:=n) F) x θ⟩
  let L : S →ₗᵢ[ℝ] Y := held.normalIsometry x
  have curve : (fun θ => pulseK data cols h (x,θ)) = fun θ => L (K₀ θ) := by
    funext θ
    exact pulseK_from_initial data cols F h x θ
  rw [curve,PulseTransport.energy_isometry L period K₀]
  exact (PulseTransport.energy_isometry S.subtypeₗᵢ period K₀).symm

/-- Genuine same-fiber H5/H6 identification, on the whole manifold. The
ordinary rotations have already been included in the actual incoming state;
the current pulse rotation does not enter its angular mean. -/
theorem stagePulseDebit_from_initial (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (h : State M N) (hcols : cols.Valid (n:=n) data F)
    (held : Carries (n:=n) F h) (up : ℝ) :
    stagePulseDebit (n:=n) data cols h up = stagePulseDebit (n:=n) data cols (start F) up := by
  funext x
  unfold stagePulseDebit
  rw [pulseEnergy_from_initial data cols F h hcols held x (2*Real.pi)]

theorem historyPulseDebit_from_initial (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ)
    (hcols : cols.Valid (n:=n) data F)
    (doors : ∀ j ≤ m, ProjectionDoor (n:=n) (historyMap (n:=n) data cols F r μ rp up j)
      (historyMap (n:=n) data cols F r μ rp up (j+1))) :
    historyDebit (n:=n) data cols F r μ rp up m =
      stagePulseDebit (n:=n) data cols (start F) up :=
  (history_pulse (n:=n) data cols F r μ rp up).2.2.trans
    (stagePulseDebit_from_initial data cols F _ hcols
      (realize_carries data cols F r μ rp up hcols doors m) up)

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

variable {M : Type*} {n N m k : ℕ}
local notation "Y" => E N
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- All initial material columns use the same polar from the reference normal
to the normal of this actual initial graph. Local weak columns retain their
original weights and do not require a global normal frame. -/
def InitialColumns.polarMove (cols : InitialColumns M N m k) (P F₀ : M → Y) :
    InitialColumns M N m k where
  measured i x := normalTransport (n:=n) P F₀ x (cols.measured i x)
  spare x := normalTransport (n:=n) P F₀ x (cols.spare x)
  weak i x := normalTransport (n:=n) P F₀ x (cols.weak i x)

theorem weightedWeak_polarMove (data : Recipe M m k) (cols : InitialColumns M N m k)
    (P F₀ : M → Y) (i : Fin k) (x : M) :
    data.weight i x • (cols.polarMove (n:=n) P F₀).weak i x =
      normalTransport (n:=n) P F₀ x (data.weight i x • cols.weak i x) :=
  ((normalTransport (n:=n) P F₀ x).map_smul (data.weight i x) (cols.weak i x)).symm

theorem InitialColumns.Valid.polarMove {data : Recipe M m k} {cols : InitialColumns M N m k}
    {P F₀ : M → Y} (valid : cols.Valid (n:=n) data P) (door : ProjectionDoor (n:=n) P F₀) :
    (cols.polarMove (n:=n) P F₀).Valid (n:=n) data F₀ := by
  refine ⟨fun i x => normalTransport_mem P F₀ door x _ (valid.measured_mem i x),
    fun x => normalTransport_mem P F₀ door x _ (valid.spare_mem x),
    fun i x hi => normalTransport_mem P F₀ door x _ (valid.weak_mem i x hi),?_,?_,?_,
    valid.weight_abs,?_,?_,?_⟩
  · intro i j x
    exact (normalTransport_inner P F₀ door x _ _ (valid.measured_mem i x)
      (valid.measured_mem j x)).trans (valid.measured_inner i j x)
  · intro x
    exact (normalTransport_inner P F₀ door x _ _ (valid.spare_mem x)
      (valid.spare_mem x)).trans (valid.spare_inner x)
  · intro i x
    exact (normalTransport_inner P F₀ door x _ _ (valid.measured_mem i x)
      (valid.spare_mem x)).trans (valid.measured_spare i x)
  · intro i x hi
    exact (normalTransport_inner P F₀ door x _ _ (valid.spare_mem x)
      (valid.weak_mem i x hi)).trans (valid.spare_weak i x hi)
  · intro j i x hi
    exact (normalTransport_inner P F₀ door x _ _ (valid.measured_mem j x)
      (valid.weak_mem i x hi)).trans (valid.measured_weak j i x hi)
  · intro i x hi
    exact (normalTransport_inner P F₀ door x _ _ (valid.weak_mem i x hi)
      (valid.weak_mem i x hi)).trans (valid.weak_inner i x hi)

theorem initialPulseDebit_polarMove (data : Recipe M m k) (cols : InitialColumns M N m k)
    (P F₀ : M → Y) (valid : cols.Valid (n:=n) data P) (door : ProjectionDoor (n:=n) P F₀)
    (up : ℝ) :
    stagePulseDebit (n:=n) data (cols.polarMove (n:=n) P F₀) (start F₀) up =
      stagePulseDebit (n:=n) data cols (start P) up := by
  let h : State M N := ⟨F₀,normalTransport (n:=n) P F₀⟩
  have carries : Carries (n:=n) P h := ⟨normalTransport_mem P F₀ door,normalTransport_inner P F₀ door⟩
  exact stagePulseDebit_from_initial data cols P h valid carries up

/-- From the fixed reference profile all the way to the sole pulse of the
realized family. Both the initial and the subsequent doors concern the
actual maps, with no independent debit or energy supplied. -/
theorem historyPulseDebit_polarMove (data : Recipe M m k) (cols : InitialColumns M N m k)
    (P F₀ : M → Y) (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ)
    (valid : cols.Valid (n:=n) data P) (door : ProjectionDoor (n:=n) P F₀)
    (doors : let actual := cols.polarMove (n:=n) P F₀
      ∀ j ≤ m, ProjectionDoor (n:=n) (historyMap (n:=n) data actual F₀ r μ rp up j)
        (historyMap (n:=n) data actual F₀ r μ rp up (j+1))) :
    historyDebit (n:=n) data (cols.polarMove (n:=n) P F₀) F₀ r μ rp up m =
      stagePulseDebit (n:=n) data cols (start P) up :=
  (historyPulseDebit_from_initial data (cols.polarMove (n:=n) P F₀) F₀ r μ rp up
    (valid.polarMove door) doors).trans (initialPulseDebit_polarMove data cols P F₀ valid door up)

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section OrdinaryChartFold

open Set Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar PolarGap
open NativeAccelerationJets NativeShapeJetIdentity PulseStageMetricBudget CriticalEmbedding.NewBatch09
open scoped ContDiff BigOperators InnerProductSpace

variable {dn dv m k : ℕ} {χ : Type*}
local notation "Xᶠ" => E dn
local notation "Vᶠ" => E dv
local notation "Hᶠ" => Xᶠ →L[ℝ] Xᶠ →L[ℝ] Vᶠ

/-- The last ordinary window retains six derivatives for the pulse. -/
def ordinaryGrade (J m j : ℕ) : ℕ := J+6*(m+1-j)

def previousWidth (r₀ : Scale) (r : Fin m → Scale) (j : ℕ) : Scale :=
  if h : j=0 then r₀ else if hj : j-1<m then r ⟨j-1,hj⟩ else r₀

theorem previousWidth_succ (r₀ : Scale) (r : Fin m → Scale) (i : Fin m) :
    previousWidth r₀ r (i.val+1) = r i := by simp [previousWidth,i.isLt]

def accumulated (r₀ : Scale) (r : Fin m → Scale) (L e₀ : ℝ) : ℕ → ℝ
  | 0 => e₀
  | j+1 => accumulated r₀ r L e₀ j +
      if hj : j<m then (r ⟨j,hj⟩:ℝ)/(previousWidth r₀ r j:ℝ)+L*(r ⟨j,hj⟩:ℝ) else 0

private theorem accumulated_nonneg (r₀ : Scale) (r : Fin m → Scale) (L e₀ : ℝ)
    (hL : 0≤L) (he : 0≤e₀) (j : ℕ) : 0≤accumulated r₀ r L e₀ j := by
  induction j with
  | zero => exact he
  | succ j ih =>
    rw [accumulated]
    split_ifs with hi
    · exact add_nonneg ih (add_nonneg
        (div_nonneg (r ⟨j,hi⟩).property.le (previousWidth r₀ r j).property.le)
        (mul_nonneg hL (r ⟨j,hi⟩).property.le))
    · simpa only [add_zero] using ih

def ordinaryReserves (B a : ℝ) : ℕ → ℝ × ℝ
  | 0 => (B,a)
  | j+1 => let p := ordinaryReserves B a j; (p.1+p.2/6,p.2/2)

private theorem floor_pos (B a : ℝ) (ha : 0<a) (j : ℕ) : 0<(ordinaryReserves B a j).2 := by
  induction j with
  | zero => exact ha
  | succ j ih => exact div_pos ih (by norm_num)

/-- Extra columns can be the weighted local weak fields. The proof only
requires their smooth, normal representatives, without trivializing the
remaining normal space. -/
def ordinaryInventory (cols : InitialColumns Xᶠ dv m k) (extra : χ → Xᶠ → Vᶠ) :
    Fin m ⊕ (Unit ⊕ χ) → Xᶠ → Vᶠ
  | .inl i => cols.measured i
  | .inr (.inl _) => cols.spare
  | .inr (.inr i) => extra i

def prefixArray (data : Recipe Xᶠ m k) (cols : InitialColumns Xᶠ dv m k)
    (st : State Xᶠ dv) (j : ℕ) : Xᶠ → Hᶠ :=
  heldChart (Finset.univ.filter (fun i : Fin m => i.val<j)) data.amplitude data.phase
    (fun i => st.read (cols.measured i))

private theorem normal_eq_physical (F : Xᶠ → Vᶠ) (x : Xᶠ) :
    normalSpace (I:=𝓘(ℝ,Xᶠ)) F x = firstJetNormal (fderiv ℝ F x) := by
  unfold normalSpace
  rw [mfderiv_eq_fderiv] <;> rfl

private theorem fold_step_map (data : Recipe Xᶠ m k) (cols : InitialColumns Xᶠ dv m k)
    (st : State Xᶠ dv) (i : Fin m) (s : Scale) (μ : ℝ) :
    (ordinaryStep (n:=dn) data cols st i s μ).F = ordinaryPhysical st.F
      (data.amplitude i) (data.phase i) (st.read (cols.measured i)) (st.read cols.spare) s μ := by
  funext x
  exact ordinaryMap_apply data cols st i s μ x

private theorem fold_step_read (data : Recipe Xᶠ m k) (cols : InitialColumns Xᶠ dv m k)
    (st : State Xᶠ dv) (i : Fin m) (s : Scale) (μ : ℝ) (X : Xᶠ → Vᶠ) (x : Xᶠ) :
    let next := ordinaryStep (n:=dn) data cols st i s μ
    next.read X x = actualPolarOperator (firstJetNormal (fderiv ℝ next.F x)).starProjection
      (firstJetNormal (fderiv ℝ st.F x)).starProjection
      (circleRotation (st.read (cols.measured i) x) (st.read cols.spare x)
        ((s:ℝ)⁻¹ * data.phase i x) (st.read X x)) := by
  dsimp only [ordinaryStep,State.read,normalTransport,ContinuousLinearMap.comp_apply]
  simp only [normal_eq_physical]

private theorem fold_polar_inner (A A' : Xᶠ →L[ℝ] Vᶠ) (B a : ℝ) (ha : 0<a)
    (hc : A∈FirstJetClass.firstJets B a) (hgap : ‖A'-A‖≤a/6)
    (u v : Vᶠ) (hu : u∈firstJetNormal A) (hv : v∈firstJetNormal A) :
    let T := actualPolarOperator (firstJetNormal A').starProjection (firstJetNormal A).starProjection
    inner ℝ (T u) (T v) = inner ℝ u v := by
  intro T
  have eq : A+(1:ℝ) • (A'-A)=A' := by rw [one_smul]; abel
  have gp := normal_projection_gap A (A'-A) a 1 ha zero_le_one hc.2
    (show (1:ℝ)*‖A'-A‖≤a/2 by linarith)
  rw [eq,one_mul] at gp
  have door : ‖(firstJetNormal A').starProjection-(firstJetNormal A).starProjection‖<1 := by
    calc
      _ ≤ ‖A'-A‖*(3/a) := gp
      _ ≤ (a/6)*(3/a) := mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = 1/2 := by field_simp [ha.ne'] <;> ring
      _ < 1 := by norm_num
  let e := actualNormalPolarEquiv (firstJetNormal A') (firstJetNormal A) door
  have read (z : firstJetNormal A) : T z = (e z : Vᶠ) := by
    dsimp only [T,e]
    rw [← actualNormalPolarEquiv_operator _ _ door]
    simp [ContinuousLinearMap.comp_apply]
  rw [read ⟨u,hu⟩,read ⟨v,hv⟩]
  exact e.inner_map_map ⟨u,hu⟩ ⟨v,hv⟩

private theorem fold_weighted {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g j : ℕ} {s r : Scale} {S U : Set Xᶠ} {f : Xᶠ → Y} {R R' : ℝ}
    (hj : j≤g) (hsr : (s:ℝ)≤r) (hUS : U⊆S) (hR : R≤R')
    (h : WeightedJetBound g r S f R) : WeightedJetBound j s U f R' := by
  refine ⟨h.1.trans hR,?_⟩
  intro l hl x hx
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le hsr l)
    (norm_nonneg _)).trans ((h.2 _ (hl.trans hj) _ (hUS hx)).trans hR)

private theorem fold_jets {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g j : ℕ} {s r : Scale} {O U : Set Xᶠ} {f : Xᶠ → Y} {R R' : ℝ}
    (hj : j≤g) (hsr : (s:ℝ)≤r) (hU : U⊆O) (hR : R≤R')
    (h : JetBudget g r O O f R) : JetBudget j s U U f R' :=
  ⟨(h.1.mono hU).of_le (by exact_mod_cast hj), fold_weighted hj hsr hU hR h.2⟩

private theorem fold_fitted (data : Recipe Xᶠ m k) (cols : InitialColumns Xᶠ dv m k)
    (st : State Xᶠ dv) (i : Fin m) (s : Scale) (μ : ℝ) (x : Xᶠ)
    (hee : inner ℝ (st.read (cols.measured i) x) (st.read (cols.measured i) x)=1)
    (hep : inner ℝ (st.read (cols.measured i) x) (st.read cols.spare x)=0)
    (hprev : ∀ j : Fin m, j.val < i.val →
      inner ℝ (st.read (cols.measured i) x) (st.read (cols.measured j) x)=0 ∧
      inner ℝ (st.read cols.spare x) (st.read (cols.measured j) x)=0) :
    prefixArray data cols (ordinaryStep (n:=dn) data cols st i s μ) (i.val+1) x =
      ordinaryModel st.F (data.amplitude i) (data.phase i)
        (st.read (cols.measured i)) (st.read cols.spare) s μ (prefixArray data cols st i.val) x := by
  classical
  let past := Finset.univ.filter (fun l : Fin m => l.val < i.val)
  have fresh : i ∉ past := by simp [past]
  have plus : Finset.univ.filter (fun l : Fin m => l.val < i.val+1) = insert i past := by
    ext l
    simp only [past,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]
    omega
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  let T := actualPolarOperator (firstJetNormal (fderiv ℝ (ordinaryStep (n:=dn) data cols st i s μ).F x)).starProjection
    (firstJetNormal (fderiv ℝ st.F x)).starProjection
  let coeff := fun l : Fin m => data.amplitude l x * fderiv ℝ (data.phase l) x v * fderiv ℝ (data.phase l) x w
  have same (l : Fin m) (hl : l ∈ past) :
      (ordinaryStep (n:=dn) data cols st i s μ).read (cols.measured l) x = T (st.read (cols.measured l) x) := by
    rw [fold_step_read,circleRotation_fixes _ _ _ _ (hprev l (Finset.mem_filter.mp hl).2).1
      (hprev l (Finset.mem_filter.mp hl).2).2]
  have newRow := fold_step_read data cols st i s μ (cols.measured i) x
  rw [circleRotation_measured _ _ _ hee hep] at newRow
  let radial := Reference.primitiveCircle ((s:ℝ)⁻¹*data.phase i x)
    (st.read (cols.measured i) x) (st.read cols.spare x)
  have freshTerm : fderiv ℝ (data.phase i) x v • (fderiv ℝ (data.phase i) x w •
      (data.amplitude i x • radial)) = coeff i • radial := by
    rw [smul_smul,smul_smul]
    dsimp only [coeff]
    congr 1 <;> ring
  have fitted : ordinaryModel st.F (data.amplitude i) (data.phase i) (st.read (cols.measured i))
        (st.read cols.spare) s μ (prefixArray data cols st i.val) x v w =
      T ((∑ l∈past, coeff l • st.read (cols.measured l) x) + coeff i • radial) := by
    dsimp only [ordinaryModel]
    have hT := congrArg
      (fun f : Xᶠ → Vᶠ => actualPolarOperator (firstJetNormal (fderiv ℝ f x)).starProjection
        (firstJetNormal (fderiv ℝ st.F x)).starProjection)
      (fold_step_map data cols st i s μ).symm
    rw [hT]
    change T ((prefixArray data cols st i.val x v w) +
      fderiv ℝ (data.phase i) x v • (fderiv ℝ (data.phase i) x w • (data.amplitude i x • radial))) = _
    rw [freshTerm]
    simp only [prefixArray,heldChart_apply,past,coeff]
  rw [fitted, map_add, map_smul, map_sum]
  simp only [prefixArray,heldChart_apply,plus,Finset.sum_insert fresh]
  change coeff i • _ + (∑ l∈past, coeff l • _) = (∑ l∈past, T (coeff l • _)) + coeff i • T radial
  rw [newRow,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [same l hl,map_smul]

/-- The analytic induction is indexed by the ordinary prefix itself. A
material price is shared by every index, including the weighted weak ones. -/
structure OrdinaryPrefixBound (J j : ℕ) (data : Recipe Xᶠ m k)
    (cols : InitialColumns Xᶠ dv m k) (extra : χ → Xᶠ → Vᶠ) (F : Xᶠ → Vᶠ)
    (Ω : ℕ → Set Xᶠ) (r₀ : Scale) (r : Fin m → Scale) (L B a e₀ P : ℝ) : Prop where
  smooth :
    ContDiffOn ℝ ∞ (ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) j).F (Ω j)
  first :
    ∀ x∈Ω j, fderiv ℝ (ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) j).F x ∈
      FirstJetClass.firstJets (ordinaryReserves B a j).1 (ordinaryReserves B a j).2
  raw :
    WeightedJetBound (ordinaryGrade J m j) (previousWidth r₀ r j) (Ω j)
      (fderiv ℝ (ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) j).F) P
  materials :
    let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) j
    ∀ l, ContDiffOn ℝ ∞ (st.read (ordinaryInventory cols extra l)) (Ω j) ∧
      WeightedJetBound (ordinaryGrade J m j) (previousWidth r₀ r j) (Ω j)
        (st.read (ordinaryInventory cols extra l)) P ∧
      ∀ x∈Ω j, st.read (ordinaryInventory cols extra l) x ∈ firstJetNormal (fderiv ℝ st.F x)
  inner :
    let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) j
    ∀ l l' x, x∈Ω j →
      inner ℝ (st.read (ordinaryInventory cols extra l) x) (st.read (ordinaryInventory cols extra l') x) =
        inner ℝ (ordinaryInventory cols extra l x) (ordinaryInventory cols extra l' x)
  shape :
    let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) j
    JetBudget (ordinaryGrade J m j) (previousWidth r₀ r j) (Ω j) (Ω j)
      (oldError st.F L (prefixArray data cols st j)) (P*accumulated r₀ r L e₀ j)
  stage :
    ∀ i : Fin m, j=i.val+1 →
      let prev := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) i.val
      let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) j
      JetBudget (ordinaryGrade J m j) (previousWidth r₀ r j) (Ω j) (Ω j)
        (fun x => ((L*(r i:ℝ))^2)⁻¹ • (nativeChartGramForm (fderiv ℝ st.F x) -
          nativeChartGramForm (fderiv ℝ prev.F x)) - ordinaryDebit (data.amplitude i) (data.phase i) x)
        (P*accumulated r₀ r L e₀ j)
  gap :
    ∀ i : Fin m, j=i.val+1 →
      let prev := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) i.val
      let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) j
      ∀ x∈Ω j, ‖fderiv ℝ st.F x-fderiv ℝ prev.F x‖ < (ordinaryReserves B a i.val).2/6

/-- Exactly the input at the reference graph, together with the fixed
nonoscillating scalar data. All quantitative hypotheses are at width r₀.
The successive normal gauges and their derivatives are absent here. -/
structure OrdinaryStart (J : ℕ) (data : Recipe Xᶠ m k) (cols : InitialColumns Xᶠ dv m k)
    (extra : χ → Xᶠ → Vᶠ) (F : Xᶠ → Vᶠ) (O : Set Xᶠ) (r₀ : Scale) (L B a R e₀ : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ F O
  first : ∀ x∈O, fderiv ℝ F x∈FirstJetClass.firstJets B a
  raw : WeightedJetBound (ordinaryGrade J m 0) r₀ O (fderiv ℝ F) R
  material : ∀ l, ContDiffOn ℝ ∞ (ordinaryInventory cols extra l) O ∧
    WeightedJetBound (ordinaryGrade J m 0) r₀ O (ordinaryInventory cols extra l) R ∧
    ∀ x∈O, ordinaryInventory cols extra l x∈firstJetNormal (fderiv ℝ F x)
  units : ∀ i l : Fin m, ∀x∈O, inner ℝ (cols.measured i x) (cols.measured l x) = if i=l then 1 else 0
  pair : ∀ i : Fin m, ∀x∈O, inner ℝ (cols.measured i x) (cols.spare x)=0
  spare : ∀x∈O, inner ℝ (cols.spare x) (cols.spare x)=1
  amplitude : ∀ i, ContDiffOn ℝ ∞ (data.amplitude i) O ∧
    WeightedJetBound (ordinaryGrade J m 0) r₀ O (data.amplitude i) R
  phase : ∀ i, WeightedJetBound (ordinaryGrade J m 0) r₀ O (fderiv ℝ (data.phase i)) R
  shape : JetBudget (ordinaryGrade J m 0) r₀ O O (oldError F L (fun _ => 0)) e₀

private theorem prefix_zero_array (data : Recipe Xᶠ m k) (cols : InitialColumns Xᶠ dv m k)
    (st : State Xᶠ dv) : prefixArray data cols st 0 = fun _ => 0 := by
  classical
  funext x
  simp [prefixArray,heldChart]

private theorem prefix_width_le (r₀ : Scale) (r : Fin m → Scale)
    (down : ∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) (j : ℕ) (hj : j≤m) :
    (previousWidth r₀ r j:ℝ)≤r₀ := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    let i : Fin m := ⟨j,by omega⟩
    rw [show j+1=i.val+1 from rfl,previousWidth_succ]
    exact (down i).trans (ih (by omega))

/-- Each stage price and slope threshold depend on the initial scalar
ceiling and fixed buffers. The same late input and same widths are used at
all steps. The error accumulator is an explicit sum of purchased ratios. -/
theorem exists_ordinary_prefix_prices_uniform (J : ℕ) (φ : Fin m → Xᶠ → ℝ)
    (Ω : ℕ → Set Xᶠ) (K : Fin m → Set Xᶠ) (hΩ : ∀j, IsOpen (Ω j))
    (hK : ∀i, IsCompact (K i)) (hKO : ∀i, K i ⊆ Ω i.val)
    (inside : ∀i, Ω (i.val+1) ⊆ K i)
    (hphase : ∀i, ContDiffOn ℝ ∞ (φ i) (Ω 0))
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∀ j ≤ m, ∃ P > (0:ℝ), ∃ δ > (0:ℝ), ∀ data : Recipe Xᶠ m k, data.phase=φ →
      ∀ (cols : InitialColumns Xᶠ dv m k) (extra : χ → Xᶠ → Vᶠ) (F : Xᶠ → Vᶠ)
        (r₀ : Scale) (r : Fin m → Scale) (L e₀ : ℝ), (r₀:ℝ)≤1 → 0<L →
        (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) → (∀ i, L*(r i:ℝ)≤δ) →
        OrdinaryStart J data cols extra F (Ω 0) r₀ L B a R e₀ →
        OrdinaryPrefixBound J j data cols extra F Ω r₀ r L B a e₀ P := by
  classical
  have nested (j : ℕ) (hj : j≤m) : Ω j ⊆ Ω 0 := by
    induction j with
    | zero => exact Subset.rfl
    | succ j ih =>
      let i : Fin m := ⟨j,by omega⟩
      exact ((inside i).trans (hKO i)).trans (ih (by omega))
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨1+R,by positivity,1,zero_lt_one,?_⟩
    intro data phaseEq cols extra F r₀ r L e₀ hr₀ hL down small init
    subst φ
    have up : R ≤ 1+R := by linarith
    refine ⟨init.smooth,init.first,fold_weighted le_rfl le_rfl Subset.rfl up init.raw,
      fun l => ⟨(init.material l).1,fold_weighted le_rfl le_rfl Subset.rfl up (init.material l).2.1,
        (init.material l).2.2⟩, fun _ _ _ _ => rfl,?_,?_,?_⟩
    · change JetBudget (ordinaryGrade J m 0) r₀ (Ω 0) (Ω 0)
        (oldError F L (prefixArray data cols (start F) 0)) ((1+R)*e₀)
      rw [prefix_zero_array]
      apply init.shape.le
      change e₀ ≤ (1+R)*e₀
      nlinarith [mul_nonneg hR init.shape.2.1]
    · intro i hi; omega
    · intro i hi; omega
  | succ j ih =>
    intro hj
    let i : Fin m := ⟨j,by omega⟩
    let g := ordinaryGrade J m (j+1)
    have slack : g+3 ≤ ordinaryGrade J m j := by
      simp only [g,ordinaryGrade]
      omega
    have top : ordinaryGrade J m j ≤ ordinaryGrade J m 0 := by simp only [ordinaryGrade]; omega
    obtain ⟨P,hP,δ,hδ,prev⟩ := ih (by omega)
    let T := max R P
    have hT : 0≤T := hR.trans (le_max_left _ _)
    let R' := T+(m:ℝ)*((2:ℝ)^(g+1))^3*T^4
    have coverT : T≤R' := le_add_of_nonneg_right (by positivity)
    have priceF : P≤R' := (le_max_right _ _).trans coverT
    have priceData : R≤R' := (le_max_left _ _).trans coverT
    have hφ := (hphase i).mono (nested j i.isLt.le)
    let level := ordinaryReserves B a j
    have pos : 0<level.2 := floor_pos B a ha j
    obtain ⟨C,hC,ε,hε,shapeStep⟩ := exists_ordinary_shape_and_raw_budget (av:=dv)
      (g+1) (φ i) (K i) (Ω j) (hK i) (hΩ j) (hKO i) hφ level.1 level.2 R' pos (hR.trans priceData)
    obtain ⟨Cm,hCm,metricStep⟩ := exists_ordinary_metric_budget (mv:=dv)
      g (φ i) (K i) (Ω j) (hK i) (hΩ j) (hKO i) hφ R' (hR.trans priceData)
    obtain ⟨Cr,hCr,rotate⟩ := exists_circle_working_material_prices (rv:=dv)
      g (φ i) (K i) (Ω j) (hK i) (hΩ j) (hKO i) hφ P hP.le
    let Rpol := max P (max C Cr)
    have lp : P≤Rpol := le_max_left _ _
    have lc : C≤Rpol := (le_max_left _ _).trans (le_max_right _ _)
    have lr : Cr≤Rpol := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨Cg,hCg,transport⟩ := exists_adjacent_normal_material_prices (n:=dn) (N:=dv)
      g level.1 level.2 Rpol pos (hP.le.trans lp)
    let P' := (1+P)*(1+C+Cm)+Cg
    have bigC : C≤P' := by dsimp only [P']; nlinarith [mul_nonneg hP.le (by positivity : 0≤1+C+Cm)]
    have bigG : Cg≤P' := le_add_of_nonneg_left (by positivity)
    refine ⟨P',hC.trans_le bigC,min δ ε,lt_min hδ hε,?_⟩
    intro data phaseEq cols extra F r₀ r L e₀ hr₀ hL down small init
    subst φ
    let μ := fun a : Fin m => L*(r a:ℝ)
    let st := ordinaryPrefix (n:=dn) data cols F r μ j
    let next := ordinaryStep (n:=dn) data cols st i (r i) (μ i)
    have nextEq : ordinaryPrefix (n:=dn) data cols F r μ (j+1)=next := by
      have hjm : j<m := by omega
      simp only [ordinaryPrefix,dite_eq_left hjm] <;> rfl
    let Eold := P*accumulated r₀ r L e₀ j
    let U := Ω (j+1)
    have sub : U ⊆ Ω j := (inside i).trans (hKO i)
    have old := prev data rfl cols extra F r₀ r L e₀ hr₀ hL down
      (fun l => (small l).trans (min_le_left _ _)) init
    have width := prefix_width_le r₀ r down j i.isLt.le
    have hsp := (down i).trans (width.trans hr₀)
    let inv := ordinaryInventory cols extra
    let e := st.read (cols.measured i)
    let p := st.read cols.spare
    have ev := old.materials (.inl i)
    have sv := old.materials (.inr (.inl ()))
    have hw := (init.amplitude i).1.mono (nested j i.isLt.le)
    have amp (l : Fin m) : WeightedJetBound (g+3) (previousWidth r₀ r j) U (data.amplitude l) R' :=
      fold_weighted (slack.trans top) width (nested (j+1) hj) priceData (init.amplitude l).2
    have bp (l : Fin m) : WeightedJetBound (g+3) (previousWidth r₀ r j) U (fderiv ℝ (data.phase l)) R' :=
      fold_weighted (slack.trans top) width (nested (j+1) hj) priceData (init.phase l)
    have bs := fold_weighted slack le_rfl sub priceF old.raw
    have be := fold_weighted slack le_rfl sub priceF ev.2.1
    have bq := fold_weighted slack le_rfl sub priceF sv.2.1
    have bφ (l : ℕ) (hl : l≤g+1+1) (x : Xᶠ) (hx : x∈U) :
        (previousWidth r₀ r j:ℝ)^l * ‖iteratedFDeriv ℝ (l+1) (data.phase i) x‖ ≤ R' := by
      simpa only [norm_iteratedFDeriv_fderiv] using (bp i).2 l (by omega) x hx
    let active := Finset.univ.filter (fun l : Fin m => l.val<j)
    have bmodel : JetBudget (g+1) (previousWidth r₀ r j) U U (prefixArray data cols st j) R' := by
      have b := heldChart_budget (g+1) (previousWidth r₀ r j) U U (hΩ _) Subset.rfl active
        data.amplitude data.phase (fun l => st.read (cols.measured l)) (fun _=>T) (fun _=>T) (fun _=>T)
        (fun l _ => ⟨((init.amplitude l).1.mono (nested (j+1) hj)).of_le (by simp),
          fold_weighted (by omega) width (nested (j+1) hj) (le_max_left _ _) (init.amplitude l).2⟩)
        (fun l _ => ⟨(((hphase l).fderiv_of_isOpen (m:=∞) (hΩ 0) (by simp)).mono
          (nested (j+1) hj)).of_le (by simp),
          fold_weighted (by omega) width (nested (j+1) hj) (le_max_left _ _) (init.phase l)⟩)
        (fun l _ => ⟨((old.materials (.inl l)).1.mono sub).of_le (by simp),
          fold_weighted (by omega) le_rfl sub (le_max_right _ _) (old.materials (.inl l)).2.1⟩)
      apply b.le
      simp only [Finset.sum_const, nsmul_eq_mul]
      have card : (active.card:ℝ) ≤ (m:ℝ) := by
        exact_mod_cast (show active.card≤m by simpa using Finset.card_le_univ active)
      dsimp only [R']
      nlinarith [mul_le_mul_of_nonneg_right card (by positivity : 0≤((2:ℝ)^(g+1))^3*T^4)]
    have bErr := fold_jets (show g+1≤ordinaryGrade J m j by omega) le_rfl sub le_rfl old.shape
    obtain ⟨hErr,newRaw,rNext,newFirst⟩ := shapeStep U (hΩ _) (inside i) st.F (data.amplitude i)
      e p (prefixArray data cols st j) 0 (r i) (previousWidth r₀ r j) L Eold (down i)
      (width.trans hr₀) hL ((small i).trans (min_le_right _ _)) old.smooth hw ev.1 sv.1
      (fun x hx => old.first x (sub hx)) bs (amp i) be bq bφ bmodel bErr
    have fEq := fold_step_map data cols st i (r i) (μ i)
    change next.F = _ at fEq
    rw [← fEq] at hErr newRaw rNext newFirst
    have regs : ContDiffOn ℝ ∞ (fderiv ℝ st.F) U :=
      (old.smooth.mono sub).fderiv_of_isOpen (m:=∞) (hΩ _) (by simp)
    have regn : ContDiffOn ℝ ∞ (fderiv ℝ next.F) U :=
      (rNext.mono sub).fderiv_of_isOpen (m:=∞) (hΩ _) (by simp)
    let E := (.inl i : Fin m ⊕ (Unit ⊕ χ))
    let S₀ := (.inr (.inl ()) : Fin m ⊕ (Unit ⊕ χ))
    have geom (x : Xᶠ) (hx : x∈U) :
        inner ℝ (e x) (e x)=1 ∧ inner ℝ (p x) (p x)=1 ∧ inner ℝ (e x) (p x)=0 := by
      have hi := nested (j+1) hj hx
      have same : inner ℝ (cols.measured i x) (cols.measured i x)=1 :=
        (init.units i i x hi).trans (ite_eq_left rfl)
      exact ⟨(old.inner E E x (sub hx)).trans same,
        (old.inner S₀ S₀ x (sub hx)).trans (init.spare x hi),
        (old.inner E S₀ x (sub hx)).trans (init.pair i x hi)⟩
    have crossed (x : Xᶠ) (hx : x∈U) (l : Fin m) (hl : l.val<j) :
        inner ℝ (e x) (st.read (cols.measured l) x)=0 ∧
        inner ℝ (p x) (st.read (cols.measured l) x)=0 := by
      have hi := nested (j+1) hj hx
      have diff : i≠l := by rintro rfl; exact (Nat.lt_irrefl _ hl)
      have orth : inner ℝ (cols.measured i x) (cols.measured l x)=0 :=
        (init.units i l x hi).trans (ite_eq_right diff)
      exact ⟨(old.inner E (.inl l) x (sub hx)).trans orth,
        (old.inner S₀ (.inl l) x (sub hx)).trans ((real_inner_comm _ _).trans (init.pair l x hi))⟩
    have ident (x : Xᶠ) (hx : x∈U) :=
      fold_fitted data cols st i (r i) (μ i) x (geom x hx).1 (geom x hx).2.2 (crossed x hx)
    have unused (x : Xᶠ) (hx : x∈U) (v w : Xᶠ) :
        inner ℝ (prefixArray data cols st j x v w) (e x)=0 ∧
        inner ℝ (prefixArray data cols st j x v w) (p x)=0 := by
      simp only [prefixArray,heldChart_apply,sum_inner]
      constructor
      · apply Finset.sum_eq_zero
        intro l hl
        rw [real_inner_smul_left,real_inner_comm (e x) (st.read (cols.measured l) x),(crossed x hx l (Finset.mem_filter.mp hl).2).1,mul_zero]
      · apply Finset.sum_eq_zero
        intro l hl
        rw [real_inner_smul_left,real_inner_comm (p x) (st.read (cols.measured l) x),(crossed x hx l (Finset.mem_filter.mp hl).2).2,mul_zero]
    have hmetric := metricStep U (hΩ _) (inside i) st.F (data.amplitude i) e p (prefixArray data cols st j)
      0 (r i) (previousWidth r₀ r j) L Eold (down i) (width.trans hr₀) hL old.smooth hw ev.1 sv.1
      (fold_weighted (by omega) le_rfl Subset.rfl le_rfl (amp i))
      (fold_weighted (by omega) le_rfl Subset.rfl le_rfl be)
      (fold_weighted (by omega) le_rfl Subset.rfl le_rfl bq)
      (fun x hx => ⟨ev.2.2 x (sub hx),sv.2.2 x (sub hx)⟩) geom unused
      (fold_jets (by omega) le_rfl Subset.rfl le_rfl bErr)
    rw [← fEq] at hmetric
    let θ := fun x : Xᶠ => (r i:ℝ)⁻¹*data.phase i x
    let rot := fun l x => circleRotation (e x) (p x) (θ x) (st.read (inv l) x)
    have inrot (l) (x : Xᶠ) (hx : x∈U) : rot l x ∈ firstJetNormal (fderiv ℝ st.F x) :=
      circleRotation_mem _ _ _ _ _ (ev.2.2 x (sub hx)) (sv.2.2 x (sub hx))
        ((old.materials l).2.2 x (sub hx))
    have bank (l) : ContDiffOn ℝ ∞ (next.read (inv l)) U ∧
        WeightedJetBound g (r i) U (next.read (inv l)) P' ∧
        ∀ x∈U, next.read (inv l) x ∈ firstJetNormal (fderiv ℝ next.F x) := by
      have hx := old.materials l
      obtain ⟨rrot,brot⟩ := rotate (r i) hsp U (inside i) e p (st.read (inv l)) ev.1 sv.1 hx.1
        (fold_weighted (by omega) (down i) sub le_rfl ev.2.1)
        (fold_weighted (by omega) (down i) sub le_rfl sv.2.1)
        (fold_weighted (by omega) (down i) sub le_rfl hx.2.1)
      have use := transport (r i) U U (hΩ _) Subset.rfl (fderiv ℝ st.F) (fderiv ℝ next.F) (rot l)
        regs regn (rrot.mono sub) (fun x hx => old.first x (sub hx)) (fun x hx => (newFirst x hx).1.le)
        (inrot l) (fold_weighted (by omega) (down i) sub lp old.raw)
        (fold_weighted (by omega) le_rfl Subset.rfl lc newRaw)
        (fold_weighted le_rfl le_rfl Subset.rfl lr brot)
      have funEq : next.read (inv l) = fun x => actualPolarOperator
          (firstJetNormal (fderiv ℝ next.F x)).starProjection
          (firstJetNormal (fderiv ℝ st.F x)).starProjection (rot l x) :=
        funext (fold_step_read data cols st i (r i) (μ i) (inv l))
      rw [funEq]
      exact ⟨use.1,fold_weighted le_rfl le_rfl Subset.rfl bigG use.2,fun x hx =>
        step_material_mem _ _ _ pos (old.first x (sub hx)) (newFirst x hx).1.le⟩
    have inner' (l l') (x : Xᶠ) (hx : x∈U) :
        inner ℝ (next.read (inv l) x) (next.read (inv l') x) =
          inner ℝ (inv l x) (inv l' x) := by
      rw [fold_step_read,fold_step_read]
      exact (fold_polar_inner _ _ level.1 level.2 pos (old.first x (sub hx)) (newFirst x hx).1.le
        (rot l x) (rot l' x) (inrot l x hx) (inrot l' x hx)).trans
        ((circleRotation_inner (e x) (p x) (θ x) (geom x hx).1 (geom x hx).2.1 (geom x hx).2.2
          _ _).trans (old.inner l l' x (sub hx)))
    have he := accumulated_nonneg r₀ r L e₀ hL.le init.shape.2.1 j
    have ratio : 0 ≤ (r i:ℝ)/(previousWidth r₀ r j:ℝ) :=
      div_nonneg (r i).property.le (previousWidth r₀ r j).property.le
    have muPos : 0 ≤ μ i := mul_nonneg hL.le (r i).property.le
    have out («D» : ℝ) (hd : 0≤«D») (hb : «D»≤1+C+Cm) :
        «D»*(Eold+(r i:ℝ)/(previousWidth r₀ r j:ℝ)+μ i) ≤ P'*accumulated r₀ r L e₀ (j+1) := by
      have h1 : «D»*P ≤ P' := by
        dsimp only [P']
        nlinarith [mul_le_mul_of_nonneg_right hb hP.le]
      have h2 : «D» ≤ P' := by
        dsimp only [P']
        nlinarith [mul_nonneg hP.le (by positivity : 0≤1+C+Cm)]
      rw [accumulated,dite_eq_left (show j<m by omega)]
      change «D»*(P*accumulated r₀ r L e₀ j+_+μ i) ≤ P'*(accumulated r₀ r L e₀ j+(_+μ i))
      nlinarith [mul_le_mul_of_nonneg_right h1 he,mul_le_mul_of_nonneg_right h2 ratio,
        mul_le_mul_of_nonneg_right h2 muPos]
    have hwidth : previousWidth r₀ r (j+1)=r i := previousWidth_succ r₀ r i
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [nextEq]; exact rNext.mono sub
    · rw [nextEq]; exact fun x hx => (newFirst x hx).2
    · rw [nextEq,hwidth]; exact fold_weighted (by omega) le_rfl Subset.rfl bigC newRaw
    · dsimp only; rw [nextEq,hwidth]; exact bank
    · dsimp only; rw [nextEq]; exact inner'
    · dsimp only
      rw [nextEq,hwidth]
      apply ordinary_budget_congr (hΩ _) (fun x hx => by
        change L⁻¹ • nativeSecondFormArray next.F x - prefixArray data cols next (j+1) x = _
        rw [ident x hx])
      exact fold_jets (show g≤g+1 by omega) le_rfl Subset.rfl (out C hC.le (by linarith)) hErr
    · intro l hl
      have eq : l=i := Fin.ext (by dsimp only [i]; omega)
      subst l
      dsimp only
      rw [nextEq,hwidth]
      exact hmetric.le (out Cm hCm.le (by linarith))
    · intro l hl
      have eq : l=i := Fin.ext (by dsimp only [i]; omega)
      subst l
      dsimp only
      rw [nextEq]
      exact fun x hx => (newFirst x hx).1

theorem exists_ordinary_prefix_prices (J : ℕ) (data : Recipe Xᶠ m k)
    (Ω : ℕ → Set Xᶠ) (K : Fin m → Set Xᶠ) (hΩ : ∀j, IsOpen (Ω j))
    (hK : ∀i, IsCompact (K i)) (hKO : ∀i, K i ⊆ Ω i.val)
    (inside : ∀i, Ω (i.val+1) ⊆ K i)
    (hphase : ∀i, ContDiffOn ℝ ∞ (data.phase i) (Ω 0))
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∀ j ≤ m, ∃ P > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ (cols : InitialColumns Xᶠ dv m k) (extra : χ → Xᶠ → Vᶠ) (F : Xᶠ → Vᶠ)
        (r₀ : Scale) (r : Fin m → Scale) (L e₀ : ℝ), (r₀:ℝ)≤1 → 0<L →
        (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) → (∀ i, L*(r i:ℝ)≤δ) →
        OrdinaryStart J data cols extra F (Ω 0) r₀ L B a R e₀ →
        OrdinaryPrefixBound J j data cols extra F Ω r₀ r L B a e₀ P := by
  intro j hj
  obtain ⟨P,hP,δ,hδ,step⟩ := exists_ordinary_prefix_prices_uniform (k:=k) (dv:=dv) (χ:=χ)
    J data.phase Ω K hΩ hK hKO inside hphase B a R ha hR j hj
  exact ⟨P,hP,δ,hδ,step data rfl⟩

/-- Simultaneous early prices for every prefix of a single actual history.
Only after this purchase are the ordinary ratios, the common slope A/r₀,
the initial map, the weighted materials and the initial error instantiated. -/
theorem exists_ordinary_history_prices_uniform (J : ℕ) (φ : Fin m → Xᶠ → ℝ)
    (Ω : ℕ → Set Xᶠ) (K : Fin m → Set Xᶠ) (hΩ : ∀j, IsOpen (Ω j))
    (hK : ∀i, IsCompact (K i)) (hKO : ∀i, K i ⊆ Ω i.val)
    (inside : ∀i, Ω (i.val+1) ⊆ K i)
    (hphase : ∀i, ContDiffOn ℝ ∞ (φ i) (Ω 0))
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ C > (0:ℝ), ∃ Amax > (0:ℝ), ∀ data : Recipe Xᶠ m k, data.phase=φ → ∀ (r₀ : Scale) (r : Fin m → Scale) (A e₀ : ℝ),
      (r₀:ℝ)≤1 → 0<A → A≤Amax → (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) →
      let L := A/(r₀:ℝ)
      ∀ (cols : InitialColumns Xᶠ dv m k) (extra : χ → Xᶠ → Vᶠ) (F : Xᶠ → Vᶠ),
      OrdinaryStart J data cols extra F (Ω 0) r₀ L B a R e₀ →
      ∀ j ≤ m, OrdinaryPrefixBound J j data cols extra F Ω r₀ r L B a e₀ C := by
  classical
  have pick (i : Fin (m+1)) := exists_ordinary_prefix_prices_uniform (dv:=dv) (χ:=χ) (k:=k)
    J φ Ω K hΩ hK hKO inside hphase B a R ha hR i.val (by omega)
  choose P hP δ hδ step using pick
  let C := 1+∑ i, P i
  let Amax := (1+∑ i, (δ i)⁻¹)⁻¹
  have dc : 0 < 1+∑ i, (δ i)⁻¹ :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => (inv_pos.mpr (hδ i)).le))
  have cpos : 0<C := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => (hP i).le))
  refine ⟨C,cpos,Amax,inv_pos.mpr dc,?_⟩
  intro data hsame r₀ r A e₀ hr₀ hA hcap down L cols extra F init j hj
  let z : Fin (m+1) := ⟨j,by omega⟩
  have cap : Amax≤δ z := by
    have one : (δ z)⁻¹ ≤ ∑ i, (δ i)⁻¹ :=
      Finset.single_le_sum (fun i _ => (inv_pos.mpr (hδ i)).le) (Finset.mem_univ z)
    calc
      _ ≤ ((δ z)⁻¹)⁻¹ := (inv_le_inv₀ dc (inv_pos.mpr (hδ z))).2 (by linarith)
      _ = _ := inv_inv _
  have Lpos : 0<L := div_pos hA r₀.property
  have hrmax (i : Fin m) : (r i:ℝ)≤r₀ := (down i).trans (prefix_width_le r₀ r down i.val i.isLt.le)
  have small (i : Fin m) : L*(r i:ℝ)≤δ z := by
    calc
      _ ≤ L*(r₀:ℝ) := mul_le_mul_of_nonneg_left (hrmax i) Lpos.le
      _ = A := div_mul_cancel₀ _ r₀.property.ne'
      _ ≤ δ z := hcap.trans cap
  have h := step z data hsame cols extra F r₀ r L e₀ hr₀ Lpos down small init
  have bound : P z ≤ C :=
    (Finset.single_le_sum (fun i _ => (hP i).le) (Finset.mem_univ z)).trans (le_add_of_nonneg_left zero_le_one)
  have e := accumulated_nonneg r₀ r L e₀ Lpos.le init.shape.2.1 j
  refine ⟨h.smooth,h.first,fold_weighted le_rfl le_rfl Subset.rfl bound h.raw,
    fun l => ⟨(h.materials l).1,fold_weighted le_rfl le_rfl Subset.rfl bound (h.materials l).2.1,
      (h.materials l).2.2⟩,h.inner,h.shape.le (mul_le_mul_of_nonneg_right bound e),
    fun i hi => (h.stage i hi).le (mul_le_mul_of_nonneg_right bound e),h.gap⟩

theorem exists_ordinary_history_prices (J : ℕ) (data : Recipe Xᶠ m k)
    (Ω : ℕ → Set Xᶠ) (K : Fin m → Set Xᶠ) (hΩ : ∀j, IsOpen (Ω j))
    (hK : ∀i, IsCompact (K i)) (hKO : ∀i, K i ⊆ Ω i.val)
    (inside : ∀i, Ω (i.val+1) ⊆ K i)
    (hphase : ∀i, ContDiffOn ℝ ∞ (data.phase i) (Ω 0))
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ C > (0:ℝ), ∃ Amax > (0:ℝ), ∀ (r₀ : Scale) (r : Fin m → Scale) (A e₀ : ℝ),
      (r₀:ℝ)≤1 → 0<A → A≤Amax → (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) →
      let L := A/(r₀:ℝ)
      ∀ (cols : InitialColumns Xᶠ dv m k) (extra : χ → Xᶠ → Vᶠ) (F : Xᶠ → Vᶠ),
      OrdinaryStart J data cols extra F (Ω 0) r₀ L B a R e₀ →
      ∀ j ≤ m, OrdinaryPrefixBound J j data cols extra F Ω r₀ r L B a e₀ C := by
  obtain ⟨C,hC,cap,hcap,step⟩ := exists_ordinary_history_prices_uniform (k:=k) (dv:=dv) (χ:=χ)
    J data.phase Ω K hΩ hK hKO inside hphase B a R ha hR
  exact ⟨C,hC,cap,hcap,step data rfl⟩

end OrdinaryChartFold

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section RawMaterialBank

open Set GlobalEmbedding.Paper
open scoped ContDiff
variable {bn bN : ℕ}
local notation "Xₘ" => EuclideanSpace ℝ (Fin bn)
local notation "Vₘ" => EuclideanSpace ℝ (Fin bN)

private theorem bank_finite_columns {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J k : ℕ} {r : Scale} {O S : Set Xₘ} (hO : IsOpen O) (hSO : S ⊆ O)
    {R : ℝ} (hR : 0≤R) (f : Fin k → Xₘ → Y)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) O) (bf : ∀ i, WeightedJetBound J r S (f i) R) :
    ContDiffOn ℝ ∞ (fun x i => f i x) O ∧ WeightedJetBound J r S (fun x i => f i x) R := by
  let bank := fun x i => f i x
  have reg : ContDiffOn ℝ ∞ bank O := contDiffOn_pi.2 hf
  refine ⟨reg,hR,?_⟩
  intro j hj x hx
  have deriv : iteratedFDeriv ℝ j bank x =
      ContinuousMultilinearMap.pi (fun i : Fin k => iteratedFDeriv ℝ j (f i) x) := by
    apply ContinuousMultilinearMap.ext
    intro u
    funext i
    let read : (Fin k → Y) →L[ℝ] Y := ContinuousLinearMap.proj i
    have row := read.iteratedFDeriv_comp_left (reg.contDiffAt (hO.mem_nhds (hSO hx)))
      (by simp : (j:ℕ∞ω)≤∞)
    exact (congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Xₘ) Y => T u) row).symm
  change (r:ℝ)^j * ‖iteratedFDeriv ℝ j bank x‖ ≤ R
  rw [deriv,ContinuousMultilinearMap.opNorm_pi,mul_comm,← le_div_iff₀ (pow_pos r.property j)]
  apply (pi_norm_le_iff_of_nonneg (div_nonneg hR (pow_nonneg r.property.le _))).2
  intro i
  apply (le_div_iff₀ (pow_pos r.property j)).2
  simpa only [mul_comm] using (bf i).2 j hj x hx

private theorem bank_pair {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {J : ℕ} {r : Scale} {O S : Set Xₘ}
    (hO : IsOpen O) (hSO : S ⊆ O) {R : ℝ} {f : Xₘ → Y} {g : Xₘ → Z}
    (hf : ContDiffOn ℝ ∞ f O ∧ WeightedJetBound J r S f R)
    (hg : ContDiffOn ℝ ∞ g O ∧ WeightedJetBound J r S g R) :
    ContDiffOn ℝ ∞ (fun x => (f x,g x)) O ∧ WeightedJetBound J r S (fun x => (f x,g x)) R := by
  refine ⟨hf.1.prodMk hg.1,hf.2.1,?_⟩
  intro j hj x hx
  have nh := hO.mem_nhds (hSO hx)
  rw [iteratedFDeriv_prodMk (hf.1.contDiffAt nh) (hg.1.contDiffAt nh)
    (by simp : (j:ℕ∞ω)≤∞),ContinuousMultilinearMap.opNorm_prod,
    mul_max_of_nonneg _ _ (pow_nonneg r.property.le j)]
  exact max_le (hf.2.2 j hj x hx) (hg.2.2 j hj x hx)

private theorem pulse_raw_of_columns (J k : ℕ) (r : Scale) (O S : Set Xₘ)
    (hO : IsOpen O) (hSO : S ⊆ O) (R : ℝ) (hR : 0≤R) (p : Xₘ → Vₘ)
    (w : Fin k → Xₘ → ℝ) (v : Fin k → Xₘ → Vₘ) (b : Xₘ → ℝ)
    (hp : ContDiffOn ℝ ∞ p O) (hw : ∀ i, ContDiffOn ℝ ∞ (w i) O)
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun x => w i x • v i x) O) (hb : ContDiffOn ℝ ∞ b O)
    (bp : WeightedJetBound J r S p R) (bw : ∀ i, WeightedJetBound J r S (w i) R)
    (bv : ∀ i, WeightedJetBound J r S (fun x => w i x • v i x) R) (bb : WeightedJetBound J r S b R) :
    let raw : Xₘ → PulseProfileBudget.Raw Vₘ k := fun x =>
      (p x,(fun i => w i x),(fun i => w i x • v i x),b x)
    ContDiffOn ℝ ∞ raw O ∧ WeightedJetBound J r S raw R := by
  intro raw
  have weights := bank_finite_columns hO hSO hR w hw bw
  have weak := bank_finite_columns hO hSO hR (fun i x => w i x • v i x) hv bv
  exact bank_pair hO hSO ⟨hp,bp⟩ (bank_pair hO hSO weights (bank_pair hO hSO weak ⟨hb,bb⟩))

/-- Read the physical spare, scalar weights and weighted weak columns through
the actual working map. The sup norms of finite products preserve the
common price through every order, including for an empty weak family. -/
theorem pulse_raw_of_transported_columns (J k : ℕ) (r : Scale) (O S : Set Xₘ)
    (hO : IsOpen O) (hSO : S ⊆ O) (R : ℝ) (hR : 0≤R)
    (G : Xₘ → Vₘ →L[ℝ] Vₘ) (spare : Xₘ → Vₘ) (w : Fin k → Xₘ → ℝ)
    (v : Fin k → Xₘ → Vₘ) (b : Xₘ → ℝ)
    (hp : ContDiffOn ℝ ∞ (fun x => G x (spare x)) O)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) O)
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun x => G x (w i x • v i x)) O)
    (hb : ContDiffOn ℝ ∞ b O)
    (bp : WeightedJetBound J r S (fun x => G x (spare x)) R)
    (bw : ∀ i, WeightedJetBound J r S (w i) R)
    (bv : ∀ i, WeightedJetBound J r S (fun x => G x (w i x • v i x)) R)
    (bb : WeightedJetBound J r S b R) :
    let weights := fun x i => w i x
    let weak := fun x i => w i x • G x (v i x)
    let raw : Xₘ → PulseProfileBudget.Raw Vₘ k := fun x => (G x (spare x),weights x,weak x,b x)
    (ContDiffOn ℝ ∞ weights O ∧ WeightedJetBound J r S weights R) ∧
      (ContDiffOn ℝ ∞ weak O ∧ WeightedJetBound J r S weak R) ∧
      (ContDiffOn ℝ ∞ raw O ∧ WeightedJetBound J r S raw R) := by
  intro weights weak raw
  have vw (i : Fin k) : (fun x => w i x • G x (v i x)) =
      (fun x => G x (w i x • v i x)) := funext (fun x => (map_smul (G x) _ _).symm)
  have rweak (i : Fin k) : ContDiffOn ℝ ∞ (fun x => w i x • G x (v i x)) O := by
    rw [vw i]; exact hv i
  have bweak (i : Fin k) : WeightedJetBound J r S (fun x => w i x • G x (v i x)) R := by
    rw [vw i]; exact bv i
  refine ⟨bank_finite_columns hO hSO hR w hw bw,
    bank_finite_columns hO hSO hR (fun i x => w i x • G x (v i x)) rweak bweak,?_⟩
  exact pulse_raw_of_columns J k r O S hO hSO R hR (fun x => G x (spare x)) w
    (fun i x => G x (v i x)) b hp hw rweak hb bp bw bweak bb

end RawMaterialBank

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Manifold
open scoped ContDiff
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

/-- In the Euclidean source the chosen chart of the global pulse is the
identity chart itself; hence no differentiability outside a working window
is needed to identify its physical formula. -/
theorem pulseStep_euclidean (n N m k : ℕ) (data : Recipe (E n) m k)
    (cols : InitialColumns (E n) N m k) (h : State (E n) N) (r : Scale) (μ : ℝ) :
    (pulseStep (n:=n) data cols h r μ).F =
      PulsePhysicalStage.physicalMap h.F (2*Real.pi) (pulseK data cols h)
        data.pulseAmplitude data.pulsePhase r μ := by
  funext x
  change PulseChartConsistency.chartMap h.F (2*Real.pi) (pulseK data cols h)
    data.pulseAmplitude data.pulsePhase r μ (chartAt (E n) x) (chartAt (E n) x x) = _
  rw [chartAt_self_eq] <;> rfl

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section FullChartFamily

open Set Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar PolarGap
open NativeAccelerationJets NativeTangentialLeakageJets PulseStageMetricBudget
open scoped ContDiff BigOperators InnerProductSpace
variable {dn dv m k : ℕ}
local notation "Xₕ₆" => E dn
local notation "Vₕ₆" => E dv
local notation "Hₕ₆" => Xₕ₆ →L[ℝ] Xₕ₆ →L[ℝ] Vₕ₆

/-- The old held tensor and the actual angular acceleration use one and
the same adjacent polar, computed from the graph produced by the pulse. -/
def pulseFittedArray (data : Recipe Xₕ₆ m k) (cols : InitialColumns Xₕ₆ dv m k)
    (st : State Xₕ₆ dv) (s : Scale) (μ : ℝ) (x : Xₕ₆) : Hₕ₆ :=
  let next := pulseStep (n:=dn) data cols st s μ
  let ξ := fderiv ℝ data.pulsePhase x
  postTensor (actualPolarOperator (firstJetNormal (fderiv ℝ next.F x)).starProjection
      (firstJetNormal (fderiv ℝ st.F x)).starProjection)
    (prefixArray data cols st m x + ξ.smulRight (ξ.smulRight
      (data.pulseAmplitude x • pulseK data cols st (x,(s:ℝ)⁻¹ * data.pulsePhase x))))

/-- End of the ordinary prefixes and of the single spare pulse on one
physical chart. All windows refer to the common history constructed from
the same initial map and its transported columns. -/
theorem exists_preterminal_chart_history_budget_uniform (J : ℕ) (φ : Fin m → Xₕ₆ → ℝ) (ψ : Xₕ₆ → ℝ)
    (Ω : ℕ → Set Xₕ₆) (K : Fin m → Set Xₕ₆) (hΩ : ∀j, IsOpen (Ω j))
    (hK : ∀i, IsCompact (K i)) (hKO : ∀i, K i ⊆ Ω i.val)
    (inside : ∀i, Ω (i.val+1) ⊆ K i)
    (hφ : ∀i, ContDiffOn ℝ ∞ (φ i) (Ω 0))
    (Kp : Set Xₕ₆) (hKp : IsCompact Kp) (hpK : Kp⊆Ω m)
    (hψ : ContDiffOn ℝ ∞ ψ (Ω m))
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ), ∀ data : Recipe Xₕ₆ m k, data.phase=φ → data.pulsePhase=ψ →
    ∀ (r₀ : Scale) (r : Fin m → Scale) (s : Scale) (A e₀ : ℝ),
      (r₀:ℝ)≤1 → 0<A → A≤Amax → (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) →
      (s:ℝ)≤previousWidth r₀ r m →
    ∀ (U : Set Xₕ₆), IsOpen U → U⊆Kp →
    ∀ (cols : InitialColumns Xₕ₆ dv m k) (F : Xₕ₆ → Vₕ₆),
      let L := A/(r₀:ℝ)
      let μ := L*(s:ℝ)
      let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) m
      let next := realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
      let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
      OrdinaryStart J data cols startWeak F (Ω 0) r₀ L B a R e₀ →
      (∀ x∈Ω 0, ∀ i, |data.weight i x|≤1) →
      (∀ x∈Ω 0, ∀ i, data.weight i x≠0 →
        inner ℝ (cols.spare x) (cols.weak i x)=0 ∧ inner ℝ (cols.weak i x) (cols.weak i x)=1 ∧
        ∀ l, inner ℝ (cols.measured l x) (cols.weak i x)=0) →
      (∀ i, ContDiffOn ℝ ∞ (data.weight i) (Ω 0) ∧
        WeightedJetBound (J+3) r₀ (Ω 0) (data.weight i) R) →
      ContDiffOn ℝ ∞ data.pulseAmplitude (Ω 0) →
      WeightedJetBound (J+3) r₀ (Ω 0) data.pulseAmplitude R →
      (∀ x∈U, ∑ i, data.weight i x = 1) →
      (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
      JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
      JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
        PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
      WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
      (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
        fderiv ℝ next.F x∈FirstJetClass.firstJets
          (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
      (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
        WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
        ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x)) := by
  classical
  obtain ⟨P,hP,ε,hε,ordinary⟩ := exists_ordinary_history_prices_uniform (dv:=dv) (χ:=Fin k) (k:=k)
    J φ Ω K hΩ hK hKO inside hφ B a R ha hR
  let M := max R P
  let cls := ordinaryReserves B a m
  have hp : P≤M := le_max_right _ _
  have hr : R≤M := le_max_left _ _
  have hM := hR.trans hr
  have hc : 0<cls.2 := floor_pos B a ha m
  obtain ⟨Cs,hCs,δ,hδ,shape⟩ := PulseStageShapeBudget.exists_prepaid_physical_pulse_step (fsV:=dv)
    (J+1) k ψ Kp (Ω m) hKp (hΩ _) hpK hψ cls.1 cls.2 M P hc hM hP.le
  obtain ⟨Cm,hCm,metric⟩ := exists_physical_pulse_metric_budget (N:=dv) (J+1) k
    ψ Kp (Ω m) hKp (hΩ _) hpK hψ cls.1 cls.2 M P hc hM hP.le
  obtain ⟨Cr,hCr,rotate⟩ := exists_pulse_working_material_prices (rv:=dv) (J+1) k
    ψ Kp (Ω m) hKp (hΩ _) hpK hψ M hM
  let W := max M (max Cs Cr)
  have wM : M≤W := le_max_left _ _
  have ws : Cs≤W := (le_max_left _ _).trans (le_max_right _ _)
  have wr : Cr≤W := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cg,hCg,polar⟩ := exists_adjacent_normal_material_prices (N:=dv)
    (J+1) cls.1 cls.2 W hc (hM.trans wM)
  let C := max Cs (max Cm Cg)
  have cs : Cs≤C := le_max_left _ _
  have cm : Cm≤C := (le_max_left _ _).trans (le_max_right _ _)
  have cg : Cg≤C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨P,hP,C,hCs.trans_le cs,min ε (min δ 1),lt_min hε (lt_min hδ zero_lt_one),?_⟩
  intro data hphase hpulse
  subst φ
  subst ψ
  intro r₀ r s A e₀ hr₀ hA hcap down endWidth U hU hUK cols F L μ weak st next cap init weightAbs weakGeom hwt rb bb part
  have stages := ordinary data rfl r₀ r A e₀ hr₀ hA (hcap.trans (min_le_left _ _)) down cols weak F init
  have old := stages m le_rfl
  let rprev := previousWidth r₀ r m
  have prior := prefix_width_le r₀ r down m le_rfl
  have unitWidth := prior.trans hr₀
  have Lpos : 0<L := div_pos hA r₀.property
  have μpos : 0<μ := mul_pos Lpos s.property
  have μA : μ ≤ A := (mul_le_mul_of_nonneg_left (endWidth.trans prior) Lpos.le).trans_eq
    (div_mul_cancel₀ _ r₀.property.ne')
  have small := (μA.trans hcap).trans (min_le_right _ _)
  have sub : U⊆Ω m := hUK.trans hpK
  have into (j : ℕ) (hj : j≤m) : Ω j ⊆ Ω 0 := by
    induction j with
    | zero => exact Subset.rfl
    | succ j ih =>
      let i : Fin m := ⟨j,by omega⟩
      exact ((inside i).trans (hKO i)).trans (ih (by omega))
  have enter := into m le_rfl
  have slack : J+3 ≤ ordinaryGrade J m m := by simp [ordinaryGrade] <;> omega
  let inv := ordinaryInventory cols weak
  let spare := st.read cols.spare
  let v := fun l => st.read (cols.weak l)
  let S₀ := (.inr (.inl ()) : Fin m ⊕ (Unit ⊕ Fin k))
  let weakId := fun l : Fin k => (.inr (.inr l) : Fin m ⊕ (Unit ⊕ Fin k))
  have inSpare := old.materials S₀
  have allRaw := pulse_raw_of_transported_columns (J+3) k rprev (Ω m) U (hΩ _) sub M hM
    st.G cols.spare data.weight cols.weak data.pulseAmplitude inSpare.1
    (fun l => (hwt l).1.mono enter) (fun l => (old.materials (weakId l)).1) (rb.mono enter)
    (fold_weighted slack le_rfl sub hp inSpare.2.1)
    (fun l => fold_weighted le_rfl prior (sub.trans enter) hr (hwt l).2)
    (fun l => fold_weighted slack le_rfl sub hp (old.materials (weakId l)).2.1)
    (fold_weighted le_rfl prior (sub.trans enter) hr bb)
  have bDF := fold_weighted slack le_rfl sub hp old.raw
  let model := prefixArray data cols st m
  let amount := accumulated r₀ r L e₀ m
  have posE : 0≤amount := accumulated_nonneg r₀ r L e₀ Lpos.le init.shape.2.1 m
  have error : JetBudget (J+1) rprev (Ω m) U (oldError st.F L model) (P*amount) :=
    ⟨old.shape.1.of_le (by exact_mod_cast (show J+1≤ordinaryGrade J m m by omega)),
      fold_weighted (by omega) le_rfl sub le_rfl old.shape.2⟩
  let physical := PulsePhysicalStage.physicalMap st.F (2*Real.pi) (pulseK data cols st)
    data.pulseAmplitude data.pulsePhase s μ
  have nextStep : next = pulseStep (n:=dn) data cols st s μ := by
    simp only [next,st,realize,if_neg (Nat.not_succ_le_self _)]
  have nextF : next.F=physical := (congrArg State.F nextStep).trans (pulseStep_euclidean dn dv m k data cols st s μ)
  obtain ⟨shapeBound,newRaw,smoothNew,newDoor⟩ := shape U hU hUK st.F spare data.weight v data.pulseAmplitude
    model s rprev L amount endWidth unitWidth Lpos (small.trans (min_le_left _ _)) posE old.smooth
    allRaw.2.2.1 old.first bDF allRaw.2.2.2 part error
  have priceNN : 0≤amount+(s:ℝ)/(rprev:ℝ)+μ :=
    add_nonneg (add_nonneg posE (div_nonneg s.property.le rprev.property.le)) μpos.le
  have readWeak (l : Fin k) (x : Xₕ₆) :
      st.read (inv (weakId l)) x = data.weight l x • v l x := map_smul (st.G x) _ _
  have innerWeak (l) (z : Fin k) (x : Xₕ₆) (hx : x∈Ω m) (hz : data.weight z x≠0) :
      inner ℝ (st.read (inv l) x) (v z x)=inner ℝ (inv l x) (cols.weak z x) := by
    have h := old.inner l (weakId z) x hx
    rw [readWeak] at h
    change inner ℝ (st.read (inv l) x) (data.weight z x • v z x) =
      inner ℝ (inv l x) (data.weight z x • cols.weak z x) at h
    simp only [real_inner_smul_right] at h
    exact mul_left_cancel₀ hz h
  have geometry (x : Xₕ₆) (hx : x∈Ω m) : inner ℝ (spare x) (spare x)=1 ∧
      (∀ l, |data.weight l x|≤1) ∧ (∀ l, data.weight l x≠0 →
        inner ℝ (spare x) (v l x)=0 ∧ inner ℝ (v l x) (v l x)=1) := by
    refine ⟨(old.inner S₀ S₀ x hx).trans (init.spare x (enter hx)),weightAbs x (enter hx),?_⟩
    intro l hl
    have hh := innerWeak (weakId l) l x hx hl
    rw [readWeak] at hh
    change inner ℝ (data.weight l x • v l x) (v l x) =
      inner ℝ (data.weight l x • cols.weak l x) (cols.weak l x) at hh
    simp only [real_inner_smul_left] at hh
    exact ⟨(innerWeak S₀ l x hx hl).trans (weakGeom x (enter hx) l hl).1,
      (mul_left_cancel₀ hl hh).trans (weakGeom x (enter hx) l hl).2.1⟩
  have normal (x : Xₕ₆) (hx : x∈Ω m) :
      spare x∈firstJetNormal (fderiv ℝ st.F x) ∧
      ∀ l, data.weight l x≠0 → v l x∈firstJetNormal (fderiv ℝ st.F x) := by
    refine ⟨inSpare.2.2 x hx,?_⟩
    intro l hl
    have weighted := (old.materials (weakId l)).2.2 x hx
    rw [readWeak] at weighted
    have back := (firstJetNormal (fderiv ℝ st.F x)).smul_mem (data.weight l x)⁻¹ weighted
    simpa only [smul_smul,inv_mul_cancel₀ hl,one_smul] using back
  have unused (x : Xₕ₆) (hx : x∈Ω m) (z w : Xₕ₆) :
      inner ℝ (model x z w) (spare x)=0 ∧
      ∀ l, data.weight l x≠0 → inner ℝ (model x z w) (v l x)=0 := by
    simp only [model,prefixArray,heldChart_apply,sum_inner]
    constructor
    · apply Finset.sum_eq_zero
      intro l _
      have hpair : inner ℝ (st.read (cols.measured l) x) (spare x) = 0 :=
        (old.inner (.inl l) S₀ x hx).trans (init.pair l x (enter hx))
      rw [real_inner_smul_left,hpair,mul_zero]
    · intro l hl
      apply Finset.sum_eq_zero
      intro j _
      have hpair : inner ℝ (st.read (cols.measured j) x) (v l x) = 0 :=
        (innerWeak (.inl j) l x hx hl).trans ((weakGeom x (enter hx) l hl).2.2 j)
      rw [real_inner_smul_left,hpair,mul_zero]
  let pt := fun y : Xₕ₆ => (0:Xₕ₆)+(s:ℝ) • y
  let O := pt ⁻¹' U
  have aff : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul _)
  have hO : IsOpen O := hU.preimage aff.continuous
  have onto : pt '' O=U := by
    apply Subset.antisymm
    · rintro _ ⟨_,hy,rfl⟩; exact hy
    · intro x hx
      have back : pt ((s:ℝ)⁻¹ • x)=x := by simp [pt,smul_smul,s.property.ne']
      exact ⟨_,show pt ((s:ℝ)⁻¹ • x)∈U by rwa [back],back⟩
  have rawJ : WeightedJetBound (J+1+1) rprev (pt '' O)
      (fun x => ((spare x,(fun i => data.weight i x),(fun i => data.weight i x • v i x),data.pulseAmplitude x)
        : PulseProfileBudget.Raw Vₕ₆ k)) M := by
    rw [onto]
    exact fold_weighted (by omega) le_rfl Subset.rfl le_rfl allRaw.2.2.2
  have slopeJ : WeightedJetBound (J+1+1) rprev (pt '' O) (fderiv ℝ st.F) M := by
    rw [onto]
    exact fold_weighted (by omega) le_rfl Subset.rfl le_rfl bDF
  have metricPaid := metric st.F spare data.weight v data.pulseAmplitude model 0 s rprev L μ amount O O
    hO Subset.rfl (fun _ hy => sub hy) (fun _ hy => hUK hy) endWidth unitWidth Lpos rfl
    (small.trans (min_le_right _ _)) posE old.smooth allRaw.2.2.1 old.first slopeJ rawJ
    (onto.symm ▸ error) (fun y hy => part _ hy) (fun y hy => normal _ (sub hy))
    (fun y hy z w => unused _ (sub hy) z w)
  let stageError := fun x => (μ^2)⁻¹ • (nativeChartGramForm (fderiv ℝ physical x) -
    nativeChartGramForm (fderiv ℝ st.F x)) -
    PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x
  have physicalMetric : JetBudget (J+1) s U U stageError (Cm*(amount+(s:ℝ)/(rprev:ℝ)+μ)) :=
    ordinary_physical_budget 0 s stageError _ metricPaid.1
  let angles := fun x : Xₕ₆ => (s:ℝ)⁻¹ * data.pulsePhase x
  let unit := fun x : Xₕ₆ => PulseWindowRotation.unitDirection (pulseK data cols st (x,angles x))
  let rot := fun l x => PulseRotation.rotation (spare x) (unit x) (st.read (inv l) x)
  have rotNormal (l) (x : Xₕ₆) (hx : x∈U) : rot l x∈firstJetNormal (fderiv ℝ st.F x) := by
    let H := firstJetNormal (fderiv ℝ st.F x)
    have hnorm := normal x (sub hx)
    have hacc : pulseK data cols st (x,angles x) ∈ H :=
      weightedAcceleration_mem H (spare x) (fun z => data.weight z x) (fun z => v z x) (angles x)
        hnorm.1 hnorm.2
    exact pulseRotation_mem H (spare x) (unit x) _ hnorm.1 (H.smul_mem _ hacc)
      ((old.materials l).2.2 x (sub hx))
  have readNext (l) : next.read (inv l) = fun x => actualPolarOperator
      (firstJetNormal (fderiv ℝ physical x)).starProjection
      (firstJetNormal (fderiv ℝ st.F x)).starProjection (rot l x) := by
    funext x
    rw [←nextF,nextStep]
    dsimp only [State.read,pulseStep,normalTransport,ContinuousLinearMap.comp_apply]
    simp only [normal_eq_physical] <;> rfl
  have moved (l) : ContDiffOn ℝ ∞ (next.read (inv l)) U ∧
      WeightedJetBound (J+1) s U (next.read (inv l)) C ∧
      ∀ x∈U, next.read (inv l) x∈firstJetNormal (fderiv ℝ next.F x) := by
    have hl := old.materials l
    have rc := rotate s (endWidth.trans unitWidth) U hUK spare data.weight v (st.read (inv l))
      inSpare.1 allRaw.1.1 allRaw.2.1.1 hl.1 geometry
      (fold_weighted (by omega) endWidth sub hp inSpare.2.1)
      (fold_weighted (by omega) endWidth Subset.rfl le_rfl allRaw.1.2)
      (fold_weighted (by omega) endWidth Subset.rfl le_rfl allRaw.2.1.2)
      (fold_weighted (by omega) endWidth sub hp hl.2.1)
    have pay := polar s U U hU Subset.rfl (fderiv ℝ st.F) (fderiv ℝ physical) (rot l)
      ((old.smooth.mono sub).fderiv_of_isOpen (m:=∞) hU (by simp))
      (smoothNew.fderiv_of_isOpen (m:=∞) hU (by simp)) (rc.1.mono sub)
      (fun x hx => old.first x (sub hx)) (fun x hx => (newDoor x hx).1.le) (rotNormal l)
      (fold_weighted (by omega) endWidth Subset.rfl wM bDF)
      (fold_weighted (by omega) le_rfl Subset.rfl ws newRaw)
      (fold_weighted le_rfl le_rfl Subset.rfl wr rc.2)
    rw [readNext,nextF]
    exact ⟨pay.1,fold_weighted le_rfl le_rfl Subset.rfl cg pay.2,fun x hx =>
      step_material_mem _ _ _ hc (old.first x (sub hx)) (newDoor x hx).1.le⟩
  refine ⟨stages,?_,?_,?_,?_,?_,moved⟩
  · rw [nextF]
    have same : pulseFittedArray data cols st s μ = fun x =>
        postTensor (actualPolarOperator (firstJetNormal (fderiv ℝ physical x)).starProjection
          (firstJetNormal (fderiv ℝ st.F x)).starProjection)
          (model x+(fderiv ℝ data.pulsePhase x).smulRight ((fderiv ℝ data.pulsePhase x).smulRight
            (data.pulseAmplitude x • pulseK data cols st (x,(s:ℝ)⁻¹ * data.pulsePhase x)))) := by
      funext x
      let read (f : Xₕ₆ → Vₕ₆) := postTensor
        (actualPolarOperator (firstJetNormal (fderiv ℝ f x)).starProjection
          (firstJetNormal (fderiv ℝ st.F x)).starProjection)
        (model x+(fderiv ℝ data.pulsePhase x).smulRight ((fderiv ℝ data.pulsePhase x).smulRight
          (data.pulseAmplitude x • pulseK data cols st (x,(s:ℝ)⁻¹ * data.pulsePhase x))))
      change read (pulseStep (n:=dn) data cols st s μ).F=read physical
      exact congrArg read (pulseStep_euclidean dn dv m k data cols st s μ)
    rw [same]
    exact shapeBound.le (mul_le_mul_of_nonneg_right cs priceNN)
  · rw [nextF]
    exact physicalMetric.le (mul_le_mul_of_nonneg_right cm priceNN)
  · rw [nextF]
    exact fold_weighted le_rfl le_rfl Subset.rfl cs newRaw
  · rw [nextF]
    exact smoothNew
  · rw [nextF]
    exact newDoor

theorem exists_preterminal_chart_history_budget (J : ℕ) (data : Recipe Xₕ₆ m k)
    (Ω : ℕ → Set Xₕ₆) (K : Fin m → Set Xₕ₆) (hΩ : ∀j, IsOpen (Ω j))
    (hK : ∀i, IsCompact (K i)) (hKO : ∀i, K i ⊆ Ω i.val)
    (inside : ∀i, Ω (i.val+1) ⊆ K i)
    (hφ : ∀i, ContDiffOn ℝ ∞ (data.phase i) (Ω 0))
    (Kp : Set Xₕ₆) (hKp : IsCompact Kp) (hpK : Kp⊆Ω m)
    (hψ : ContDiffOn ℝ ∞ data.pulsePhase (Ω m))
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ),
    ∀ (r₀ : Scale) (r : Fin m → Scale) (s : Scale) (A e₀ : ℝ),
      (r₀:ℝ)≤1 → 0<A → A≤Amax → (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) →
      (s:ℝ)≤previousWidth r₀ r m →
    ∀ (U : Set Xₕ₆), IsOpen U → U⊆Kp →
    ∀ (cols : InitialColumns Xₕ₆ dv m k) (F : Xₕ₆ → Vₕ₆),
      let L := A/(r₀:ℝ)
      let μ := L*(s:ℝ)
      let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) m
      let next := realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
      let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
      OrdinaryStart J data cols startWeak F (Ω 0) r₀ L B a R e₀ →
      (∀ x∈Ω 0, ∀ i, |data.weight i x|≤1) →
      (∀ x∈Ω 0, ∀ i, data.weight i x≠0 →
        inner ℝ (cols.spare x) (cols.weak i x)=0 ∧ inner ℝ (cols.weak i x) (cols.weak i x)=1 ∧
        ∀ l, inner ℝ (cols.measured l x) (cols.weak i x)=0) →
      (∀ i, ContDiffOn ℝ ∞ (data.weight i) (Ω 0) ∧
        WeightedJetBound (J+3) r₀ (Ω 0) (data.weight i) R) →
      ContDiffOn ℝ ∞ data.pulseAmplitude (Ω 0) →
      WeightedJetBound (J+3) r₀ (Ω 0) data.pulseAmplitude R →
      (∀ x∈U, ∑ i, data.weight i x = 1) →
      (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
      JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
      JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
        PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
      WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
      (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
        fderiv ℝ next.F x∈FirstJetClass.firstJets
          (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
      (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
        WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
        ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x)) := by
  obtain ⟨P,hP,C,hC,cap,hcap,step⟩ := exists_preterminal_chart_history_budget_uniform (k:=k) (dv:=dv)
    J data.phase data.pulsePhase Ω K hΩ hK hKO inside hφ Kp hKp hpK hψ B a R ha hR
  exact ⟨P,hP,C,hC,cap,hcap,step data rfl rfl⟩

end FullChartFamily

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section GlobalHistoryCoordinates

open Set Filter Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar PolarGap
open NativeAccelerationJets NativeTangentialLeakageJets PulseStageMetricBudget
open scoped ContDiff Topology InnerProductSpace
variable {dn dv m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E dn) M]
  [IsManifold 𝓘(ℝ,E dn) ∞ M]
local notation "X𝚌" => E dn
local notation "V𝚌" => E dv

def Recipe.inChart (data : Recipe M m k) (e : OpenPartialHomeomorph M X𝚌) : Recipe X𝚌 m k where
  amplitude i := data.amplitude i ∘ (e.symm : X𝚌 → M)
  phase i := data.phase i ∘ (e.symm : X𝚌 → M)
  weight i := data.weight i ∘ (e.symm : X𝚌 → M)
  pulseAmplitude := data.pulseAmplitude ∘ (e.symm : X𝚌 → M)
  pulsePhase := data.pulsePhase ∘ (e.symm : X𝚌 → M)

def InitialColumns.inChart (cols : InitialColumns M dv m k) (e : OpenPartialHomeomorph M X𝚌) :
    InitialColumns X𝚌 dv m k where
  measured i := cols.measured i ∘ (e.symm : X𝚌 → M)
  spare := cols.spare ∘ (e.symm : X𝚌 → M)
  weak i := cols.weak i ∘ (e.symm : X𝚌 → M)

/-- Both the map and the whole operator on the original ambient space
are read on the same coordinate patch. -/
structure State.InChart (h : State M dv) (l : State X𝚌 dv)
    (e : OpenPartialHomeomorph M X𝚌) (U : Set X𝚌) : Prop where
  map_eq : EqOn (h.F ∘ (e.symm : X𝚌 → M)) l.F U
  operator_eq : EqOn (h.G ∘ (e.symm : X𝚌 → M)) l.G U

private theorem in_chart_smooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : M → Y) (f : X𝚌 → Y)
    (e : OpenPartialHomeomorph M X𝚌) (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (U : Set X𝚌) (hU : IsOpen U) (hUe : U ⊆ e.target)
    (hf : ContDiffOn ℝ ∞ f U) (idn : EqOn (F ∘ (e.symm : X𝚌 → M)) f U)
    (x : X𝚌) (hx : x∈U) : ContMDiffAt 𝓘(ℝ,X𝚌) 𝓘(ℝ,Y) ∞ F (e.symm x) := by
  have hs := e.map_target (hUe hx)
  have hit := e.right_inv (hUe hx)
  have atf := hf.contDiffAt (hU.mem_nhds hx)
  have at' : ContMDiffAt 𝓘(ℝ,X𝚌) 𝓘(ℝ,Y) ∞ f (e (e.symm x)) := hit.symm ▸ atf.contMDiffAt
  apply (at'.comp _ (contMDiffAt_of_mem_maximalAtlas he hs)).congr_of_eventuallyEq
  have nU : e ⁻¹' U ∈ 𝓝 (e.symm x) :=
    (e.continuousAt hs).preimage_mem_nhds (hU.mem_nhds (hit.symm ▸ hx))
  filter_upwards [e.open_source.mem_nhds hs,nU] with z hz hzU
  have on := idn (show e z∈U from hzU)
  simpa only [Function.comp_apply,e.left_inv hz] using on

private theorem in_chart_normal (F : M → V𝚌) (f : X𝚌 → V𝚌)
    (e : OpenPartialHomeomorph M X𝚌) (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (U : Set X𝚌) (hU : IsOpen U) (hUe : U ⊆ e.target)
    (hf : ContDiffOn ℝ ∞ f U) (idn : EqOn (F ∘ (e.symm : X𝚌 → M)) f U)
    (x : X𝚌) (hx : x∈U) :
    normalSpace (I:=𝓘(ℝ,X𝚌)) F (e.symm x) = normalSpace (I:=𝓘(ℝ,X𝚌)) f x := by
  have atF := in_chart_smooth F f e he U hU hUe hf idn x hx
  rw [← chart_firstJetNormal_eq F e he x (hUe hx) (atF.mdifferentiableAt (by simp)),
    (idn.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq,normal_eq_physical]

private theorem in_chart_injective (F : M → V𝚌) (f : X𝚌 → V𝚌)
    (e : OpenPartialHomeomorph M X𝚌) (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (U : Set X𝚌) (hU : IsOpen U) (hUe : U ⊆ e.target)
    (hf : ContDiffOn ℝ ∞ f U) (idn : EqOn (F ∘ (e.symm : X𝚌 → M)) f U)
    (x : X𝚌) (hx : x∈U) (inj : Function.Injective (fderiv ℝ f x)) :
    Function.Injective (mfderiv 𝓘(ℝ,X𝚌) 𝓘(ℝ,V𝚌) F (e.symm x)) := by
  have cd := in_chart_smooth F f e he U hU hUe hf idn x hx
  have de : e.MDifferentiable 𝓘(ℝ,X𝚌) 𝓘(ℝ,X𝚌) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  let «D» := fun v : X𝚌 => mfderiv 𝓘(ℝ,X𝚌) 𝓘(ℝ,X𝚌) (e.symm : X𝚌 → M) x
    ((tangentSpaceCastModel 𝓘(ℝ,X𝚌) x).symm v)
  have surj : Function.Surjective «D» := (de.symm.mfderiv_bijective (hUe hx)).surjective.comp
    (tangentSpaceCastModel 𝓘(ℝ,X𝚌) x).symm.surjective
  have df : fderiv ℝ (F ∘ (e.symm : X𝚌 → M)) x = fderiv ℝ f x :=
    (idn.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq
  intro u v eq
  obtain ⟨z,rfl⟩ := surj u
  obtain ⟨w,rfl⟩ := surj v
  apply congrArg «D»
  apply inj
  rw [←df]
  rw [Convergence.Smoothing.fderiv_chart_repr_apply F e he (hUe hx) (cd.mdifferentiableAt (by simp)) z,
    Convergence.Smoothing.fderiv_chart_repr_apply F e he (hUe hx) (cd.mdifferentiableAt (by simp)) w]
  exact congrArg (tangentSpaceCastModel 𝓘(ℝ,V𝚌) (F (e.symm x))) eq

private theorem chart_projection_congr {P Q : Submodule ℝ V𝚌}
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] (same : P = Q) :
    P.starProjection = Q.starProjection := by
  subst Q
  rfl

private theorem chart_ordinary_step (data : Recipe M m k) (cols : InitialColumns M dv m k)
    (e : OpenPartialHomeomorph M X𝚌) (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (h : State M dv) (l : State X𝚌 dv) (i : Fin m) (s : Scale) (μ : ℝ)
    (U : Set X𝚌) (hU : IsOpen U) (hUe : U ⊆ e.target) (current : h.InChart l e U)
    (h0 : ContDiffOn ℝ ∞ l.F U)
    (h1 : ContDiffOn ℝ ∞ (ordinaryStep (n:=dn) (data.inChart e) (cols.inChart e) l i s μ).F U) :
    (ordinaryStep (n:=dn) data cols h i s μ).InChart
      (ordinaryStep (n:=dn) (data.inChart e) (cols.inChart e) l i s μ) e U := by
  let newG := ordinaryStep (n:=dn) data cols h i s μ
  let newL := ordinaryStep (n:=dn) (data.inChart e) (cols.inChart e) l i s μ
  have read (v : M → V𝚌) (x : X𝚌) (hx : x∈U) : h.read v (e.symm x)=l.read (v ∘ e.symm) x :=
    congrArg (fun A : V𝚌 →L[ℝ] V𝚌 => A (v (e.symm x))) (current.operator_eq hx)
  have nextF : EqOn (newG.F ∘ e.symm) newL.F U := by
    intro x hx
    change ordinaryMap data cols h i s μ (e.symm x) = ordinaryMap (data.inChart e) (cols.inChart e) l i s μ x
    rw [ordinaryMap_apply,ordinaryMap_apply]
    change h.F (e.symm x) + _ • Reference.primitiveCircle _ (h.read (cols.measured i) (e.symm x))
      (h.read cols.spare (e.symm x)) = _
    rw [show h.F (e.symm x)=l.F x from current.map_eq hx,read _ x hx,read _ x hx] <;> rfl
  refine ⟨nextF,?_⟩
  intro x hx
  have oldN := in_chart_normal h.F l.F e he U hU hUe h0 current.map_eq x hx
  have newN := in_chart_normal newG.F newL.F e he U hU hUe h1 nextF x hx
  have t : normalTransport (n:=dn) h.F newG.F (e.symm x) = normalTransport (n:=dn) l.F newL.F x := by
    unfold normalTransport
    rw [chart_projection_congr oldN, chart_projection_congr newN]
  change (normalTransport (n:=dn) h.F newG.F (e.symm x)).comp
    ((circleRotation (h.read (cols.measured i) (e.symm x)) (h.read cols.spare (e.symm x))
      ((s:ℝ)⁻¹*data.phase i (e.symm x))).comp (h.G (e.symm x))) = _
  rw [t,read _ x hx,read _ x hx,show h.G (e.symm x)=l.G x from current.operator_eq hx] <;> rfl

/-- On each given maximal chart, all the Euclidean ordinary prefixes are
the chart representatives of the global recursion, including its operator
on every ambient vector. Only local smoothness of the actual Euclidean
prefix maps is needed; the analytic prefix estimate supplies it. -/
private theorem ordinaryPrefix_inChart (data : Recipe M m k) (cols : InitialColumns M dv m k)
    (F : M → V𝚌) (e : OpenPartialHomeomorph M X𝚌)
    (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (Ω : ℕ → Set X𝚌) (hΩ : ∀j, IsOpen (Ω j)) (inChart : Ω 0 ⊆ e.target)
    (nested : ∀ i : Fin m, Ω (i.val+1) ⊆ Ω i.val) (r : Fin m → Scale) (μ : Fin m → ℝ)
    (smooth : ∀j≤m, ContDiffOn ℝ ∞
      (ordinaryPrefix (n:=dn) (data.inChart e) (cols.inChart e) (F ∘ e.symm) r μ j).F (Ω j)) :
    ∀ j≤m, (ordinaryPrefix (n:=dn) data cols F r μ j).InChart
      (ordinaryPrefix (n:=dn) (data.inChart e) (cols.inChart e) (F ∘ e.symm) r μ j) e (Ω j) := by
  have within (j : ℕ) (hj : j≤m) : Ω j ⊆ e.target := by
    induction j with
    | zero => exact inChart
    | succ j ih =>
      let i : Fin m := ⟨j,by omega⟩
      exact (nested i).trans (ih (by omega))
  intro j
  induction j with
  | zero => exact fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ j ih =>
    intro hj
    have hjm : j < m := by omega
    let i : Fin m := ⟨j,hjm⟩
    have current := ih i.isLt.le
    have next := smooth (j+1) hj
    simp only [ordinaryPrefix,dite_eq_left hjm] at next ⊢
    apply chart_ordinary_step data cols e he _ _ i (r i) (μ i) _ (hΩ _) (within _ hj)
    · exact ⟨current.map_eq.mono (nested i),current.operator_eq.mono (nested i)⟩
    · exact (smooth _ i.isLt.le).mono (nested i)
    · exact next

/-- Read the installed spare pulse in a fixed maximal chart, including
the global tangent lift and the entire updated operator. All first
derivatives on the right come from the Euclidean history on the open
working window. -/
private theorem pulseStep_inChart (data : Recipe M m k) (cols : InitialColumns M dv m k)
    (e : OpenPartialHomeomorph M X𝚌) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (h : State M dv) (l : State X𝚌 dv) (s : Scale) (μ : ℝ)
    (U : Set X𝚌) (hU : IsOpen U) (hUe : U⊆e.target) (current : h.InChart l e U)
    (h0 : ContDiffOn ℝ ∞ l.F U) (hψ : ContDiffOn ℝ ∞ (data.inChart e).pulsePhase U)
    (hi : ∀x∈U, Function.Injective (fderiv ℝ l.F x))
    (h1 : ContDiffOn ℝ ∞ (pulseStep (n:=dn) (data.inChart e) (cols.inChart e) l s μ).F U) :
    (pulseStep (n:=dn) data cols h s μ).InChart (pulseStep (n:=dn) (data.inChart e) (cols.inChart e) l s μ) e U := by
  let localData := data.inChart e
  let localCols := cols.inChart e
  let newG := pulseStep (n:=dn) data cols h s μ
  let newL := pulseStep (n:=dn) localData localCols l s μ
  have read (v : M → V𝚌) (x : X𝚌) (hx : x∈U) : h.read v (e.symm x)=l.read (v ∘ e.symm) x :=
    congrArg (fun A : V𝚌 →L[ℝ] V𝚌 => A (v (e.symm x))) (current.operator_eq hx)
  have hK (x : X𝚌) (hx : x∈U) :
      (fun θ : ℝ => pulseK data cols h (e.symm x,θ)) = (fun θ => pulseK localData localCols l (x,θ)) := by
    funext θ
    dsimp only [pulseK,Recipe.inChart,InitialColumns.inChart,localData,localCols,Function.comp_apply]
    have readAt (u : M → V𝚌) := read u x hx
    simp only [readAt]
  have nextF : EqOn (newG.F ∘ e.symm) newL.F U := by
    intro x hx
    have md := in_chart_smooth h.F l.F e he U hU hUe h0 current.map_eq x hx
    have mp := in_chart_smooth data.pulsePhase localData.pulsePhase e he U hU hUe hψ
      (fun _ _ => rfl) x hx
    have inj := in_chart_injective h.F l.F e he U hU hUe h0 current.map_eq x hx (hi x hx)
    have g := PulseGlobalRegularity.globalMap_in_chart h.F (2*Real.pi) (pulseK data cols h)
      data.pulseAmplitude data.pulsePhase s μ (e.symm x) e he (e.map_target (hUe hx))
      (md.mdifferentiableAt (by simp)) (mp.mdifferentiableAt (by simp)) inj
    rw [e.right_inv (hUe hx)] at g
    change PulseGlobalRegularity.globalMap (n:=dn) _ _ _ _ _ _ _ _ =
      (pulseStep (n:=dn) localData localCols l s μ).F x
    rw [g,pulseStep_euclidean]
    dsimp only [PulseChartConsistency.chartMap,PulsePhysicalStage.physicalMap,PulseStage.normalPosition,
      PulseStage.profile,PulseStage.companion,ParameterizedTangent.position,
      ParameterizedTangent.reading,TangentPrimitive.coefficient,Function.comp_apply]
    rw [show h.F (e.symm x)=l.F x from current.map_eq hx,hK x hx,
      (current.map_eq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq] <;> rfl
  refine ⟨nextF,?_⟩
  intro x hx
  have oldN := in_chart_normal h.F l.F e he U hU hUe h0 current.map_eq x hx
  have newN := in_chart_normal newG.F newL.F e he U hU hUe h1 nextF x hx
  have t : normalTransport (n:=dn) h.F newG.F (e.symm x)=normalTransport (n:=dn) l.F newL.F x := by
    unfold normalTransport
    rw [chart_projection_congr oldN, chart_projection_congr newN]
  have unit : pulseUnit data cols h s (e.symm x) = pulseUnit localData localCols l s x :=
    congrArg PulseWindowRotation.unitDirection (congrFun (hK x hx) ((s:ℝ)⁻¹*data.pulsePhase (e.symm x)))
  change (normalTransport (n:=dn) h.F newG.F (e.symm x)).comp
    ((PulseRotation.rotation (h.read cols.spare (e.symm x)) (pulseUnit data cols h s (e.symm x))).comp
      (h.G (e.symm x))) = _
  rw [t,read _ x hx,unit,show h.G (e.symm x)=l.G x from current.operator_eq hx] <;> rfl

/-- One set of constants controls an actual manifold history on a maximal chart.
The returned equalities concern the entire transported operator as well as the maps.
All nested-domain first-jet reserves used in the comparison come from the same
purchased prefixes. -/
theorem exists_actual_preterminal_chart_history_budget (J : ℕ) (φ : Fin m → X𝚌 → ℝ) (ψ : X𝚌 → ℝ)
    (e : OpenPartialHomeomorph M X𝚌) (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (Ω : ℕ → Set X𝚌) (K : Fin m → Set X𝚌) (hΩ : ∀j, IsOpen (Ω j))
    (hK : ∀i, IsCompact (K i)) (hKO : ∀i, K i ⊆ Ω i.val)
    (inside : ∀i, Ω (i.val+1) ⊆ K i)
    (within : Ω 0 ⊆ e.target)
    (hφ : ∀i, ContDiffOn ℝ ∞ (φ i) (Ω 0))
    (Kp : Set X𝚌) (hKp : IsCompact Kp) (hpK : Kp⊆Ω m)
    (hψ : ContDiffOn ℝ ∞ ψ (Ω m))
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ), ∀ recipe : Recipe M m k,
      (recipe.inChart e).phase=φ → (recipe.inChart e).pulsePhase=ψ →
    ∀ (r₀ : Scale) (r : Fin m → Scale) (s : Scale) (A e₀ : ℝ),
      (r₀:ℝ)≤1 → 0<A → A≤Amax → (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) →
      (s:ℝ)≤previousWidth r₀ r m →
    ∀ (U : Set X𝚌), IsOpen U → U⊆Kp →
    ∀ (bank : InitialColumns M dv m k) (initial : M → V𝚌),
      let data := recipe.inChart e
      let cols := bank.inChart e
      let F := initial ∘ (e.symm : X𝚌 → M)
      let L := A/(r₀:ℝ)
      let μ := L*(s:ℝ)
      let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) m
      let next := realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
      let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
      OrdinaryStart J data cols startWeak F (Ω 0) r₀ L B a R e₀ →
      (∀ x∈Ω 0, ∀ i, |data.weight i x|≤1) →
      (∀ x∈Ω 0, ∀ i, data.weight i x≠0 →
        inner ℝ (cols.spare x) (cols.weak i x)=0 ∧ inner ℝ (cols.weak i x) (cols.weak i x)=1 ∧
        ∀ l, inner ℝ (cols.measured l x) (cols.weak i x)=0) →
      (∀ i, ContDiffOn ℝ ∞ (data.weight i) (Ω 0) ∧
        WeightedJetBound (J+3) r₀ (Ω 0) (data.weight i) R) →
      ContDiffOn ℝ ∞ data.pulseAmplitude (Ω 0) →
      WeightedJetBound (J+3) r₀ (Ω 0) data.pulseAmplitude R →
      (∀ x∈U, ∑ i, data.weight i x = 1) →
      (∀ j≤m, (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
        (realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
      (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
      (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
      JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
      JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
        PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
      WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
      (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
        fderiv ℝ next.F x∈FirstJetClass.firstJets
          (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
      (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
        WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
        ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x)) := by
  obtain ⟨P,hP,C,hC,Amax,hAmax,buy⟩ := exists_preterminal_chart_history_budget_uniform (dv:=dv) (k:=k)
    J φ ψ Ω K hΩ hK hKO inside hφ Kp hKp hpK hψ B a R ha hR
  refine ⟨P,hP,C,hC,Amax,hAmax,?_⟩
  intro recipe samePhase samePulse
  subst φ
  subst ψ
  intro r₀ r s A e₀ hr₀ hA small down lastWidth U hU hUK bank initial data cols F
    L μ weak st next cap first weightAbs weakGeom hWt rb bb partition
  have paid := buy (recipe.inChart e) rfl rfl r₀ r s A e₀ hr₀ hA small down lastWidth U hU hUK cols F
    first weightAbs weakGeom hWt rb bb partition
  have chain (i : Fin m) : Ω (i.val+1) ⊆ Ω i.val := (inside i).trans (hKO i)
  have readPrefix := ordinaryPrefix_inChart recipe bank initial e he Ω hΩ within chain r
    (fun i => L*(r i:ℝ)) (fun j hj => (paid.1 j hj).smooth)
  have old := paid.1 m le_rfl
  have readOld := readPrefix m le_rfl
  have sub : U ⊆ Ω m := hUK.trans hpK
  have chartAtPrefix (j : ℕ) (hj : j≤m) : Ω j ⊆ e.target := by
    induction j with
    | zero => exact within
    | succ j ih =>
      let i : Fin m := ⟨j,by omega⟩
      exact (chain i).trans (ih (by omega))
  refine ⟨?_,?_,paid⟩
  · intro j hj
    simpa only [realize,if_pos hj] using readPrefix j hj
  · simp only [next,realize,if_neg (Nat.not_succ_le_self m)]
    apply pulseStep_inChart recipe bank e he _ _ s μ U hU (sub.trans (chartAtPrefix m le_rfl))
    · exact ⟨readOld.map_eq.mono sub,readOld.operator_eq.mono sub⟩
    · exact old.smooth.mono sub
    · exact hψ.mono sub
    · intro x hx
      exact UniformPolar.injective_of_lower _ (ordinaryReserves B a m).2 (floor_pos B a ha m)
        (old.first x (sub hx)).2
    · simpa only [realize,if_neg (Nat.not_succ_le_self m)] using paid.2.2.2.2.1

end GlobalHistoryCoordinates

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section ActualChartGramSum

open Set Filter Manifold GlobalEmbedding.Paper NativeAccelerationJets PulseStageMetricBudget
open scoped Topology ContDiff BigOperators

variable {dn dv m k : ℕ} {χ : Type*}
local notation "Xₜ" => E dn
local notation "Vₜ" => E dv
local notation "Formₜ" => Xₜ →L[ℝ] Xₜ →L[ℝ] ℝ

private local instance gramSumFormNorm : NormedAddCommGroup Formₜ :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance gramSumFormSpace : NormedSpace ℝ Formₜ := inferInstance

private theorem undo_chart_slope {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {s : Scale} {U : Set Xₜ} (hU : IsOpen U) (a : ℝ) (ha : a ≠ 0)
    (u v : Xₜ → Y) {b : ℝ} (h : JetBudget J s U U (fun x => (a^2)⁻¹ • u x - v x) b) :
    JetBudget J s U U (fun x => u x - a^2 • v x) (a^2*b) := by
  have eqn : (fun x => u x - a^2 • v x) = a^2 • (fun x => (a^2)⁻¹ • u x - v x) := by
    funext x
    change _ = a^2 • ((a^2)⁻¹ • u x - v x)
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 ha), one_smul]
  rw [eqn]
  have scaled := JetBudget.const_smul hU Subset.rfl (a^2) h
  rw [abs_of_nonneg (sq_nonneg a)] at scaled
  exact scaled

private theorem sum_chart_budgets {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {s : Scale} {U : Set Xₜ} (hU : IsOpen U)
    (f : Fin m → Xₜ → Y) (b : Fin m → ℝ) (h : ∀ i, JetBudget J s U U (f i) (b i)) :
    JetBudget J s U U (fun x => ∑ i, f i x) (∑ i, b i) := by
  classical
  refine ⟨ContDiffOn.sum (fun i _ => (h i).1), Finset.sum_nonneg (fun i _ => (h i).2.1), ?_⟩
  intro l hl x hx
  have hl' : (l : ℕ∞ω) ≤ J := by exact_mod_cast hl
  rw [iteratedFDeriv_fun_sum_apply (u:=Finset.univ) (f:=f)
    (fun i _ => ((h i).1.contDiffAt (hU.mem_nhds hx)).of_le hl')]
  calc
    _ ≤ (s:ℝ)^l * ∑ i, ‖iteratedFDeriv ℝ l (f i) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg s.property.le _)
    _ = ∑ i, (s:ℝ)^l * ‖iteratedFDeriv ℝ l (f i) x‖ := by rw [Finset.mul_sum]
    _ ≤ ∑ i, b i := Finset.sum_le_sum fun i _ => (h i).2.2 l hl x hx

/-- Sum the actual ordinary Gram increments and the final spare-pulse increment
at their physical squared slopes, on the common last window and width. -/
theorem preterminal_chart_gram_budget (J : ℕ) (data : Recipe Xₜ m k)
    (cols : InitialColumns Xₜ dv m k) (extra : χ → Xₜ → Vₜ) (F : Xₜ → Vₜ)
    (Ω : ℕ → Set Xₜ) (U : Set Xₜ) (hU : IsOpen U) (hUm : U ⊆ Ω m)
    (nested : ∀ i : Fin m, Ω (i.val+1) ⊆ Ω i.val)
    (r₀ : Scale) (r : Fin m → Scale) (s : Scale)
    (down : ∀ i, (r i:ℝ) ≤ previousWidth r₀ r i.val) (hs : (s:ℝ) ≤ previousWidth r₀ r m)
    (L B a e₀ P cap : ℝ) (hL : 0 < L)
    (stages : ∀ j ≤ m, OrdinaryPrefixBound J j data cols extra F Ω r₀ r L B a e₀ P) :
    let μ := fun i : Fin m => L*(r i:ℝ)
    let μp := L*(s:ℝ)
    let st := ordinaryPrefix (n:=dn) data cols F r μ m
    let next := realize (n:=dn) data cols F r μ s μp (m+1)
    let dp := PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase
    JetBudget (J+1) s U U (fun x => (μp^2)⁻¹ •
      (nativeChartGramForm (fderiv ℝ next.F x) - nativeChartGramForm (fderiv ℝ st.F x)) - dp x) cap →
    JetBudget J s U U (fun x => nativeChartGramForm (fderiv ℝ next.F x) -
      nativeChartGramForm (fderiv ℝ F x) -
      (∑ i, (μ i)^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) - μp^2 • dp x)
      ((∑ i, (μ i)^2*(P*accumulated r₀ r L e₀ (i.val+1))) + μp^2*cap) := by
  classical
  intro μ μp st next dp pulse
  let G (j : ℕ) (x : Xₜ) : Formₜ :=
    nativeChartGramForm (fderiv ℝ (ordinaryPrefix (n:=dn) data cols F r μ j).F x)
  let last (x : Xₜ) : Formₜ := nativeChartGramForm (fderiv ℝ next.F x)
  let debit (i : Fin m) := ordinaryDebit (data.amplitude i) (data.phase i)
  let err (i : Fin m) (x : Xₜ) := G (i.val+1) x - G i.val x - (μ i)^2 • debit i x
  let cost (i : Fin m) := (μ i)^2*(P*accumulated r₀ r L e₀ (i.val+1))
  have back (j l : ℕ) (hjl : j≤l) (hl : l≤m) :
      Ω l ⊆ Ω j ∧ (previousWidth r₀ r l:ℝ) ≤ previousWidth r₀ r j := by
    induction l with
    | zero =>
      have h : j=0 := by omega
      subst j
      exact ⟨Subset.rfl,le_rfl⟩
    | succ l ih =>
      by_cases h : j=l+1
      · subst j
        exact ⟨Subset.rfl,le_rfl⟩
      · let i : Fin m := ⟨l,by omega⟩
        obtain ⟨setIncl,widthLe⟩ := ih (by omega) (by omega)
        refine ⟨(nested i).trans setIncl,?_⟩
        change (previousWidth r₀ r (i.val+1):ℝ) ≤ previousWidth r₀ r j
        rw [previousWidth_succ]
        exact (down i).trans widthLe
  have rows (i : Fin m) : JetBudget J s U U (err i) (cost i) := by
    have past := back (i.val+1) m i.isLt le_rfl
    have stage := (stages (i.val+1) i.isLt).stage i rfl
    apply undo_chart_slope hU (μ i) (mul_ne_zero hL.ne' (r i).property.ne')
      (fun x => G (i.val+1) x - G i.val x) (debit i)
    exact fold_jets (show J≤ordinaryGrade J m (i.val+1) from Nat.le_add_right _ _)
      (hs.trans past.2) (hUm.trans past.1) le_rfl stage
  let ep (x : Xₜ) := last x - G m x - μp^2 • dp x
  have tail : JetBudget J s U U ep (μp^2*cap) :=
    undo_chart_slope hU μp (mul_ne_zero hL.ne' s.property.ne') (fun x => last x - G m x) dp
      (fold_jets (Nat.le_succ _) le_rfl Subset.rfl le_rfl pulse)
  have total := JetBudget.add hU Subset.rfl (sum_chart_budgets hU err cost rows) tail
  have telescope (x : Xₜ) : (∑ i : Fin m, (G (i.val+1) x - G i.val x)) = G m x - G 0 x :=
    (Fin.sum_univ_eq_sum_range (fun j => G (j+1) x - G j x) m).trans
      (Finset.sum_range_sub (fun j => G j x) m)
  have balance : (fun x => last x - G 0 x - (∑ i, (μ i)^2 • debit i x) - μp^2 • dp x) =
      (fun x => ∑ i, err i x) + ep := by
    funext x
    change _ = (∑ i : Fin m, ((G (i.val+1) x - G i.val x) - (μ i)^2 • debit i x)) +
      (last x - G m x - μp^2 • dp x)
    rw [Finset.sum_sub_distrib, telescope]
    abel
  change JetBudget J s U U (fun x => last x - G 0 x - (∑ i, (μ i)^2 • debit i x) - μp^2 • dp x)
    ((∑ i, cost i) + μp^2*cap)
  rw [balance]
  exact total

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E dn) M]
  [IsManifold 𝓘(ℝ,E dn) ∞ M]

/-- The same finite price on the chart of the manifold installation. The
pulse energy here uses the operator of the actual last ordinary global
prefix for its spare and each of its weak directions. -/
theorem actual_preterminal_chart_gram_budget (J : ℕ) (recipe : Recipe M m k)
    (bank : InitialColumns M dv m k) (initial : M → Vₜ) (e : OpenPartialHomeomorph M Xₜ)
    (extra : χ → Xₜ → Vₜ) (Ω : ℕ → Set Xₜ) (U : Set Xₜ) (hU : IsOpen U) (hUm : U ⊆ Ω m)
    (nested : ∀ i : Fin m, Ω (i.val+1) ⊆ Ω i.val)
    (r₀ : Scale) (r : Fin m → Scale) (s : Scale)
    (down : ∀ i, (r i:ℝ) ≤ previousWidth r₀ r i.val) (hs : (s:ℝ) ≤ previousWidth r₀ r m)
    (L B a e₀ P cap : ℝ) (hL : 0 < L) :
    let data := recipe.inChart e
    let cols := bank.inChart e
    let F := initial ∘ (e.symm : Xₜ → M)
    let μ := fun i : Fin m => L*(r i:ℝ)
    let μp := L*(s:ℝ)
    let st := ordinaryPrefix (n:=dn) data cols F r μ m
    let next := realize (n:=dn) data cols F r μ s μp (m+1)
    let globalOld := ordinaryPrefix (n:=dn) recipe bank initial r μ m
    let globalNext := realize (n:=dn) recipe bank initial r μ s μp (m+1)
    let dp := PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase
    let globalDebit := PulseStageMetricBudget.debit
      (fun q : Xₜ × ℝ => pulseK recipe bank globalOld (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase
    (∀ j ≤ m, OrdinaryPrefixBound J j data cols extra F Ω r₀ r L B a e₀ P) →
    globalOld.InChart st e (Ω m) → globalNext.InChart next e U →
    JetBudget (J+1) s U U (fun x => (μp^2)⁻¹ •
      (nativeChartGramForm (fderiv ℝ next.F x) - nativeChartGramForm (fderiv ℝ st.F x)) - dp x) cap →
    JetBudget J s U U (fun x => nativeChartGramForm (fderiv ℝ (globalNext.F ∘ (e.symm : Xₜ → M)) x) -
      nativeChartGramForm (fderiv ℝ F x) -
      (∑ i, (μ i)^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) - μp^2 • globalDebit x)
      ((∑ i, (μ i)^2*(P*accumulated r₀ r L e₀ (i.val+1))) + μp^2*cap) := by
  intro data cols F μ μp st next globalOld globalNext dp globalDebit stages oldRead newRead pulse
  have paid := preterminal_chart_gram_budget J data cols extra F Ω U hU hUm nested r₀ r s down hs
    L B a e₀ P cap hL stages pulse
  have transfer {f g : Xₜ → Formₜ} {K : ℝ} (idn : EqOn f g U) (bg : JetBudget J s U U g K) :
      JetBudget J s U U f K := by
    refine ⟨bg.1.congr idn,bg.2.1,?_⟩
    intro j hj x hx
    rw [((idn.eventuallyEq_of_mem (hU.mem_nhds hx)).iteratedFDeriv ℝ j).eq_of_nhds]
    exact bg.2.2 j hj x hx
  refine transfer ?_ paid
  intro x hx
  have de : fderiv ℝ (globalNext.F ∘ (e.symm : Xₜ → M)) x = fderiv ℝ next.F x :=
    (newRead.map_eq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq
  have op : globalOld.G (e.symm x)=st.G x := oldRead.operator_eq (hUm hx)
  have angles : (fun θ : ℝ => pulseK recipe bank globalOld (e.symm x,θ)) =
      (fun θ => pulseK data cols st (x,θ)) := by
    funext θ
    simp only [pulseK,State.read,data,cols,Recipe.inChart,InitialColumns.inChart,Function.comp_apply,op]
  have discount : globalDebit x = dp x := by
    dsimp only [globalDebit,dp,PulseStageMetricBudget.debit]
    rw [angles]
  change nativeChartGramForm (fderiv ℝ (globalNext.F ∘ (e.symm : Xₜ → M)) x) -
    nativeChartGramForm (fderiv ℝ F x) - (∑ i, (μ i)^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
    μp^2 • globalDebit x = nativeChartGramForm (fderiv ℝ next.F x) - nativeChartGramForm (fderiv ℝ F x) -
    (∑ i, (μ i)^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) - μp^2 • dp x
  rw [de,discount]

end ActualChartGramSum

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section FullActualHistoryGram

open Set Manifold GlobalEmbedding.Paper PolarGap NativeAccelerationJets NativeTangentialLeakageJets PulseStageMetricBudget
open scoped ContDiff InnerProductSpace BigOperators
variable {dn dv m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E dn) M]
  [IsManifold 𝓘(ℝ,E dn) ∞ M]
local notation "X𝚌" => E dn
local notation "V𝚌" => E dv

/-- All ordinary and pulse estimates on one chart, together with the total
metric error of that same manifold history. A single purchase covers all
later amplitudes, weights, states and ordered widths. -/
theorem exists_actual_preterminal_chart_gram_budget (J : ℕ) (φ : Fin m → X𝚌 → ℝ) (ψ : X𝚌 → ℝ)
    (e : OpenPartialHomeomorph M X𝚌) (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (Ω : ℕ → Set X𝚌) (K : Fin m → Set X𝚌) (hΩ : ∀j, IsOpen (Ω j))
    (hK : ∀i, IsCompact (K i)) (hKO : ∀i, K i ⊆ Ω i.val)
    (inside : ∀i, Ω (i.val+1) ⊆ K i)
    (within : Ω 0 ⊆ e.target)
    (hφ : ∀i, ContDiffOn ℝ ∞ (φ i) (Ω 0))
    (Kp : Set X𝚌) (hKp : IsCompact Kp) (hpK : Kp⊆Ω m)
    (hψ : ContDiffOn ℝ ∞ ψ (Ω m))
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ), ∀ recipe : Recipe M m k,
      (recipe.inChart e).phase=φ → (recipe.inChart e).pulsePhase=ψ →
    ∀ (r₀ : Scale) (r : Fin m → Scale) (s : Scale) (A e₀ : ℝ),
      (r₀:ℝ)≤1 → 0<A → A≤Amax → (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) →
      (s:ℝ)≤previousWidth r₀ r m →
    ∀ (U : Set X𝚌), IsOpen U → U⊆Kp →
    ∀ (bank : InitialColumns M dv m k) (initial : M → V𝚌),
      let data := recipe.inChart e
      let cols := bank.inChart e
      let F := initial ∘ (e.symm : X𝚌 → M)
      let L := A/(r₀:ℝ)
      let μ := L*(s:ℝ)
      let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) m
      let next := realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
      let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
      OrdinaryStart J data cols startWeak F (Ω 0) r₀ L B a R e₀ →
      (∀ x∈Ω 0, ∀ i, |data.weight i x|≤1) →
      (∀ x∈Ω 0, ∀ i, data.weight i x≠0 →
        inner ℝ (cols.spare x) (cols.weak i x)=0 ∧ inner ℝ (cols.weak i x) (cols.weak i x)=1 ∧
        ∀ l, inner ℝ (cols.measured l x) (cols.weak i x)=0) →
      (∀ i, ContDiffOn ℝ ∞ (data.weight i) (Ω 0) ∧
        WeightedJetBound (J+3) r₀ (Ω 0) (data.weight i) R) →
      ContDiffOn ℝ ∞ data.pulseAmplitude (Ω 0) →
      WeightedJetBound (J+3) r₀ (Ω 0) data.pulseAmplitude R →
      (∀ x∈U, ∑ i, data.weight i x = 1) →
      ((∀ j≤m, (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
        (realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
      (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
      (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
      JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
      JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
        PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
      WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
      (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
        fderiv ℝ next.F x∈FirstJetClass.firstJets
          (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
      (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
        WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
        ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
      JetBudget J s U U (fun x =>
        nativeChartGramForm (fderiv ℝ ((realize (n:=dn) recipe bank initial r
          (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : X𝚌 → M)) x) -
        nativeChartGramForm (fderiv ℝ F x) -
        (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
        μ^2 • PulseStageMetricBudget.debit
          (fun q : X𝚌 × ℝ => pulseK recipe bank
            (ordinaryPrefix (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) m)
            (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
        ((∑ i : Fin m, (L*(r i:ℝ))^2 * (P*accumulated r₀ r L e₀ (i.val+1))) + μ^2 * cap) := by
  obtain ⟨P,hP,C,hC,Amax,hAmax,buy⟩ := exists_actual_preterminal_chart_history_budget
    (dv:=dv) (k:=k) J φ ψ e he Ω K hΩ hK hKO inside within hφ Kp hKp hpK hψ B a R ha hR
  refine ⟨P,hP,C,hC,Amax,hAmax,?_⟩
  intro recipe samePhase samePulse r₀ r s A e₀ hr₀ hA small down endWidth U hU hUK
    bank initial data cols F L μ startWeak st next cap init weightAbs weakGeom hWt rb bb partition
  have out := buy recipe samePhase samePulse r₀ r s A e₀ hr₀ hA small down endWidth U hU hUK
    bank initial init weightAbs weakGeom hWt rb bb partition
  have atM := out.1 m le_rfl
  have oldRead : (ordinaryPrefix (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) m).InChart st e (Ω m) := by
    simpa only [realize,if_pos (le_refl m)] using atM
  exact ⟨out, actual_preterminal_chart_gram_budget J recipe bank initial e startWeak Ω U hU
    (hUK.trans hpK) (fun i => (inside i).trans (hKO i)) r₀ r s down endWidth L B a e₀ P cap
    (div_pos hA r₀.property) out.2.2.1 oldRead out.2.1 out.2.2.2.2.1⟩

end FullActualHistoryGram

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section SynchronizedHistory

open Set Manifold GlobalEmbedding.Paper PolarGap NativeAccelerationJets NativeTangentialLeakageJets PulseStageMetricBudget
open scoped ContDiff InnerProductSpace BigOperators
variable {dn dv m k : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E dn) M]
  [IsManifold 𝓘(ℝ,E dn) ∞ M] [Finite «ι»]
local notation "X𝚌" => E dn
local notation "V𝚌" => E dv

/-- Uniform prices and an amplitude allowance for a finite chart bank.
The successive widths are specified by fractions of the still unchosen base
radius. Every coordinate estimate reads the same globally defined map and
transported columns, including the last Gram increment. -/
theorem exists_finite_actual_preterminal_chart_gram_budget
    (J : ℕ) (φ : «ι» → Fin m → X𝚌 → ℝ) (ψ : «ι» → X𝚌 → ℝ)
    (chart : «ι» → OpenPartialHomeomorph M X𝚌)
    (he : ∀ l, chart l∈IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (domain : «ι» → ℕ → Set X𝚌) (K : «ι» → Fin m → Set X𝚌) (hO : ∀l j, IsOpen (domain l j))
    (hK : ∀l i, IsCompact (K l i)) (hKO : ∀l i, K l i ⊆ domain l i.val)
    (inside : ∀l i, domain l (i.val+1) ⊆ K l i) (within : ∀l, domain l 0 ⊆ (chart l).target)
    (hφ : ∀l i, ContDiffOn ℝ ∞ (φ l i) (domain l 0))
    (Kp : «ι» → Set X𝚌) (hKp : ∀l, IsCompact (Kp l)) (hpK : ∀l, Kp l ⊆ domain l m)
    (hψ : ∀l, ContDiffOn ℝ ∞ (ψ l) (domain l m))
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ),
    ∀ (v : Fin m → Scale) (vp : Scale),
      (∀ i, (v i:ℝ)≤previousWidth ⟨1,zero_lt_one⟩ v i.val) →
      (vp:ℝ)≤previousWidth ⟨1,zero_lt_one⟩ v m →
    ∀ (A e₀ : ℝ), 0<A → A≤Amax →
    ∀ (recipe : Recipe M m k),
      (∀ l, (recipe.inChart (chart l)).phase=φ l) →
      (∀ l, (recipe.inChart (chart l)).pulsePhase=ψ l) →
    ∀ (bank : InitialColumns M dv m k) (initial : M → V𝚌) (r₀ : Scale), (r₀:ℝ)≤1 →
      let r := fun i : Fin m => (⟨(r₀:ℝ)*(v i:ℝ),mul_pos r₀.property (v i).property⟩ : Scale)
      let s := (⟨(r₀:ℝ)*(vp:ℝ),mul_pos r₀.property vp.property⟩ : Scale)
      let L := A/(r₀:ℝ)
      let μ := L*(s:ℝ)
      (∀i, L*(r i:ℝ)=A*(v i:ℝ)) ∧ μ=A*(vp:ℝ) ∧
      ∀ (l : «ι») (U : Set X𝚌), IsOpen U → U⊆Kp l →
      let e := chart l
      let Ω := domain l
      let data := recipe.inChart e
      let cols := bank.inChart e
      let F := initial ∘ (e.symm : X𝚌 → M)
      let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) m
      let next := realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
      let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
      OrdinaryStart J data cols startWeak F (Ω 0) r₀ L B a R e₀ →
      (∀ x∈Ω 0, ∀ i, |data.weight i x|≤1) →
      (∀ x∈Ω 0, ∀ i, data.weight i x≠0 →
        inner ℝ (cols.spare x) (cols.weak i x)=0 ∧ inner ℝ (cols.weak i x) (cols.weak i x)=1 ∧
        ∀ l, inner ℝ (cols.measured l x) (cols.weak i x)=0) →
      (∀ i, ContDiffOn ℝ ∞ (data.weight i) (Ω 0) ∧
        WeightedJetBound (J+3) r₀ (Ω 0) (data.weight i) R) →
      ContDiffOn ℝ ∞ data.pulseAmplitude (Ω 0) →
      WeightedJetBound (J+3) r₀ (Ω 0) data.pulseAmplitude R →
      (∀ x∈U, ∑ i, data.weight i x = 1) →
      ((∀ j≤m, (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
        (realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
      (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
      (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
      JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
      JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
        PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
      WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
      (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
        fderiv ℝ next.F x∈FirstJetClass.firstJets
          (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
      (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
        WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
        ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
      JetBudget J s U U (fun x =>
        nativeChartGramForm (fderiv ℝ ((realize (n:=dn) recipe bank initial r
          (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : X𝚌 → M)) x) -
        nativeChartGramForm (fderiv ℝ F x) -
        (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
        μ^2 • PulseStageMetricBudget.debit
          (fun q : X𝚌 × ℝ => pulseK recipe bank
            (ordinaryPrefix (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) m)
            (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
        ((∑ i : Fin m, (L*(r i:ℝ))^2 * (P*accumulated r₀ r L e₀ (i.val+1))) + μ^2 * cap) := by
  classical
  letI := Fintype.ofFinite «ι»
  have purchase (l : «ι») := exists_actual_preterminal_chart_gram_budget (dv:=dv) (k:=k)
    J (φ l) (ψ l) (chart l) (he l) (domain l) (K l) (hO l) (hK l) (hKO l)
    (inside l) (within l) (hφ l) (Kp l) (hKp l) (hpK l) (hψ l) B a R ha hR
  choose p hp c hc cutoff hcut applyChart using purchase
  let P := 1+∑ l, p l
  let C := 1+∑ l, c l
  let «D» := 1+∑ l, (cutoff l)⁻¹
  have upper (f : «ι» → ℝ) (hf : ∀l, 0<f l) (l : «ι») : f l ≤ 1+∑ l, f l :=
    (Finset.single_le_sum (fun i _ => (hf i).le) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left zero_le_one)
  have common (f : «ι» → ℝ) (hf : ∀l, 0<f l) : 0<1+∑ l, f l :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun l _ => (hf l).le))
  have dpos : 0<«D» := common _ (fun l => inv_pos.mpr (hcut l))
  refine ⟨P,common p hp,C,common c hc,«D»⁻¹,inv_pos.mpr dpos,?_⟩
  intro v vp steps last A e₀ hA small recipe ph ps bank initial r₀ hr₀ r s L μ
  have prior (j : ℕ) : (previousWidth r₀ r j:ℝ) =
      (r₀:ℝ)*(previousWidth ⟨1,zero_lt_one⟩ v j:ℝ) := by
    by_cases hz : j=0
    · simp [previousWidth,hz]
    · by_cases hj : j-1<m <;> simp [previousWidth,hz,hj,r]
  have down (i : Fin m) : (r i:ℝ)≤previousWidth r₀ r i.val := by
    rw [prior]
    exact mul_le_mul_of_nonneg_left (steps i) r₀.property.le
  have lastWidth : (s:ℝ)≤previousWidth r₀ r m := by
    rw [prior]
    exact mul_le_mul_of_nonneg_left last r₀.property.le
  have slope (x : ℝ) : L*((r₀:ℝ)*x)=A*x := by
    change (A/(r₀:ℝ))*((r₀:ℝ)*x)=A*x
    rw [← mul_assoc,div_mul_cancel₀ _ r₀.property.ne']
  refine ⟨fun i => slope (v i),slope vp,?_⟩
  intro l U hU hUK e Ω data cols F startWeak st next cap init weightAbs weakGeom hWt rb bb partition
  have boundP : p l ≤ P := upper p hp l
  have boundC : c l ≤ C := upper c hc l
  have allow : A≤cutoff l := small.trans (by
    calc
      «D»⁻¹ ≤ ((cutoff l)⁻¹)⁻¹ := (inv_le_inv₀ dpos (inv_pos.mpr (hcut l))).2
        (upper (fun j => (cutoff j)⁻¹) (fun j => inv_pos.mpr (hcut j)) l)
      _ = cutoff l := inv_inv _)
  have out := applyChart l recipe (ph l) (ps l) r₀ r s A e₀ hr₀ hA allow down lastWidth
    U hU hUK bank initial init weightAbs weakGeom hWt rb bb partition
  obtain ⟨⟨reads,readPulse,stagePrefix,shape,pulse,raw,smooth,gap,materials⟩,total⟩ := out
  have nonneg := accumulated_nonneg r₀ r L e₀ (div_pos hA r₀.property).le init.shape.2.1
  have relax (j : ℕ) : p l * accumulated r₀ r L e₀ j ≤ P * accumulated r₀ r L e₀ j :=
    mul_le_mul_of_nonneg_right boundP (nonneg j)
  have μpos : 0<μ := mul_pos (div_pos hA r₀.property) s.property
  have capLe : c l*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)≤cap :=
    mul_le_mul_of_nonneg_right boundC
      (add_nonneg (add_nonneg (nonneg m) (div_nonneg s.property.le (previousWidth r₀ r m).property.le)) μpos.le)
  refine ⟨⟨reads,readPulse,?_,shape.le capLe,pulse.le capLe,
    fold_weighted le_rfl le_rfl Subset.rfl boundC raw,smooth,gap,?_⟩,?_⟩
  · intro j hj
    have stage := stagePrefix j hj
    refine ⟨stage.smooth,stage.first,fold_weighted le_rfl le_rfl Subset.rfl boundP stage.raw,
      fun i => ⟨(stage.materials i).1,fold_weighted le_rfl le_rfl Subset.rfl boundP (stage.materials i).2.1,
        (stage.materials i).2.2⟩,stage.inner,stage.shape.le (relax j),
      fun i eq => (stage.stage i eq).le (relax j),stage.gap⟩
  · intro i
    exact ⟨(materials i).1,fold_weighted le_rfl le_rfl Subset.rfl boundC (materials i).2.1,
      (materials i).2.2⟩
  · exact total.le (add_le_add (Finset.sum_le_sum (fun (i : Fin m) _ =>
      mul_le_mul_of_nonneg_left (relax (i.val+1)) (sq_nonneg (L*(r i:ℝ)))))
      (mul_le_mul_of_nonneg_left capLe (sq_nonneg μ)))

end SynchronizedHistory

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section BackwardChartPayment

open FiniteStageMetricBudget
open scoped BigOperators

/-- The last of the preterminal steps is the spare pulse. The terminal
width has the additional factor `τ`. Both the ratios and the permissible
initial shape error are selected before the amplitude and base radius. -/
theorem exists_prepaid_preterminal_chart_scales (m : ℕ) (P C η τ : ℝ)
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hη : 0 < η) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    ∃ t : Fin (m+1) → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1) ∧ ∃ ε > (0 : ℝ),
    ∀ (A : ℝ), 0 < A → A ≤ 1 → ∀ r₀ : Scale, ∃ (r : Fin m → Scale) (s sTerm : Scale),
      (∀ i, (r i : ℝ) = (r₀ : ℝ)*prefixRatio t i.castSucc) ∧
      (s : ℝ) = (r₀ : ℝ)*prefixRatio t (Fin.last m) ∧
      (sTerm : ℝ) = (r₀ : ℝ)*totalRatio τ t ∧ (sTerm : ℝ) = (s : ℝ)*τ ∧
      (∀ i, (r i : ℝ)/(previousWidth r₀ r i.val : ℝ) = t i.castSucc ∧
        (r i : ℝ) ≤ previousWidth r₀ r i.val) ∧
      (s : ℝ)/(previousWidth r₀ r m : ℝ) = t (Fin.last m) ∧
      (s : ℝ) ≤ previousWidth r₀ r m ∧ (sTerm : ℝ) ≤ s ∧
      let L := A/(r₀ : ℝ)
      let μp := L*(s : ℝ)
      let μTerm := L*(sTerm : ℝ)
      ∀ e₀ : ℝ, 0 ≤ e₀ → e₀ ≤ ε →
      let cap := C*(accumulated r₀ r L e₀ m + (s : ℝ)/(previousWidth r₀ r m : ℝ) + μp)
      cap ≤ τ^2*η/((m:ℝ)+2) ∧
      (∑ i, (L*(r i : ℝ))^2*(P*accumulated r₀ r L e₀ (i.val+1))) + μp^2*cap ≤ η*μTerm^2 := by
  classical
  let K := max 1 (max P C)
  have hK₁ : (1:ℝ) ≤ K := le_max_left _ _
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hPK : P ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let δ := η / ((((m+1:ℕ):ℝ)+1)*(max 1 K)^(m+1)*(1+2*((m+1:ℕ):ℝ)))
  have hδ : 0 < δ := by
    have posMax : 0 < max 1 K := hK.trans_le (le_max_right _ _)
    dsimp only [δ]
    positivity
  obtain ⟨t,ht,htot,buy⟩ := exists_prepaid_backward_installation_ratios
    (m+1) K η τ hK.le hη hτ hτ₁
  let ε := δ*(totalRatio τ t)^2/K
  have hε : 0 < ε := div_pos (mul_pos hδ (sq_pos_of_pos htot)) hK
  refine ⟨t,fun i => ⟨(ht i).1,(ht i).2.1⟩,ε,hε,?_⟩
  intro A hA hA₁ r₀
  obtain ⟨factor, priced⟩ := buy A hA hA₁
  let before (j : ℕ) := ∏ i ∈ Finset.univ.filter (fun i : Fin (m+1) => i.val < j), t i
  have pref (i : Fin (m+1)) : prefixRatio t i = before (i.val+1) := by
    unfold prefixRatio before
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.le_def,Nat.lt_succ_iff]
  have step (i : Fin (m+1)) : before (i.val+1) = t i * before i.val := by
    let earlier := Finset.univ.filter (fun j : Fin (m+1) => j.val < i.val)
    have fresh : i ∉ earlier := by simp [earlier]
    have plus : Finset.univ.filter (fun j : Fin (m+1) => j.val < i.val+1) = insert i earlier := by
      ext j
      simp only [earlier,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]
      omega
    change (∏ j ∈ Finset.univ.filter (fun j : Fin (m+1) => j.val < i.val+1), t j) =
      t i * ∏ j ∈ earlier, t j
    rw [plus,Finset.prod_insert fresh]
  let w : Fin (m+1) → Scale := fun i =>
    ⟨(r₀:ℝ)*prefixRatio t i,mul_pos r₀.property (Finset.prod_pos fun j _ => (ht j).1)⟩
  let r (i : Fin m) := w i.castSucc
  let s := w (Fin.last m)
  let sTerm : Scale := ⟨(r₀:ℝ)*totalRatio τ t,mul_pos r₀.property htot⟩
  have prior (j : ℕ) (hj : j≤m) : (previousWidth r₀ r j : ℝ) = (r₀:ℝ)*before j := by
    cases j with
    | zero => simp [previousWidth,before]
    | succ j =>
      let i : Fin m := ⟨j,by omega⟩
      change (previousWidth r₀ r (i.val+1) : ℝ) = _
      rw [previousWidth_succ]
      exact congrArg (fun z : ℝ => (r₀:ℝ)*z) (pref i.castSucc)
  have ratio (i : Fin (m+1)) : (w i:ℝ)/(previousWidth r₀ r i.val : ℝ) = t i := by
    apply (div_eq_iff (previousWidth r₀ r i.val).property.ne').mpr
    rw [prior i.val (Nat.le_of_lt_succ i.isLt)]
    change (r₀:ℝ)*prefixRatio t i = t i*((r₀:ℝ)*before i.val)
    rw [pref,step]
    ring
  have down (i : Fin (m+1)) : (w i:ℝ) ≤ previousWidth r₀ r i.val :=
    (div_le_one (previousWidth r₀ r i.val).property).mp ((ratio i).trans_le (ht i).2.1)
  have lastPref : prefixRatio t (Fin.last m) = ∏ i, t i := by simp [prefixRatio,Fin.le_last]
  have stEq : (sTerm:ℝ) = (s:ℝ)*τ := by
    change (r₀:ℝ)*(τ*∏ i, t i) = ((r₀:ℝ)*prefixRatio t (Fin.last m))*τ
    rw [lastPref]
    ring
  refine ⟨r,s,sTerm,fun _ => rfl,rfl,rfl,stEq,fun i => ⟨ratio i.castSucc,down i.castSucc⟩,
    ratio (Fin.last m),down (Fin.last m),stEq.trans_le (mul_le_of_le_one_right s.property.le hτ₁),?_⟩
  intro L μp μTerm e₀ he₀ he cap
  let slope (i : Fin (m+1)) := A*prefixRatio t i
  have scaled (i : Fin (m+1)) : L*(w i:ℝ) = slope i := by
    change (A/(r₀:ℝ))*((r₀:ℝ)*prefixRatio t i) = A*prefixRatio t i
    rw [←mul_assoc,div_mul_cancel₀ _ r₀.property.ne']
  have scaledTerm : μTerm = A*totalRatio τ t := by
    change (A/(r₀:ℝ))*((r₀:ℝ)*totalRatio τ t) = _
    rw [←mul_assoc,div_mul_cancel₀ _ r₀.property.ne']
  let acc := accumulated r₀ r L e₀
  let err (j : ℕ) := K*acc j
  have nn (j : ℕ) : 0 ≤ acc j := accumulated_nonneg r₀ r L e₀ (div_pos hA r₀.property).le he₀ j
  have major (j : ℕ) : acc j ≤ err j := le_mul_of_one_le_left (nn j) hK₁
  have initial : err 0 ≤ δ*(totalRatio τ t)^2 := by
    calc
      err 0 = K*e₀ := rfl
      _ ≤ K*ε := mul_le_mul_of_nonneg_left he hK.le
      _ = δ*(totalRatio τ t)^2 := by
        dsimp only [ε]
        rw [mul_comm,div_mul_cancel₀ _ hK.ne']
  have bump (i : Fin m) : acc (i.val+1) = acc i.val + t i.castSucc + slope i.castSucc := by
    change accumulated r₀ r L e₀ (i.val+1) = _
    rw [accumulated,dif_pos i.isLt]
    change acc i.val + ((w i.castSucc:ℝ)/(previousWidth r₀ r i.castSucc.val:ℝ) +
      L*(w i.castSucc:ℝ)) = _
    rw [ratio,scaled,add_assoc]
  let payer (i : Fin (m+1)) := K*(err i.val + t i + slope i)
  have recur (i : Fin (m+1)) : err (i.val+1) ≤ payer i := by
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    by_cases h : i.val<m
    · let j : Fin m := ⟨i.val,h⟩
      have hj : j.castSucc = i := Fin.ext rfl
      have add := bump j
      change acc (i.val+1) = acc i.val + t j.castSucc + slope j.castSucc at add
      rw [hj] at add
      rw [add]
      linarith only [major i.val]
    · change accumulated r₀ r L e₀ (i.val+1) ≤ _
      rw [accumulated,dif_neg h,add_zero]
      change acc i.val ≤ err i.val + t i + slope i
      linarith only [major i.val,(ht i).1,(show 0 < slope i from (factor i).1)]
  obtain ⟨each,allSteps⟩ := priced err (mul_nonneg hK.le he₀) initial recur
  have ord (i : Fin m) : P*acc (i.val+1) ≤ payer i.castSucc := by
    rw [bump i]
    have raised := add_le_add (add_le_add (major i.val) (le_refl (t i.castSucc)))
      (le_refl (slope i.castSucc))
    have hOld : 0 ≤ err i.val := mul_nonneg hK.le (nn _)
    have hSum := add_nonneg (add_nonneg hOld (ht i.castSucc).1.le)
      (show 0 ≤ slope i.castSucc from (factor i.castSucc).1.le)
    exact (mul_le_mul_of_nonneg_left raised hP).trans (mul_le_mul_of_nonneg_right hPK hSum)
  have pulse : cap ≤ payer (Fin.last m) := by
    change C*(acc m + (s:ℝ)/(previousWidth r₀ r m:ℝ) + μp) ≤ _
    rw [show (s:ℝ)/(previousWidth r₀ r m:ℝ) = t (Fin.last m) from ratio _,
      show μp = slope (Fin.last m) from scaled _]
    have raised := add_le_add (add_le_add (major m) (le_refl (t (Fin.last m))))
      (le_refl (slope (Fin.last m)))
    have nonneg : 0 ≤ err m + t (Fin.last m) + slope (Fin.last m) :=
      add_nonneg (add_nonneg (mul_nonneg hK.le (nn _)) (ht _).1.le) (factor _).1.le
    exact (mul_le_mul_of_nonneg_left raised hC).trans (mul_le_mul_of_nonneg_right hCK nonneg)
  have lastTail : tailRatio τ t (Fin.last m) = τ := by
    have empty : Finset.univ.filter (fun j : Fin (m+1) => Fin.last m < j) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun j _ => not_lt_of_ge (Fin.le_last j))
    simp [tailRatio,empty]
  constructor
  · apply pulse.trans
    have hl := (each (Fin.last m)).1
    change payer (Fin.last m) ≤ (tailRatio τ t (Fin.last m))^2*η/(((m+1:ℕ):ℝ)+1) at hl
    have den : (((m+1:ℕ):ℝ)+1) = (m:ℝ)+2 := by push_cast; ring
    rwa [lastTail,den] at hl
  · have sumRows := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin m) _ =>
      mul_le_mul_of_nonneg_left (ord i) (sq_nonneg (slope i.castSucc)))
    have lastRow := mul_le_mul_of_nonneg_left pulse (sq_nonneg (slope (Fin.last m)))
    calc
      (∑ i, (L*(r i:ℝ))^2*(P*accumulated r₀ r L e₀ (i.val+1))) + μp^2*cap =
          (∑ i : Fin m, (slope i.castSucc)^2*(P*acc (i.val+1))) + (slope (Fin.last m))^2*cap := by
            simp only [acc,r,s,μp,scaled]
      _ ≤ (∑ i : Fin m, (slope i.castSucc)^2*payer i.castSucc) +
          (slope (Fin.last m))^2*payer (Fin.last m) := add_le_add sumRows lastRow
      _ = ∑ i : Fin (m+1), payer i*(slope i)^2 := by
        have swap (i : Fin (m+1)) : (slope i)^2*payer i = payer i*(slope i)^2 := mul_comm _ _
        rw [Fin.sum_univ_castSucc (fun i : Fin (m+1) => payer i*(slope i)^2)]
        simp only [swap]
      _ ≤ η*μTerm^2 := by rw [scaledTerm]; exact allSteps

end BackwardChartPayment

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section PrepaidSynchronizedHistory

open Set Manifold GlobalEmbedding.Paper PolarGap NativeAccelerationJets NativeTangentialLeakageJets PulseStageMetricBudget
open FiniteStageMetricBudget
open scoped ContDiff InnerProductSpace BigOperators
variable {dn dv m k : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E dn) M]
  [IsManifold 𝓘(ℝ,E dn) ∞ M] [Finite «ι»]
local notation "X𝚌" => E dn
local notation "V𝚌" => E dv

/-- The chart history prices are fixed before the terminal tolerance and ratio. -/
private theorem prepaid_chart_history_early_prices
    (J : ℕ) (φ : «ι» → Fin m → X𝚌 → ℝ) (ψ : «ι» → X𝚌 → ℝ)
    (chart : «ι» → OpenPartialHomeomorph M X𝚌)
    (he : ∀ l, chart l∈IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (domain : «ι» → ℕ → Set X𝚌) (K : «ι» → Fin m → Set X𝚌) (hO : ∀l j, IsOpen (domain l j))
    (hK : ∀l i, IsCompact (K l i)) (hKO : ∀l i, K l i ⊆ domain l i.val)
    (inside : ∀l i, domain l (i.val+1) ⊆ K l i) (within : ∀l, domain l 0 ⊆ (chart l).target)
    (hφ : ∀l i, ContDiffOn ℝ ∞ (φ l i) (domain l 0))
    (Kp : «ι» → Set X𝚌) (hKp : ∀l, IsCompact (Kp l)) (hpK : ∀l, Kp l ⊆ domain l m)
    (hψ : ∀l, ContDiffOn ℝ ∞ (ψ l) (domain l m))
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ),
    ∀ η τ : ℝ, 0<η → 0<τ → τ≤1 →
    ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
    ∀ (A e₀ : ℝ), 0<A → A≤min 1 Amax → e₀≤ε →
    ∀ (recipe : Recipe M m k),
      (∀ l, (recipe.inChart (chart l)).phase=φ l) →
      (∀ l, (recipe.inChart (chart l)).pulsePhase=ψ l) →
    ∀ (bank : InitialColumns M dv m k) (initial : M → V𝚌) (r₀ : Scale), (r₀:ℝ)≤1 →
    ∃ (r : Fin m → Scale) (s sTerm : Scale),
      (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
      (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
      (sTerm:ℝ)=(s:ℝ)*τ ∧
      (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
        (r i:ℝ)≤previousWidth r₀ r i.val) ∧
      (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
      (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
      let L := A/(r₀:ℝ)
      let μ := L*(s:ℝ)
      let μTerm := L*(sTerm:ℝ)
      ∀ (l : «ι») (U : Set X𝚌), IsOpen U → U⊆Kp l →
      let e := chart l
      let Ω := domain l
      let data := recipe.inChart e
      let cols := bank.inChart e
      let F := initial ∘ (e.symm : X𝚌 → M)
      let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) m
      let next := realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
      let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
      OrdinaryStart J data cols startWeak F (Ω 0) r₀ L B a R e₀ →
      (∀ x∈Ω 0, ∀ i, |data.weight i x|≤1) →
      (∀ x∈Ω 0, ∀ i, data.weight i x≠0 →
        inner ℝ (cols.spare x) (cols.weak i x)=0 ∧ inner ℝ (cols.weak i x) (cols.weak i x)=1 ∧
        ∀ l, inner ℝ (cols.measured l x) (cols.weak i x)=0) →
      (∀ i, ContDiffOn ℝ ∞ (data.weight i) (Ω 0) ∧
        WeightedJetBound (J+3) r₀ (Ω 0) (data.weight i) R) →
      ContDiffOn ℝ ∞ data.pulseAmplitude (Ω 0) →
      WeightedJetBound (J+3) r₀ (Ω 0) data.pulseAmplitude R →
      (∀ x∈U, ∑ i, data.weight i x = 1) →
      ((∀ j≤m, (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
        (realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
      (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
      (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
      JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
      JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
        PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
      WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
      (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
        fderiv ℝ next.F x∈FirstJetClass.firstJets
          (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
      (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
        WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
        ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
      cap ≤ τ^2*η/((m:ℝ)+2) ∧
      JetBudget J s U U (fun x =>
        nativeChartGramForm (fderiv ℝ ((realize (n:=dn) recipe bank initial r
          (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : X𝚌 → M)) x) -
        nativeChartGramForm (fderiv ℝ F x) -
        (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
        μ^2 • PulseStageMetricBudget.debit
          (fun q : X𝚌 × ℝ => pulseK recipe bank
            (ordinaryPrefix (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) m)
            (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
        (η*μTerm^2) := by
  obtain ⟨P,hP,C,hC,Amax,hAm,history⟩ := exists_finite_actual_preterminal_chart_gram_budget
    (dv:=dv) (k:=k) J φ ψ chart he domain K hO hK hKO inside within hφ
    Kp hKp hpK hψ B a R ha hR
  refine ⟨P,hP,C,hC,Amax,hAm,?_⟩
  intro η τ hη hτ hτ₁
  obtain ⟨t,ht,ε,hε,scales⟩ :=
    exists_prepaid_preterminal_chart_scales m P C η τ hP.le hC.le hη hτ hτ₁
  let one : Scale := ⟨1,zero_lt_one⟩
  obtain ⟨v,vp,_,unitOrd,unitPulse,_,_,unitSteps,_,unitLast,_,_⟩ :=
    scales 1 zero_lt_one le_rfl one
  have vEq (i : Fin m) : (v i:ℝ)=prefixRatio t i.castSucc := by
    simpa only [one,one_mul] using unitOrd i
  have vpEq : (vp:ℝ)=prefixRatio t (Fin.last m) := by
    simpa only [one,one_mul] using unitPulse
  refine ⟨t,ht,ε,hε,?_⟩
  intro A e₀ hA small hε₀ recipe ph ps bank initial r₀ hr₀
  obtain ⟨r,s,sTerm,ord,pulse,term,rel,steps,last,down,termDown,payment⟩ :=
    scales A hA (small.trans (min_le_left _ _)) r₀
  let scaled (v : Scale) : Scale := ⟨(r₀:ℝ)*(v:ℝ),mul_pos r₀.property v.property⟩
  have hr : r = fun i => scaled (v i) := by
    funext i
    apply Subtype.ext
    exact (ord i).trans (congrArg (fun x : ℝ => (r₀:ℝ)*x) (vEq i).symm)
  have hs : s = scaled vp := by
    apply Subtype.ext
    exact pulse.trans (congrArg (fun x : ℝ => (r₀:ℝ)*x) vpEq.symm)
  refine ⟨r,s,sTerm,ord,pulse,term,rel,steps,last,down,termDown,?_⟩
  subst r
  subst s
  have same := history v vp (fun i => (unitSteps i).2) unitLast A e₀ hA
    (small.trans (min_le_right _ _)) recipe ph ps bank initial r₀ hr₀
  intro L μ μTerm l U hU hUK e Ω data cols F startWeak st next cap init
    weightAbs weakGeom hWt rb bb partition
  have paid := same.2.2 l U hU hUK init weightAbs weakGeom hWt rb bb partition
  have priced := payment e₀ init.shape.2.1 hε₀
  exact ⟨paid.1,priced.1,paid.2.le priced.2⟩

/-- The common chart prices select all ordinary ratios, the pulse ratio
and the initial tolerance before the amplitude. Each physical history then
has these exact widths, and its complete preterminal metric error fits the
terminal squared slope on every selected chart. -/
theorem exists_prepaid_finite_actual_preterminal_chart_gram_budget
    (J : ℕ) (φ : «ι» → Fin m → X𝚌 → ℝ) (ψ : «ι» → X𝚌 → ℝ)
    (chart : «ι» → OpenPartialHomeomorph M X𝚌)
    (he : ∀ l, chart l∈IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (domain : «ι» → ℕ → Set X𝚌) (K : «ι» → Fin m → Set X𝚌) (hO : ∀l j, IsOpen (domain l j))
    (hK : ∀l i, IsCompact (K l i)) (hKO : ∀l i, K l i ⊆ domain l i.val)
    (inside : ∀l i, domain l (i.val+1) ⊆ K l i) (within : ∀l, domain l 0 ⊆ (chart l).target)
    (hφ : ∀l i, ContDiffOn ℝ ∞ (φ l i) (domain l 0))
    (Kp : «ι» → Set X𝚌) (hKp : ∀l, IsCompact (Kp l)) (hpK : ∀l, Kp l ⊆ domain l m)
    (hψ : ∀l, ContDiffOn ℝ ∞ (ψ l) (domain l m))
    (B a R η τ : ℝ) (ha : 0<a) (hR : 0≤R) (hη : 0<η) (hτ : 0<τ) (hτ₁ : τ≤1) :
    ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ),
    ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
    ∀ (A e₀ : ℝ), 0<A → A≤min 1 Amax → e₀≤ε →
    ∀ (recipe : Recipe M m k),
      (∀ l, (recipe.inChart (chart l)).phase=φ l) →
      (∀ l, (recipe.inChart (chart l)).pulsePhase=ψ l) →
    ∀ (bank : InitialColumns M dv m k) (initial : M → V𝚌) (r₀ : Scale), (r₀:ℝ)≤1 →
    ∃ (r : Fin m → Scale) (s sTerm : Scale),
      (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
      (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
      (sTerm:ℝ)=(s:ℝ)*τ ∧
      (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
        (r i:ℝ)≤previousWidth r₀ r i.val) ∧
      (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
      (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
      let L := A/(r₀:ℝ)
      let μ := L*(s:ℝ)
      let μTerm := L*(sTerm:ℝ)
      ∀ (l : «ι») (U : Set X𝚌), IsOpen U → U⊆Kp l →
      let e := chart l
      let Ω := domain l
      let data := recipe.inChart e
      let cols := bank.inChart e
      let F := initial ∘ (e.symm : X𝚌 → M)
      let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) m
      let next := realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
      let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
      OrdinaryStart J data cols startWeak F (Ω 0) r₀ L B a R e₀ →
      (∀ x∈Ω 0, ∀ i, |data.weight i x|≤1) →
      (∀ x∈Ω 0, ∀ i, data.weight i x≠0 →
        inner ℝ (cols.spare x) (cols.weak i x)=0 ∧ inner ℝ (cols.weak i x) (cols.weak i x)=1 ∧
        ∀ l, inner ℝ (cols.measured l x) (cols.weak i x)=0) →
      (∀ i, ContDiffOn ℝ ∞ (data.weight i) (Ω 0) ∧
        WeightedJetBound (J+3) r₀ (Ω 0) (data.weight i) R) →
      ContDiffOn ℝ ∞ data.pulseAmplitude (Ω 0) →
      WeightedJetBound (J+3) r₀ (Ω 0) data.pulseAmplitude R →
      (∀ x∈U, ∑ i, data.weight i x = 1) →
      ((∀ j≤m, (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
        (realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
      (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
      (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
      JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
      JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
        PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
      WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
      (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
        fderiv ℝ next.F x∈FirstJetClass.firstJets
          (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
      (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
        WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
        ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
      cap ≤ τ^2*η/((m:ℝ)+2) ∧
      JetBudget J s U U (fun x =>
        nativeChartGramForm (fderiv ℝ ((realize (n:=dn) recipe bank initial r
          (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : X𝚌 → M)) x) -
        nativeChartGramForm (fderiv ℝ F x) -
        (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
        μ^2 • PulseStageMetricBudget.debit
          (fun q : X𝚌 × ℝ => pulseK recipe bank
            (ordinaryPrefix (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) m)
            (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
        (η*μTerm^2) := by
  obtain ⟨P,hP,C,hC,Amax,hAm,buy⟩ := prepaid_chart_history_early_prices
    (dv:=dv) (k:=k) J φ ψ chart he domain K hO hK hKO inside within hφ
    Kp hKp hpK hψ B a R ha hR
  exact ⟨P,hP,C,hC,Amax,hAm,buy η τ hη hτ hτ₁⟩

end PrepaidSynchronizedHistory

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators InnerProductSpace MatrixOrder
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section GraphFiber
variable {d q : ℕ} {V : Submodule ℝ (E d)}

/-- The positive inverse Gram-root in the graph construction is read
on the projected standard vertical coordinates, in their original order. -/
def principalGraphAxis (T : V →L[ℝ] E q) (i : Fin q) : E (d+q) :=
  let P := CFC.sqrt (Matrix.gram ℝ (Reference.graphNormalColumns T))
  ∑ j, P⁻¹ j i • Reference.graphNormalColumns T j

theorem principalGraphAxis_orthonormal (T : V →L[ℝ] E q) :
    Orthonormal ℝ (principalGraphAxis T) :=
  (Reference.graphNormalColumns_polar T).1

private theorem principalGraphAxis_in_range (T : V →L[ℝ] E q) (i : Fin q) :
    principalGraphAxis T i ∈ LinearMap.range (Reference.graphVerticalNormal T).toLinearMap := by
  let S := LinearMap.range (Reference.graphVerticalNormal T).toLinearMap
  unfold principalGraphAxis
  apply S.sum_mem
  intro j _
  apply S.smul_mem
  exact ⟨(EuclideanSpace.basisFun (Fin q) ℝ) j,rfl⟩

/-- The isometry on the labelled vertical summand is fixed on every
coordinate by the principal polar formula above. -/
def graphVerticalReader (T : V →L[ℝ] E q) : E q →ₗᵢ[ℝ] E (d+q) :=
  let basis := (EuclideanSpace.basisFun (Fin q) ℝ).toBasis
  let U := basis.constr ℝ (principalGraphAxis T)
  U.isometryOfOrthonormal (v:=basis) (EuclideanSpace.basisFun (Fin q) ℝ).orthonormal (by
    have eq : (U ∘ basis) = principalGraphAxis T := by
      funext i
      exact basis.constr_basis ℝ _ i
    rw [eq]
    exact principalGraphAxis_orthonormal T)

theorem graphVerticalReader_basis (T : V →L[ℝ] E q) (i : Fin q) :
    graphVerticalReader T ((EuclideanSpace.basisFun (Fin q) ℝ) i) = principalGraphAxis T i :=
  (EuclideanSpace.basisFun (Fin q) ℝ).toBasis.constr_basis ℝ _ i

private theorem graphVerticalReader_in_range (T : V →L[ℝ] E q) (a : E q) :
    graphVerticalReader T a ∈ LinearMap.range (Reference.graphVerticalNormal T).toLinearMap := by
  let basis := EuclideanSpace.basisFun (Fin q) ℝ
  let S := LinearMap.range (Reference.graphVerticalNormal T).toLinearMap
  rw [← basis.sum_repr a,map_sum]
  apply S.sum_mem
  intro j _
  rw [map_smul,graphVerticalReader_basis]
  exact S.smul_mem _ (principalGraphAxis_in_range T j)

private theorem graphVerticalReader_in_normal (T : V →L[ℝ] E q) (a : E q) :
    graphVerticalReader T a ∈ (Reference.graphTangentPlane T)ᗮ := by
  obtain ⟨v,hv⟩ := graphVerticalReader_in_range T a
  rw [← hv]
  exact (Reference.graphTangentPlane T)ᗮ.starProjection_apply_mem _

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The horizontal block goes through the actual horizontal normal, including
its true coordinate inclusion into the graph. -/
def graphHorizontalReader (q : ℕ) (J : W →ₗᵢ[ℝ] Vᗮ) : W →ₗᵢ[ℝ] E (d+q) :=
  (Reference.graphLeft d q).comp (Vᗮ.subtypeₗᵢ.comp J)

private theorem graphHorizontalReader_range (T : V →L[ℝ] E q) (J : W →ₗᵢ[ℝ] Vᗮ) (w : W) :
    graphHorizontalReader q J w ∈ (Reference.graphTangentPlane T)ᗮ ∧
      graphHorizontalReader q J w ∈ (LinearMap.range (Reference.graphVerticalNormal T).toLinearMap)ᗮ :=
  (Reference.normal_orthogonal_to_vertical_iff T _).2 ⟨J w,rfl⟩

/-- Both blocks enter one map of Hilbert sums. Its first block is the graph
polar of the vertical projection. Its second block is the separately
transported horizontal normal. -/
def graphSplitReader (T : V →L[ℝ] E q) (J : W →ₗᵢ[ℝ] Vᗮ) :
    WithLp 2 (E q × W) →ₗᵢ[ℝ] E (d+q) :=
  let A := graphVerticalReader T
  let B := graphHorizontalReader q J
  let L := (A.toLinearMap.coprod B.toLinearMap).comp (WithLp.linearEquiv 2 ℝ (E q × W)).toLinearMap
  L.isometryOfInner (by
    intro z t
    have cross (a : E q) (w : W) : inner ℝ (A a) (B w) = 0 :=
      (graphHorizontalReader_range T J w).2 _ (graphVerticalReader_in_range T a)
    have opposite (w : W) (a : E q) : inner ℝ (B w) (A a) = 0 :=
      (real_inner_comm _ _).trans (cross a w)
    change inner ℝ (A z.ofLp.1 + B z.ofLp.2) (A t.ofLp.1 + B t.ofLp.2) = inner ℝ z t
    rw [WithLp.prod_inner_apply,inner_add_left,inner_add_right,inner_add_right,
      cross,opposite,A.inner_map_map,B.inner_map_map,add_zero,zero_add])

theorem graphSplitReader_parts (T : V →L[ℝ] E q) (J : W →ₗᵢ[ℝ] Vᗮ) (a : E q) (w : W) :
    graphSplitReader T J (WithLp.toLp 2 (a,w)) =
      graphVerticalReader T a + graphHorizontalReader q J w := rfl

theorem graphSplitReader_mem (T : V →L[ℝ] E q) (J : W →ₗᵢ[ℝ] Vᗮ)
    (z : WithLp 2 (E q × W)) : graphSplitReader T J z ∈ (Reference.graphTangentPlane T)ᗮ :=
  (Reference.graphTangentPlane T)ᗮ.add_mem (graphVerticalReader_in_normal T z.ofLp.1)
    (graphHorizontalReader_range T J z.ofLp.2).1

/-- A reference-fiber pulse with a labelled spare and locally specified weak
columns. Its energy and the installed energy agree even at zero weights. -/
theorem graphSplit_pulse_energy [CompleteSpace W] (T : V →L[ℝ] E q) (J : W →ₗᵢ[ℝ] Vᗮ)
    {k : ℕ} (sp : Fin q) (weights : Fin k → ℝ) (wk : Fin k → W) (τ : ℝ) :
    let basis := EuclideanSpace.basisFun (Fin q) ℝ
    let refP : WithLp 2 (E q × W) := WithLp.toLp 2 (basis sp,0)
    let refV := fun i : Fin k => (WithLp.toLp 2 (0,wk i) : WithLp 2 (E q × W))
    PulseCompanion.energy τ (PulseWindowAcceleration.acceleration
      (principalGraphAxis T sp) weights (fun i => graphHorizontalReader q J (wk i))) =
      PulseCompanion.energy τ (PulseWindowAcceleration.acceleration refP weights refV) := by
  intro basis refP refV
  let L := graphSplitReader T J
  have held : L refP = principalGraphAxis T sp := by
    change graphSplitReader T J (WithLp.toLp 2 (basis sp,0)) = _
    rw [graphSplitReader_parts,map_zero,add_zero,graphVerticalReader_basis]
  have weak (i : Fin k) : L (refV i) = graphHorizontalReader q J (wk i) := by
    change graphSplitReader T J (WithLp.toLp 2 (0,wk i)) = _
    rw [graphSplitReader_parts,map_zero,zero_add]
  have curve : PulseWindowAcceleration.acceleration (principalGraphAxis T sp) weights
      (fun i => graphHorizontalReader q J (wk i)) =
        fun θ => L (PulseWindowAcceleration.acceleration refP weights refV θ) := by
    funext θ
    simp only [← PulseRotationBudget.modelAcceleration_actual,PulseRotationBudget.modelAcceleration,
      map_add,map_sum,map_smul,held,weak]
  rw [curve]
  exact PulseTransport.energy_isometry L τ _

end GraphFiber

section ActualGraph
open scoped Bundle
variable {n d m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The slope of the very same horizontal map and scaled height that occur
in the map of the total space. -/
def actualGraphSlope (u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x)) (x : M) :
    LinearMap.range (mvfderiv 𝓘(ℝ,E n) u x).toLinearMap →L[ℝ] E (m+1) :=
  Reference.slopeOfHorizontalInjection (mvfderiv 𝓘(ℝ,E n) u x).toLinearMap
    (δ • mvfderiv 𝓘(ℝ,E n) b x).toLinearMap
    ((NormedSpace.fromTangentSpace (u x)).injective.comp (hi x))

theorem actualGraphNormal_eq (u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x)) (x : M) :
    normalSpace (I:=𝓘(ℝ,E n)) (Reference.referenceGraph u b δ) x =
      (Reference.graphTangentPlane (actualGraphSlope u b δ hi x))ᗮ := by
  have plane := Reference.graphTangentPlane_referenceGraph
    ((hu x).mdifferentiableAt (by simp)) ((hb x).mdifferentiableAt (by simp)) (hi x) δ
  change (LinearMap.range (mvfderiv 𝓘(ℝ,E n) (Reference.referenceGraph u b δ) x).toLinearMap)ᗮ = _
  exact congrArg (fun A : Submodule ℝ (E (d+(m+1))) => Aᗮ) plane.symm

/-- Buy the horizontal projection radius before the chosen graph. The
comparison from the H2 witness to the original C¹ immersion is its actual
derivative estimate. The reference-to-immersion discrepancy is paid once. -/
theorem exists_horizontal_graph_door [CompactSpace M] (g : Reference.Draft.Metric n M)
    (P : M → E d) (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ P)
    (hiP : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) P x)) :
    ∃ a > (0 : ℝ), ∀ (f u : M → E d) (ε τ : ℝ), 0 ≤ ε → 0 ≤ τ → ε+τ ≤ a/6 →
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x),
        ‖mvfderiv 𝓘(ℝ,E n) f x z - mvfderiv 𝓘(ℝ,E n) P x z‖^2 ≤ ε^2*g.inner x z z) →
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x),
        ‖mvfderiv 𝓘(ℝ,E n) u x z - mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ τ^2*g.inner x z z) →
      ProjectionDoor (n:=n) P u := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI metricNorm (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E n) x) :=
    (g.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  obtain ⟨a,ha,_,gap⟩ := exists_metric_normal_gap_radius g P hP hiP
  refine ⟨a,ha,?_⟩
  intro f u ε τ hε hτ hsmall prev chosen
  have normed (b : ℝ) (hb : 0 ≤ b) (x : M) (z : TangentSpace 𝓘(ℝ,E n) x) (y : E d)
      (hle : ‖y‖^2 ≤ b^2*g.inner x z z) : ‖y‖ ≤ b*‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg y) (mul_nonneg hb (norm_nonneg z))).mp
    rw [mul_pow,← real_inner_self_eq_norm_sq z]
    exact hle
  have allDiff (x : M) (z : TangentSpace 𝓘(ℝ,E n) x) :
      ‖mvfderiv 𝓘(ℝ,E n) u x z - mvfderiv 𝓘(ℝ,E n) P x z‖ ≤ (ε+τ)*‖z‖ := by
    calc
      _ ≤ ‖mvfderiv 𝓘(ℝ,E n) u x z - mvfderiv 𝓘(ℝ,E n) f x z‖ +
            ‖mvfderiv 𝓘(ℝ,E n) f x z - mvfderiv 𝓘(ℝ,E n) P x z‖ :=
        by
          simpa only [sub_add_sub_cancel] using norm_add_le
            (mvfderiv 𝓘(ℝ,E n) u x z - mvfderiv 𝓘(ℝ,E n) f x z)
            (mvfderiv 𝓘(ℝ,E n) f x z - mvfderiv 𝓘(ℝ,E n) P x z)
      _ ≤ τ*‖z‖+ε*‖z‖ :=
        add_le_add (normed τ hτ x z _ (chosen x z)) (normed ε hε x z _ (prev x z))
      _ = _ := by ring
  intro x
  refine ((gap u (ε+τ) (add_nonneg hε hτ) hsmall allDiff).2 x).trans_lt ?_
  exact (div_lt_one ha).2 (by linarith)

/-- Only the horizontal reference normal is moved by this polar. -/
def horizontalPolarReader (P u : M → E d) (door : ProjectionDoor (n:=n) P u) (x : M) :
    normalSpace (I:=𝓘(ℝ,E n)) P x →ₗᵢ[ℝ] (LinearMap.range (mvfderiv 𝓘(ℝ,E n) u x).toLinearMap)ᗮ :=
  (actualNormalPolarEquiv (normalSpace (I:=𝓘(ℝ,E n)) u x)
    (normalSpace (I:=𝓘(ℝ,E n)) P x) (door x)).toLinearIsometry

/-- Use zero in the reference fiber away from the active part of a local
weak unit. Multiplying by the actual weight recovers the original global
weighted material, including at zero weights. -/
def activeWeak (data : Recipe M m k) (P : M → E d) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x)
    (i : Fin k) (x : M) : normalSpace (I:=𝓘(ℝ,E n)) P x :=
  if h : data.weight i x ≠ 0 then ⟨v i x,hv i x h⟩ else 0

theorem activeWeak_weighted (data : Recipe M m k) (P : M → E d) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x)
    (i : Fin k) (x : M) :
    data.weight i x • (activeWeak data P v hv i x : E d) = data.weight i x • v i x := by
  by_cases h : data.weight i x=0
  · rw [h,zero_smul,zero_smul]
  · simp only [activeWeak,dite_eq_left h]

/-- The first m canonical graph axes are measured, the last is the spare.
The weak part first follows the horizontal polar and then graphLeft. -/
def actualGraphColumns (data : Recipe M m k) (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x) :
    InitialColumns M (d+(m+1)) m k where
  measured i x := principalGraphAxis (actualGraphSlope u b δ hi x) i.castSucc
  spare x := principalGraphAxis (actualGraphSlope u b δ hi x) (Fin.last m)
  weak i x := graphHorizontalReader (m+1) (horizontalPolarReader P u door x)
    (activeWeak data P v hv i x)

theorem actualGraphColumns_valid (data : Recipe M m k) (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (hvUnit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x)=1) :
    (actualGraphColumns data P u b δ hi door v hv).Valid (n:=n) data (Reference.referenceGraph u b δ) := by
  let T := actualGraphSlope u b δ hi
  let Jx := horizontalPolarReader P u door
  let wk := activeWeak data P v hv
  have vertical (i : Fin (m+1)) (x : M) :
      principalGraphAxis (T x) i ∈ normalSpace (I:=𝓘(ℝ,E n)) (Reference.referenceGraph u b δ) x := by
    rw [actualGraphNormal_eq u b δ hu hb hi x,← graphVerticalReader_basis (T x) i]
    exact graphVerticalReader_in_normal (T x) _
  have ortho (x : M) := orthonormal_iff_ite.mp (principalGraphAxis_orthonormal (T x))
  have null (i : Fin (m+1)) (a : Fin k) (x : M) :
      inner ℝ (principalGraphAxis (T x) i) (graphHorizontalReader (m+1) (Jx x) (wk a x)) = 0 :=
    (graphHorizontalReader_range (T x) (Jx x) (wk a x)).2 _ (principalGraphAxis_in_range (T x) i)
  refine ⟨fun i x => vertical i.castSucc x,fun x => vertical (Fin.last m) x,?_,?_,?_,?_,hw,
    fun i x _ => null (Fin.last m) i x,fun j i x _ => null j.castSucc i x,?_⟩
  · intro i x _
    rw [actualGraphNormal_eq u b δ hu hb hi x]
    exact (graphHorizontalReader_range (T x) (Jx x) (wk i x)).1
  · intro i j x
    change inner ℝ (principalGraphAxis (T x) i.castSucc) (principalGraphAxis (T x) j.castSucc) =
      (if i = j then 1 else 0)
    simpa only [Fin.castSucc_inj] using ortho x i.castSucc j.castSucc
  · intro x
    change inner ℝ (principalGraphAxis (T x) (Fin.last m)) (principalGraphAxis (T x) (Fin.last m)) = 1
    simpa using ortho x (Fin.last m) (Fin.last m)
  · intro i x
    have diff : i.castSucc ≠ Fin.last m := fun h => i.isLt.ne (congrArg Fin.val h)
    change inner ℝ (principalGraphAxis (T x) i.castSucc) (principalGraphAxis (T x) (Fin.last m)) = 0
    simpa only [ite_eq_right diff] using ortho x i.castSucc (Fin.last m)
  · intro i x hx
    change inner ℝ (graphHorizontalReader (m+1) (Jx x) (wk i x))
      (graphHorizontalReader (m+1) (Jx x) (wk i x)) = 1
    rw [LinearIsometry.inner_map_map]
    change inner ℝ (activeWeak data P v hv i x : E d) (activeWeak data P v hv i x : E d) = 1
    simpa only [activeWeak,dite_eq_left hx] using hvUnit i x hx

/-- The prepaid profile is entirely in the fixed direct sum of the labelled
vertical coordinates and the reference horizontal fiber. The angular energy
uses the principal graph axes and the genuine horizontal polar on the other
side of the equality. -/
theorem actualGraph_pulse_energy (data : Recipe M m k) (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x)
    (x : M) (τ : ℝ) :
    let cols := actualGraphColumns data P u b δ hi door v hv
    let refP := WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) (Fin.last m),
      (0 : normalSpace (I:=𝓘(ℝ,E n)) P x))
    let refV := fun i : Fin k => WithLp.toLp 2 ((0 : E (m+1)),activeWeak data P v hv i x)
    PulseCompanion.energy τ (fun θ => pulseK data cols (start (Reference.referenceGraph u b δ)) (x,θ)) =
      PulseCompanion.energy τ (PulseWindowAcceleration.acceleration refP (fun i => data.weight i x) refV) := by
  letI : CompleteSpace (normalSpace (I:=𝓘(ℝ,E n)) P x) :=
    FiniteDimensional.complete ℝ (normalSpace (I:=𝓘(ℝ,E n)) P x)
  exact graphSplit_pulse_energy (actualGraphSlope u b δ hi x) (horizontalPolarReader P u door x)
    (Fin.last m) (fun i => data.weight i x) (fun i => activeWeak data P v hv i x) τ

end ActualGraph
end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section PhysicalTarget
variable {M : Type*} [TopologicalSpace M]

/-- The H2 graph in the prescribed target uses the same Euclidean order as
the graph used to construct the two normal summands. The only difference
is the equality of the dimensions. -/
theorem initialHeightGraph_eq_reference {d q N : ℕ} (h : d+q=N)
    (δ : ℝ) (u : M → E d) (b : M → E q) :
    initialHeightGraph h δ u b = h ▸ Reference.referenceGraph u b δ := by
  subst N
  let readBlock (p : (Fin d ⊕ Fin q) ≃ Fin (d+q)) (z : E d × E q) : E (d+q) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p)
      ((PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin q => ℝ)).symm (WithLp.toLp 2 z))
  let p : (Fin d ⊕ Fin q) ≃ Fin (d+q) := finSumFinEquiv.trans (finCongr (rfl : d+q = d+q))
  have index_eq : p = finSumFinEquiv := by ext j; rfl
  have read_eq (z : E d × E q) : readBlock p z = Reference.graphConcat d q z := by
    rw [index_eq] <;> rfl
  funext x
  calc
    initialHeightGraph rfl δ u b x =
        readBlock p (u x, 0) + readBlock p (δ • ((0,b x) : E d × E q)) := rfl
    _ = Reference.graphConcat d q ((u x,0) + δ • ((0,b x) : E d × E q)) := by
      rw [read_eq,read_eq,map_add]
    _ = Reference.referenceGraph u b δ x := by
      change Reference.graphConcat d q _ = Reference.graphConcat d q (u x,δ • b x)
      apply congrArg (Reference.graphConcat d q)
      exact Prod.ext (by simp) (by simp)

/-- The height of this witness is the original Whitney map, with exactly
the padding used in the definition of the critical graph. -/
theorem initialCriticalGraph_eq_reference {n : ℕ} (hn : 7 ≤ n)
    (δ : ℝ) (u : M → E (2*n-1)) (b : M → E (2*n+1)) :
    let hsize : (2*n-1)+(n-2)*(n-1)/2=criticalDim n :=
      (Reference.Phase1Check.reference_inventory n hn).1
    let hroom := (Reference.Phase1Check.reference_inventory n hn).2.2.1
    initialCriticalGraph hn δ u b =
      hsize ▸ Reference.referenceGraph u (padHeight hroom b) δ := by
  exact initialHeightGraph_eq_reference (Reference.Phase1Check.reference_inventory n hn).1
    δ u (padHeight (Reference.Phase1Check.reference_inventory n hn).2.2.1 b)

variable {n d m k N : ℕ} [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- Literal transport of the three fields along the equality of ambient
dimensions. This preserves every measured label and the last spare. -/
def actualHeightColumns (h : d+(m+1)=N) (data : Recipe M m k)
    (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x) :
    InitialColumns M N m k :=
  h ▸ actualGraphColumns data P u b δ hi door v hv

theorem actualHeightColumns_valid (h : d+(m+1)=N) (data : Recipe M m k)
    (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (huv : ∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x)=1) :
    (actualHeightColumns h data P u b δ hi door v hv).Valid (n:=n) data
      (initialHeightGraph h δ u b) := by
  subst N
  rw [initialHeightGraph_eq_reference]
  exact actualGraphColumns_valid data P u b δ hu hb hi door v hv hw huv

/-- The reference energy uses only the early reference fiber, fixed weighted
weak materials and last coordinate. -/
def referencePulseEnergy (data : Recipe M m k) (P : M → E d) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x)
    (x : M) (τ : ℝ) : ℝ :=
  let p := WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) (Fin.last m),
    (0 : normalSpace (I:=𝓘(ℝ,E n)) P x))
  let w := fun i : Fin k => WithLp.toLp 2 ((0 : E (m+1)),activeWeak data P v hv i x)
  PulseCompanion.energy τ (PulseWindowAcceleration.acceleration p (fun i => data.weight i x) w)

theorem actualHeightColumns_energy (h : d+(m+1)=N) (data : Recipe M m k)
    (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x)
    (x : M) (τ : ℝ) :
    let F := initialHeightGraph h δ u b
    let cols := actualHeightColumns h data P u b δ hi door v hv
    PulseCompanion.energy τ (fun θ => pulseK data cols (start F) (x,θ)) =
      referencePulseEnergy data P v hv x τ := by
  subst N
  exact actualGraph_pulse_energy data P u b δ hi door v hv x τ

private theorem recast_height {q : ℕ} (hq : m+1=q) (hs : d+q=N)
    (δ : ℝ) (u : M → E d) (b : M → E q) :
    initialHeightGraph ((congrArg (d+·) hq).trans hs) δ u (hq.symm ▸ b) =
      initialHeightGraph hs δ u b := by
  subst q
  rfl

theorem criticalGraph_columns_from_gap (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2)
    (data : Recipe M m k) (P u : M → E (2*n-1)) (b : M → E (2*n+1)) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u)
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x))
    (gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
      (normalSpace (I:=𝓘(ℝ,E n)) P x).starProjection‖ ≤ (1/2:ℝ))
    (v : Fin k → M → E (2*n-1))
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (huv : ∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x)=1) :
    let hs := (Reference.Phase1Check.reference_inventory n hn).1
    let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
    let b' : M → E (m+1) := room.symm ▸ padHeight hr b
    let hN := (congrArg ((2*n-1)+·) room).trans hs
    let door : ProjectionDoor (n:=n) P u := fun x => (gap x).trans_lt (by norm_num)
    let cols := actualHeightColumns hN data P u b' δ hi door v hv
    cols.Valid (n:=n) data (initialCriticalGraph hn δ u b) ∧
      ∀ x τ, PulseCompanion.energy τ (fun θ => pulseK data cols (start (initialCriticalGraph hn δ u b)) (x,θ)) =
        referencePulseEnergy data P v hv x τ := by
  intro hs hr b' hN door cols
  have smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E ((n-2)*(n-1)/2)) ∞ (padHeight hr b) := by
    unfold padHeight
    exact ContinuousLinearMap.contMDiff _ |>.comp hb
  have castSmooth {a q : ℕ} (h : a=q) (y : M → E q) (hy : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E q) ∞ y) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E a) ∞ (h.symm ▸ y) := by subst q; exact hy
  have eq : initialHeightGraph hN δ u b' = initialCriticalGraph hn δ u b :=
    recast_height room hs δ u (padHeight hr b)
  rw [← eq]
  exact ⟨actualHeightColumns_valid hN data P u b' δ hu (castSmooth room _ smooth) hi door v hv hw huv,
    actualHeightColumns_energy hN data P u b' δ hi door v hv⟩

end PhysicalTarget
end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Matrix GlobalEmbedding.Paper
open scoped ContDiff MatrixOrder Matrix.Norms.L2Operator BigOperators InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
variable {n d m k N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- Smoothness of the prescribed inverse Gram-root coordinate, including its
choice of sign and order. No new orthonormal frame is selected. -/
theorem actualPrincipalGraphAxis_contMDiff (u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (i : Fin (m+1)) :
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (d+(m+1))) ∞
      (fun x => principalGraphAxis (actualGraphSlope u b δ hi x) i) := by
  classical
  let F := Reference.referenceGraph u b δ
  let T := actualGraphSlope u b δ hi
  let cols (x : M) := Reference.graphNormalColumns (T x)
  have hF := Reference.contMDiff_referenceGraph hu hb δ
  have inj (x : M) : Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (d+(m+1))) F x) := by
    intro a t h
    have h' : mvfderiv 𝓘(ℝ,E n) F x a = mvfderiv 𝓘(ℝ,E n) F x t :=
      congrArg (NormedSpace.fromTangentSpace (F x)) h
    have diff := Reference.mvfderiv_referenceGraph
      ((hu x).mdifferentiableAt (by simp)) ((hb x).mdifferentiableAt (by simp)) δ
    change mvfderiv 𝓘(ℝ,E n) (Reference.referenceGraph u b δ) x a =
      mvfderiv 𝓘(ℝ,E n) (Reference.referenceGraph u b δ) x t at h'
    rw [diff a,diff t] at h'
    apply hi x
    apply (NormedSpace.fromTangentSpace (u x)).injective
    exact congrArg Prod.fst ((Reference.graphConcat d (m+1)).injective h')
  have hProj := smooth_immersion_normal_projection F hF inj
  have hc (j : Fin (m+1)) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (d+(m+1))) ∞ (fun x => cols x j) := by
    let v := Reference.graphRight d (m+1) ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) j)
    have e : (fun x => cols x j) =
        fun x => (normalSpace (I:=𝓘(ℝ,E n)) F x).starProjection v := by
      funext x
      change cols x j = (normalSpace (I:=𝓘(ℝ,E n)) (Reference.referenceGraph u b δ) x).starProjection v
      rw [actualGraphNormal_eq u b δ hu hb hi x]
      rfl
    rw [e]
    exact hProj.clm_apply (contMDiff_const (c:=v))
  let G (x : M) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.gram ℝ (cols x)
  have hp (x : M) : (G x).PosDef :=
    Matrix.posDef_gram_of_linearIndependent (Reference.graphNormalColumns_linearIndependent (T x))
  have entry (j l : Fin (m+1)) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (fun x => G x j l) :=
    (contDiff_inner (𝕜:=ℝ)).comp_contMDiff ((hc j).prodMk_space (hc l))
  have hG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Matrix (Fin (m+1)) (Fin (m+1)) ℝ) ∞ G := by
    have h : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Matrix (Fin (m+1)) (Fin (m+1)) ℝ) ∞
        (fun x => ∑ j, ∑ l, G x j l • Matrix.single j l (1:ℝ)) :=
      .sum fun j _ => .sum fun l _ => (entry j l).smul contMDiff_const
    convert h using 1
    funext x j l
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
  let S := selfAdjoint.submodule ℝ (Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
  let gS (x : M) : S := ⟨G x,(hp x).isHermitian⟩
  let proj : Matrix (Fin (m+1)) (Fin (m+1)) ℝ →L[ℝ] S :=
    (((2:ℝ)⁻¹) • (ContinuousLinearMap.id ℝ _ +
      (starL' ℝ : Matrix (Fin (m+1)) (Fin (m+1)) ℝ ≃L[ℝ] _).toContinuousLinearMap)).codRestrict S (by
        intro X
        change star ((2:ℝ)⁻¹ • (X+star X)) = (2:ℝ)⁻¹ • (X+star X)
        simp only [star_smul,star_trivial,star_add,star_star]
        exact congrArg (fun Y : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => (2:ℝ)⁻¹ • Y)
          (add_comm (star X) X))
  have symSmooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,S) ∞ gS := by
    have e : gS = fun x => proj (G x) := by
      funext x
      apply Subtype.ext
      change G x = (2:ℝ)⁻¹ • (G x + star (G x))
      rw [Matrix.star_eq_conjTranspose (G x), (hp x).isHermitian.eq, ← two_smul ℝ _, smul_smul]
      norm_num
    rw [e]
    exact proj.contDiff.comp_contMDiff hG
  have invSmooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Matrix (Fin (m+1)) (Fin (m+1)) ℝ) ∞
      (fun x => (CFC.sqrt (G x))⁻¹) := by
    intro x
    exact (smooth_positive_matrix_root (gS x) (hp x)).2.2.2.2.1.comp_contMDiffAt (symSmooth x)
  have coeff (j : Fin (m+1)) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞
      (fun x => (CFC.sqrt (G x))⁻¹ j i) := by
    let readEntry : Matrix (Fin (m+1)) (Fin (m+1)) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => A j i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact readEntry.toContinuousLinearMap.contDiff.comp_contMDiff invSmooth
  exact ContMDiff.sum fun j _ => (coeff j).smul (hc j)

/-- Both pieces read precisely the labelled coordinates used by the finite
installation; the ambient dimension cast changes neither field. -/
theorem actualHeightColumns_vertical_contMDiff (h : d+(m+1)=N) (data : Recipe M m k)
    (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x) :
    let cols := actualHeightColumns h data P u b δ hi door v hv
    (∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (cols.measured i)) ∧
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ cols.spare := by
  subst N
  exact ⟨fun i => actualPrincipalGraphAxis_contMDiff u b δ hu hb hi i.castSucc,
    actualPrincipalGraphAxis_contMDiff u b δ hu hb hi (Fin.last m)⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped ContDiff
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

variable {n d m k N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- Along the actual H2 graph, the weighted weak column is the ambient
horizontal polar applied to the original weighted material, followed by
the fixed horizontal inclusion. The weight may vanish on the sample. -/
theorem actualHeightColumns_weighted_weak_contMDiffOn
    (hN : d+(m+1)=N) (data : Recipe M m k) (P u : M → E d)
    (b : M → E (m+1)) (δ : ℝ)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ P)
    (hiP : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) P x))
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x)
    (S : Set M) (i : Fin k)
    (hweighted : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ (fun x => data.weight i x • v i x) S) :
    ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun x => data.weight i x •
      (actualHeightColumns hN data P u b δ hi door v hv).weak i x) S := by
  subst N
  let T := fun x => actualPolarOperator (normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection
    (normalSpace (I:=𝓘(ℝ,E n)) P x).starProjection
  let inc := (Reference.graphLeft d (m+1)).toContinuousLinearMap
  have hT : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E d →L[ℝ] E d) ∞ T S :=
    contMDiffOn_actualPolarOperator 𝓘(ℝ,E n) _ _ S
      (smooth_immersion_normal_projection (I:=𝓘(ℝ,E n)) u hu hi).contMDiffOn
      (smooth_immersion_normal_projection (I:=𝓘(ℝ,E n)) P hP hiP).contMDiffOn
      (fun x _ => door x)
  apply (inc.contMDiff.comp_contMDiffOn (hT.clm_apply hweighted)).congr
  intro x _
  let z := activeWeak data P v hv i x
  have read : T x (z : E d) = (horizontalPolarReader P u door x z : E d) := by
    change actualPolarOperator _ _ (z : E d) =
      (actualNormalPolarEquiv (normalSpace (I:=𝓘(ℝ,E n)) u x)
        (normalSpace (I:=𝓘(ℝ,E n)) P x) (door x) z : E d)
    rw [← actualNormalPolarEquiv_operator _ _ (door x)]
    simp [ContinuousLinearMap.comp_apply]
  change data.weight i x • inc (horizontalPolarReader P u door x z : E d) =
    inc (T x (data.weight i x • v i x))
  calc
    _ = data.weight i x • inc (T x (z : E d)) := by rw [read]
    _ = inc (T x (data.weight i x • (z : E d))) := by rw [map_smul,map_smul]
    _ = _ := congrArg (fun w : E d => inc (T x w)) (activeWeak_weighted data P v hv i x)

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set Topology GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

/-- Fix the horizontal reference before the pulse data and selected debit.
The same H2 witness supplies its derivative estimate, embedding, original
residual and the half-gap used in the literal normalized vertical and
horizontally transported weak columns. -/
theorem exists_reference_and_initial_graph_materials {n m k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) :
    ∃ P : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ P ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) P x)) ∧
      (∀ x, ‖P x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (w : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) P x w -
        mvfderiv 𝓘(ℝ,E n) f x w‖^2 ≤ (1/12:ℝ)^2*g'.inner x w w) ∧
      ∀ (data : Recipe M m k) (v : Fin k → M → E (2*n-1))
        (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x),
        (∀ i x, |data.weight i x| ≤ 1) →
        (∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x)=1) →
        ∀ K : ℝ, 0 ≤ K → ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
          ∀ (H : ℝ → Phase1.CovariantTwoTensorField n M) (A : ℝ),
          0<A → A<A₀ → K*A^2<1 → Phase1.IsSmoothSymmetricTensor (H A) →
          (∀ x w, |H A x w w| ≤ K*A^2*g'.inner x w w) → ∀ η : ℝ, 0<η →
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
            (∀ x, ‖u x-f x‖ ≤ C*A) ∧ (∀ x (w : TangentSpace 𝓘(ℝ,E n) x),
              ‖mvfderiv 𝓘(ℝ,E n) u x w - mvfderiv 𝓘(ℝ,E n) f x w‖^2 ≤ (C*A)^2*g'.inner x w w) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) P x).starProjection‖ ≤ (1/2:ℝ),
            let F := initialCriticalGraph hn δ u b
            ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧ IsEmbedding F ∧
            (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) ∧
            (∀ x z w, originalResidual g F x z w =
              g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
            (∀ x z, z ≠ 0 → 0 < originalResidual g F x z z - H A x z z ∧
              originalResidual g F x z z - H A x z z < η*g'.inner x z z) ∧
            let hs := (Reference.Phase1Check.reference_inventory n hn).1
            let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
            let hN := (congrArg ((2*n-1)+·) room).trans hs
            let door : ProjectionDoor (n:=n) P u := fun x => (gap x).trans_lt (by norm_num)
            let cols := actualHeightColumns hN data P u (room.symm ▸ padHeight hr b) δ hi door v hv
            cols.Valid (n:=n) data F ∧
              ∀ x τ, PulseCompanion.energy τ (fun θ => pulseK data cols (start F) (x,θ)) =
                referencePulseEnergy data P v hv x τ := by
  obtain ⟨P,hP,iP,nearP,dP,elect⟩ :=
    Stress.exists_referenceHorizontal_and_initialCriticalGraph_with_normal_gap
      hn hδ b hb hbInj g g' hbase f hf hH2
  refine ⟨P,hP,iP,nearP,dP,?_⟩
  intro data v hv hw huv K hK
  obtain ⟨A₀,C,hA₀,hC,choose⟩ := elect K hK
  refine ⟨A₀,C,hA₀,hC,?_⟩
  intro H A hA hs hρ hSmooth hBound η hη
  obtain ⟨u,hu,hi,«near»,der,gap,hF,emb,iF,res,err⟩ :=
    choose H A hA hs hρ hSmooth hBound η hη
  exact ⟨u,hu,hi,«near»,der,gap,hF,emb,iF,res,err,
    criticalGraph_columns_from_gap hn room data P u b δ hu hb hi gap v hv hw huv⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set Filter Topology GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open NativeAccelerationJets PolarGap PulseStageMetricBudget

variable {n m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] {«ι» : Type*} [Finite «ι»]

private theorem initial_table_width {Y α : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Finite α]
    (J : ℕ) (R : ℝ) (hR : 0≤R) (K Ω : «ι» → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hΩ : ∀ i, IsOpen (Ω i)) (hKΩ : ∀ i, K i ⊆ Ω i) (f : «ι» → α → E n → Y)
    (hf : ∀ i j, ContDiffOn ℝ ∞ (f i j) (Ω i)) (val : ∀ i j x, x ∈ K i → ‖f i j x‖ ≤ R) :
    ∃ t > (0:ℝ), t ≤ 1 ∧ ∀ r : Scale, (r:ℝ) ≤ t →
      ∀ i j, WeightedJetBound J r (K i) (f i j) (R+1) := by
  obtain ⟨t,ht,h1,cost⟩ := exists_initial_material_width J R 1 hR zero_lt_one
    (fun i : «ι» × α => K i.1) (fun i => Ω i.1) (fun i => hK i.1)
    (fun i => hΩ i.1) (fun i => hKΩ i.1) (fun i => f i.1 i.2)
    (fun i => hf i.1 i.2) (fun i => val i.1 i.2)
  exact ⟨t,ht,h1, fun r hr i j => (cost r hr (i,j)).1.2⟩

section InitialShapeNorms

variable {d : ℕ}
local notation "ICₛ" => E n →L[ℝ] E d
local notation "IHₛ" => E n →L[ℝ] ICₛ
private local instance initialColumnNorm : NormedAddCommGroup ICₛ :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance initialColumnSpace : NormedSpace ℝ ICₛ :=
  ContinuousLinearMap.toNormedSpace
private local instance initialHessianNorm : NormedAddCommGroup IHₛ :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance initialHessianSpace : NormedSpace ℝ IHₛ :=
  ContinuousLinearMap.toNormedSpace

private theorem initial_chart_shape_width (J : ℕ) (F : M → E d)
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ F)
    (hiF : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) F x))
    (e : «ι» → OpenPartialHomeomorph M (E n)) (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (K : «ι» → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hin : ∀ i, K i ⊆ (e i).target)
    (A ε : ℝ) (hA : 0<A) (hε : 0<ε) :
    ∃ t > (0:ℝ), ∀ r : Scale, (r:ℝ) ≤ t → ∀ i (O : Set (E n)), IsOpen O → O ⊆ K i →
      JetBudget J r O O (oldError (F ∘ (e i).symm) (A/(r:ℝ)) (fun _ => 0)) ε := by
  obtain ⟨t,ht,cost⟩ := exists_finite_coupled_initial_shape_radius F hF hiF e he K hK hin A ε hA hε J
  refine ⟨t,ht,?_⟩
  intro r hr i O ho hOK
  let L := A/(r:ℝ)
  have hL : 0<L := div_pos hA r.property
  let H : E n → IHₛ := chartSecondFormArray F (e i)
  have reg := contDiffOn_chartSecondFormArray F hF hiF (e i) (he i)
  have eq : EqOn (oldError (F ∘ (e i).symm) L (fun _ => 0)) (fun z => L⁻¹ • H z) (e i).target := by
    intro z hz
    have nn := chart_firstJetNormal_eq F (e i) (he i) z hz ((hF _).mdifferentiableAt (by simp))
    simp only [oldError,sub_zero,nativeSecondFormArray,H,chartSecondFormArray,nn]
  have raw : JetBudget J r O O H (ε*L) := by
    refine ⟨(reg.mono (hOK.trans (hin i))).of_le (by simp),mul_nonneg hε.le hL.le,?_⟩
    intro j hj z hz
    have hzK := hOK hz
    have hze := hin i hzK
    have init := cost (r:ℝ) r.property hr 1 one_pos le_rfl i z 0
      (by simpa only [smul_zero,add_zero] using hzK) j hj
    have weights := coupled_weighted_physical_shape_norm F hF hiF (e i) (he i) z r 1 A
      r.property one_pos hA j 0 (by simpa only [smul_zero,add_zero] using hze)
    simp only [mul_one,smul_zero,add_zero] at init weights
    exact (div_le_iff₀ hL).mp (weights.symm.trans_le init)
  have scaled := JetBudget.const_smul ho Subset.rfl (L⁻¹) raw
  have price : |L⁻¹| * (ε*L) = ε := by
    rw [abs_of_pos (inv_pos.mpr hL),mul_comm ε L,←mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
  rw [price] at scaled
  exact ordinary_budget_congr ho (fun z hz => eq (hin i (hOK hz))) scaled

end InitialShapeNorms

private theorem initial_physical_classes (g : Reference.Draft.Metric n M)
    (e : «ι» → OpenPartialHomeomorph M (E n)) (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (K : «ι» → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hin : ∀ i, K i ⊆ (e i).target) :
    ∃ B > (0 : ℝ), ∃ a > (0 : ℝ), ∀ F : M → E (criticalDim n),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F →
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ) * g.inner x v v) →
      ∀ i x, x ∈ K i →
        fderiv ℝ (F ∘ ((e i).symm : E n → M)) x ∈ FirstJetClass.firstJets B a := by
  obtain ⟨B, hB, a, ha, native⟩ := NativeEllipticity.exists_finite_native_firstJetClass g e he K hK hin
  refine ⟨B, hB, a, ha, ?_⟩
  intro F hF half i x hx
  let f : E n → E (criticalDim n) := F ∘ ((e i).symm : E n → M)
  let oneWidth : Scale := DonorGramJets.nativeScale
  have center : x + (oneWidth : ℝ) • (0 : E n) = x := by rw [smul_zero, add_zero]
  have atx : DifferentiableAt ℝ f x :=
    (((hF ((e i).symm x)).comp x
      (contMDiffAt_symm_of_mem_maximalAtlas (he i) (hin i hx))).contDiffAt).differentiableAt (by simp)
  have hat : DifferentiableAt ℝ f (x + (oneWidth : ℝ) • (0 : E n)) := by
    rw [center]
    exact atx
  have cls : fderiv ℝ (nativePosition f x oneWidth) (0 : E n) ∈ FirstJetClass.firstJets B a :=
    native F hF half i x oneWidth 0 (by rw [center]; exact hx)
  rw [fderiv_nativePosition f x oneWidth (0 : E n) hat, center] at cls
  exact cls

private theorem initial_chart_inventory
    (e : «ι» → OpenPartialHomeomorph M (E n)) (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (K Ω : «ι» → Set (E n)) (hΩe : ∀ i, Ω i ⊆ (e i).target) (hKe : ∀ i, K i ⊆ (e i).target)
    (U : ℝ) (one : 1 ≤ U)
    (F : M → E (criticalDim n)) (data : Recipe M m k) (cols : InitialColumns M (criticalDim n) m k)
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (valid : cols.Valid (n:=n) data F)
    (hm : ∀ j, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (cols.measured j))
    (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ cols.spare)
    (hw : ∀ i j, ContDiffOn ℝ ∞ (fun x => data.weight j ((e i).symm x) • cols.weak j ((e i).symm x)) (Ω i)) :
    let weak := fun (i : «ι») (j : Fin k) (x : E n) => data.weight j ((e i).symm x) • cols.weak j ((e i).symm x)
    let inv := fun i => ordinaryInventory (cols.inChart (e i)) (weak i)
    (∀ i, ContDiffOn ℝ ∞ (F ∘ ((e i).symm : E n → M)) (Ω i)) ∧
    (∀ i j, ContDiffOn ℝ ∞ (inv i j) (Ω i)) ∧
    (∀ i j x, ‖inv i j x‖ ≤ U) ∧
    (∀ i j x, x∈K i → inv i j x ∈ firstJetNormal (fderiv ℝ (F ∘ ((e i).symm : E n → M)) x)) := by
  classical
  intro weak inv
  let FC (i : «ι») : E n → E (criticalDim n) := F ∘ ((e i).symm : E n → M)
  have hU : 0 ≤ U := zero_le_one.trans one
  have chartSmooth (G : M → E (criticalDim n))
      (hG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ G) (i : «ι») :
      ContDiffOn ℝ ∞ (G ∘ (e i).symm) (Ω i) := by
    intro x hx
    exact (((hG _).comp x (contMDiffAt_symm_of_mem_maximalAtlas (he i) (hΩe i hx))).contDiffAt).contDiffWithinAt
  have invReg (i : «ι») (j) : ContDiffOn ℝ ∞ (inv i j) (Ω i) := by
    rcases j with j | (_ | j)
    · exact chartSmooth (cols.measured j) (hm j) i
    · exact chartSmooth cols.spare hs i
    · exact hw i j
  have unitNorm {w : E (criticalDim n)} (h : inner ℝ w w = 1) : ‖w‖=1 := by
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg w]
  have invBound (i : «ι») (j) (x : E n) : ‖inv i j x‖ ≤ U := by
    rcases j with j | (_ | j)
    · change ‖cols.measured j ((e i).symm x)‖ ≤ U
      exact (unitNorm (w := cols.measured j ((e i).symm x))
        ((valid.measured_inner j j ((e i).symm x)).trans (if_pos rfl))).le.trans one
    · exact (unitNorm (valid.spare_inner _)).le.trans one
    · by_cases z : data.weight j ((e i).symm x) = 0
      · change ‖data.weight j ((e i).symm x) • cols.weak j ((e i).symm x)‖ ≤ U
        rw [z,zero_smul,norm_zero]
        exact hU
      · change ‖data.weight j ((e i).symm x) • cols.weak j ((e i).symm x)‖ ≤ U
        rw [norm_smul,Real.norm_eq_abs,unitNorm (valid.weak_inner j _ z),mul_one]
        exact (valid.weight_abs j _).trans one
  have invNormal (i : «ι») (j) (x : E n) (hx : x∈K i) :
      inv i j x ∈ firstJetNormal (fderiv ℝ (FC i) x) := by
    change inv i j x ∈ firstJetNormal (fderiv ℝ (F ∘ ((e i).symm : E n → M)) x)
    rw [chart_firstJetNormal_eq F (e i) (he i) x (hKe i hx) ((hF _).mdifferentiableAt (by simp))]
    rcases j with j | (_ | j)
    · exact valid.measured_mem j _
    · exact valid.spare_mem _
    · by_cases z : data.weight j ((e i).symm x)=0
      · change data.weight j ((e i).symm x) • cols.weak j ((e i).symm x) ∈ _
        rw [z,zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (valid.weak_mem j _ z)
  exact ⟨chartSmooth F hF, invReg, invBound, invNormal⟩

private theorem initial_starts_at_physical_class (J : ℕ)
    (e : «ι» → OpenPartialHomeomorph M (E n)) (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (K Ω : «ι» → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hΩ : ∀ i, IsOpen (Ω i))
    (hKΩ : ∀ i, K i ⊆ Ω i) (hΩe : ∀ i, Ω i ⊆ (e i).target)
    (B a R A ε : ℝ) (hB : 0 ≤ B) (hR : 1 ≤ R) (hA : 0 < A) (hε : 0 < ε)
    (F : M → E (criticalDim n)) (data : Recipe M m k) (cols : InitialColumns M (criticalDim n) m k)
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (hiF : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x))
    (phys : ∀ i x, x∈K i → fderiv ℝ (F ∘ ((e i).symm : E n → M)) x ∈ FirstJetClass.firstJets B a)
    (valid : cols.Valid (n:=n) data F)
    (hm : ∀ j, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (cols.measured j))
    (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ cols.spare)
    (hw : ∀ i j, ContDiffOn ℝ ∞ (fun x => data.weight j ((e i).symm x) • cols.weak j ((e i).symm x)) (Ω i))
    (ham : ∀ i j, ContDiffOn ℝ ∞ ((data.inChart (e i)).amplitude j) (Ω i))
    (hphase : ∀ i j, ContDiffOn ℝ ∞ ((data.inChart (e i)).phase j) (Ω i))
    (aV : ∀ i j x, x ∈ K i → |(data.inChart (e i)).amplitude j x| ≤ R)
    (pV : ∀ i j x, x ∈ K i → ‖fderiv ℝ ((data.inChart (e i)).phase j) x‖ ≤ R) :
      ∃ t > (0:ℝ), t ≤ 1 ∧ ∀ r : Scale, (r:ℝ) ≤ t → ∀ i (O : Set (E n)), IsOpen O → O ⊆ K i →
        OrdinaryStart J (data.inChart (e i)) (cols.inChart (e i))
          (fun j x => data.weight j ((e i).symm x) • cols.weak j ((e i).symm x))
          (F ∘ (e i).symm) O r (A/(r:ℝ)) B a (max B R+1) ε := by
  classical
  have hKe (i : «ι») := (hKΩ i).trans (hΩe i)
  let «D» := ordinaryGrade J m 0
  let U := max B R
  have hBU : B ≤ U := le_max_left _ _
  have hRU : R ≤ U := le_max_right _ _
  have hU := hB.trans hBU
  let FC (i : «ι») := F ∘ (e i).symm
  let dat (i : «ι») := data.inChart (e i)
  let col (i : «ι») := cols.inChart (e i)
  let weak (i : «ι») (j : Fin k) (x : E n) := data.weight j ((e i).symm x) • cols.weak j ((e i).symm x)
  let inv (i : «ι») := ordinaryInventory (col i) (weak i)
  obtain ⟨regF, invReg, invBound, invNormal⟩ :=
    initial_chart_inventory e he K Ω hΩe hKe U (hR.trans hRU) F data cols hF valid hm hs hw
  have regD (i : «ι») := (regF i).fderiv_of_isOpen (hΩ i) (m:=∞) (by simp)
  obtain ⟨fd,hfd,hd1,dPrice⟩ := initial_table_width «D» U hU K Ω hK hΩ hKΩ
    (fun i (_ : Unit) => fderiv ℝ (FC i)) (fun i _ => regD i)
    (fun i _ x hx => (phys i x hx).1.trans hBU)
  obtain ⟨fi,hfi,_,mPrice⟩ := initial_table_width «D» U hU K Ω hK hΩ hKΩ inv invReg
    (fun i j x _ => invBound i j x)
  obtain ⟨fa,hfa,_,aPrice⟩ := initial_table_width «D» U hU K Ω hK hΩ hKΩ (fun i => (dat i).amplitude) ham
    (fun i j x hx => by simpa only [Real.norm_eq_abs] using (aV i j x hx).trans hRU)
  obtain ⟨fp,hfp,_,pPrice⟩ := initial_table_width «D» U hU K Ω hK hΩ hKΩ
    (fun i j => fderiv ℝ ((dat i).phase j))
    (fun i j => (hphase i j).fderiv_of_isOpen (hΩ i) (m:=∞) (by simp))
    (fun i j x hx => (pV i j x hx).trans hRU)
  obtain ⟨fs,hfs,sPrice⟩ := initial_chart_shape_width «D» F hF hiF e he K hK hKe A ε hA hε
  refine ⟨min fd (min fi (min fa (min fp fs))),lt_min hfd (lt_min hfi (lt_min hfa (lt_min hfp hfs))),
    (min_le_left _ _).trans hd1,?_⟩
  intro r hr i O ho inc
  have hd' := (le_min_iff.mp hr)
  have hi' := le_min_iff.mp hd'.2
  have ha' := le_min_iff.mp hi'.2
  have hp' := le_min_iff.mp ha'.2
  have restrict {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : E n → Y)
      (bf : WeightedJetBound «D» r (K i) f (U+1)) : WeightedJetBound «D» r O f (U+1) :=
    ⟨bf.1,fun j hj x hx => bf.2 j hj x (inc hx)⟩
  refine ⟨(regF i).mono (inc.trans (hKΩ i)),fun x hx => phys i x (inc hx),
    restrict _ (dPrice r hd'.1 i ()),?_,?_,?_,?_,?_,?_,sPrice r hp'.2 i O ho inc⟩
  · intro j
    exact ⟨(invReg i j).mono (inc.trans (hKΩ i)),restrict _ (mPrice r hi'.1 i j),
      fun x hx => invNormal i j x (inc hx)⟩
  · intro j l x _
    exact valid.measured_inner j l _
  · intro j x _
    exact valid.measured_spare j _
  · intro x _
    exact valid.spare_inner _
  · intro j
    exact ⟨(ham i j).mono (inc.trans (hKΩ i)),restrict _ (aPrice r ha'.1 i j)⟩
  · intro j
    exact restrict _ (pPrice r hp'.1 i j)

/-- A single smaller physical radius initializes every open buffer of the
finite atlas, for the same graph and its actual held/spare/weighted weak
inventory. Only the value bounds of the physical coefficients and phase
differentials enter the early price. Positive-order costs of the chosen
map and material move the cutoff radius. -/
theorem exists_initial_ordinary_starts (J : ℕ) (g : Reference.Draft.Metric n M)
    (e : «ι» → OpenPartialHomeomorph M (E n)) (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (K Ω : «ι» → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hΩ : ∀ i, IsOpen (Ω i))
    (hKΩ : ∀ i, K i ⊆ Ω i) (hΩe : ∀ i, Ω i ⊆ (e i).target)
    (R : ℝ) (hR : 1 ≤ R) :
    ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∀ (g' : Reference.Draft.Metric n M)
      (H : Phase1.CovariantTwoTensorField n M) (κ η A ε : ℝ), 0<A → 0<ε → κ+η≤1/2 →
      (∀ x v, g'.inner x v v ≤ g.inner x v v) → (∀ x v, |H x v v| ≤ κ*g'.inner x v v) →
      ∀ (F : M → E (criticalDim n)) (data : Recipe M m k) (cols : InitialColumns M (criticalDim n) m k),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F →
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) →
      (∀ x v, v ≠ 0 → 0 < originalResidual g F x v v - H x v v ∧
        originalResidual g F x v v - H x v v < η*g'.inner x v v) →
      cols.Valid (n:=n) data F →
      (∀ j, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (cols.measured j)) →
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ cols.spare →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => data.weight j ((e i).symm x) • cols.weak j ((e i).symm x)) (Ω i)) →
      (∀ i j, ContDiffOn ℝ ∞ ((data.inChart (e i)).amplitude j) (Ω i)) →
      (∀ i j, ContDiffOn ℝ ∞ ((data.inChart (e i)).phase j) (Ω i)) →
      (∀ i j x, x ∈ K i → |(data.inChart (e i)).amplitude j x| ≤ R) →
      (∀ i j x, x ∈ K i → ‖fderiv ℝ ((data.inChart (e i)).phase j) x‖ ≤ R) →
      ∃ t > (0:ℝ), t ≤ 1 ∧ ∀ r : Scale, (r:ℝ) ≤ t → ∀ i (O : Set (E n)), IsOpen O → O ⊆ K i →
        OrdinaryStart J (data.inChart (e i)) (cols.inChart (e i))
          (fun j x => data.weight j ((e i).symm x) • cols.weak j ((e i).symm x))
          (F ∘ (e i).symm) O r (A/(r:ℝ)) B a (max B R+1) ε := by
  obtain ⟨B,hB,a,ha,first⟩ := initial_physical_classes g e he K hK (fun i => (hKΩ i).trans (hΩe i))
  refine ⟨B,hB,a,ha,?_⟩
  intro g' H κ η A ε hA hε small comp value F data cols hF hiF residual valid hm hs hw ham hphase aV pV
  have half := NativeEllipticity.original_residual_half_bound_of_debit g g' F H κ η small comp value residual
  exact initial_starts_at_physical_class J e he K Ω hK hΩ hKΩ hΩe B a R A ε hB.le hR hA hε
    F data cols hF hiF (first F hF half) valid hm hs hw ham hphase aV pV

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open NativeAccelerationJets

variable {n d m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] {«ι» : Type*} [Finite «ι»]

private theorem initial_pulse_scalar_width
    (J : ℕ) (B R : ℝ) (hR : 1 ≤ R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (data : Recipe M m k) (F : M → E d) (cols : InitialColumns M d m k)
    (valid : cols.Valid (n:=n) data F) (e : «ι» → OpenPartialHomeomorph M (E n))
    (K Ω : «ι» → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hΩ : ∀ i, IsOpen (Ω i))
    (hKΩ : ∀ i, K i ⊆ Ω i)
    (hw : ∀ i j, ContDiffOn ℝ ∞ ((data.inChart (e i)).weight j) (Ω i))
    (hb : ∀ i, ContDiffOn ℝ ∞ (data.inChart (e i)).pulseAmplitude (Ω i))
    (val : ∀ i x, x ∈ K i → |(data.inChart (e i)).pulseAmplitude x| ≤ R) :
    ∃ t > (0:ℝ), t ≤ t₀ ∧ t ≤ 1 ∧ ∀ (r : Scale), (r:ℝ) ≤ t →
      ∀ i (O : Set (E n)), O ⊆ K i →
        (∀ j, ContDiffOn ℝ ∞ ((data.inChart (e i)).weight j) O ∧
          WeightedJetBound (J+3) r O ((data.inChart (e i)).weight j) (max B R+1)) ∧
        ContDiffOn ℝ ∞ (data.inChart (e i)).pulseAmplitude O ∧
          WeightedJetBound (J+3) r O (data.inChart (e i)).pulseAmplitude (max B R+1) := by
  classical
  let row (i : «ι») : Fin k ⊕ Unit → E n → ℝ :=
    Sum.elim ((data.inChart (e i)).weight) (fun _ => (data.inChart (e i)).pulseAmplitude)
  have hRU : R ≤ max B R := le_max_right _ _
  have hU : 0 ≤ max B R := zero_le_one.trans (hR.trans hRU)
  obtain ⟨s, hs, hs₁, paid⟩ := initial_table_width (J+3) (max B R) hU K Ω hK hΩ hKΩ row
    (by intro i j; cases j with
        | inl j => exact hw i j
        | inr z => exact hb i)
    (by intro i j x hx; cases j with
        | inl j =>
          change ‖data.weight j ((e i).symm x)‖ ≤ max B R
          rw [Real.norm_eq_abs]
          exact (valid.weight_abs j _).trans (hR.trans hRU)
        | inr z =>
          change ‖(data.inChart (e i)).pulseAmplitude x‖ ≤ max B R
          rw [Real.norm_eq_abs]
          exact (val i x hx).trans hRU)
  refine ⟨min t₀ s, lt_min ht₀ hs, min_le_left _ _, (min_le_right _ _).trans hs₁, ?_⟩
  intro r hr i O hOK
  have restrict (j : Fin k ⊕ Unit) : WeightedJetBound (J+3) r O (row i j) (max B R+1) := by
    have bound := paid r (hr.trans (min_le_right _ _)) i j
    exact ⟨bound.1,fun l hl x hx => bound.2 l hl x (hOK hx)⟩
  exact ⟨fun j => ⟨(hw i j).mono (hOK.trans (hKΩ i)), restrict (.inl j)⟩,
    (hb i).mono (hOK.trans (hKΩ i)), restrict (.inr ())⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set Topology GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

/-- The ellipticity constants and the horizontal reference precede the choice
of the material rows and their debit. The late approximation gives one graph,
one polar on its horizontal summand, and a radius cutoff for all charts,
including the two scalar inputs of the spare pulse. -/
theorem exists_same_h2_graph_initial_starts
    {n m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M] {«ι» : Type*} [Finite «ι»]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f)
    (e : «ι» → OpenPartialHomeomorph M (E n)) (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (K Ω : «ι» → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hΩ : ∀ i, IsOpen (Ω i))
    (hKΩ : ∀ i, K i ⊆ Ω i) (hΩe : ∀ i, Ω i ⊆ (e i).target)
    (R : ℝ) (hR : 1 ≤ R) :
    ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∃ P : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ P ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) P x)) ∧
      (∀ x, ‖P x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) P x z -
        mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (1/12:ℝ)^2*g'.inner x z z) ∧
      ∀ «D» : ℝ, 0 ≤ «D» → ∃ A₀ > (0:ℝ), ∃ C > (0:ℝ),
      ∀ (data : Recipe M m k) (v : Fin k → M → E (2*n-1))
        (hv : ∀ j x, data.weight j x ≠ 0 → v j x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x),
        (∀ j x, |data.weight j x| ≤ 1) →
        (∀ j x, data.weight j x ≠ 0 → inner ℝ (v j x) (v j x)=1) →
        (∀ i j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (fun x => data.weight j x • v j x)
          (((e i).symm : E n → M) '' Ω i)) →
        (∀ i j, ContDiffOn ℝ ∞ ((data.inChart (e i)).amplitude j) (Ω i)) →
        (∀ i j, ContDiffOn ℝ ∞ ((data.inChart (e i)).phase j) (Ω i)) →
        (∀ i j x, x ∈ K i → |(data.inChart (e i)).amplitude j x| ≤ R) →
        (∀ i j x, x ∈ K i → ‖fderiv ℝ ((data.inChart (e i)).phase j) x‖ ≤ R) →
        (∀ i j, ContDiffOn ℝ ∞ ((data.inChart (e i)).weight j) (Ω i)) →
        (∀ i, ContDiffOn ℝ ∞ (data.inChart (e i)).pulseAmplitude (Ω i)) →
        (∀ i x, x ∈ K i → |(data.inChart (e i)).pulseAmplitude x| ≤ R) →
          ∀ (H : ℝ → Phase1.CovariantTwoTensorField n M) (A η ε : ℝ),
          0 < A → A < A₀ → 0 < η → 0 < ε → «D»*A^2+η ≤ 1/2 →
          Phase1.IsSmoothSymmetricTensor (H A) →
          (∀ x z, |H A x z z| ≤ «D»*A^2*g'.inner x z z) →
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
              (∀ x, ‖u x-f x‖ ≤ C*A) ∧
              (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x z -
                mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (C*A)^2*g'.inner x z z) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) P x).starProjection‖ ≤ (1/2:ℝ),
              let F := initialCriticalGraph hn δ u b
              let hs := (Reference.Phase1Check.reference_inventory n hn).1
              let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
              let hN := (congrArg ((2*n-1)+·) room).trans hs
              let door : ProjectionDoor (n:=n) P u := fun x => (gap x).trans_lt (by norm_num)
              let cols := actualHeightColumns hN data P u (room.symm ▸ padHeight hr b) δ hi door v hv
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧ IsEmbedding F ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) ∧
              (∀ x z w, originalResidual g F x z w =
                g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
              (∀ x z, z ≠ 0 → 0 < originalResidual g F x z z - H A x z z ∧
                originalResidual g F x z z - H A x z z < η*g'.inner x z z) ∧
              cols.Valid (n:=n) data F ∧
              (∀ x τ, PulseCompanion.energy τ (fun θ => pulseK data cols (start F) (x,θ)) =
                referencePulseEnergy data P v hv x τ) ∧
              ∃ t > (0:ℝ), t ≤ 1 ∧ ∀ r : Scale, (r:ℝ) ≤ t → ∀ i (O : Set (E n)),
                IsOpen O → O ⊆ K i →
                  OrdinaryStart J (data.inChart (e i)) (cols.inChart (e i))
                    (fun j x => data.weight j ((e i).symm x) • cols.weak j ((e i).symm x))
                    (F ∘ (e i).symm) O r (A/(r:ℝ)) B a (max B R+1) ε ∧
                  (∀ j, ContDiffOn ℝ ∞ ((data.inChart (e i)).weight j) O ∧
                    WeightedJetBound (J+3) r O ((data.inChart (e i)).weight j) (max B R+1)) ∧
                  ContDiffOn ℝ ∞ (data.inChart (e i)).pulseAmplitude O ∧
                    WeightedJetBound (J+3) r O (data.inChart (e i)).pulseAmplitude (max B R+1) := by
  classical
  obtain ⟨B,hB,a,ha,first⟩ :=
    exists_initial_ordinary_starts (m:=m) (k:=k) J g e he K Ω hK hΩ hKΩ hΩe R hR
  obtain ⟨P,hP,iP,pClose,pDer,h2⟩ :=
    Stress.exists_referenceHorizontal_and_initialCriticalGraph_with_normal_gap hn hδ b hb hbInj g g' hbase f hf hH2
  refine ⟨B,hB,a,ha,P,hP,iP,pClose,pDer,?_⟩
  intro «D» hD
  obtain ⟨A₀,C,hA₀,hC,late⟩ := h2 «D» hD
  refine ⟨A₀,hA₀,C,hC,?_⟩
  intro data v hv hw hv₁ wreg areg preg aval pval swreg sbreg sbval
  intro H A η ε hA hsmall hη hε half hsmooth hvalue
  have lt1 : «D»*A^2 < 1 := by linarith only [half,hη]
  obtain ⟨u,hu,hi,«near»,der,gap,hF,emb,inj,res,err⟩ :=
    late H A hA hsmall lt1 hsmooth hvalue η hη
  obtain ⟨valid,energy⟩ := criticalGraph_columns_from_gap hn room data P u b δ hu hb hi gap v hv hw hv₁
  refine ⟨u,hu,hi,«near»,der,gap,?_⟩
  intro F hs hr hN door cols
  have comp (x : M) (z : TangentSpace 𝓘(ℝ,E n) x) : g'.inner x z z ≤ g.inner x z z := by
    rw [hbase]
    apply sub_le_self
    apply mul_nonneg (sq_nonneg δ)
    simp only [inducedMetric_apply,innerₗ_apply_apply]
    exact real_inner_self_nonneg
  let b' : M → E (m+1) := room.symm ▸ padHeight hr b
  have padded : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E ((n-2)*(n-1)/2)) ∞ (padHeight hr b) := by
    unfold padHeight
    exact ContinuousLinearMap.contMDiff _ |>.comp hb
  have recast {x y : ℕ} (idn : x=y) (h : M → E y)
      (reg : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E y) ∞ h) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E x) ∞ (idn.symm ▸ h) := by subst y; exact reg
  have vert := actualHeightColumns_vertical_contMDiff hN data P u b' δ hu (recast room _ padded)
    hi door v hv
  have weak (i : «ι») (j : Fin k) : ContDiffOn ℝ ∞
      (fun x => data.weight j ((e i).symm x) • cols.weak j ((e i).symm x)) (Ω i) := by
    let S := ((e i).symm : E n → M) '' Ω i
    have reg := actualHeightColumns_weighted_weak_contMDiffOn hN data P u b' δ hP iP hu hi
      door v hv S j (wreg i j)
    have ec := (contMDiffOn_symm_of_mem_maximalAtlas (he i)).mono (hΩe i)
    exact contMDiffOn_iff_contDiffOn.mp (reg.comp ec (fun x hx => ⟨x,hx,rfl⟩))
  obtain ⟨t₀,ht₀,_,ordinary⟩ := first g' (H A) («D»*A^2) η A ε hA hε half comp hvalue F data cols
    hF inj err valid vert.1 vert.2 weak areg preg aval pval
  obtain ⟨t,ht,ht₀',ht₁,pulse⟩ := initial_pulse_scalar_width J B R hR t₀ ht₀ data F cols
    valid e K Ω hK hΩ hKΩ swreg sbreg sbval
  exact ⟨hF,emb,inj,res,err,valid,energy,t,ht,ht₁,fun r hr i O ho hOK =>
    ⟨ordinary r (hr.trans ht₀') i O ho hOK,pulse r hr i O hOK⟩⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end


noncomputable section
open Manifold Set GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open PolarGap

variable {dn dv : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E dn) M]
  [IsManifold 𝓘(ℝ,E dn) ∞ M]

private theorem covered_point_projection_half (F F' : M → E dv) (f f' : E dn → E dv)
    (e : OpenPartialHomeomorph M (E dn)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E dn) ∞ M)
    (U : Set (E dn)) (hU : IsOpen U) (hUe : U ⊆ e.target)
    (hf : ContDiffOn ℝ ∞ f U) (hf' : ContDiffOn ℝ ∞ f' U)
    (eq : EqOn (F ∘ (e.symm : E dn → M)) f U)
    (eq' : EqOn (F' ∘ (e.symm : E dn → M)) f' U)
    (x : E dn) (hx : x ∈ U) (B a : ℝ) (ha : 0 < a)
    (cls : fderiv ℝ f x ∈ FirstJetClass.firstJets B a)
    (gap : ‖fderiv ℝ f' x - fderiv ℝ f x‖ ≤ a/6) :
    ‖(normalSpace (I:=𝓘(ℝ,E dn)) F' (e.symm x)).starProjection -
      (normalSpace (I:=𝓘(ℝ,E dn)) F (e.symm x)).starProjection‖ ≤ (1/2:ℝ) := by
  let A := fderiv ℝ f x
  let A' := fderiv ℝ f' x
  have newN := (in_chart_normal F' f' e he U hU hUe hf' eq' x hx).trans (normal_eq_physical f' x)
  have oldN := (in_chart_normal F f e he U hU hUe hf eq x hx).trans (normal_eq_physical f x)
  rw [chart_projection_congr newN,chart_projection_congr oldN]
  change ‖(firstJetNormal A').starProjection - (firstJetNormal A).starProjection‖ ≤ 1/2
  have small : (1:ℝ)*‖A'-A‖ ≤ a/2 := by
    rw [one_mul]
    exact gap.trans (by linarith only [ha])
  have est := normal_projection_gap A (A'-A) a 1 ha zero_le_one cls.2 small
  have add : A+(1:ℝ) • (A'-A) = A' := by rw [one_smul]; abel
  rw [add,one_mul] at est
  calc
    _ ≤ ‖A'-A‖ * (3/a) := est
    _ ≤ (a/6) * (3/a) := mul_le_mul_of_nonneg_right gap (by positivity)
    _ = 1/2 := by field_simp [ha.ne'] <;> ring

private theorem covered_point_door (F F' : M → E dv) (f f' : E dn → E dv)
    (e : OpenPartialHomeomorph M (E dn)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E dn) ∞ M)
    (U : Set (E dn)) (hU : IsOpen U) (hUe : U ⊆ e.target)
    (hf : ContDiffOn ℝ ∞ f U) (hf' : ContDiffOn ℝ ∞ f' U)
    (eq : EqOn (F ∘ (e.symm : E dn → M)) f U)
    (eq' : EqOn (F' ∘ (e.symm : E dn → M)) f' U)
    (x : E dn) (hx : x ∈ U) (B a : ℝ) (ha : 0 < a)
    (cls : fderiv ℝ f x ∈ FirstJetClass.firstJets B a)
    (gap : ‖fderiv ℝ f' x - fderiv ℝ f x‖ < a/6) :
    ‖(normalSpace (I:=𝓘(ℝ,E dn)) F' (e.symm x)).starProjection -
      (normalSpace (I:=𝓘(ℝ,E dn)) F (e.symm x)).starProjection‖ < 1 :=
  (covered_point_projection_half F F' f f' e he U hU hUe hf hf' eq eq' x hx B a ha cls gap.le).trans_lt
    (by norm_num)

private theorem covered_projection_door {«ι» : Type*} (F F' : M → E dv)
    (f f' : «ι» → E dn → E dv) (e : «ι» → OpenPartialHomeomorph M (E dn))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E dn) ∞ M)
    (U : «ι» → Set (E dn)) (hU : ∀ i, IsOpen (U i)) (hUe : ∀ i, U i ⊆ (e i).target)
    (cover : ∀ p : M, ∃ i, p ∈ ((e i).symm : E dn → M) '' U i)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i)) (hf' : ∀ i, ContDiffOn ℝ ∞ (f' i) (U i))
    (eq : ∀ i, EqOn (F ∘ ((e i).symm : E dn → M)) (f i) (U i))
    (eq' : ∀ i, EqOn (F' ∘ ((e i).symm : E dn → M)) (f' i) (U i))
    (B a : «ι» → ℝ) (ha : ∀ i, 0 < a i)
    (cls : ∀ i x, x ∈ U i → fderiv ℝ (f i) x ∈ FirstJetClass.firstJets (B i) (a i))
    (gap : ∀ i x, x ∈ U i → ‖fderiv ℝ (f' i) x - fderiv ℝ (f i) x‖ ≤ a i/6) :
    ProjectionDoor (n:=dn) F F' := by
  intro p
  obtain ⟨i,x,hx,hit⟩ := cover p
  rw [←hit]
  exact (covered_point_projection_half F F' (f i) (f' i) (e i) (he i) (U i) (hU i) (hUe i)
    (hf i) (hf' i) (eq i) (eq' i) x hx (B i) (a i) (ha i) (cls i x hx) (gap i x hx)).trans_lt
    (by norm_num)

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section CoveredPreterminalHistory

open Set Manifold GlobalEmbedding.Paper PolarGap NativeAccelerationJets NativeTangentialLeakageJets PulseStageMetricBudget
open FiniteStageMetricBudget
open scoped ContDiff InnerProductSpace BigOperators
variable {dn dv m k : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E dn) M]
  [IsManifold 𝓘(ℝ,E dn) ∞ M] [Finite «ι»]
local notation "X𝚌" => E dn
local notation "V𝚌" => E dv

/-- The global history uses the same prepaid chart prices at every tolerance and terminal ratio. -/
theorem covered_history_early_prices
    (J : ℕ) (φ : «ι» → Fin m → X𝚌 → ℝ) (ψ : «ι» → X𝚌 → ℝ)
    (chart : «ι» → OpenPartialHomeomorph M X𝚌)
    (he : ∀ l, chart l∈IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (domain : «ι» → ℕ → Set X𝚌) (K : «ι» → Fin m → Set X𝚌) (hO : ∀l j, IsOpen (domain l j))
    (hK : ∀l i, IsCompact (K l i)) (hKO : ∀l i, K l i ⊆ domain l i.val)
    (inside : ∀l i, domain l (i.val+1) ⊆ K l i) (within : ∀l, domain l 0 ⊆ (chart l).target)
    (hφ : ∀l i, ContDiffOn ℝ ∞ (φ l i) (domain l 0))
    (Kp : «ι» → Set X𝚌) (hKp : ∀l, IsCompact (Kp l)) (hpK : ∀l, Kp l ⊆ domain l m)
    (hψ : ∀l, ContDiffOn ℝ ∞ (ψ l) (domain l m))
    (patch : «ι» → Set X𝚌) (hPatch : ∀l, IsOpen (patch l)) (hPatchK : ∀l, patch l ⊆ Kp l)
    (covers : ∀ x : M, ∃ l : «ι», ∃ z ∈ patch l, (chart l).symm z = x)
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ),
    ∀ η τ : ℝ, 0<η → 0<τ → τ≤1 →
    ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
    ∀ (A e₀ : ℝ), 0<A → A≤min 1 Amax → e₀≤ε →
    ∀ (recipe : Recipe M m k),
      (∀ l, (recipe.inChart (chart l)).phase=φ l) →
      (∀ l, (recipe.inChart (chart l)).pulsePhase=ψ l) →
    ∀ (bank : InitialColumns M dv m k) (initial : M → V𝚌), bank.Valid (n:=dn) recipe initial →
    ∀ r₀ : Scale, (r₀:ℝ)≤1 →
    ∃ (r : Fin m → Scale) (s sTerm : Scale),
      (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
      (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
      (sTerm:ℝ)=(s:ℝ)*τ ∧
      (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
        (r i:ℝ)≤previousWidth r₀ r i.val) ∧
      (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
      (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
      let L := A/(r₀:ℝ)
      let μ := L*(s:ℝ)
      let μTerm := L*(sTerm:ℝ)
      let actual := realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
      (∀ l,
        let e := chart l
        let data := recipe.inChart e
        let cols := bank.inChart e
        let F := initial ∘ (e.symm : X𝚌 → M)
        let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
        OrdinaryStart J data cols startWeak F (domain l 0) r₀ L B a R e₀ ∧
          (∀ i, ContDiffOn ℝ ∞ (data.weight i) (domain l 0) ∧
            WeightedJetBound (J+3) r₀ (domain l 0) (data.weight i) R) ∧
          ContDiffOn ℝ ∞ data.pulseAmplitude (domain l 0) ∧
          WeightedJetBound (J+3) r₀ (domain l 0) data.pulseAmplitude R ∧
          ∀ x ∈ patch l, ∑ i, data.weight i x = 1) →
      (∀ j : ℕ, ContMDiff 𝓘(ℝ,X𝚌) 𝓘(ℝ,V𝚌) ∞ (actual j).F ∧
        ∀ x, Function.Injective (mfderiv 𝓘(ℝ,X𝚌) 𝓘(ℝ,V𝚌) (actual j).F x)) ∧
      (∀ j≤m, ProjectionDoor (n:=dn) (actual j).F (actual (j+1)).F) ∧
      (∀ j, Carries (n:=dn) initial (actual j)) ∧
      ∀ l : «ι»,
      let U := patch l
      let e := chart l
      let Ω := domain l
      let data := recipe.inChart e
      let cols := bank.inChart e
      let F := initial ∘ (e.symm : X𝚌 → M)
      let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) m
      let next := realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
      let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
      ((∀ j≤m, (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
        (realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
      (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
      (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
      JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
      JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
        PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
      WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
      (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
        fderiv ℝ next.F x∈FirstJetClass.firstJets
          (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
      (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
        WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
        ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
      cap ≤ τ^2*η/((m:ℝ)+2) ∧
      JetBudget J s U U (fun x =>
        nativeChartGramForm (fderiv ℝ ((realize (n:=dn) recipe bank initial r
          (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : X𝚌 → M)) x) -
        nativeChartGramForm (fderiv ℝ F x) -
        (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
        μ^2 • PulseStageMetricBudget.debit
          (fun q : X𝚌 × ℝ => pulseK recipe bank
            (ordinaryPrefix (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) m)
            (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
        (η*μTerm^2) := by
  obtain ⟨P,hP,C,hC,Amax,hAm,buy⟩ :=
    prepaid_chart_history_early_prices (dv:=dv) (k:=k)
      J φ ψ chart he domain K hO hK hKO inside within hφ Kp hKp hpK hψ B a R ha hR
  refine ⟨P,hP,C,hC,Amax,hAm,?_⟩
  intro η τ hη hτ hτ₁
  obtain ⟨t,ht,ε,hε,purchase⟩ := buy η τ hη hτ hτ₁
  refine ⟨t,ht,ε,hε,?_⟩
  intro A e₀ hA small eSmall recipe ph ps bank initial valid r₀ hr₀
  obtain ⟨r,s,sTerm,ord,pulse,term,rel,steps,last,down,termDown,fit⟩ :=
    purchase A e₀ hA small eSmall recipe ph ps bank initial r₀ hr₀
  refine ⟨r,s,sTerm,ord,pulse,term,rel,steps,last,down,termDown,?_⟩
  intro L μ μTerm actual initialLocal
  let rep (l : «ι») := realize (n:=dn) (recipe.inChart (chart l)) (bank.inChart (chart l))
    (initial ∘ ((chart l).symm : X𝚌 → M)) r (fun i => L*(r i:ℝ)) s μ
  have paid (l : «ι») := fit l (patch l) (hPatch l) (hPatchK l) (initialLocal l).1
    (fun x _ i => valid.weight_abs i ((chart l).symm x))
    (fun x _ i hi => ⟨valid.spare_weak i _ hi,valid.weak_inner i _ hi,
      fun j => valid.measured_weak j i _ hi⟩)
    (initialLocal l).2.1 (initialLocal l).2.2.1 (initialLocal l).2.2.2.1 (initialLocal l).2.2.2.2
  have nesting (l : «ι») (i j : ℕ) (hij : i≤j) (hj : j≤m) : domain l j ⊆ domain l i := by
    induction j with
    | zero =>
      have eq : i=0 := by omega
      subst i
      exact Subset.rfl
    | succ j ih =>
      by_cases eq : i=j+1
      · subst i
        exact Subset.rfl
      · let h : Fin m := ⟨j,by omega⟩
        exact ((inside l h).trans (hKO l h)).trans (ih (by omega) (by omega))
  have sub (l : «ι») (j : ℕ) (hj : j≤m) : patch l ⊆ domain l j :=
    (hPatchK l).trans ((hpK l).trans (nesting l j m hj le_rfl))
  have target (l : «ι») : patch l ⊆ (chart l).target := (sub l 0 (Nat.zero_le m)).trans (within l)
  have modelRead (l : «ι») (j : ℕ) : (actual j).InChart (rep l j) (chart l) (patch l) := by
    by_cases hj : j≤m
    · have read := (paid l).1.1 j hj
      exact ⟨read.map_eq.mono (sub l j hj),read.operator_eq.mono (sub l j hj)⟩
    · simpa only [actual,rep,realize,if_neg hj,if_neg (Nat.not_succ_le_self m)] using (paid l).1.2.1
  have regular (l : «ι») (j : ℕ) : ContDiffOn ℝ ∞ (rep l j).F (patch l) := by
    by_cases hj : j≤m
    · have stage := (paid l).1.2.2.1 j hj
      simpa only [rep,realize,if_pos hj] using stage.smooth.mono (sub l j hj)
    · simpa only [rep,realize,if_neg hj,if_neg (Nat.not_succ_le_self m)] using (paid l).1.2.2.2.2.2.2.1
  have first (l : «ι») (j : ℕ) (hj : j≤m+1) (z : X𝚌) (hz : z∈patch l) :
      fderiv ℝ (rep l j).F z ∈ FirstJetClass.firstJets
        (ordinaryReserves B a j).1 (ordinaryReserves B a j).2 := by
    by_cases before : j≤m
    · simpa only [rep,realize,if_pos before] using
        ((paid l).1.2.2.1 j before).first z (sub l j before hz)
    · have eq : j=m+1 := by omega
      subst j
      exact ((paid l).1.2.2.2.2.2.2.2.1 z hz).2
  have gap (l : «ι») (j : ℕ) (hj : j≤m) (z : X𝚌) (hz : z∈patch l) :
      ‖fderiv ℝ (rep l (j+1)).F z - fderiv ℝ (rep l j).F z‖ < (ordinaryReserves B a j).2/6 := by
    by_cases earlier : j<m
    · let i : Fin m := ⟨j,earlier⟩
      have stage := (paid l).1.2.2.1 (j+1) (by omega)
      simpa only [rep,realize,if_pos earlier.le,if_pos (show j+1≤m by omega)] using
        stage.gap i rfl z (sub l (j+1) (by omega) hz)
    · have eq : j=m := by omega
      subst j
      simpa only [rep,realize,if_pos (le_refl m),if_neg (Nat.not_succ_le_self m)] using
        ((paid l).1.2.2.2.2.2.2.2.1 z hz).1
  have immersionAt (l : «ι») (j : ℕ) (z : X𝚌) (hz : z∈patch l) :
      Function.Injective (fderiv ℝ (rep l j).F z) := by
    have take (i : ℕ) (hi : i≤m+1) := UniformPolar.injective_of_lower
      (fderiv ℝ (rep l i).F z) (ordinaryReserves B a i).2 (floor_pos B a ha i) (first l i hi z hz).2
    by_cases hj : j≤m+1
    · exact take j hj
    · have stable : rep l j = rep l (m+1) := by
        simp only [rep,realize,if_neg (show ¬j≤m by omega),if_neg (Nat.not_succ_le_self m)]
      rw [stable]
      exact take _ le_rfl
  have doors (j : ℕ) (hj : j≤m) : ProjectionDoor (n:=dn) (actual j).F (actual (j+1)).F := by
    intro x
    obtain ⟨l,z,hz,rfl⟩ := covers x
    exact covered_point_door (actual j).F (actual (j+1)).F (rep l j).F (rep l (j+1)).F
      (chart l) (he l) (patch l) (hPatch l) (target l) (regular l j) (regular l (j+1))
      (modelRead l j).map_eq (modelRead l (j+1)).map_eq z hz
      (ordinaryReserves B a j).1 (ordinaryReserves B a j).2 (floor_pos B a ha j)
      (first l j (by omega) z hz) (gap l j hj z hz)
  refine ⟨?_,doors,realize_carries recipe bank initial r (fun i => L*(r i:ℝ)) s μ valid doors,paid⟩
  intro j
  constructor
  · intro x
    obtain ⟨l,z,hz,rfl⟩ := covers x
    exact in_chart_smooth (actual j).F (rep l j).F (chart l) (he l) (patch l) (hPatch l)
      (target l) (regular l j) (modelRead l j).map_eq z hz
  · intro x
    obtain ⟨l,z,hz,rfl⟩ := covers x
    exact in_chart_injective (actual j).F (rep l j).F (chart l) (he l) (patch l) (hPatch l)
      (target l) (regular l j) (modelRead l j).map_eq z hz (immersionAt l j z hz)

/-- One global finite installation on the terminal chart cover. The stage
doors and the smooth immersed maps are recovered from the already priced
coordinate representatives. The transport of every original normal vector
therefore preserves its inner products throughout this very same history. -/
theorem exists_prepaid_global_preterminal_installation
    (J : ℕ) (φ : «ι» → Fin m → X𝚌 → ℝ) (ψ : «ι» → X𝚌 → ℝ)
    (chart : «ι» → OpenPartialHomeomorph M X𝚌)
    (he : ∀ l, chart l∈IsManifold.maximalAtlas 𝓘(ℝ,X𝚌) ∞ M)
    (domain : «ι» → ℕ → Set X𝚌) (K : «ι» → Fin m → Set X𝚌) (hO : ∀l j, IsOpen (domain l j))
    (hK : ∀l i, IsCompact (K l i)) (hKO : ∀l i, K l i ⊆ domain l i.val)
    (inside : ∀l i, domain l (i.val+1) ⊆ K l i) (within : ∀l, domain l 0 ⊆ (chart l).target)
    (hφ : ∀l i, ContDiffOn ℝ ∞ (φ l i) (domain l 0))
    (Kp : «ι» → Set X𝚌) (hKp : ∀l, IsCompact (Kp l)) (hpK : ∀l, Kp l ⊆ domain l m)
    (hψ : ∀l, ContDiffOn ℝ ∞ (ψ l) (domain l m))
    (patch : «ι» → Set X𝚌) (hPatch : ∀l, IsOpen (patch l)) (hPatchK : ∀l, patch l ⊆ Kp l)
    (covers : ∀ x : M, ∃ l : «ι», ∃ z ∈ patch l, (chart l).symm z = x)
    (B a R η τ : ℝ) (ha : 0<a) (hR : 0≤R) (hη : 0<η) (hτ : 0<τ) (hτ₁ : τ≤1) :
    ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ),
    ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
    ∀ (A e₀ : ℝ), 0<A → A≤min 1 Amax → e₀≤ε →
    ∀ (recipe : Recipe M m k),
      (∀ l, (recipe.inChart (chart l)).phase=φ l) →
      (∀ l, (recipe.inChart (chart l)).pulsePhase=ψ l) →
    ∀ (bank : InitialColumns M dv m k) (initial : M → V𝚌), bank.Valid (n:=dn) recipe initial →
    ∀ r₀ : Scale, (r₀:ℝ)≤1 →
    ∃ (r : Fin m → Scale) (s sTerm : Scale),
      (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
      (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
      (sTerm:ℝ)=(s:ℝ)*τ ∧
      (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
        (r i:ℝ)≤previousWidth r₀ r i.val) ∧
      (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
      (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
      let L := A/(r₀:ℝ)
      let μ := L*(s:ℝ)
      let μTerm := L*(sTerm:ℝ)
      let actual := realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
      (∀ l,
        let e := chart l
        let data := recipe.inChart e
        let cols := bank.inChart e
        let F := initial ∘ (e.symm : X𝚌 → M)
        let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
        OrdinaryStart J data cols startWeak F (domain l 0) r₀ L B a R e₀ ∧
          (∀ i, ContDiffOn ℝ ∞ (data.weight i) (domain l 0) ∧
            WeightedJetBound (J+3) r₀ (domain l 0) (data.weight i) R) ∧
          ContDiffOn ℝ ∞ data.pulseAmplitude (domain l 0) ∧
          WeightedJetBound (J+3) r₀ (domain l 0) data.pulseAmplitude R ∧
          ∀ x ∈ patch l, ∑ i, data.weight i x = 1) →
      (∀ j : ℕ, ContMDiff 𝓘(ℝ,X𝚌) 𝓘(ℝ,V𝚌) ∞ (actual j).F ∧
        ∀ x, Function.Injective (mfderiv 𝓘(ℝ,X𝚌) 𝓘(ℝ,V𝚌) (actual j).F x)) ∧
      (∀ j≤m, ProjectionDoor (n:=dn) (actual j).F (actual (j+1)).F) ∧
      (∀ j, Carries (n:=dn) initial (actual j)) ∧
      ∀ l : «ι»,
      let U := patch l
      let e := chart l
      let Ω := domain l
      let data := recipe.inChart e
      let cols := bank.inChart e
      let F := initial ∘ (e.symm : X𝚌 → M)
      let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let st := ordinaryPrefix (n:=dn) data cols F r (fun i => L*(r i:ℝ)) m
      let next := realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
      let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
      ((∀ j≤m, (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
        (realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
      (realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
      (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
      JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
      JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
        PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
      WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
      (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
        fderiv ℝ next.F x∈FirstJetClass.firstJets
          (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
      (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
        WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
        ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
      cap ≤ τ^2*η/((m:ℝ)+2) ∧
      JetBudget J s U U (fun x =>
        nativeChartGramForm (fderiv ℝ ((realize (n:=dn) recipe bank initial r
          (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : X𝚌 → M)) x) -
        nativeChartGramForm (fderiv ℝ F x) -
        (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
        μ^2 • PulseStageMetricBudget.debit
          (fun q : X𝚌 × ℝ => pulseK recipe bank
            (ordinaryPrefix (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) m)
            (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
        (η*μTerm^2) := by
  obtain ⟨P,hP,C,hC,Amax,hAm,buy⟩ := covered_history_early_prices
    (dv:=dv) (k:=k) J φ ψ chart he domain K hO hK hKO inside within hφ
    Kp hKp hpK hψ patch hPatch hPatchK covers B a R ha hR
  exact ⟨P,hP,C,hC,Amax,hAm,buy η τ hη hτ hτ₁⟩

end CoveredPreterminalHistory

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set Topology GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open PolarGap NativeAccelerationJets NativeTangentialLeakageJets PulseStageMetricBudget FiniteStageMetricBudget

/-- A single H2 graph and its canonical initial columns fund the entire
finite preterminal installation. The ratios and all chart prices are fixed
before the inventory and its debit. The last radius cutoff applies to
every chart of the same graph. -/
theorem exists_same_h2_prepaid_preterminal_installation
    {n m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M] {«ι» : Type*} [Finite «ι»]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f)
    (chart : «ι» → OpenPartialHomeomorph M (E n)) (he : ∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (KInit ΩInit : «ι» → Set (E n)) (hKInit : ∀ i, IsCompact (KInit i)) (hΩInit : ∀ i, IsOpen (ΩInit i))
    (hKΩInit : ∀ i, KInit i ⊆ ΩInit i) (hΩeInit : ∀ i, ΩInit i ⊆ (chart i).target)
    (R : ℝ) (hR : 1 ≤ R) :
    ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∃ refF : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ refF ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) refF x)) ∧
      (∀ x, ‖refF x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) refF x z -
        mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (1/12:ℝ)^2*g'.inner x z z) ∧
      ∀ «D» : ℝ, 0≤«D» →
      ∀ (φ : «ι» → Fin m → E n → ℝ) (ψ : «ι» → E n → ℝ)
        (domain : «ι» → ℕ → Set (E n)) (K : «ι» → Fin m → Set (E n)),
        (∀ l j, IsOpen (domain l j)) → (∀ l i, IsCompact (K l i)) →
        (∀ l i, K l i ⊆ domain l i.val) → (∀ l i, domain l (i.val+1) ⊆ K l i) →
        (∀ l, domain l 0 ⊆ KInit l) →
        (∀ l i, ContDiffOn ℝ ∞ (φ l i) (ΩInit l)) →
        (∀ l i x, x ∈ KInit l → ‖fderiv ℝ (φ l i) x‖ ≤ R) →
      ∀ (Kp patch : «ι» → Set (E n)), (∀ l, IsCompact (Kp l)) →
        (∀ l, Kp l ⊆ domain l m) → (∀ l, ContDiffOn ℝ ∞ (ψ l) (domain l m)) →
        (∀ l, IsOpen (patch l)) → (∀ l, patch l ⊆ Kp l) →
        (∀ x : M, ∃ l : «ι», ∃ z ∈ patch l, (chart l).symm z = x) →
      ∀ η τ : ℝ, 0<η → 0<τ → τ≤1 →
      ∃ A₀ > (0:ℝ), ∃ C₀ > (0:ℝ), ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ),
      ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
      ∀ (recipe : Recipe M m k) (v : Fin k → M → E (2*n-1))
        (hv : ∀ j x, recipe.weight j x ≠ 0 → v j x ∈ normalSpace (I:=𝓘(ℝ,E n)) refF x),
        (∀ j x, |recipe.weight j x| ≤ 1) →
        (∀ j x, recipe.weight j x ≠ 0 → inner ℝ (v j x) (v j x)=1) →
        (∀ i j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (fun x => recipe.weight j x • v j x)
          (((chart i).symm : E n → M) '' ΩInit i)) →
        (∀ i j, ContDiffOn ℝ ∞ ((recipe.inChart (chart i)).amplitude j) (ΩInit i)) →
        (∀ i j x, x ∈ KInit i → |(recipe.inChart (chart i)).amplitude j x| ≤ R) →
        (∀ i j, ContDiffOn ℝ ∞ ((recipe.inChart (chart i)).weight j) (ΩInit i)) →
        (∀ i, ContDiffOn ℝ ∞ (recipe.inChart (chart i)).pulseAmplitude (ΩInit i)) →
        (∀ i x, x ∈ KInit i → |(recipe.inChart (chart i)).pulseAmplitude x| ≤ R) →
        (∀ l, (recipe.inChart (chart l)).phase=φ l) →
        (∀ l, (recipe.inChart (chart l)).pulsePhase=ψ l) →
        (∀ l x, x∈patch l → ∑ j, recipe.weight j ((chart l).symm x) = 1) →
        ∀ (H : ℝ → Phase1.CovariantTwoTensorField n M) (A η₀ e₀ : ℝ),
        0<A → A<min A₀ (min 1 Amax) → 0<η₀ → 0<e₀ → e₀≤ε → «D»*A^2+η₀≤1/2 →
        Phase1.IsSmoothSymmetricTensor (H A) → (∀ x z, |H A x z z| ≤ «D»*A^2*g'.inner x z z) →
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
              (∀ x, ‖u x-f x‖ ≤ C₀*A) ∧
              (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x z -
                mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (C₀*A)^2*g'.inner x z z) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) refF x).starProjection‖ ≤ (1/2:ℝ),
              let initial : M → E (criticalDim n) := initialCriticalGraph hn δ u b
              let hs := (Reference.Phase1Check.reference_inventory n hn).1
              let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
              let hN := (congrArg ((2*n-1)+·) room).trans hs
              let door : ProjectionDoor (n:=n) refF u := fun x => (gap x).trans_lt (by norm_num)
              let bank : InitialColumns M (criticalDim n) m k :=
                actualHeightColumns hN recipe refF u (room.symm ▸ padHeight hr b) δ hi door v hv
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial ∧ IsEmbedding initial ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) initial x)) ∧
              (∀ x z w, originalResidual g initial x z w =
                g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
              (∀ x z, z ≠ 0 → 0 < originalResidual g initial x z z - H A x z z ∧
                originalResidual g initial x z z - H A x z z < η₀*g'.inner x z z) ∧
              bank.Valid (n:=n) recipe initial ∧
              (∀ x τ, PulseCompanion.energy τ (fun θ => pulseK recipe bank (start initial) (x,θ)) =
                referencePulseEnergy recipe refF v hv x τ) ∧
              ∃ radius > (0:ℝ), radius≤1 ∧ ∀ r₀ : Scale, (r₀:ℝ)≤radius →
              ∃ (r : Fin m → Scale) (s sTerm : Scale),
                (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
                (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
                (sTerm:ℝ)=(s:ℝ)*τ ∧
                (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
                  (r i:ℝ)≤previousWidth r₀ r i.val) ∧
                (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
                (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
                let L := A/(r₀:ℝ)
                let μ := L*(s:ℝ)
                let μTerm := L*(sTerm:ℝ)
                let actual : ℕ → State M (criticalDim n) :=
                  realize (n:=n) (N:=criticalDim n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                (∀ j : ℕ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (actual j).F ∧
                  ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (actual j).F x)) ∧
                (∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F) ∧
                (∀ j, Carries (n:=n) initial (actual j)) ∧
                ∀ l : «ι»,
                let U := patch l
                let e := chart l
                let Ω := domain l
                let data := recipe.inChart e
                let cols := bank.inChart e
                let F := initial ∘ (e.symm : E n → M)
                let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
                let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) m
                let next := realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
                let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
                ((∀ j≤m, (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
                  (realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
                (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
                (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
                JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
                JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
                  (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
                  PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
                WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
                (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
                  fderiv ℝ next.F x∈FirstJetClass.firstJets
                    (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
                (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
                  WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
                  ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
                cap ≤ τ^2*η/((m:ℝ)+2) ∧
                JetBudget J s U U (fun x =>
                  nativeChartGramForm (fderiv ℝ ((realize (n:=n) recipe bank initial r
                    (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : E n → M)) x) -
                  nativeChartGramForm (fderiv ℝ F x) -
                  (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
                  μ^2 • PulseStageMetricBudget.debit
                    (fun q : E n × ℝ => pulseK recipe bank
                      (ordinaryPrefix (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) m)
                      (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
                  (η*μTerm^2) := by
  obtain ⟨B,hB,a,ha,refF,smoothRef,injRef,nearRef,derRef,initialPrices⟩ :=
    exists_same_h2_graph_initial_starts (k:=k) hn room J hδ b hb hbInj g g' hbase f hf hH2
      chart he KInit ΩInit hKInit hΩInit hKΩInit hΩeInit R hR
  refine ⟨B,hB,a,ha,refF,smoothRef,injRef,nearRef,derRef,?_⟩
  intro «D» hD φ ψ domain K hO hK hKO inside startInside hφ bφ Kp patch hKp hpK hψ
    hPatch hPatchK covers η τ hη hτ hτ₁
  obtain ⟨A₀,hA₀,C₀,hC₀,chooseGraph⟩ := initialPrices «D» hD
  have inInitial (l : «ι») : domain l 0 ⊆ ΩInit l := (startInside l).trans (hKΩInit l)
  have hR₀ : 0 ≤ max B R+1 := add_nonneg (hB.le.trans (le_max_left _ _)) zero_le_one
  obtain ⟨P,hP,C,hC,Amax,hAm,t,ht,ε,hε,run⟩ :=
    exists_prepaid_global_preterminal_installation (dv:=criticalDim n) (k:=k)
      J φ ψ chart he domain K hO hK hKO inside (fun l => (inInitial l).trans (hΩeInit l))
      (fun l i => (hφ l i).mono (inInitial l)) Kp hKp hpK hψ patch hPatch hPatchK covers
      B a (max B R+1) η τ ha hR₀ hη hτ hτ₁
  refine ⟨A₀,hA₀,C₀,hC₀,P,hP,C,hC,Amax,hAm,t,ht,ε,hε,?_⟩
  intro recipe v hv weightAbs unit weakReg ampReg ampBound weightReg pulseReg pulseBound
    phaseEq pulseEq partition H A η₀ e₀ hA small hη₀ he₀ eSmall half smoothH boundH
  have recipePhase (l : «ι») (j : Fin m) :
      ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).phase j) (ΩInit l) := by
    rw [phaseEq l]
    exact hφ l j
  have phaseBound (l : «ι») (j : Fin m) (x : E n) (hx : x∈KInit l) :
      ‖fderiv ℝ ((recipe.inChart (chart l)).phase j) x‖ ≤ R := by
    rw [phaseEq l]
    exact bφ l j x hx
  obtain ⟨u,hu,hi,«near»,der,gap,installed⟩ :=
    chooseGraph recipe v hv weightAbs unit weakReg ampReg recipePhase ampBound phaseBound
      weightReg pulseReg pulseBound H A η₀ e₀ hA (small.trans_le (min_le_left _ _))
      hη₀ he₀ half smoothH boundH
  refine ⟨u,hu,hi,«near»,der,gap,?_⟩
  intro initial hs hr hN door bank
  obtain ⟨smooth,embed,inj,residual,strict,valid,energy,radius,posRadius,unitRadius,start⟩ := installed
  refine ⟨smooth,embed,inj,residual,strict,valid,energy,radius,posRadius,unitRadius,?_⟩
  intro r₀ rSmall
  obtain ⟨r,s,sTerm,ord,pulse,term,rel,steps,last,down,termDown,paid⟩ :=
    run A e₀ hA (small.le.trans (min_le_right _ _)) eSmall recipe phaseEq pulseEq bank initial
      valid r₀ (rSmall.trans unitRadius)
  refine ⟨r,s,sTerm,ord,pulse,term,rel,steps,last,down,termDown,?_⟩
  apply paid
  intro l
  have first := start r₀ rSmall l (domain l 0) (hO l 0) (startInside l)
  exact ⟨first.1,first.2.1,first.2.2.1,first.2.2.2,partition l⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section FiniteHistoryCloseness

open Set Filter Manifold GlobalEmbedding.Paper NativeCircleJets NativeCircleStage NativeAccelerationJets
open DonorGramJets NativeTangentialLeakageJets PulseStageMetricBudget NativeShapePhysicalization
open PulsePrimitive PulseCompanion
open scoped ContDiff Topology BigOperators
variable {dn dv m k : ℕ}
local notation "Xδ" => E dn
local notation "Vδ" => E dv

private theorem displacement_bounds (U : Set Xδ) (hU : IsOpen U) (old next : Xδ → Vδ)
    (s : Scale) (μ H : ℝ) (hμ : 0≤μ) (hF : DifferentiableOn ℝ old U)
    (profile : Xδ → Vδ)
    (hprofile : JetBudget 1 nativeScale
      ((fun y : Xδ => (0:Xδ)+(s:ℝ) • y) ⁻¹' U) ((fun y : Xδ => (0:Xδ)+(s:ℝ) • y) ⁻¹' U) profile H)
    (hread : ∀ y, let x := (0:Xδ)+(s:ℝ) • y
      next x-old x=((s:ℝ)*μ) • profile y) :
    ∀ x∈U, ‖next x-old x‖≤(s:ℝ)*μ*H ∧ ‖fderiv ℝ next x-fderiv ℝ old x‖≤μ*H := by
  let pt := fun y : Xδ => (0:Xδ)+(s:ℝ) • y
  let O := pt ⁻¹' U
  have aff : Continuous pt := (show ContDiff ℝ ∞ pt from
    contDiff_const.add (contDiff_id.const_smul (s:ℝ))).continuous
  have hO : IsOpen O := hU.preimage aff
  have reg := JetBudget.const_smul hO Subset.rfl ((s:ℝ)*μ) hprofile
  rw [abs_of_nonneg (mul_nonneg s.property.le hμ)] at reg
  have cost : JetBudget 1 s U U (next-old) ((s:ℝ)*μ*H) := by
    apply ordinary_physical_budget (0:Xδ) s (next-old) ((s:ℝ)*μ*H)
    exact ordinary_budget_congr hO (fun y _ => hread y) reg
  intro x hx
  have dx := (cost.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have do' := (hF x hx).differentiableAt (hU.mem_nhds hx)
  have dn' : DifferentiableAt ℝ next x := by
    have hd : DifferentiableAt ℝ ((next-old)+old) x := dx.add do'
    simpa only [sub_add_cancel] using hd
  have bd := cost.2.2 1 le_rfl x hx
  rw [pow_one,norm_iteratedFDeriv_one,fderiv_sub dn' do'] at bd
  have dprice : ‖fderiv ℝ next x-fderiv ℝ old x‖≤μ*H := by
    rcases le_or_gt ‖fderiv ℝ next x-fderiv ℝ old x‖ (μ*H) with h|h
    · exact h
    · exact False.elim ((not_lt_of_ge bd) (by simpa only [mul_assoc] using mul_lt_mul_of_pos_left h s.property))
  refine ⟨?_,dprice⟩
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Pi.sub_apply] using cost.2.2 0 (by omega) x hx

private theorem zero_center_update_displacement (F Z : Xδ → Vδ) (s : Scale) (μ : ℝ) (y : Xδ) :
    let x := (0:Xδ) + (s:ℝ) • y
    physicalUpdate F Z 0 s μ x - F x = ((s:ℝ)*μ) • Z y := by
  simp only [physicalUpdate,zero_add,sub_zero,smul_smul,inv_mul_cancel₀ s.property.ne',
    one_smul,add_sub_cancel_left]

/-- Fix the original unit-circle price once, before the patch or its fields. -/
private noncomputable def circle_patch_price (dv : ℕ) (φ : Xδ → ℝ) {K Ω : Set Xδ}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (R : ℝ) (hR : 0 ≤ R) : ℝ :=
  Classical.choose (NativeCircleProfilePrice.exists_unit_circle_jets (n:=dn) (N:=dv)
    1 φ hK hΩ hKΩ hφ R hR)

private theorem circle_patch_price_pos (dv : ℕ) (φ : Xδ → ℝ) {K Ω : Set Xδ}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (R : ℝ) (hR : 0 ≤ R) : 0 < circle_patch_price dv φ hK hΩ hKΩ hφ R hR :=
  (Classical.choose_spec (NativeCircleProfilePrice.exists_unit_circle_jets (n:=dn) (N:=dv)
    1 φ hK hΩ hKΩ hφ R hR)).1

private theorem circle_patch_open (U : Set Xδ) (hU : IsOpen U) (s : Scale) :
    IsOpen ((fun y : Xδ => (0:Xδ)+(s:ℝ) • y) ⁻¹' U) :=
  hU.preimage (continuous_const.add (continuous_id.const_smul (s:ℝ)))

private theorem circle_profile_first_jet {O : Set Xδ} {Z : Xδ → Vδ} {H : ℝ}
    (paid : ContDiffOn ℝ ∞ Z O ∧ WeightedJetBound 1 nativeScale O Z H) :
    JetBudget 1 nativeScale O O Z H :=
  ⟨paid.1.of_le (by simp), paid.2⟩

private theorem circle_profile_from_physical_fields (φ : Xδ → ℝ) {K Ω U : Set Xδ}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (R : ℝ) (hR : 0 ≤ R) (hU : IsOpen U) (hUK : U ⊆ K)
    (s r : Scale) (hs : (s:ℝ) ≤ r) (hr : (r:ℝ) ≤ 1)
    (b : Xδ → ℝ) (e p : Xδ → Vδ)
    (rb : ContDiffOn ℝ ∞ b Ω) (re : ContDiffOn ℝ ∞ e Ω) (rp : ContDiffOn ℝ ∞ p Ω)
    (bb : WeightedJetBound 1 r U b R) (be : WeightedJetBound 1 r U e R)
    (bp : WeightedJetBound 1 r U p R) :
    let pt := fun y : Xδ => (0:Xδ)+(s:ℝ) • y
    let O := pt ⁻¹' U
    let Z := circlePosition (b ∘ pt) (nativePhase φ 0 s) (e ∘ pt) (p ∘ pt) 1
    JetBudget 1 nativeScale O O Z (circle_patch_price dv φ hK hΩ hKΩ hφ R hR) := by
  intro pt O Z
  have maps : MapsTo pt O U := fun _ hy => hy
  have imageIn : pt '' O ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact maps hy
  have boundB : WeightedJetBound 1 r (pt '' O) b R :=
    fold_weighted le_rfl le_rfl imageIn le_rfl bb
  have boundE : WeightedJetBound 1 r (pt '' O) e R :=
    fold_weighted le_rfl le_rfl imageIn le_rfl be
  have boundP : WeightedJetBound 1 r (pt '' O) p R :=
    fold_weighted le_rfl le_rfl imageIn le_rfl bp
  apply circle_profile_first_jet (O:=O) (Z:=Z)
  exact (Classical.choose_spec (NativeCircleProfilePrice.exists_unit_circle_jets (n:=dn) (N:=dv)
    1 φ hK hΩ hKΩ hφ R hR)).2 (0:Xδ) s r (hs.trans hr) hs O (circle_patch_open U hU s)
      b e p (fun _ hy => hUK (maps hy)) rb re rp boundB boundE boundP

private theorem exists_circle_profile_on_patch (φ : Xδ → ℝ) (K Ω : Set Xδ)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K⊆Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (R : ℝ) (hR : 0≤R) :
    ∃ H>(0:ℝ), ∀ (U : Set Xδ), IsOpen U → U⊆K →
    ∀ (s r : Scale), (s:ℝ)≤r → (r:ℝ)≤1 →
    ∀ (b : Xδ → ℝ) (e p : Xδ → Vδ),
    ContDiffOn ℝ ∞ b Ω → ContDiffOn ℝ ∞ e Ω → ContDiffOn ℝ ∞ p Ω →
    WeightedJetBound 1 r U b R → WeightedJetBound 1 r U e R → WeightedJetBound 1 r U p R →
    let pt := fun y : Xδ => (0:Xδ)+(s:ℝ) • y
    let O := pt ⁻¹' U
    let Z := circlePosition (b ∘ pt) (nativePhase φ 0 s) (e ∘ pt) (p ∘ pt) 1
    JetBudget 1 nativeScale O O Z H := by
  refine ⟨circle_patch_price dv φ hK hΩ hKΩ hφ R hR,
    circle_patch_price_pos dv φ hK hΩ hKΩ hφ R hR, ?_⟩
  intro U hU hUK s r hs hr b e p rb re rp bb be bp
  exact circle_profile_from_physical_fields φ hK hΩ hKΩ hφ R hR hU hUK
    s r hs hr b e p rb re rp bb be bp

private theorem exists_circle_displacement_price (φ : Xδ → ℝ) (K Ω : Set Xδ)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K⊆Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (R : ℝ) (hR : 0≤R) :
    ∃ H>(0:ℝ), ∀ (U : Set Xδ), IsOpen U → U⊆K →
    ∀ (F : Xδ→Vδ) (b : Xδ→ℝ) (e p : Xδ→Vδ) (s r : Scale) (μ : ℝ),
    (s:ℝ)≤r → (r:ℝ)≤1 → 0≤μ → ContDiffOn ℝ ∞ F Ω →
    ContDiffOn ℝ ∞ b Ω → ContDiffOn ℝ ∞ e Ω → ContDiffOn ℝ ∞ p Ω →
    WeightedJetBound 1 r U b R → WeightedJetBound 1 r U e R → WeightedJetBound 1 r U p R →
    let next := ordinaryPhysical F b φ e p s μ
    ∀x∈U, ‖next x-F x‖≤(s:ℝ)*μ*H ∧ ‖fderiv ℝ next x-fderiv ℝ F x‖≤μ*H := by
  obtain ⟨H,hH,buy⟩ := exists_circle_profile_on_patch (dv:=dv) φ K Ω hK hΩ hKΩ hφ R hR
  refine ⟨H,hH,?_⟩
  intro U hU hi F b e p s r μ hs hr hμ rF rb re rp bb be bp next
  let pt := fun y : Xδ => (0:Xδ)+(s:ℝ) • y
  let O := pt ⁻¹' U
  let Z := circlePosition (b ∘ pt) (nativePhase φ 0 s) (e ∘ pt) (p ∘ pt) 1
  have priced : JetBudget 1 nativeScale O O Z H := buy U hU hi s r hs hr b e p rb re rp bb be bp
  have actual : next = physicalUpdate F Z 0 s μ := ordinary_physical_update F b φ e p 0 s μ
  have old : DifferentiableOn ℝ F U := (rF.mono (hi.trans hKΩ)).differentiableOn (by simp)
  apply displacement_bounds U hU F next s μ H hμ old Z priced
  intro y
  rw [actual]
  exact zero_center_update_displacement F Z s μ y

private theorem exists_pulse_displacement_price (ψ : Xδ→ℝ) (K Ω : Set Xδ)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K⊆Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ H>(0:ℝ), ∀ (U : Set Xδ), IsOpen U → U⊆K →
    ∀ (F p : Xδ→Vδ) (weights : Fin k→Xδ→ℝ) (v : Fin k→Xδ→Vδ) (b : Xδ→ℝ) (s r : Scale) (μ : ℝ),
    let raw := fun x : Xδ => ((p x,(fun i => weights i x),(fun i => weights i x • v i x),b x) :
      PulseProfileBudget.Raw Vδ k)
    (s:ℝ)≤r → (r:ℝ)≤1 → 0≤μ → μ≤1 → ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
    (∀x∈Ω,fderiv ℝ F x∈FirstJetClass.firstJets B a) →
    WeightedJetBound 1 r U (fderiv ℝ F) R → WeightedJetBound 1 r U raw R →
    let next := PulsePhysicalStage.physicalMap F (2*Real.pi) (pulseAcceleration p weights v) b ψ s μ
    ∀x∈U, ‖next x-F x‖≤(s:ℝ)*μ*H ∧ ‖fderiv ℝ next x-fderiv ℝ F x‖≤μ*H := by
  obtain ⟨M,hM,buyMat⟩ := exists_material_lift_price (N:=dv) 0 k ψ K Ω hK hΩ hKΩ hψ B a R ha hR
  obtain ⟨H,hH,joint⟩ := exists_joint_prices (jD:=dv) 0 k ψ K Ω hK hΩ hKΩ hψ M hM.le
  refine ⟨4*H,by positivity,?_⟩
  intro U hU hi F p weights v b s r μ raw hs hr hμ hμ₁ rF rraw cls bF braw next
  let pt := fun y : Xδ => (0:Xδ)+(s:ℝ) • y
  let O := pt ⁻¹' U
  have imageIn : pt '' O ⊆ U := by rintro _ ⟨y,hy,rfl⟩; exact hy
  have aff : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul _)
  have hO : IsOpen O := hU.preimage aff.continuous
  let mat := fun x => (raw x,TangentPrimitive.coefficient F (fderiv ℝ ψ) x)
  let θ := nativePhase ψ 0 s
  let jp := fun y => jointPosition (mat (pt y),θ y)
  let slow := materialPart jointPosition (mat∘pt) θ
  let fast := angularPart jointPosition (mat∘pt) θ
  have obs : MapsTo pt O K := fun _ hy => hi hy
  have maps := obs.mono_right hKΩ
  obtain ⟨rmat,bmat⟩ := buyMat F raw 0 s r O obs hr rF rraw cls
    (fold_weighted le_rfl le_rfl imageIn le_rfl bF) (fold_weighted le_rfl le_rfl imageIn le_rfl braw)
  obtain ⟨bjp,bslow,bfast,decompose⟩ := joint 0 s r O O mat hO Subset.rfl maps obs hs hr rmat bmat
  have rθ : ContDiffOn ℝ ∞ θ O := (hψ.comp aff.contDiffOn maps).const_smul _
  have smooth : ContDiffOn ℝ ∞ jp O :=
    (jointPosition_smooth (jD:=dv) k).comp_contDiffOn ((rmat.comp aff.contDiffOn maps).prodMk rθ)
  have dt : (s:ℝ)/r≤1 := (div_le_one r.property).2 hs
  have df : JetBudget 0 nativeScale O O (fderiv ℝ jp) (2*H) :=
    ordinary_budget_congr hO decompose ((JetBudget.add hO Subset.rfl bslow bfast).le
      (by linarith [mul_le_of_le_one_right hH.le dt]))
  have bpy : JetBudget 1 nativeScale O O jp (2*H) := by
    refine ⟨smooth.of_le (by simp),by positivity,?_⟩
    intro j hj x hx
    cases j with
    | zero => exact (bjp.2.2 0 le_rfl x hx).trans (by linarith)
    | succ j =>
      have bd := df.2.2 j (show j ≤ 0 by omega) x hx
      simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_fderiv] using bd
  let read : (Vδ×Vδ) →L[ℝ] Vδ := ContinuousLinearMap.fst ℝ Vδ Vδ + μ • ContinuousLinearMap.snd ℝ Vδ Vδ
  have normRead : ‖read‖≤2 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hμ]
    linarith [ContinuousLinearMap.norm_fst_le ℝ Vδ Vδ,
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ Vδ Vδ) hμ]
  have priced : JetBudget 1 nativeScale O O (read∘jp) (4*H) := by
    refine ⟨read.contDiff.comp_contDiffOn bpy.1,by positivity,?_⟩
    intro j hj x hx
    have b₁ := read.norm_iteratedFDeriv_comp_left (bpy.1.contDiffAt (hO.mem_nhds hx))
      (by exact_mod_cast hj : (j:ℕ∞ω)≤1)
    have b₂ := bpy.2.2 j hj x hx
    simp only [nativeScale,one_pow,one_mul] at b₂ ⊢
    exact b₁.trans ((mul_le_mul normRead b₂ (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  let κ := pulseAcceleration p weights v
  let Z := fun y => b (pt y) • twicePrimitive (2*Real.pi) (fun t => κ (pt y,t)) (θ y)
  let Y := fun y => tangentProfile (2*Real.pi) (fun t => κ (pt y,t)) (b (pt y)) (θ y) •
    TangentPrimitive.coefficient F (fderiv ℝ ψ) (pt y)
  have actual (y : Xδ) : jp y=(Z y,Y y) := by
    dsimp only [jp,mat,raw,jointPosition]
    rw [PulseProfileBudget.fields_actual] <;> rfl
  have localMap : PulsePhysicalStage.localMap F (2*Real.pi) κ b ψ 0 s μ =
      nativePosition F 0 s+μ • Z+μ^2 • Y := by
    let localK := fun t : Xδ × ℝ => κ (pt t.1,t.2)
    let localB := fun y => b (pt y)
    have ht : PulseMetric.tangentPosition (nativePosition F 0 s) (2*Real.pi) localK localB θ = Y := by
      funext y
      change tangentProfile (2*Real.pi) (fun t => κ (pt y,t)) (b (pt y)) (θ y) •
        TangentPrimitive.coefficient (nativePosition F 0 s) (fderiv ℝ (nativePhase ψ 0 s)) y = _
      rw [PulsePhysicalStage.dual_coefficient_matches] <;> rfl
    change nativePosition F 0 s+μ • Z+μ^2 • PulseMetric.tangentPosition _ _ localK localB θ=_
    rw [ht]
  apply displacement_bounds U hU F next s μ (4*H) hμ ((rF.mono (hi.trans hKΩ)).differentiableOn (by simp))
    (read∘jp) priced
  intro y
  change PulsePhysicalStage.physicalMap F (2*Real.pi) κ b ψ s μ (0+(s:ℝ) • y)-F (pt y)=_
  rw [PulsePhysicalStage.physical_from_old_center,localMap]
  change F 0+(s:ℝ) • (nativePosition F 0 s y+μ • Z y+μ^2 • Y y)-F (pt y)=
    ((s:ℝ)*μ) • read (jp y)
  rw [actual]
  change F 0+(s:ℝ) • ((s:ℝ)⁻¹ • (F (pt y)-F 0)+μ • Z y+μ^2 • Y y)-F (pt y)=
    ((s:ℝ)*μ) • (Z y+μ • Y y)
  simp only [smul_add,smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
  module

private theorem difference_chain {E' : Type*} [SeminormedAddCommGroup E'] (f : ℕ→E') (T : ℕ) (b : ℝ)
    (hb : 0≤b) (step : ∀j<T, ‖f (j+1)-f j‖≤b) (j : ℕ) (hj : j≤T) :
    ‖f j-f 0‖≤(T:ℝ)*b := by
  have ind (i : ℕ) (hi : i≤T) : ‖f i-f 0‖≤(i:ℝ)*b := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        ‖f (i+1)-f 0‖ ≤ ‖f (i+1)-f i‖+‖f i-f 0‖ := by
          simpa only [dist_eq_norm] using dist_triangle (f (i+1)) (f i) (f 0)
        _ ≤ b+(i:ℝ)*b := add_le_add (step i (by omega)) (ih (by omega))
        _ = _ := by push_cast; ring
  exact (ind j hj).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hb)

variable {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E dn) M]
  [IsManifold 𝓘(ℝ,E dn) ∞ M] [Finite «ι»]

/-- Uniform zeroth and first derivative distance to the initial map, along all
prefixes of the very same installed history. The physical displacement of
each row keeps its width, including both powers of the pulse slope. -/
theorem exists_finite_history_c1_closeness
    (φ : «ι» → Fin m → Xδ → ℝ) (ψ : «ι» → Xδ → ℝ) (chart : «ι» → OpenPartialHomeomorph M Xδ)
    (domain : «ι» → ℕ → Set Xδ) (K : «ι» → Fin m → Set Xδ) (hO : ∀l j, IsOpen (domain l j))
    (hK : ∀l i, IsCompact (K l i)) (hKO : ∀l i, K l i ⊆ domain l i.val)
    (inside : ∀l i, domain l (i.val+1) ⊆ K l i)
    (hφ : ∀l i, ContDiffOn ℝ ∞ (φ l i) (domain l 0))
    (Kp : «ι» → Set Xδ) (hKp : ∀l, IsCompact (Kp l)) (hpK : ∀l, Kp l ⊆ domain l m)
    (hψ : ∀l, ContDiffOn ℝ ∞ (ψ l) (domain l m))
    (patch : «ι» → Set Xδ) (hPatch : ∀ l, IsOpen (patch l)) (hPatchK : ∀l, patch l⊆Kp l)
    (covers : ∀x:M, ∃l:«ι», ∃z∈patch l, (chart l).symm z=x)
    (B a R P : ℝ) (ha : 0<a) (hR : 0≤R) (hP : 0≤P) :
    ∃ price>(0:ℝ), ∀ (J : ℕ) (A e₀ : ℝ), 0<A → A≤1 →
    ∀ (recipe : Recipe M m k), (∀l,(recipe.inChart (chart l)).phase=φ l) →
      (∀l,(recipe.inChart (chart l)).pulsePhase=ψ l) →
    ∀ (bank : InitialColumns M dv m k) (initial : M→Vδ) (r₀ : Scale) (r : Fin m→Scale) (s : Scale),
      (r₀:ℝ)≤1 → (∀i,(r i:ℝ)≤previousWidth r₀ r i.val) → (s:ℝ)≤previousWidth r₀ r m →
      let L := A/(r₀:ℝ)
      let actual := realize (n:=dn) recipe bank initial r (fun i => L*(r i:ℝ)) s (L*(s:ℝ))
      (∀l, let e := chart l
           let data := recipe.inChart e
           let cols := bank.inChart e
           let F := initial ∘ (e.symm : Xδ→M)
           let extra := fun (i : Fin k) x => data.weight i x • cols.weak i x
           (∀i, ContDiffOn ℝ ∞ (data.amplitude i) (domain l 0) ∧
             WeightedJetBound 1 r₀ (domain l 0) (data.amplitude i) R) ∧
           (∀i, ContDiffOn ℝ ∞ (data.weight i) (domain l 0) ∧
             WeightedJetBound 1 r₀ (domain l 0) (data.weight i) R) ∧
           ContDiffOn ℝ ∞ data.pulseAmplitude (domain l 0) ∧
           WeightedJetBound 1 r₀ (domain l 0) data.pulseAmplitude R ∧
           (∀ j≤m, OrdinaryPrefixBound J j data cols extra F (domain l) r₀ r L B a e₀ P) ∧
           ∀ j≤m+1, Set.EqOn ((actual j).F ∘ (e.symm : Xδ→M))
             (realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s (L*(s:ℝ)) j).F (patch l)) →
      ∀ j, (∀x, ‖(actual j).F x-initial x‖ ≤ price*A*(r₀:ℝ)) ∧
        ∀ l z, z∈patch l → ‖fderiv ℝ ((actual j).F ∘ ((chart l).symm : Xδ→M)) z-
          fderiv ℝ (initial ∘ ((chart l).symm : Xδ→M)) z‖ ≤ price*A := by
  classical
  letI := Fintype.ofFinite «ι»
  have nested (l : «ι») (i j : ℕ) (hij : i≤j) (hj : j≤m) : domain l j⊆domain l i := by
    induction j with
    | zero =>
      have eq : i=0 := by omega
      subst i
      exact Subset.rfl
    | succ j ih =>
      by_cases eq : i=j+1
      · subst i; exact Subset.rfl
      · let h : Fin m := ⟨j,by omega⟩
        exact ((inside l h).trans (hKO l h)).trans (ih (by omega) (by omega))
  let R' := max R P
  have boundR : R≤R' := le_max_left _ _
  have boundP : P≤R' := le_max_right _ _
  have circle (l : «ι») (i : Fin m) := exists_circle_displacement_price (dv:=dv) (φ l i) (K l i)
    (domain l i.val) (hK l i) (hO l _) (hKO l i) ((hφ l i).mono (nested l 0 _ (Nat.zero_le _) i.isLt.le))
    R' (hR.trans boundR)
  choose H hH ord using circle
  let reserve := ordinaryReserves B a m
  have pulse (l : «ι») := exists_pulse_displacement_price (dv:=dv) (k:=k) (ψ l) (Kp l) (domain l m)
    (hKp l) (hO l m) (hpK l) (hψ l) reserve.1 reserve.2 R' (floor_pos B a ha m) (hR.trans boundR)
  choose Hp hHp pul using pulse
  let group := fun l : «ι» => Hp l+∑ i, H l i
  let all := 1+∑ l, group l
  have groupNN (l : «ι») : 0≤group l := add_nonneg (hHp l).le (Finset.sum_nonneg (fun i _ => (hH l i).le))
  have allPos : 0<all := by dsimp [all]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => groupNN i)]
  have groupLE (l : «ι») : group l≤all := by
    have h := Finset.single_le_sum (fun i _ => groupNN i) (Finset.mem_univ l)
    dsimp only [all]; linarith
  have ordLE (l : «ι») (i : Fin m) : H l i≤all := by
    apply le_trans _ (groupLE l)
    have h := Finset.single_le_sum (fun j _ => (hH l j).le) (Finset.mem_univ i)
    dsimp only [group]; linarith [hHp l]
  have pulLE (l : «ι») : Hp l≤all := by
    apply le_trans _ (groupLE l)
    dsimp only [group]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (hH l i).le)]
  let price := ((m+1:ℕ):ℝ)*all
  refine ⟨price,mul_pos (by positivity) allPos,?_⟩
  intro J A e₀ hA hA₁ recipe ph ps bank initial r₀ r s hr down endWidth L actual inputs
  have hL : 0<L := div_pos hA r₀.property
  have scaleA (u : Scale) (hu : (u:ℝ)≤r₀) : L*(u:ℝ)≤A :=
    (mul_le_mul_of_nonneg_left hu hL.le).trans_eq (div_mul_cancel₀ _ r₀.property.ne')
  have shrink (u : Scale) (hu : (u:ℝ)≤r₀) (h : ℝ) (hh : 0≤h) (hle : h≤all) :
      (u:ℝ)*(L*(u:ℝ))*h≤all*A*(r₀:ℝ) ∧ (L*(u:ℝ))*h≤all*A := by
    have two := mul_le_mul (scaleA u hu) hle hh hA.le
    have three := mul_le_mul hu two (mul_nonneg (mul_nonneg hL.le u.property.le) hh) r₀.property.le
    exact ⟨by nlinarith only [three],by nlinarith only [two]⟩
  have coordinate (l : «ι») (j : ℕ) (hj : j≤m+1) (z : Xδ) (hz : z∈patch l) :
      ‖(actual j).F ((chart l).symm z)-initial ((chart l).symm z)‖≤price*A*(r₀:ℝ) ∧
      ‖fderiv ℝ ((actual j).F ∘ ((chart l).symm : Xδ→M)) z-
        fderiv ℝ (initial ∘ ((chart l).symm : Xδ→M)) z‖≤price*A := by
    let e := chart l
    let data := recipe.inChart e
    let cols := bank.inChart e
    let F := initial ∘ (e.symm : Xδ→M)
    let U := patch l
    let Ω := domain l
    let extra := fun (i : Fin k) x => data.weight i x • cols.weak i x
    let stages := realize (n:=dn) data cols F r (fun i => L*(r i:ℝ)) s (L*(s:ℝ))
    obtain ⟨amps,wts,rb,bb,history,reading⟩ := inputs l
    have sub (i : ℕ) (hi : i≤m) : U⊆Ω i := (hPatchK l).trans ((hpK l).trans (nested l i m hi le_rfl))
    have each (i : ℕ) (hi : i<m+1) :
        ‖(stages (i+1)).F z-(stages i).F z‖≤all*A*(r₀:ℝ) ∧
        ‖fderiv ℝ (stages (i+1)).F z-fderiv ℝ (stages i).F z‖≤all*A := by
      by_cases before : i<m
      · let ix : Fin m := ⟨i,before⟩
        let st := ordinaryPrefix (n:=dn) data cols F r (fun j => L*(r j:ℝ)) i
        have old := history i before.le
        have meas := old.materials (.inl ix)
        have spare := old.materials (.inr (.inl ()))
        have prior := prefix_width_le r₀ r down i before.le
        have wi := down ix
        have earlier := nested l 0 i (Nat.zero_le _) before.le
        have inK : U⊆K l ix := (sub (i+1) (by omega)).trans (inside l ix)
        have grade : 1≤ordinaryGrade J m i := by unfold ordinaryGrade; omega
        have phase : data.phase ix=φ l ix := congrFun (ph l) ix
        have c := ord l ix U (hPatch l) inK st.F (data.amplitude ix) (st.read (cols.measured ix))
          (st.read cols.spare) (r ix) (previousWidth r₀ r i) (L*(r ix:ℝ)) wi (prior.trans hr)
          (mul_nonneg hL.le (r ix).property.le) old.smooth ((amps ix).1.mono earlier) meas.1 spare.1
          (fold_weighted le_rfl prior (sub 0 (Nat.zero_le m)) boundR (amps ix).2)
          (fold_weighted grade le_rfl (sub i before.le) boundP meas.2.1)
          (fold_weighted grade le_rfl (sub i before.le) boundP spare.2.1) z hz
        rw [←phase] at c
        have stepEq : (stages (i+1)).F = ordinaryPhysical st.F (data.amplitude ix) (data.phase ix)
            (st.read (cols.measured ix)) (st.read cols.spare) (r ix) (L*(r ix:ℝ)) := by
          change (realize (n:=dn) data cols F r _ s _ (ix.val+1)).F=_
          rw [realize_ordinary,show realize (n:=dn) data cols F r (fun j => L*(r j:ℝ)) s (L*(s:ℝ)) ix.val=st by
            unfold realize
            exact ite_eq_left ix.isLt.le]
          exact fold_step_map data cols st ix (r ix) _
        have prevEq : (stages i).F=st.F := by simp only [stages,realize,if_pos before.le,st]
        rw [stepEq,prevEq]
        have num := shrink (r ix) (wi.trans prior) _ (hH l ix).le (ordLE l ix)
        exact ⟨c.1.trans num.1,c.2.trans num.2⟩
      · have eq : i=m := by omega
        subst i
        let st := ordinaryPrefix (n:=dn) data cols F r (fun j => L*(r j:ℝ)) m
        let rp := previousWidth r₀ r m
        have old := history m le_rfl
        have prior := prefix_width_le r₀ r down m le_rfl
        have hsub := sub m le_rfl
        have enter := nested l 0 m (Nat.zero_le _) le_rfl
        have grade : 1≤ordinaryGrade J m m := by unfold ordinaryGrade; omega
        let ix : Fin m ⊕ (Unit ⊕ Fin k) := .inr (.inl ())
        have spare := old.materials ix
        have raw := pulse_raw_of_transported_columns 1 k rp (Ω m) U (hO l m) hsub R' (hR.trans boundR)
          st.G cols.spare data.weight cols.weak data.pulseAmplitude spare.1
          (fun j => (wts j).1.mono enter) (fun j => (old.materials (.inr (.inr j))).1) (rb.mono enter)
          (fold_weighted grade le_rfl hsub boundP spare.2.1)
          (fun j => fold_weighted le_rfl prior (hsub.trans enter) boundR (wts j).2)
          (fun j => fold_weighted grade le_rfl hsub boundP (old.materials (.inr (.inr j))).2.1)
          (fold_weighted le_rfl prior (hsub.trans enter) boundR bb)
        have c := pul l U (hPatch l) (hPatchK l) st.F (st.read cols.spare) data.weight
          (fun i => st.read (cols.weak i)) data.pulseAmplitude s rp (L*(s:ℝ)) endWidth (prior.trans hr)
          (mul_nonneg hL.le s.property.le) ((scaleA s (endWidth.trans prior)).trans hA₁)
          old.smooth raw.2.2.1 old.first (fold_weighted grade le_rfl hsub boundP old.raw) raw.2.2.2 z hz
        have phase : data.pulsePhase=ψ l := ps l
        rw [←phase] at c
        have prevEq : (stages m).F=st.F := by simp only [stages,realize,if_pos le_rfl,st]
        have stepEq : (stages (m+1)).F=PulsePhysicalStage.physicalMap st.F (2*Real.pi)
            (pulseK data cols st) data.pulseAmplitude data.pulsePhase s (L*(s:ℝ)) := by
          rw [show stages (m+1)=pulseStep (n:=dn) data cols st s (L*(s:ℝ)) by
            simp only [stages,st,realize,if_neg (Nat.not_succ_le_self m)]]
          exact pulseStep_euclidean dn dv m k data cols st s _
        rw [prevEq,stepEq]
        have num := shrink s (endWidth.trans prior) _ (hHp l).le (pulLE l)
        exact ⟨c.1.trans num.1,c.2.trans num.2⟩
    have startEq : (stages 0).F=F := congrArg State.F (realize_zero data cols F r _ s _)
    have zero' := difference_chain (fun i => (stages i).F z) (m+1) (all*A*(r₀:ℝ))
      (mul_nonneg (mul_nonneg allPos.le hA.le) r₀.property.le) (fun i hi => (each i hi).1) j hj
    have one' := difference_chain (fun i => fderiv ℝ (stages i).F z) (m+1) (all*A)
      (mul_nonneg allPos.le hA.le) (fun i hi => (each i hi).2) j hj
    change ‖(stages j).F z-(stages 0).F z‖≤_ at zero'
    change ‖fderiv ℝ (stages j).F z-fderiv ℝ (stages 0).F z‖≤_ at one'
    rw [startEq] at zero' one'
    have same : EqOn ((actual j).F∘(e.symm : Xδ→M)) (stages j).F U := reading j hj
    change ‖((actual j).F∘(e.symm : Xδ→M)) z-F z‖≤_ ∧
      ‖fderiv ℝ ((actual j).F∘(e.symm : Xδ→M)) z-fderiv ℝ F z‖≤_
    rw [same hz,(same.eventuallyEq_of_mem ((hPatch l).mem_nhds hz)).fderiv_eq]
    dsimp only [price]
    constructor <;> nlinarith only [zero',one']
  intro j
  let j' := min j (m+1)
  have hj' : j'≤m+1 := min_le_right _ _
  have tail : actual j=actual j' := by
    by_cases h : j≤m+1
    · rw [show j'=j from min_eq_left h]
    · have h' : m+1≤j := by omega
      rw [show j'=m+1 from min_eq_right h']
      simp only [actual,realize,if_neg (show ¬j≤m by omega),if_neg (Nat.not_succ_le_self m)]
  rw [tail]
  constructor
  · intro x
    obtain ⟨l,z,hz,rfl⟩ := covers x
    exact (coordinate l j' hj' z hz).1
  · intro l z hz
    exact (coordinate l j' hj' z hz).2

end FiniteHistoryCloseness

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section FiniteInstallationMetricNorm
open scoped Bundle

/-- The operator norms in the material histories use the prescribed fiber metric.
On Euclidean targets this is the standard tangent metric of the vector space. -/
local instance (priority := 2000) finiteInstallationRiemannianTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section IntrinsicHistoryDerivative

open Bundle Manifold Set GlobalEmbedding.Paper
open scoped ContDiff
variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] {«ι» : Type*}

/-- The initial signed-debit bound is measured in the original metric. -/
private theorem initial_derivative_sq_of_half_residual (g : Reference.Draft.Metric n M)
    (F : M → E (criticalDim n))
    (half : ∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ) * g.inner x v v)
    (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) :
    ‖mvfderiv 𝓘(ℝ,E n) F x v‖ ^ 2 ≤ (3/2 : ℝ) * g.inner x v v := by
  have h := (abs_le.mp (half x v)).1
  change -((1/2 : ℝ) * g.inner x v v) ≤ g.inner x v v -
    inner ℝ (mvfderiv 𝓘(ℝ,E n) F x v) (mvfderiv 𝓘(ℝ,E n) F x v) at h
  rw [real_inner_self_eq_norm_sq] at h
  linarith

/-- The lower bound for the initial derivative in each chart bounds the cost of
lifting a tangent vector to that chart, using the same initial map's metric
upper bound. The cover can have any index type. -/
private theorem intrinsic_increment_bound_of_initial_chart_lower
    (g : Reference.Draft.Metric n M) (e : «ι» → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) (U : «ι» → Set (E n))
    (hUe : ∀ i, U i ⊆ (e i).target) (cover : ∀ x : M, ∃ i, ∃ z ∈ U i, (e i).symm z = x)
    (a K A : ℝ) (ha : 0 < a) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (F G : M → E N) (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) 1 F)
    (hG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) 1 G)
    (lower : ∀ i z, z ∈ U i → ∀ w : E n,
      a * ‖w‖ ≤ ‖fderiv ℝ (F ∘ ((e i).symm : E n → M)) z w‖)
    (upper : ∀ (x : M) (v : TangentSpace 𝓘(ℝ,E n) x),
      ‖mvfderiv 𝓘(ℝ,E n) F x v‖ ^ 2 ≤ (3/2 : ℝ) * g.inner x v v)
    (gap : ∀ i z, z ∈ U i →
      ‖fderiv ℝ (G ∘ ((e i).symm : E n → M)) z -
        fderiv ℝ (F ∘ ((e i).symm : E n → M)) z‖ ≤ K * A) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ x, ‖mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) (G - F) x‖ ≤ (2/a) * K * A := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro x
  obtain ⟨i,z,hz,rfl⟩ := cover x
  have hz' := hUe i hz
  have de : (e i).MDifferentiable 𝓘(ℝ,E n) 𝓘(ℝ,E n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas (he i)).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas (he i)).mdifferentiableOn (by simp)⟩
  let lift := fun w : E n =>
    mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) ((e i).symm : E n → M) z
      ((tangentSpaceCastModel 𝓘(ℝ,E n) z).symm w)
  have onto : Function.Surjective lift := (de.symm.mfderiv_bijective hz').surjective.comp
    (tangentSpaceCastModel 𝓘(ℝ,E n) z).symm.surjective
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  obtain ⟨w,hw⟩ := onto v
  have read (Q : M → E N) (hQ : MDifferentiableAt 𝓘(ℝ,E n) 𝓘(ℝ,E N) Q ((e i).symm z)) :
      fderiv ℝ (Q ∘ ((e i).symm : E n → M)) z w =
        mvfderiv 𝓘(ℝ,E n) Q ((e i).symm z) v := by
    rw [Convergence.Smoothing.fderiv_chart_repr_apply Q (e i) (he i) hz' hQ w]
    change mvfderiv 𝓘(ℝ,E n) Q ((e i).symm z) (lift w) = _
    rw [hw]
  have df := (hF ((e i).symm z)).mdifferentiableAt (by simp)
  have dg := (hG ((e i).symm z)).mdifferentiableAt (by simp)
  have metric : g.inner ((e i).symm z) v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have hs := upper ((e i).symm z) v
  rw [metric] at hs
  have boundF : ‖fderiv ℝ (F ∘ ((e i).symm : E n → M)) z w‖ ≤ 2 * ‖v‖ := by
    rw [read F df]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg v))).mp
    nlinarith [sq_nonneg ‖v‖]
  have boundW : ‖w‖ ≤ (2/a) * ‖v‖ := calc
    ‖w‖ ≤ (2 * ‖v‖) / a := (le_div_iff₀ ha).mpr (by
      simpa only [mul_comm ‖w‖ a] using (lower i z hz w).trans boundF)
    _ = (2/a) * ‖v‖ := by ring
  let diff := fderiv ℝ (G ∘ ((e i).symm : E n → M)) z -
    fderiv ℝ (F ∘ ((e i).symm : E n → M)) z
  have val : mvfderiv 𝓘(ℝ,E n) (G - F) ((e i).symm z) v = diff w := by
    simp only [diff, mvfderiv_sub dg df, ContinuousLinearMap.sub_apply, read G dg, read F df]
  rw [norm_tangentSpace_vectorSpace (v := mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) (G - F) ((e i).symm z) v)]
  change ‖mvfderiv 𝓘(ℝ,E n) (G - F) ((e i).symm z) v‖ ≤ _
  rw [val]
  calc
    ‖diff w‖ ≤ ‖diff‖ * ‖w‖ := diff.le_opNorm w
    _ ≤ (K*A) * ‖w‖ := mul_le_mul_of_nonneg_right (gap i z hz) (norm_nonneg _)
    _ ≤ (K*A) * ((2/a) * ‖v‖) := mul_le_mul_of_nonneg_left boundW (mul_nonneg hK hA)
    _ = (2/a * K * A) * ‖v‖ := by ring

end IntrinsicHistoryDerivative

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Topology
open scoped Bundle Manifold ContDiff NNReal

namespace CriticalEmbedding.Installation.FiniteInstallationFamily

/-- The H1 height pays one pair of margins for every horizontal H2 witness.
The two low increment prices fix the amplitude threshold before the initial
graph, columns and widths. Every actual prefix retains half of both margins. -/
theorem exists_uniform_finite_history_embedding
    {n m k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (hn : 7 ≤ n) (g : Reference.Draft.Metric n M) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hib : Function.Injective b)
    (hdb : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (δ : ℝ) (hδ : 0<δ) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distG := fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal
    ∃ cb > (0:ℝ), ∃ db > (0:ℝ), ∀ K₀ K₁ : ℝ, 0≤K₀ → 0≤K₁ →
    ∃ AEmb > (0:ℝ), ∀ (u : M → E (2*n-1)) (data : Recipe M m k)
      (cols : InitialColumns M (criticalDim n) m k) (r : Fin m → Scale)
      (slope : Fin m → ℝ) (rp : Scale) (up A : ℝ) (r₀ : Scale),
      0<A → A<AEmb → (r₀:ℝ)≤1 →
      let initial := initialCriticalGraph hn δ u b
      let actual := realize (n:=n) data cols initial r slope rp up
      (∀ j, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (actual j).F) →
      (∀ j x, ‖(actual j).F x-initial x‖ ≤ K₀*A*(r₀:ℝ)) →
      (∀ j x, ‖mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ((actual j).F-initial) x‖ ≤ K₁*A) →
      ∀ j, Reference.Draft.heightMargins (actual j).F distG (cb/2) (db/2) ∧
        IsClosedEmbedding (actual j).F := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distG
  obtain ⟨ch,dh,height⟩ := Reference.exists_heightMargins_of_injective_immersion g b
    (hb.of_le (by simp)) hib hdb
  let cb := δ*ch
  let db := δ*dh
  have cb_pos : 0 < cb := mul_pos hδ height.1
  have db_pos : 0 < db := mul_pos hδ height.2.1
  refine ⟨cb,cb_pos,db,db_pos,?_⟩
  intro K₀ K₁ hK₀ hK₁
  have val_den : 0<1+K₀ := by linarith only [hK₀]
  have der_den : 0<1+K₁ := by linarith only [hK₁]
  let AEmb := min ((cb/2)/(1+K₁)) ((db/4)/(1+K₀))
  have hEmb : 0 < AEmb := lt_min (div_pos (half_pos cb_pos) der_den)
    (div_pos (div_pos db_pos (by norm_num)) val_den)
  refine ⟨AEmb,hEmb,?_⟩
  intro u data cols r slope rp up A r₀ hA small width initial actual smooth value deriv
  have start_margin : Reference.Draft.heightMargins initial distG cb db :=
    initialCriticalGraph_heightMargins hn hδ u height
  have start_smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial := by
    simpa only [actual,realize_zero,start] using smooth 0
  have dmul := (lt_div_iff₀ der_den).mp (small.trans_le (min_le_left _ _))
  have vmul := (lt_div_iff₀ val_den).mp (small.trans_le (min_le_right _ _))
  have der_cap : K₁*A ≤ cb/2 := by nlinarith only [dmul,hA]
  have val_cap : K₀*A*(r₀:ℝ) ≤ db/4 := by
    calc
      _ ≤ K₀*A := mul_le_of_le_one_right (mul_nonneg hK₀ hA.le) width
      _ ≤ db/4 := by nlinarith only [vmul,hA]
  intro j
  let e := (actual j).F-initial
  have reg : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) 1 e :=
    ((smooth j).sub start_smooth).of_le (by simp)
  let c : ℝ≥0 := ⟨cb/2,(half_pos cb_pos).le⟩
  have hc : (c:ℝ)<cb := half_lt_self cb_pos
  have hd : 2*(db/4)<db := by linarith only [db_pos]
  have val (x : M) : ‖e x‖ ≤ db/4 := (value j x).trans val_cap
  have der (x : M) : ‖mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) e x‖ ≤ (c:ℝ) :=
    (deriv j x).trans der_cap
  have kept := Reference.heightMargins_add_of_mfderiv_bound g reg c hc hd val der start_margin
  have restore : (fun x => initial x+e x) = (actual j).F := by
    funext x
    change initial x+((actual j).F x-initial x) = (actual j).F x
    abel
  have paid : Reference.Draft.heightMargins (actual j).F distG (cb/2) (db/2) := by
    have hleft : cb-(c:ℝ)=cb/2 := by change cb-cb/2=cb/2; ring
    have hright : db-2*(db/4)=db/2 := by ring
    simpa only [restore,hleft,hright] using kept
  exact ⟨paid,(smooth j).continuous.isClosedEmbedding (Reference.injective_of_heightMargins paid)⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set Topology GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open PolarGap NativeAccelerationJets NativeTangentialLeakageJets PulseStageMetricBudget FiniteStageMetricBudget

/-- The graph selected for H2 remains embedded through every ordinary
installation and the final pulse. The amplitude cutoff is chosen from the
fixed height and the preterminal chart prices before the material recipe
and graph witness. -/
theorem exists_same_h2_prepaid_preterminal_embedding
    {n m k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M] {«ι» : Type*} [Finite «ι»]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (hdb : ∀x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f)
    (chart : «ι» → OpenPartialHomeomorph M (E n)) (he : ∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (KInit ΩInit : «ι» → Set (E n)) (hKInit : ∀ i, IsCompact (KInit i)) (hΩInit : ∀ i, IsOpen (ΩInit i))
    (hKΩInit : ∀ i, KInit i ⊆ ΩInit i) (hΩeInit : ∀ i, ΩInit i ⊆ (chart i).target)
    (R : ℝ) (hR : 1 ≤ R) :
    ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∃ refF : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ refF ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) refF x)) ∧
      (∀ x, ‖refF x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) refF x z -
        mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (1/12:ℝ)^2*g'.inner x z z) ∧
      ∀ «D» : ℝ, 0≤«D» →
      ∀ (φ : «ι» → Fin m → E n → ℝ) (ψ : «ι» → E n → ℝ)
        (domain : «ι» → ℕ → Set (E n)) (K : «ι» → Fin m → Set (E n)),
        (∀ l j, IsOpen (domain l j)) → (∀ l i, IsCompact (K l i)) →
        (∀ l i, K l i ⊆ domain l i.val) → (∀ l i, domain l (i.val+1) ⊆ K l i) →
        (∀ l, domain l 0 ⊆ KInit l) →
        (∀ l i, ContDiffOn ℝ ∞ (φ l i) (ΩInit l)) →
        (∀ l i x, x ∈ KInit l → ‖fderiv ℝ (φ l i) x‖ ≤ R) →
      ∀ (Kp patch : «ι» → Set (E n)), (∀ l, IsCompact (Kp l)) →
        (∀ l, Kp l ⊆ domain l m) → (∀ l, ContDiffOn ℝ ∞ (ψ l) (domain l m)) →
        (∀ l, IsOpen (patch l)) → (∀ l, patch l ⊆ Kp l) →
        (∀ x : M, ∃ l : «ι», ∃ z ∈ patch l, (chart l).symm z = x) →
      ∀ η τ : ℝ, 0<η → 0<τ → τ≤1 →
      ∃ A₀ > (0:ℝ), ∃ C₀ > (0:ℝ), ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ),
      ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
      ∀ (recipe : Recipe M m k) (v : Fin k → M → E (2*n-1))
        (hv : ∀ j x, recipe.weight j x ≠ 0 → v j x ∈ normalSpace (I:=𝓘(ℝ,E n)) refF x),
        (∀ j x, |recipe.weight j x| ≤ 1) →
        (∀ j x, recipe.weight j x ≠ 0 → inner ℝ (v j x) (v j x)=1) →
        (∀ i j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (fun x => recipe.weight j x • v j x)
          (((chart i).symm : E n → M) '' ΩInit i)) →
        (∀ i j, ContDiffOn ℝ ∞ ((recipe.inChart (chart i)).amplitude j) (ΩInit i)) →
        (∀ i j x, x ∈ KInit i → |(recipe.inChart (chart i)).amplitude j x| ≤ R) →
        (∀ i j, ContDiffOn ℝ ∞ ((recipe.inChart (chart i)).weight j) (ΩInit i)) →
        (∀ i, ContDiffOn ℝ ∞ (recipe.inChart (chart i)).pulseAmplitude (ΩInit i)) →
        (∀ i x, x ∈ KInit i → |(recipe.inChart (chart i)).pulseAmplitude x| ≤ R) →
        (∀ l, (recipe.inChart (chart l)).phase=φ l) →
        (∀ l, (recipe.inChart (chart l)).pulsePhase=ψ l) →
        (∀ l x, x∈patch l → ∑ j, recipe.weight j ((chart l).symm x) = 1) →
        ∀ (H : ℝ → Phase1.CovariantTwoTensorField n M) (A η₀ e₀ : ℝ),
        0<A → A<min A₀ (min 1 Amax) → 0<η₀ → 0<e₀ → e₀≤ε → «D»*A^2+η₀≤1/2 →
        Phase1.IsSmoothSymmetricTensor (H A) → (∀ x z, |H A x z z| ≤ «D»*A^2*g'.inner x z z) →
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
              (∀ x, ‖u x-f x‖ ≤ C₀*A) ∧
              (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x z -
                mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (C₀*A)^2*g'.inner x z z) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) refF x).starProjection‖ ≤ (1/2:ℝ),
              let initial : M → E (criticalDim n) := initialCriticalGraph hn δ u b
              let hs := (Reference.Phase1Check.reference_inventory n hn).1
              let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
              let hN := (congrArg ((2*n-1)+·) room).trans hs
              let door : ProjectionDoor (n:=n) refF u := fun x => (gap x).trans_lt (by norm_num)
              let bank : InitialColumns M (criticalDim n) m k :=
                actualHeightColumns hN recipe refF u (room.symm ▸ padHeight hr b) δ hi door v hv
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial ∧ IsEmbedding initial ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) initial x)) ∧
              (∀ x z w, originalResidual g initial x z w =
                g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
              (∀ x z, z ≠ 0 → 0 < originalResidual g initial x z z - H A x z z ∧
                originalResidual g initial x z z - H A x z z < η₀*g'.inner x z z) ∧
              bank.Valid (n:=n) recipe initial ∧
              (∀ x τ, PulseCompanion.energy τ (fun θ => pulseK recipe bank (start initial) (x,θ)) =
                referencePulseEnergy recipe refF v hv x τ) ∧
              ∃ radius > (0:ℝ), radius≤1 ∧ ∀ r₀ : Scale, (r₀:ℝ)≤radius →
              ∃ (r : Fin m → Scale) (s sTerm : Scale),
                (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
                (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
                (sTerm:ℝ)=(s:ℝ)*τ ∧
                (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
                  (r i:ℝ)≤previousWidth r₀ r i.val) ∧
                (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
                (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
                let L := A/(r₀:ℝ)
                let μ := L*(s:ℝ)
                let μTerm := L*(sTerm:ℝ)
                let actual : ℕ → State M (criticalDim n) :=
                  realize (n:=n) (N:=criticalDim n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                (∀ j : ℕ, IsClosedEmbedding (actual j).F) ∧
                (∀ j : ℕ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (actual j).F ∧
                  ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (actual j).F x)) ∧
                (∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F) ∧
                (∀ j, Carries (n:=n) initial (actual j)) ∧
                ∀ l : «ι»,
                let U := patch l
                let e := chart l
                let Ω := domain l
                let data := recipe.inChart e
                let cols := bank.inChart e
                let F := initial ∘ (e.symm : E n → M)
                let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
                let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) m
                let next := realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
                let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
                ((∀ j≤m, (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
                  (realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
                (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
                (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
                JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
                JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
                  (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
                  PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
                WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
                (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
                  fderiv ℝ next.F x∈FirstJetClass.firstJets
                    (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
                (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
                  WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
                  ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
                cap ≤ τ^2*η/((m:ℝ)+2) ∧
                JetBudget J s U U (fun x =>
                  nativeChartGramForm (fderiv ℝ ((realize (n:=n) recipe bank initial r
                    (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : E n → M)) x) -
                  nativeChartGramForm (fderiv ℝ F x) -
                  (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
                  μ^2 • PulseStageMetricBudget.debit
                    (fun q : E n × ℝ => pulseK recipe bank
                      (ordinaryPrefix (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) m)
                      (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
                  (η*μTerm^2) := by
  obtain ⟨B,hB,a,ha,refF,smoothRef,injRef,nearRef,derRef,initialPrices⟩ :=
    exists_same_h2_graph_initial_starts (k:=k) hn room J hδ b hb hbInj g g' hbase f hf hH2
      chart he KInit ΩInit hKInit hΩInit hKΩInit hΩeInit R hR
  obtain ⟨cb,hcb,db,hdb',height⟩ :=
    exists_uniform_finite_history_embedding (m:=m) (k:=k) hn g b hb hbInj hdb δ hδ
  refine ⟨B,hB,a,ha,refF,smoothRef,injRef,nearRef,derRef,?_⟩
  intro «D» hD φ ψ domain K hO hK hKO inside startInside hφ bφ Kp patch hKp hpK hψ
    hPatch hPatchK covers η τ hη hτ hτ₁
  obtain ⟨A₀,hA₀,C₀,hC₀,chooseGraph⟩ := initialPrices «D» hD
  have inInitial (l : «ι») : domain l 0 ⊆ ΩInit l := (startInside l).trans (hKΩInit l)
  have hR₀ : 0 ≤ max B R+1 := add_nonneg (hB.le.trans (le_max_left _ _)) zero_le_one
  obtain ⟨P,hP,C,hC,Amax,hAm,t,ht,ε,hε,run⟩ :=
    exists_prepaid_global_preterminal_installation (dv:=criticalDim n) (k:=k)
      J φ ψ chart he domain K hO hK hKO inside (fun l => (inInitial l).trans (hΩeInit l))
      (fun l i => (hφ l i).mono (inInitial l)) Kp hKp hpK hψ patch hPatch hPatchK covers
      B a (max B R+1) η τ ha hR₀ hη hτ hτ₁
  obtain ⟨price,positive,buyClose⟩ := exists_finite_history_c1_closeness (dv:=criticalDim n) (k:=k)
    φ ψ chart domain K hO hK hKO inside (fun l i => (hφ l i).mono (inInitial l))
    Kp hKp hpK hψ patch hPatch hPatchK covers B a (max B R+1) P ha hR₀ hP.le
  have intrinsicPrice : 0≤(2/a)*price := mul_nonneg (div_nonneg (by norm_num) ha.le) positive.le
  obtain ⟨AEmb,hEmb,keep⟩ := height price ((2/a)*price) positive.le intrinsicPrice
  refine ⟨A₀,hA₀,C₀,hC₀,P,hP,C,hC,min Amax AEmb,lt_min hAm hEmb,t,ht,ε,hε,?_⟩
  intro recipe v hv weightAbs unit weakReg ampReg ampBound weightReg pulseReg pulseBound
    phaseEq pulseEq partition H A η₀ e₀ hA small hη₀ he₀ eSmall half smoothH boundH
  have recipePhase (l : «ι») (j : Fin m) :
      ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).phase j) (ΩInit l) := by
    rw [phaseEq l]
    exact hφ l j
  have phaseBound (l : «ι») (j : Fin m) (x : E n) (hx : x∈KInit l) :
      ‖fderiv ℝ ((recipe.inChart (chart l)).phase j) x‖ ≤ R := by
    rw [phaseEq l]
    exact bφ l j x hx
  obtain ⟨u,hu,hi,«near»,der,gap,installed⟩ :=
    chooseGraph recipe v hv weightAbs unit weakReg ampReg recipePhase ampBound phaseBound
      weightReg pulseReg pulseBound H A η₀ e₀ hA (small.trans_le (min_le_left _ _))
      hη₀ he₀ half smoothH boundH
  refine ⟨u,hu,hi,«near»,der,gap,?_⟩
  intro initial hs hr hN door bank
  obtain ⟨smooth,embed,inj,residual,strict,valid,energy,radius,posRadius,unitRadius,start⟩ := installed
  refine ⟨smooth,embed,inj,residual,strict,valid,energy,radius,posRadius,unitRadius,?_⟩
  intro r₀ rSmall
  have cutoff : A<min 1 (min Amax AEmb) := small.trans_le (min_le_right _ _)
  have unitA : A≤1 := (cutoff.trans_le (min_le_left _ _)).le
  have lateA : A<min Amax AEmb := cutoff.trans_le (min_le_right _ _)
  have runSmall : A≤min 1 Amax := le_min unitA (lateA.trans_le (min_le_left _ _)).le
  have heightSmall : A<AEmb := lateA.trans_le (min_le_right _ _)
  obtain ⟨r,s,sTerm,ord,pulse,term,rel,steps,last,down,termDown,paid⟩ :=
    run A e₀ hA runSmall eSmall recipe phaseEq pulseEq bank initial valid r₀ (rSmall.trans unitRadius)
  refine ⟨r,s,sTerm,ord,pulse,term,rel,steps,last,down,termDown,?_⟩
  intro L μ μTerm actual
  have first (l : «ι») := start r₀ rSmall l (domain l 0) (hO l 0) (startInside l)
  have out := paid (fun l => ⟨(first l).1,(first l).2.1,(first l).2.2.1,(first l).2.2.2,partition l⟩)
  refine ⟨?_,out⟩
  have nested (l : «ι») (i j : ℕ) (hij : i≤j) (hj : j≤m) : domain l j⊆domain l i := by
    induction j with
    | zero =>
      have eq : i=0 := by omega
      subst i
      exact Subset.rfl
    | succ j ih =>
      by_cases eq : i=j+1
      · subst i; exact Subset.rfl
      · let d : Fin m := ⟨j,by omega⟩
        exact ((inside l d).trans (hKO l d)).trans (ih (by omega) (by omega))
  have sub (l : «ι») (i : ℕ) (hi : i≤m) : patch l⊆domain l i :=
    (hPatchK l).trans ((hpK l).trans (nested l i m hi le_rfl))
  have htarget (l : «ι») : patch l⊆(chart l).target :=
    (sub l 0 (Nat.zero_le m)).trans ((inInitial l).trans (hΩeInit l))
  have closeAt := buyClose J A e₀ hA unitA recipe phaseEq pulseEq bank initial r₀ r s
    (rSmall.trans unitRadius) (fun i => (steps i).2) down
  have close : ∀j, (∀x, ‖(actual j).F x-initial x‖≤price*A*(r₀:ℝ)) ∧
      ∀l z, z∈patch l → ‖fderiv ℝ ((actual j).F ∘ ((chart l).symm : E n→M)) z -
        fderiv ℝ (initial ∘ ((chart l).symm : E n→M)) z‖≤price*A := by
    apply closeAt
    intro l
    have loc := first l
    have chartPaid := (out.2.2.2 l).1
    refine ⟨fun i => ⟨(loc.1.amplitude i).1,
      fold_weighted (by unfold ordinaryGrade; omega) le_rfl Subset.rfl le_rfl (loc.1.amplitude i).2⟩,
      fun i => ⟨(loc.2.1 i).1,fold_weighted (by omega) le_rfl Subset.rfl le_rfl (loc.2.1 i).2⟩,
      loc.2.2.1,fold_weighted (by omega) le_rfl Subset.rfl le_rfl loc.2.2.2,
      chartPaid.2.2.1,?_⟩
    intro j hj
    by_cases early : j≤m
    · exact ((chartPaid.1 j early).map_eq).mono (sub l j early)
    · have eq : j=m+1 := by omega
      subst j
      exact chartPaid.2.1.map_eq
  have comp (x : M) (z : TangentSpace 𝓘(ℝ,E n) x) : g'.inner x z z≤g.inner x z z := by
    rw [hbase]
    apply sub_le_self
    apply mul_nonneg (sq_nonneg δ)
    simp only [inducedMetric_apply,innerₗ_apply_apply]
    exact real_inner_self_nonneg
  have halfResidual := NativeEllipticity.original_residual_half_bound_of_debit
    g g' initial (H A) («D»*A^2) η₀ half comp boundH strict
  have upper := initial_derivative_sq_of_half_residual g initial halfResidual
  have lower (l : «ι») (z : E n) (hz : z∈patch l) (w : E n) :
      a*‖w‖≤‖fderiv ℝ (initial∘((chart l).symm : E n→M)) z w‖ :=
    ((first l).1.first z (sub l 0 (Nat.zero_le m) hz)).2 w
  have retained := keep u recipe bank r (fun i => L*(r i:ℝ)) s μ A r₀ hA heightSmall
    (rSmall.trans unitRadius) (fun j => (out.1 j).1) (fun j => (close j).1)
    (fun j => intrinsic_increment_bound_of_initial_chart_lower g chart he patch htarget covers
      a price A ha positive.le hA.le initial (actual j).F (smooth.of_le (by simp))
      ((out.1 j).1.of_le (by simp)) lower upper (close j).2)
  exact fun j => (retained j).2

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

variable {n d m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The pulse energy in the initial four-part debit is smooth for the fixed
reference immersion. Only the weighted weak fields enter the smoothness data. -/
theorem referencePulseEnergy_contMDiff (data : Recipe M m k) (P : M → E d)
    (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I := 𝓘(ℝ,E n)) P x)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ P)
    (hiP : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) P x))
    (hw : ∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (data.weight i))
    (hweighted : ∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞
      (fun x => data.weight i x • v i x)) :
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞
      (fun x => referencePulseEnergy data P v hv x (2*Real.pi)) := by
  let b : M → E (m+1) := fun _ => 0
  have hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b := contMDiff_const
  have door : ProjectionDoor (n := n) P P := by
    intro x
    simp only [sub_self, norm_zero, zero_lt_one]
  let cols : InitialColumns M (d+(m+1)) m k :=
    actualHeightColumns rfl data P P b 0 hiP door v hv
  let F : M → E (d+(m+1)) := initialHeightGraph rfl 0 P b
  have hp : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (d+(m+1))) ∞ cols.spare :=
    (actualHeightColumns_vertical_contMDiff (rfl : d+(m+1)=d+(m+1))
      data P P b 0 hP hb hiP door v hv).2
  have hweak (i : Fin k) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (d+(m+1))) ∞
      (fun x => data.weight i x • cols.weak i x) :=
    contMDiffOn_univ.mp (actualHeightColumns_weighted_weak_contMDiffOn
      (rfl : d+(m+1)=d+(m+1)) data P P b 0 hP hiP hP hiP door v hv
      Set.univ i (hweighted i).contMDiffOn)
  let K : M × ℝ → E (d+(m+1)) := pulseK data cols (start F)
  have hK : ContMDiff (𝓘(ℝ,E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E (d+(m+1))) ∞ K :=
    PulseWindowGlobalBudget.acceleration_smooth cols.spare data.weight cols.weak hp hw hweak
  have same : (fun x => PulseCompanion.energy (2*Real.pi) (fun θ => K (x,θ))) =
      (fun x => referencePulseEnergy data P v hv x (2*Real.pi)) := by
    funext x
    exact actualHeightColumns_energy (rfl : d+(m+1)=d+(m+1)) data P P b 0
      hiP door v hv x (2*Real.pi)
  rw [← same]
  exact PulseEnergy.energy_contMDiff (2*Real.pi) (by positivity) K hK

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

/-- One ceiling for the acceleration and its angular energy, chosen from the
number of windows before the reference fibre, weak directions and weights. -/
theorem exists_uniform_pulse_energy_cap (k : ℕ) :
    ∃ H > (0 : ℝ), ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [CompleteSpace V] (p : V) (ω : Fin k → ℝ) (v : Fin k → V),
      inner ℝ p p = 1 → (∀ i, |ω i| ≤ 1) →
      (∀ i, ω i ≠ 0 → inner ℝ p (v i) = 0 ∧ inner ℝ (v i) (v i) = 1) →
      (∀ θ, ‖PulseWindowAcceleration.acceleration p ω v θ‖ ≤ H) ∧
      0 ≤ PulseCompanion.energy (2*Real.pi) (PulseWindowAcceleration.acceleration p ω v) ∧
      PulseCompanion.energy (2*Real.pi) (PulseWindowAcceleration.acceleration p ω v) ≤ H := by
  obtain ⟨_, _, B, hB, _, _, reserve⟩ := PulseWindowReserve.exists_uniform_reserves k
  let T : ℝ := 2*Real.pi
  have hT : 0 < T := mul_pos (by norm_num) Real.pi_pos
  refine ⟨max B ((T*B)^2), hB.trans_le (le_max_left _ _), ?_⟩
  intro V _ _ _ p ω v hp hω hv
  let K := PulseWindowAcceleration.acceleration p ω v
  have bound (θ : ℝ) : ‖K θ‖ ≤ B := (reserve V p ω v hp hω hv θ).2.1
  have primitive (θ : ℝ) : ‖PulsePrimitive.periodicPrimitive T K θ‖ ≤ T*B := by
    rw [PulsePrimitive.periodicPrimitive_eq_integral T hT.ne' K θ, norm_smul,
      Real.norm_of_nonneg hT.le]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    have integrand (x : ℝ) (hx : x ∈ Set.uIoc (0 : ℝ) 1) : ‖x • K (T*x+θ)‖ ≤ B := by
      rw [Set.uIoc_of_le zero_le_one] at hx
      rw [norm_smul, Real.norm_of_nonneg hx.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans (bound _)
    simpa only [sub_zero, abs_one, mul_one] using
      (intervalIntegral.norm_integral_le_of_norm_le_const integrand)
  have hE := PulseCompanion.energy_nonneg T K
  have energyBound : ‖PulseCompanion.energy T K‖ ≤ (T*B)^2 := by
    change ‖∫ x in (0 : ℝ)..1, PulseCompanion.speedSquare T K (T*x)‖ ≤ (T*B)^2
    have point (x : ℝ) (_hx : x ∈ Set.uIoc (0 : ℝ) 1) :
        ‖PulseCompanion.speedSquare T K (T*x)‖ ≤ (T*B)^2 := by
      change ‖‖PulsePrimitive.periodicPrimitive T K (T*x)‖^2‖ ≤ (T*B)^2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (primitive _) 2
    simpa only [sub_zero, abs_one, mul_one] using
      (intervalIntegral.norm_integral_le_of_norm_le_const point)
  rw [Real.norm_of_nonneg hE] at energyBound
  exact ⟨fun θ => (bound θ).trans (le_max_left _ _), hE,
    energyBound.trans (le_max_right _ _)⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

/-- The reference energy cap is chosen before the reference immersion and
the weighted weak fields. The spare and all active directions are tested
in the same reference fibre as the energy. -/
theorem exists_reference_pulse_energy_cap (k : ℕ) :
    ∃ H > (0 : ℝ), ∀ {n d m : ℕ} {M : Type*} [TopologicalSpace M]
      [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
      (data : Recipe M m k) (P : M → E d) (v : Fin k → M → E d)
      (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x),
      (∀ i x, |data.weight i x| ≤ 1) →
      (∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x) = 1) →
      ∀ x, 0 ≤ referencePulseEnergy data P v hv x (2*Real.pi) ∧
        referencePulseEnergy data P v hv x (2*Real.pi) ≤ H := by
  obtain ⟨H,hH,cap⟩ := exists_uniform_pulse_energy_cap k
  refine ⟨H,hH,?_⟩
  intro n d m M _ _ _ data P v hv hw hu x
  let S := normalSpace (I:=𝓘(ℝ,E n)) P x
  letI : CompleteSpace S := FiniteDimensional.complete ℝ S
  let b := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  let p : WithLp 2 (E (m+1) × S) := WithLp.toLp 2 (b (Fin.last m),0)
  let w (i : Fin k) : WithLp 2 (E (m+1) × S) :=
    WithLp.toLp 2 (0,activeWeak data P v hv i x)
  have hp : inner ℝ p p = 1 := by
    rw [WithLp.prod_inner_apply]
    change inner ℝ (b (Fin.last m)) (b (Fin.last m)) + inner ℝ (0 : S) 0 = 1
    rw [inner_zero_left,add_zero]
    exact b.inner_eq_one (Fin.last m)
  have frame (i : Fin k) (hi : data.weight i x ≠ 0) :
      inner ℝ p (w i) = 0 ∧ inner ℝ (w i) (w i) = 1 := by
    constructor
    · rw [WithLp.prod_inner_apply]
      change inner ℝ (b (Fin.last m)) 0 + inner ℝ (0 : S) (activeWeak data P v hv i x) = 0
      rw [inner_zero_right,inner_zero_left,add_zero]
    · rw [WithLp.prod_inner_apply]
      change inner ℝ (0 : E (m+1)) 0 + inner ℝ (activeWeak data P v hv i x)
        (activeWeak data P v hv i x) = 1
      rw [inner_zero_left,zero_add]
      change inner ℝ (activeWeak data P v hv i x : E d) (activeWeak data P v hv i x : E d) = 1
      simpa only [activeWeak,dite_eq_left hi] using hu i x hi
  exact (cap _ p (fun i => data.weight i x) w hp (fun i => hw i x) frame).2

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set Topology GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

/-- One horizontal reference and its H2 approximation theorem serve all later
finite chart menus and all material value bounds. A single cutoff radius
initializes the chosen graph and its columns on the entire menu. -/
theorem exists_reference_first_h2_graph_initial_starts.{uM, uMenu}
    {n m k : ℕ} {M : Type uM} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) :
    ∃ P : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ P ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) P x)) ∧
      (∀ x, ‖P x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) P x z -
        mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (1/12:ℝ)^2*g'.inner x z z) ∧
      ∀ («ι» : Type uMenu) [Finite «ι»] (e : «ι» → OpenPartialHomeomorph M (E n)),
      (∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) →
      ∀ (K Ω : «ι» → Set (E n)), (∀ i, IsCompact (K i)) → (∀ i, IsOpen (Ω i)) →
      (∀ i, K i ⊆ Ω i) → (∀ i, Ω i ⊆ (e i).target) →
      ∀ R : ℝ, 1 ≤ R → ∃ B > (0:ℝ), ∃ a > (0:ℝ),
      ∀ «D» : ℝ, 0 ≤ «D» → ∃ A₀ > (0:ℝ), ∃ C > (0:ℝ),
      ∀ (data : Recipe M m k) (v : Fin k → M → E (2*n-1))
        (hv : ∀ j x, data.weight j x ≠ 0 → v j x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x),
        (∀ j x, |data.weight j x| ≤ 1) →
        (∀ j x, data.weight j x ≠ 0 → inner ℝ (v j x) (v j x)=1) →
        (∀ i j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (fun x => data.weight j x • v j x)
          (((e i).symm : E n → M) '' Ω i)) →
        (∀ i j, ContDiffOn ℝ ∞ ((data.inChart (e i)).amplitude j) (Ω i)) →
        (∀ i j, ContDiffOn ℝ ∞ ((data.inChart (e i)).phase j) (Ω i)) →
        (∀ i j x, x ∈ K i → |(data.inChart (e i)).amplitude j x| ≤ R) →
        (∀ i j x, x ∈ K i → ‖fderiv ℝ ((data.inChart (e i)).phase j) x‖ ≤ R) →
        (∀ i j, ContDiffOn ℝ ∞ ((data.inChart (e i)).weight j) (Ω i)) →
        (∀ i, ContDiffOn ℝ ∞ (data.inChart (e i)).pulseAmplitude (Ω i)) →
        (∀ i x, x ∈ K i → |(data.inChart (e i)).pulseAmplitude x| ≤ R) →
          ∀ (H : ℝ → Phase1.CovariantTwoTensorField n M) (A η ε : ℝ),
          0 < A → A < A₀ → 0 < η → 0 < ε → «D»*A^2+η ≤ 1/2 →
          Phase1.IsSmoothSymmetricTensor (H A) →
          (∀ x z, |H A x z z| ≤ «D»*A^2*g'.inner x z z) →
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
              (∀ x, ‖u x-f x‖ ≤ C*A) ∧
              (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x z -
                mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (C*A)^2*g'.inner x z z) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) P x).starProjection‖ ≤ (1/2:ℝ),
              let F := initialCriticalGraph hn δ u b
              let hs := (Reference.Phase1Check.reference_inventory n hn).1
              let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
              let hN := (congrArg ((2*n-1)+·) room).trans hs
              let door : ProjectionDoor (n:=n) P u := fun x => (gap x).trans_lt (by norm_num)
              let cols := actualHeightColumns hN data P u (room.symm ▸ padHeight hr b) δ hi door v hv
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧ IsEmbedding F ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) ∧
              (∀ x z w, originalResidual g F x z w =
                g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
              (∀ x z, z ≠ 0 → 0 < originalResidual g F x z z - H A x z z ∧
                originalResidual g F x z z - H A x z z < η*g'.inner x z z) ∧
              cols.Valid (n:=n) data F ∧
              (∀ x τ, PulseCompanion.energy τ (fun θ => pulseK data cols (start F) (x,θ)) =
                referencePulseEnergy data P v hv x τ) ∧
              ∃ t > (0:ℝ), t ≤ 1 ∧ ∀ r : Scale, (r:ℝ) ≤ t → ∀ i (O : Set (E n)),
                IsOpen O → O ⊆ K i →
                  OrdinaryStart J (data.inChart (e i)) (cols.inChart (e i))
                    (fun j x => data.weight j ((e i).symm x) • cols.weak j ((e i).symm x))
                    (F ∘ (e i).symm) O r (A/(r:ℝ)) B a (max B R+1) ε ∧
                  (∀ j, ContDiffOn ℝ ∞ ((data.inChart (e i)).weight j) O ∧
                    WeightedJetBound (J+3) r O ((data.inChart (e i)).weight j) (max B R+1)) ∧
                  ContDiffOn ℝ ∞ (data.inChart (e i)).pulseAmplitude O ∧
                    WeightedJetBound (J+3) r O (data.inChart (e i)).pulseAmplitude (max B R+1) := by
  classical
  obtain ⟨P,hP,iP,pClose,pDer,h2⟩ :=
    Stress.exists_referenceHorizontal_and_initialCriticalGraph_with_normal_gap hn hδ b hb hbInj g g' hbase f hf hH2
  refine ⟨P,hP,iP,pClose,pDer,?_⟩
  intro «ι» finiteMenu e he K Ω hK hΩ hKΩ hΩe R hR
  obtain ⟨B,hB,a,ha,first⟩ :=
    exists_initial_ordinary_starts (m:=m) (k:=k) J g e he K Ω hK hΩ hKΩ hΩe R hR
  refine ⟨B,hB,a,ha,?_⟩
  intro «D» hD
  obtain ⟨A₀,C,hA₀,hC,late⟩ := h2 «D» hD
  refine ⟨A₀,hA₀,C,hC,?_⟩
  intro data v hv hw hv₁ wreg areg preg aval pval swreg sbreg sbval
  intro H A η ε hA hsmall hη hε half hsmooth hvalue
  have lt1 : «D»*A^2 < 1 := by linarith only [half,hη]
  obtain ⟨u,hu,hi,«near»,der,gap,hF,emb,inj,res,err⟩ :=
    late H A hA hsmall lt1 hsmooth hvalue η hη
  obtain ⟨valid,energy⟩ := criticalGraph_columns_from_gap hn room data P u b δ hu hb hi gap v hv hw hv₁
  refine ⟨u,hu,hi,«near»,der,gap,?_⟩
  intro F hs hr hN door cols
  have comp (x : M) (z : TangentSpace 𝓘(ℝ,E n) x) : g'.inner x z z ≤ g.inner x z z := by
    rw [hbase]
    apply sub_le_self
    apply mul_nonneg (sq_nonneg δ)
    simp only [inducedMetric_apply,innerₗ_apply_apply]
    exact real_inner_self_nonneg
  let b' : M → E (m+1) := room.symm ▸ padHeight hr b
  have padded : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E ((n-2)*(n-1)/2)) ∞ (padHeight hr b) := by
    unfold padHeight
    exact ContinuousLinearMap.contMDiff _ |>.comp hb
  have recast {x y : ℕ} (idn : x=y) (h : M → E y)
      (reg : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E y) ∞ h) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E x) ∞ (idn.symm ▸ h) := by subst y; exact reg
  have vert := actualHeightColumns_vertical_contMDiff hN data P u b' δ hu (recast room _ padded)
    hi door v hv
  have weak (i : «ι») (j : Fin k) : ContDiffOn ℝ ∞
      (fun x => data.weight j ((e i).symm x) • cols.weak j ((e i).symm x)) (Ω i) := by
    let S := ((e i).symm : E n → M) '' Ω i
    have reg := actualHeightColumns_weighted_weak_contMDiffOn hN data P u b' δ hP iP hu hi
      door v hv S j (wreg i j)
    have ec := (contMDiffOn_symm_of_mem_maximalAtlas (he i)).mono (hΩe i)
    exact contMDiffOn_iff_contDiffOn.mp (reg.comp ec (fun x hx => ⟨x,hx,rfl⟩))
  obtain ⟨t₀,ht₀,_,ordinary⟩ := first g' (H A) («D»*A^2) η A ε hA hε half comp hvalue F data cols
    hF inj err valid vert.1 vert.2 weak areg preg aval pval
  obtain ⟨t,ht,ht₀',ht₁,pulse⟩ := initial_pulse_scalar_width J B R hR t₀ ht₀ data F cols
    valid e K Ω hK hΩ hKΩ swreg sbreg sbval
  exact ⟨hF,emb,inj,res,err,valid,energy,t,ht,ht₁,fun r hr i O ho hOK =>
    ⟨ordinary r (hr.trans ht₀') i O ho hOK,pulse r hr i O hOK⟩⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set Topology GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open PolarGap NativeAccelerationJets NativeTangentialLeakageJets PulseStageMetricBudget FiniteStageMetricBudget

/-- The reference and all preterminal prices precede the tolerance and terminal ratio. -/
private theorem reference_preterminal_early_prices.{uM, uMenu}
    {n m k : ℕ} {M : Type uM} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (hdb : ∀x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) :
    ∃ refF : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ refF ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) refF x)) ∧
      (∀ x, ‖refF x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) refF x z -
        mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (1/12:ℝ)^2*g'.inner x z z) ∧
      ∀ («ι» : Type uMenu) [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (E n)),
      (∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) →
      ∀ (KInit ΩInit : «ι» → Set (E n)), (∀ i, IsCompact (KInit i)) → (∀ i, IsOpen (ΩInit i)) →
      (∀ i, KInit i ⊆ ΩInit i) → (∀ i, ΩInit i ⊆ (chart i).target) →
      ∀ R : ℝ, 1 ≤ R → ∃ B > (0:ℝ), ∃ a > (0:ℝ),
      ∀ (φ : «ι» → Fin m → E n → ℝ) (ψ : «ι» → E n → ℝ)
        (domain : «ι» → ℕ → Set (E n)) (K : «ι» → Fin m → Set (E n)),
        (∀ l j, IsOpen (domain l j)) → (∀ l i, IsCompact (K l i)) →
        (∀ l i, K l i ⊆ domain l i.val) → (∀ l i, domain l (i.val+1) ⊆ K l i) →
        (∀ l, domain l 0 ⊆ KInit l) →
        (∀ l i, ContDiffOn ℝ ∞ (φ l i) (ΩInit l)) →
        (∀ l i x, x ∈ KInit l → ‖fderiv ℝ (φ l i) x‖ ≤ R) →
      ∀ (Kp patch : «ι» → Set (E n)), (∀ l, IsCompact (Kp l)) →
        (∀ l, Kp l ⊆ domain l m) → (∀ l, ContDiffOn ℝ ∞ (ψ l) (domain l m)) →
        (∀ l, IsOpen (patch l)) → (∀ l, patch l ⊆ Kp l) →
        (∀ x : M, ∃ l : «ι», ∃ z ∈ patch l, (chart l).symm z = x) →
      ∀ «D» : ℝ, 0≤«D» →
      ∃ A₀ > (0:ℝ), ∃ C₀ > (0:ℝ), ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ),
      ∀ η τ : ℝ, 0<η → 0<τ → τ≤1 →
      ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
      ∀ (recipe : Recipe M m k) (v : Fin k → M → E (2*n-1))
        (hv : ∀ j x, recipe.weight j x ≠ 0 → v j x ∈ normalSpace (I:=𝓘(ℝ,E n)) refF x),
        (∀ j x, |recipe.weight j x| ≤ 1) →
        (∀ j x, recipe.weight j x ≠ 0 → inner ℝ (v j x) (v j x)=1) →
        (∀ i j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (fun x => recipe.weight j x • v j x)
          (((chart i).symm : E n → M) '' ΩInit i)) →
        (∀ i j, ContDiffOn ℝ ∞ ((recipe.inChart (chart i)).amplitude j) (ΩInit i)) →
        (∀ i j x, x ∈ KInit i → |(recipe.inChart (chart i)).amplitude j x| ≤ R) →
        (∀ i j, ContDiffOn ℝ ∞ ((recipe.inChart (chart i)).weight j) (ΩInit i)) →
        (∀ i, ContDiffOn ℝ ∞ (recipe.inChart (chart i)).pulseAmplitude (ΩInit i)) →
        (∀ i x, x ∈ KInit i → |(recipe.inChart (chart i)).pulseAmplitude x| ≤ R) →
        (∀ l, (recipe.inChart (chart l)).phase=φ l) →
        (∀ l, (recipe.inChart (chart l)).pulsePhase=ψ l) →
        (∀ l x, x∈patch l → ∑ j, recipe.weight j ((chart l).symm x) = 1) →
        ∀ (H : ℝ → Phase1.CovariantTwoTensorField n M) (A η₀ e₀ : ℝ),
        0<A → A<min A₀ (min 1 Amax) → 0<η₀ → 0<e₀ → e₀≤ε → «D»*A^2+η₀≤1/2 →
        Phase1.IsSmoothSymmetricTensor (H A) → (∀ x z, |H A x z z| ≤ «D»*A^2*g'.inner x z z) →
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
              (∀ x, ‖u x-f x‖ ≤ C₀*A) ∧
              (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x z -
                mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (C₀*A)^2*g'.inner x z z) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) refF x).starProjection‖ ≤ (1/2:ℝ),
              let initial : M → E (criticalDim n) := initialCriticalGraph hn δ u b
              let hs := (Reference.Phase1Check.reference_inventory n hn).1
              let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
              let hN := (congrArg ((2*n-1)+·) room).trans hs
              let door : ProjectionDoor (n:=n) refF u := fun x => (gap x).trans_lt (by norm_num)
              let bank : InitialColumns M (criticalDim n) m k :=
                actualHeightColumns hN recipe refF u (room.symm ▸ padHeight hr b) δ hi door v hv
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial ∧ IsEmbedding initial ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) initial x)) ∧
              (∀ x z w, originalResidual g initial x z w =
                g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
              (∀ x z, z ≠ 0 → 0 < originalResidual g initial x z z - H A x z z ∧
                originalResidual g initial x z z - H A x z z < η₀*g'.inner x z z) ∧
              bank.Valid (n:=n) recipe initial ∧
              (∀ x τ, PulseCompanion.energy τ (fun θ => pulseK recipe bank (start initial) (x,θ)) =
                referencePulseEnergy recipe refF v hv x τ) ∧
              ∃ radius > (0:ℝ), radius≤1 ∧ ∀ r₀ : Scale, (r₀:ℝ)≤radius →
              ∃ (r : Fin m → Scale) (s sTerm : Scale),
                (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
                (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
                (sTerm:ℝ)=(s:ℝ)*τ ∧
                (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
                  (r i:ℝ)≤previousWidth r₀ r i.val) ∧
                (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
                (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
                let L := A/(r₀:ℝ)
                let μ := L*(s:ℝ)
                let μTerm := L*(sTerm:ℝ)
                let actual : ℕ → State M (criticalDim n) :=
                  realize (n:=n) (N:=criticalDim n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                (∀ j : ℕ, IsClosedEmbedding (actual j).F) ∧
                (∀ j : ℕ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (actual j).F ∧
                  ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (actual j).F x)) ∧
                (∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F) ∧
                (∀ j, Carries (n:=n) initial (actual j)) ∧
                ∀ l : «ι»,
                let U := patch l
                let e := chart l
                let Ω := domain l
                let data := recipe.inChart e
                let cols := bank.inChart e
                let F := initial ∘ (e.symm : E n → M)
                let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
                let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) m
                let next := realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
                let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
                ((∀ j≤m, (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
                  (realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
                (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
                (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
                JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
                JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
                  (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
                  PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
                WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
                (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
                  fderiv ℝ next.F x∈FirstJetClass.firstJets
                    (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
                (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
                  WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
                  ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
                cap ≤ τ^2*η/((m:ℝ)+2) ∧
                JetBudget J s U U (fun x =>
                  nativeChartGramForm (fderiv ℝ ((realize (n:=n) recipe bank initial r
                    (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : E n → M)) x) -
                  nativeChartGramForm (fderiv ℝ F x) -
                  (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
                  μ^2 • PulseStageMetricBudget.debit
                    (fun q : E n × ℝ => pulseK recipe bank
                      (ordinaryPrefix (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) m)
                      (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
                  (η*μTerm^2) := by
  obtain ⟨refF,smoothRef,injRef,nearRef,derRef,menuPrices⟩ :=
    exists_reference_first_h2_graph_initial_starts.{uM, uMenu} (k:=k)
      hn room J hδ b hb hbInj g g' hbase f hf hH2
  obtain ⟨cb,hcb,db,hdb',height⟩ :=
    exists_uniform_finite_history_embedding (m:=m) (k:=k) hn g b hb hbInj hdb δ hδ
  refine ⟨refF,smoothRef,injRef,nearRef,derRef,?_⟩
  intro «ι» finiteMenu chart he KInit ΩInit hKInit hΩInit hKΩInit hΩeInit R hR
  obtain ⟨B,hB,a,ha,initialPrices⟩ :=
    menuPrices «ι» chart he KInit ΩInit hKInit hΩInit hKΩInit hΩeInit R hR
  refine ⟨B,hB,a,ha,?_⟩
  intro φ ψ domain K hO hK hKO inside startInside hφ bφ Kp patch hKp hpK hψ
    hPatch hPatchK covers «D» hD
  obtain ⟨A₀,hA₀,C₀,hC₀,chooseGraph⟩ := initialPrices «D» hD
  have inInitial (l : «ι») : domain l 0 ⊆ ΩInit l := (startInside l).trans (hKΩInit l)
  have hR₀ : 0 ≤ max B R+1 := add_nonneg (hB.le.trans (le_max_left _ _)) zero_le_one
  obtain ⟨P,hP,C,hC,Amax,hAm,buy⟩ :=
    covered_history_early_prices (dv:=criticalDim n) (k:=k)
      J φ ψ chart he domain K hO hK hKO inside (fun l => (inInitial l).trans (hΩeInit l))
      (fun l i => (hφ l i).mono (inInitial l)) Kp hKp hpK hψ patch hPatch hPatchK covers
      B a (max B R+1) ha hR₀
  obtain ⟨price,positive,buyClose⟩ := exists_finite_history_c1_closeness (dv:=criticalDim n) (k:=k)
    φ ψ chart domain K hO hK hKO inside (fun l i => (hφ l i).mono (inInitial l))
    Kp hKp hpK hψ patch hPatch hPatchK covers B a (max B R+1) P ha hR₀ hP.le
  have intrinsicPrice : 0≤(2/a)*price := mul_nonneg (div_nonneg (by norm_num) ha.le) positive.le
  obtain ⟨AEmb,hEmb,keep⟩ := height price ((2/a)*price) positive.le intrinsicPrice
  refine ⟨A₀,hA₀,C₀,hC₀,P,hP,C,hC,min Amax AEmb,lt_min hAm hEmb,?_⟩
  intro η τ hη hτ hτ₁
  obtain ⟨t,ht,ε,hε,run⟩ := buy η τ hη hτ hτ₁
  refine ⟨t,ht,ε,hε,?_⟩
  intro recipe v hv weightAbs unit weakReg ampReg ampBound weightReg pulseReg pulseBound
    phaseEq pulseEq partition H A η₀ e₀ hA small hη₀ he₀ eSmall half smoothH boundH
  have recipePhase (l : «ι») (j : Fin m) :
      ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).phase j) (ΩInit l) := by
    rw [phaseEq l]
    exact hφ l j
  have phaseBound (l : «ι») (j : Fin m) (x : E n) (hx : x∈KInit l) :
      ‖fderiv ℝ ((recipe.inChart (chart l)).phase j) x‖ ≤ R := by
    rw [phaseEq l]
    exact bφ l j x hx
  obtain ⟨u,hu,hi,«near»,der,gap,installed⟩ :=
    chooseGraph recipe v hv weightAbs unit weakReg ampReg recipePhase ampBound phaseBound
      weightReg pulseReg pulseBound H A η₀ e₀ hA (small.trans_le (min_le_left _ _))
      hη₀ he₀ half smoothH boundH
  refine ⟨u,hu,hi,«near»,der,gap,?_⟩
  intro initial hs hr hN door bank
  obtain ⟨smooth,embed,inj,residual,strict,valid,energy,radius,posRadius,unitRadius,start⟩ := installed
  refine ⟨smooth,embed,inj,residual,strict,valid,energy,radius,posRadius,unitRadius,?_⟩
  intro r₀ rSmall
  have cutoff : A<min 1 (min Amax AEmb) := small.trans_le (min_le_right _ _)
  have unitA : A≤1 := (cutoff.trans_le (min_le_left _ _)).le
  have lateA : A<min Amax AEmb := cutoff.trans_le (min_le_right _ _)
  have runSmall : A≤min 1 Amax := le_min unitA (lateA.trans_le (min_le_left _ _)).le
  have heightSmall : A<AEmb := lateA.trans_le (min_le_right _ _)
  obtain ⟨r,s,sTerm,ord,pulse,term,rel,steps,last,down,termDown,paid⟩ :=
    run A e₀ hA runSmall eSmall recipe phaseEq pulseEq bank initial valid r₀ (rSmall.trans unitRadius)
  refine ⟨r,s,sTerm,ord,pulse,term,rel,steps,last,down,termDown,?_⟩
  intro L μ μTerm actual
  have first (l : «ι») := start r₀ rSmall l (domain l 0) (hO l 0) (startInside l)
  have out := paid (fun l => ⟨(first l).1,(first l).2.1,(first l).2.2.1,(first l).2.2.2,partition l⟩)
  refine ⟨?_,out⟩
  have nested (l : «ι») (i j : ℕ) (hij : i≤j) (hj : j≤m) : domain l j⊆domain l i := by
    induction j with
    | zero =>
      have eq : i=0 := by omega
      subst i
      exact Subset.rfl
    | succ j ih =>
      by_cases eq : i=j+1
      · subst i; exact Subset.rfl
      · let d : Fin m := ⟨j,by omega⟩
        exact ((inside l d).trans (hKO l d)).trans (ih (by omega) (by omega))
  have sub (l : «ι») (i : ℕ) (hi : i≤m) : patch l⊆domain l i :=
    (hPatchK l).trans ((hpK l).trans (nested l i m hi le_rfl))
  have htarget (l : «ι») : patch l⊆(chart l).target :=
    (sub l 0 (Nat.zero_le m)).trans ((inInitial l).trans (hΩeInit l))
  have closeAt := buyClose J A e₀ hA unitA recipe phaseEq pulseEq bank initial r₀ r s
    (rSmall.trans unitRadius) (fun i => (steps i).2) down
  have close : ∀j, (∀x, ‖(actual j).F x-initial x‖≤price*A*(r₀:ℝ)) ∧
      ∀l z, z∈patch l → ‖fderiv ℝ ((actual j).F ∘ ((chart l).symm : E n→M)) z -
        fderiv ℝ (initial ∘ ((chart l).symm : E n→M)) z‖≤price*A := by
    apply closeAt
    intro l
    have loc := first l
    have chartPaid := (out.2.2.2 l).1
    refine ⟨fun i => ⟨(loc.1.amplitude i).1,
      fold_weighted (by unfold ordinaryGrade; omega) le_rfl Subset.rfl le_rfl (loc.1.amplitude i).2⟩,
      fun i => ⟨(loc.2.1 i).1,fold_weighted (by omega) le_rfl Subset.rfl le_rfl (loc.2.1 i).2⟩,
      loc.2.2.1,fold_weighted (by omega) le_rfl Subset.rfl le_rfl loc.2.2.2,
      chartPaid.2.2.1,?_⟩
    intro j hj
    by_cases early : j≤m
    · exact ((chartPaid.1 j early).map_eq).mono (sub l j early)
    · have eq : j=m+1 := by omega
      subst j
      exact chartPaid.2.1.map_eq
  have comp (x : M) (z : TangentSpace 𝓘(ℝ,E n) x) : g'.inner x z z≤g.inner x z z := by
    rw [hbase]
    apply sub_le_self
    apply mul_nonneg (sq_nonneg δ)
    simp only [inducedMetric_apply,innerₗ_apply_apply]
    exact real_inner_self_nonneg
  have halfResidual := NativeEllipticity.original_residual_half_bound_of_debit
    g g' initial (H A) («D»*A^2) η₀ half comp boundH strict
  have upper := initial_derivative_sq_of_half_residual g initial halfResidual
  have lower (l : «ι») (z : E n) (hz : z∈patch l) (w : E n) :
      a*‖w‖≤‖fderiv ℝ (initial∘((chart l).symm : E n→M)) z w‖ :=
    ((first l).1.first z (sub l 0 (Nat.zero_le m) hz)).2 w
  have retained := keep u recipe bank r (fun i => L*(r i:ℝ)) s μ A r₀ hA heightSmall
    (rSmall.trans unitRadius) (fun j => (out.1 j).1) (fun j => (close j).1)
    (fun j => intrinsic_increment_bound_of_initial_chart_lower g chart he patch htarget covers
      a price A ha positive.le hA.le initial (actual j).F (smooth.of_le (by simp))
      ((out.1 j).1.of_le (by simp)) lower upper (close j).2)
  exact fun j => (retained j).2

/-- Choose the horizontal reference before the chart menu, the material
bound and the H2 debit bound. Its single H2 graph realizes every
preterminal stage, including the final pulse, as a closed embedding. -/
theorem exists_reference_first_h2_prepaid_preterminal_embedding.{uM, uMenu}
    {n m k : ℕ} {M : Type uM} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (hdb : ∀x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) :
    ∃ refF : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ refF ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) refF x)) ∧
      (∀ x, ‖refF x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) refF x z -
        mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (1/12:ℝ)^2*g'.inner x z z) ∧
      ∀ («ι» : Type uMenu) [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (E n)),
      (∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) →
      ∀ (KInit ΩInit : «ι» → Set (E n)), (∀ i, IsCompact (KInit i)) → (∀ i, IsOpen (ΩInit i)) →
      (∀ i, KInit i ⊆ ΩInit i) → (∀ i, ΩInit i ⊆ (chart i).target) →
      ∀ R : ℝ, 1 ≤ R → ∃ B > (0:ℝ), ∃ a > (0:ℝ),
      ∀ (φ : «ι» → Fin m → E n → ℝ) (ψ : «ι» → E n → ℝ)
        (domain : «ι» → ℕ → Set (E n)) (K : «ι» → Fin m → Set (E n)),
        (∀ l j, IsOpen (domain l j)) → (∀ l i, IsCompact (K l i)) →
        (∀ l i, K l i ⊆ domain l i.val) → (∀ l i, domain l (i.val+1) ⊆ K l i) →
        (∀ l, domain l 0 ⊆ KInit l) →
        (∀ l i, ContDiffOn ℝ ∞ (φ l i) (ΩInit l)) →
        (∀ l i x, x ∈ KInit l → ‖fderiv ℝ (φ l i) x‖ ≤ R) →
      ∀ (Kp patch : «ι» → Set (E n)), (∀ l, IsCompact (Kp l)) →
        (∀ l, Kp l ⊆ domain l m) → (∀ l, ContDiffOn ℝ ∞ (ψ l) (domain l m)) →
        (∀ l, IsOpen (patch l)) → (∀ l, patch l ⊆ Kp l) →
        (∀ x : M, ∃ l : «ι», ∃ z ∈ patch l, (chart l).symm z = x) →
      ∀ «D» : ℝ, 0≤«D» → ∀ η τ : ℝ, 0<η → 0<τ → τ≤1 →
      ∃ A₀ > (0:ℝ), ∃ C₀ > (0:ℝ), ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Amax > (0:ℝ),
      ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
      ∀ (recipe : Recipe M m k) (v : Fin k → M → E (2*n-1))
        (hv : ∀ j x, recipe.weight j x ≠ 0 → v j x ∈ normalSpace (I:=𝓘(ℝ,E n)) refF x),
        (∀ j x, |recipe.weight j x| ≤ 1) →
        (∀ j x, recipe.weight j x ≠ 0 → inner ℝ (v j x) (v j x)=1) →
        (∀ i j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (fun x => recipe.weight j x • v j x)
          (((chart i).symm : E n → M) '' ΩInit i)) →
        (∀ i j, ContDiffOn ℝ ∞ ((recipe.inChart (chart i)).amplitude j) (ΩInit i)) →
        (∀ i j x, x ∈ KInit i → |(recipe.inChart (chart i)).amplitude j x| ≤ R) →
        (∀ i j, ContDiffOn ℝ ∞ ((recipe.inChart (chart i)).weight j) (ΩInit i)) →
        (∀ i, ContDiffOn ℝ ∞ (recipe.inChart (chart i)).pulseAmplitude (ΩInit i)) →
        (∀ i x, x ∈ KInit i → |(recipe.inChart (chart i)).pulseAmplitude x| ≤ R) →
        (∀ l, (recipe.inChart (chart l)).phase=φ l) →
        (∀ l, (recipe.inChart (chart l)).pulsePhase=ψ l) →
        (∀ l x, x∈patch l → ∑ j, recipe.weight j ((chart l).symm x) = 1) →
        ∀ (H : ℝ → Phase1.CovariantTwoTensorField n M) (A η₀ e₀ : ℝ),
        0<A → A<min A₀ (min 1 Amax) → 0<η₀ → 0<e₀ → e₀≤ε → «D»*A^2+η₀≤1/2 →
        Phase1.IsSmoothSymmetricTensor (H A) → (∀ x z, |H A x z z| ≤ «D»*A^2*g'.inner x z z) →
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
              (∀ x, ‖u x-f x‖ ≤ C₀*A) ∧
              (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x z -
                mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (C₀*A)^2*g'.inner x z z) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) refF x).starProjection‖ ≤ (1/2:ℝ),
              let initial : M → E (criticalDim n) := initialCriticalGraph hn δ u b
              let hs := (Reference.Phase1Check.reference_inventory n hn).1
              let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
              let hN := (congrArg ((2*n-1)+·) room).trans hs
              let door : ProjectionDoor (n:=n) refF u := fun x => (gap x).trans_lt (by norm_num)
              let bank : InitialColumns M (criticalDim n) m k :=
                actualHeightColumns hN recipe refF u (room.symm ▸ padHeight hr b) δ hi door v hv
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial ∧ IsEmbedding initial ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) initial x)) ∧
              (∀ x z w, originalResidual g initial x z w =
                g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
              (∀ x z, z ≠ 0 → 0 < originalResidual g initial x z z - H A x z z ∧
                originalResidual g initial x z z - H A x z z < η₀*g'.inner x z z) ∧
              bank.Valid (n:=n) recipe initial ∧
              (∀ x τ, PulseCompanion.energy τ (fun θ => pulseK recipe bank (start initial) (x,θ)) =
                referencePulseEnergy recipe refF v hv x τ) ∧
              ∃ radius > (0:ℝ), radius≤1 ∧ ∀ r₀ : Scale, (r₀:ℝ)≤radius →
              ∃ (r : Fin m → Scale) (s sTerm : Scale),
                (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
                (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
                (sTerm:ℝ)=(s:ℝ)*τ ∧
                (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
                  (r i:ℝ)≤previousWidth r₀ r i.val) ∧
                (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
                (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
                let L := A/(r₀:ℝ)
                let μ := L*(s:ℝ)
                let μTerm := L*(sTerm:ℝ)
                let actual : ℕ → State M (criticalDim n) :=
                  realize (n:=n) (N:=criticalDim n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                (∀ j : ℕ, IsClosedEmbedding (actual j).F) ∧
                (∀ j : ℕ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (actual j).F ∧
                  ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (actual j).F x)) ∧
                (∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F) ∧
                (∀ j, Carries (n:=n) initial (actual j)) ∧
                ∀ l : «ι»,
                let U := patch l
                let e := chart l
                let Ω := domain l
                let data := recipe.inChart e
                let cols := bank.inChart e
                let F := initial ∘ (e.symm : E n → M)
                let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
                let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) m
                let next := realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
                let cap := C*(accumulated r₀ r L e₀ m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
                ((∀ j≤m, (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
                  (realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
                (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
                (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a e₀ P) ∧
                JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
                JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
                  (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
                  PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
                WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
                (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
                  fderiv ℝ next.F x∈FirstJetClass.firstJets
                    (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
                (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
                  WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
                  ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
                cap ≤ τ^2*η/((m:ℝ)+2) ∧
                JetBudget J s U U (fun x =>
                  nativeChartGramForm (fderiv ℝ ((realize (n:=n) recipe bank initial r
                    (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : E n → M)) x) -
                  nativeChartGramForm (fderiv ℝ F x) -
                  (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
                  μ^2 • PulseStageMetricBudget.debit
                    (fun q : E n × ℝ => pulseK recipe bank
                      (ordinaryPrefix (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) m)
                      (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
                  (η*μTerm^2) := by
  obtain ⟨refF,hF,hi,«near»,der,menu⟩ := reference_preterminal_early_prices.{uM,uMenu}
    (k:=k) hn room J hδ b hb hbInj hdb g g' hbase f hf hH2
  refine ⟨refF,hF,hi,«near»,der,?_⟩
  intro «ι» finiteMenu chart he KInit ΩInit hKInit hΩInit hKΩInit htarget R hR
  obtain ⟨B,hB,a,ha,install⟩ := menu «ι» chart he KInit ΩInit hKInit hΩInit hKΩInit htarget R hR
  refine ⟨B,hB,a,ha,?_⟩
  intro φ ψ domain K hO hK hKO inside startInside hφ bφ Kp patch hKp hpK hψ hPatch hPatchK covers «D» hD η τ hη hτ hτ₁
  obtain ⟨A₀,hA₀,C₀,hC₀,P,hP,C,hC,Amax,hAm,buy⟩ :=
    install φ ψ domain K hO hK hKO inside startInside hφ bφ Kp patch hKp hpK hψ hPatch hPatchK covers «D» hD
  exact ⟨A₀,hA₀,C₀,hC₀,P,hP,C,hC,Amax,hAm,buy η τ hη hτ hτ₁⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open SlowDebit

private theorem debit_abs_add {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) :
    |a+b| ≤ c+d :=
  (abs_add_le a b).trans (add_le_add ha hb)

private theorem debit_abs_sum {«ι» : Type*} (s : Finset «ι») {f g : «ι» → ℝ}
    (h : ∀ i ∈ s, |f i| ≤ g i) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, g i :=
  (Finset.abs_sum_le_sum_abs f s).trans (Finset.sum_le_sum h)

private theorem debit_atom_bound (r w e z W B : ℝ)
    (hr : |r| ≤ 1) (hw : |w| ≤ W) (he : |e| ≤ B) (hW : 0 ≤ W) (hB : 0 ≤ B) :
    |r^2 * w^2 * e * (z*z)| ≤ W^2 * B * (z*z) := by
  have hr₂ : r^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg r) zero_le_one).2 hr
  have hw₂ : w^2 ≤ W^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg w) hW).2 hw
  have hcoef : r^2*w^2 ≤ W^2 := by
    simpa only [one_mul] using mul_le_mul hr₂ hw₂ (sq_nonneg w) zero_le_one
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r),
    abs_of_nonneg (sq_nonneg w), abs_of_nonneg (mul_self_nonneg z)]
  have henergy : r^2 * w^2 * |e| ≤ W^2 * B :=
    (mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg r) (sq_nonneg w))).trans
      (mul_le_mul_of_nonneg_right hcoef hB)
  exact mul_le_mul_of_nonneg_right henergy (mul_self_nonneg z)

private theorem debit_master_bound (r a sites code z : ℝ) (hr : |r| ≤ 1) :
    |(r^2*a^2/2)*sites^2*code^2*(z*z)| ≤ (a^2/2)*sites^2*code^2*(z*z) := by
  have hr₂ : r^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg r) zero_le_one).2 hr
  let cost := (a^2/2)*sites^2*code^2*(z*z)
  have hcost : 0 ≤ cost := by
    dsimp only [cost]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg a) (by norm_num))
      (sq_nonneg sites)) (sq_nonneg code)) (mul_self_nonneg z)
  have eq : (r^2*a^2/2)*sites^2*code^2*(z*z) = r^2*cost := by dsimp only [cost]; ring
  rw [eq, abs_of_nonneg (mul_nonneg (sq_nonneg r) hcost)]
  exact (mul_le_mul_of_nonneg_right hr₂ hcost).trans_eq (one_mul cost)

variable {n : ℕ} {M Ord Res Ax Mode Site : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M]

/-- A single relative price for the fixed phase and terminal inventory precedes
the choices of the bounded ordinary and pulse fields and all three scale ratios.
The conclusion concerns the four-part family with precisely those later fields. -/
theorem exists_bounded_four_part_debit
    («D» : FourPartData Ord Res Ax Mode Site M) (g : Reference.Draft.Metric n M)
    (hD : «D».Smooth (n := n)) (R Ecap : ℝ) (hR : 0 ≤ R) (hEcap : 0 ≤ Ecap) :
    ∃ Dmax > (0 : ℝ), ∀ (weight : Ord → M → ℝ) (pulseAmp pulseE : M → ℝ)
      (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
      (∀ i ∈ «D».ordinary, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (weight i)) →
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ pulseAmp →
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ pulseE →
      (∀ i ∈ «D».ordinary, ∀ x, |weight i x| ≤ R) →
      (∀ x, |pulseAmp x| ≤ R) → (∀ x, |pulseE x| ≤ Ecap) →
      (∀ i ∈ «D».ordinary, |rOrd i| ≤ 1) → |rPulse| ≤ 1 → |rTerm| ≤ 1 →
      let data : FourPartData Ord Res Ax Mode Site M := { «D» with
        ordinaryWeight := weight
        pulseAmplitude := pulseAmp
        pulseEnergy := pulseE
        ordinaryRatio := rOrd
        pulseRatio := rPulse
        terminalRatio := rTerm }
      ∀ A : ℝ, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (data.family (n := n) A) ∧
        ∀ x v, |data.family A x v v| ≤ Dmax*A^2*g.inner x v v := by
  classical
  let seed : FourPartData Ord Res Ax Mode Site M := { «D» with
    ordinaryWeight := fun _ _ => R
    pulseAmplitude := fun _ => R
    pulseEnergy := fun _ => Ecap
    ordinaryRatio := fun _ => 1
    pulseRatio := 1
    terminalRatio := 1
    residualEnergy := fun j x => 1+(«D».residualEnergy j x)^2 }
  have hs : seed.Smooth (n := n) := by
    refine ⟨fun _ _ => contMDiff_const, hD.ordinaryPhase, contMDiff_const, contMDiff_const,
      hD.pulsePhase, hD.residualMask, ?_, hD.residualPhase, hD.cutoff, hD.primaryU, hD.primaryV⟩
    intro j hj
    exact contMDiff_const.add ((hD.residualEnergy j hj).pow 2)
  obtain ⟨Dmax,hpos,pay⟩ := seed.amplitude_family g hs
  refine ⟨Dmax,hpos,?_⟩
  intro weight pulseAmp pulseE rOrd rPulse rTerm sw sa se hw ha he hr hp ht data A
  have hdata : data.Smooth (n := n) :=
    ⟨sw,hD.ordinaryPhase,sa,se,hD.pulsePhase,hD.residualMask,hD.residualEnergy,
      hD.residualPhase,hD.cutoff,hD.primaryU,hD.primaryV⟩
  obtain ⟨_,_,actualFamily⟩ := data.amplitude_family g hdata
  refine ⟨(actualFamily A).1, ?_⟩
  intro x v
  let slope (f : M → ℝ) : ℝ := mvfderiv 𝓘(ℝ,E n) f x v
  have compare : |data.family A x v v| ≤ seed.family A x v v := by
    rw [data.family_apply, seed.family_apply, abs_mul, abs_of_nonneg (sq_nonneg A)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)
    apply debit_abs_add
    · apply debit_abs_add
      · apply debit_abs_add
        · apply debit_abs_sum «D».ordinary
          intro i hi
          have b := debit_atom_bound (rOrd i) (weight i x) 1 (slope («D».ordinaryPhase i))
            R 1 (hr i hi) (hw i hi x) (by norm_num) hR zero_le_one
          simpa only [data,seed,slope,mul_one,one_pow,one_mul] using b
        · have b := debit_atom_bound rPulse (pulseAmp x) (pulseE x) (slope «D».pulsePhase)
            R Ecap hp (ha x) (he x) hR hEcap
          simpa only [data,seed,slope,one_pow,one_mul] using b
      · apply debit_abs_sum «D».residual
        intro j _
        let e := «D».residualEnergy j x
        have hval : |e| ≤ 1+e^2 := by
          nlinarith only [sq_nonneg (|e| - 1), sq_abs e, abs_nonneg e]
        have b := debit_atom_bound rTerm («D».residualMask j x) e (slope («D».residualPhase j))
          (|«D».residualMask j x|) (1+e^2) ht le_rfl hval (abs_nonneg _) (by positivity)
        simpa only [data,seed,slope,e,sq_abs,one_pow,one_mul] using b
    · apply debit_abs_sum «D».axes
      intro i _
      apply debit_abs_sum («D».modes ×ˢ (Finset.univ : Finset (Fin 3)))
      intro lb _
      have b := debit_master_bound rTerm «D».masterAmplitude («D».siteSum i x) («D».code i lb.1)
        (slope («D».masterPhase lb.1 lb.2)) ht
      have dataPhase : data.masterPhase lb.1 lb.2 = «D».masterPhase lb.1 lb.2 := rfl
      have seedPhase : seed.masterPhase lb.1 lb.2 = «D».masterPhase lb.1 lb.2 := rfl
      simp only [dataPhase,seedPhase]
      simpa only [data,seed,slope,FourPartData.siteSum,one_pow,one_mul] using b
  exact compare.trans ((le_abs_self _).trans ((pay A).2 x v))

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section

open Set GlobalEmbedding.Paper
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Installation.FiniteInstallationFamily

/-- A common material bound for the H2 chart menu, using the reciprocal
ordinary weights and the unit pulse amplitude of the fitted installation.
The ordinary phases are fixed before this bound. The switch functions and
the remaining fields of the recipe may be supplied afterwards. -/
theorem exists_fitted_recipe_material_price
    {n m k : ℕ} {M : Type*} {«ι» : Type*} [TopologicalSpace M] [Finite «ι»]
    (chart : «ι» → OpenPartialHomeomorph M (E n)) (K Ω : «ι» → Set (E n))
    (hK : ∀ l, IsCompact (K l)) (hΩ : ∀ l, IsOpen (Ω l)) (hKΩ : ∀ l, K l ⊆ Ω l)
    (φ : «ι» → Fin m → E n → ℝ) (hφ : ∀ l i, ContDiffOn ℝ ∞ (φ l i) (Ω l))
    (C : ℝ) (hC : 1 ≤ C) :
    ∃ R : ℝ, 1 ≤ R ∧ C ≤ R ∧ (∀ l i z, z ∈ K l → ‖fderiv ℝ (φ l i) z‖ ≤ R) ∧
      ∀ (recipe : Recipe M m k) (ell : Fin m → M → ℝ),
        (∀ i x, ell i x ∈ Icc (0 : ℝ) 1) →
        (∀ i x, recipe.amplitude i x = (1 - ell i x + ell i x / C)⁻¹) →
        (∀ x, recipe.pulseAmplitude x = 1) →
        (∀ i x, recipe.amplitude i x ∈ Icc 1 C) ∧
        (∀ l i z, z ∈ K l → |(recipe.inChart (chart l)).amplitude i z| ≤ R) ∧
        (∀ l z, z ∈ K l → |(recipe.inChart (chart l)).pulseAmplitude z| ≤ R) := by
  classical
  letI := Fintype.ofFinite «ι»
  have prices (l : «ι») (i : Fin m) :=
    GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
      (hK l) (hΩ l) (hKΩ l) (φ l i) (hφ l i)
  choose c hc bound using prices
  let cost (l : «ι») := ∑ i : Fin m, c l i 1
  have nonneg (l : «ι») : 0 ≤ cost l := Finset.sum_nonneg (fun i _ => hc l i 1)
  let R := max C (∑ l : «ι», cost l)
  have hCR : C ≤ R := le_max_left _ _
  refine ⟨R,hC.trans hCR,hCR,?_,?_⟩
  · intro l i z hz
    have row : c l i 1 ≤ cost l :=
      Finset.single_le_sum (fun j _ => hc l j 1) (Finset.mem_univ i)
    have bank : cost l ≤ ∑ p : «ι», cost p :=
      Finset.single_le_sum (fun p _ => nonneg p) (Finset.mem_univ l)
    have der : ‖fderiv ℝ (φ l i) z‖ ≤ c l i 1 := by
      simpa only [norm_iteratedFDeriv_one] using bound l i 1 z hz
    exact der.trans (row.trans (bank.trans (le_max_right _ _)))
  · intro recipe ell hell fit pulse
    have hC₀ : 0 < C := zero_lt_one.trans_le hC
    have fitted (i : Fin m) (x : M) : recipe.amplitude i x ∈ Icc 1 C := by
      let u := ell i x
      have hu : u ∈ Icc (0 : ℝ) 1 := hell i x
      have hfrac : u / C ≤ u := (div_le_iff₀ hC₀).mpr
        (by nlinarith only [mul_nonneg hu.1 (sub_nonneg.mpr hC)])
      have prod : (1 - u + u / C) * C = 1 + (1-u)*(C-1) := by
        rw [add_mul,div_mul_cancel₀ _ hC₀.ne']
        ring
      have hprod : 1 ≤ (1 - u + u / C) * C := by
        rw [prod]
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hC))
      have hlo : 0 < 1 - u + u / C := lt_of_lt_of_le (div_pos one_pos hC₀)
        ((div_le_iff₀ hC₀).mpr hprod)
      rw [fit]
      exact ⟨(one_le_inv₀ hlo).mpr (by linarith only [hfrac]),
        (inv_le_iff_one_le_mul₀' hlo).mpr hprod⟩
    refine ⟨fitted,?_,?_⟩
    · intro l i z _
      change |recipe.amplitude i ((chart l).symm z)| ≤ R
      have h := fitted i ((chart l).symm z)
      rw [abs_of_nonneg (zero_le_one.trans h.1)]
      exact h.2.trans hCR
    · intro l z _
      change |recipe.pulseAmplitude ((chart l).symm z)| ≤ R
      rw [pulse,abs_one]
      exact hC.trans hCR

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff BigOperators InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open SlowDebit FiniteStageMetricBudget

variable {n m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

private theorem history_prefix_and_pulse_value {N : ℕ} (recipe : Recipe M m k)
    (bank : InitialColumns M N m k) (F : M → E N) (r : Fin m → Scale)
    (μ : Fin m → ℝ) (s : Scale) (up A : ℝ) (t : Fin (m+1) → ℝ) (energy : M → ℝ)
    (scaled : ∀ i, μ i = A*prefixRatio t i.castSucc)
    (scaledLast : up = A*prefixRatio t (Fin.last m))
    (valid : bank.Valid (n:=n) recipe F)
    (doors : ∀ j ≤ m, ProjectionDoor (n:=n)
      (historyMap (n:=n) recipe bank F r μ s up j) (historyMap (n:=n) recipe bank F r μ s up (j+1)))
    (initial : ∀ x, PulseCompanion.energy (2*Real.pi)
      (fun θ => pulseK recipe bank (start F) (x,θ)) = energy x)
    (x : M) (z w : TangentSpace 𝓘(ℝ,E n) x) :
    let phase := fun (φ : M → ℝ) => mvfderiv 𝓘(ℝ,E n) φ x z * mvfderiv 𝓘(ℝ,E n) φ x w
    (∑ j ∈ Finset.range (m+1), historyDebit (n:=n) recipe bank F r μ s up j x z w) =
      A^2 * ((∑ i : Fin m, (prefixRatio t i.castSucc)^2 * (recipe.amplitude i x)^2 *
        phase (recipe.phase i)) + (prefixRatio t (Fin.last m))^2 *
        (recipe.pulseAmplitude x)^2 * energy x * phase recipe.pulsePhase) := by
  classical
  intro phase
  let row (j : ℕ) := historyDebit (n:=n) recipe bank F r μ s up j x z w
  let coeff (i : Fin m) := (prefixRatio t i.castSucc)^2 * (recipe.amplitude i x)^2 *
    phase (recipe.phase i)
  have ord (i : Fin m) : row i.val = A^2 * coeff i := by
    dsimp only [row]
    rw [(history_ordinary (n:=n) recipe bank F r μ s up i).2.2]
    change ((μ i)^2 * (recipe.amplitude i x)^2) * phase (recipe.phase i) = _
    rw [scaled i]
    dsimp only [coeff]
    ring
  have last : row m = A^2 * ((prefixRatio t (Fin.last m))^2 *
      (recipe.pulseAmplitude x)^2 * energy x * phase recipe.pulsePhase) := by
    dsimp only [row]
    rw [historyPulseDebit_from_initial recipe bank F r μ s up valid doors]
    change (up^2 * ((recipe.pulseAmplitude x)^2 * PulseCompanion.energy (2*Real.pi)
      (fun θ => pulseK recipe bank (start F) (x,θ)))) * phase recipe.pulsePhase = _
    rw [scaledLast, initial x]
    ring
  have separate : (∑ j ∈ Finset.range m, row j) = A^2 * ∑ i : Fin m, coeff i := by
    rw [← Fin.sum_univ_eq_sum_range row m, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => ord i)
  change (∑ j ∈ Finset.range (m+1), row j) = _
  rw [Finset.sum_range_succ, separate, last]
  exact (mul_add _ _ _).symm

variable {Reg Res Ax Mode Site : Type*} {W : M → Type*} [Fintype Reg]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [CompactSpace M]

/-- The H2 tensor is priced before the installation ratios and the reference weak fields.
After H2, subtracting the actual ordinary prefix and its pulse leaves the two zero
characters of the same terminal Fourier table on both original tangent slots. -/
theorem exists_installed_four_part_debit
    (k : ℕ) (T : TerminalFourierData Reg Res Mode M W)
    («D» : FourPartData (Fin m) Res Ax Mode Site M) (g : Reference.Draft.Metric n M)
    (full : «D».ordinary=Finset.univ) (sep : T.RowSeparation «D»)
    (hs : (T.install «D»).Smooth (n:=n)) (R : ℝ) (hR : 0 ≤ R) :
    ∃ Dmax > (0:ℝ), ∀ (t : Fin (m+1) → ℝ) (τ : ℝ),
    (∀ i, 0<t i ∧ t i≤1) → 0<τ → τ≤1 →
    ∀ {d : ℕ} (recipe : Recipe M m k) (P : M → E d) (v : Fin k → M → E d)
      (hv : ∀ i x, recipe.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x),
    recipe.phase=«D».ordinaryPhase → recipe.pulsePhase=«D».pulsePhase →
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ P →
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) P x)) →
    (∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (recipe.weight i)) →
    (∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ (fun x => recipe.weight i x • v i x)) →
    (∀ i x, |recipe.weight i x| ≤ 1) → (∀ i x, recipe.weight i x ≠ 0 → inner ℝ (v i x) (v i x)=1) →
    (∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (recipe.amplitude i)) →
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ recipe.pulseAmplitude →
    (∀ i x, |recipe.amplitude i x| ≤ R) → (∀ x, |recipe.pulseAmplitude x| ≤ R) →
    let energy := fun x => referencePulseEnergy recipe P v hv x (2*Real.pi)
    let data : FourPartData (Fin m) Res Ax Mode Site M := { «D» with
      ordinaryWeight := recipe.amplitude
      pulseAmplitude := recipe.pulseAmplitude
      pulseEnergy := energy
      ordinaryRatio := fun i => prefixRatio t i.castSucc
      pulseRatio := prefixRatio t (Fin.last m)
      terminalRatio := totalRatio τ t }
    ∀ A : ℝ, Phase1.IsSmoothSymmetricTensor ((T.install data).family (n:=n) A) ∧
      (∀ x z, |(T.install data).family A x z z| ≤ Dmax*A^2*g.inner x z z) ∧
      ∀ (r₀ : Scale) (r : Fin m → Scale) (s sTerm : Scale),
        (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) →
        (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) → (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t →
        let L := A/(r₀:ℝ)
        let μ := fun i => L*(r i:ℝ)
        let up := L*(s:ℝ)
        (∀ i, μ i=A*data.ordinaryRatio i) ∧ up=A*data.pulseRatio ∧
          L*(sTerm:ℝ)=A*data.terminalRatio ∧
          ∀ {N : ℕ} (bank : InitialColumns M N m k) (F : M → E N),
            bank.Valid (n:=n) recipe F →
            (∀ j ≤ m, ProjectionDoor (n:=n) (historyMap (n:=n) recipe bank F r μ s up j)
              (historyMap (n:=n) recipe bank F r μ s up (j+1))) →
            (∀ x, PulseCompanion.energy (2*Real.pi) (fun θ => pulseK recipe bank (start F) (x,θ)) =
              energy x) →
            ∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
              (T.install data).family A x z w -
                (∑ j ∈ Finset.range (m+1), historyDebit (n:=n) recipe bank F r μ s up j x z w) =
                formalTrigMean (T.residualGram data A x z w) +
                  ∑ axis ∈ data.axes, formalTrigMean (T.masterGram data A axis x z w) := by
  classical
  obtain ⟨Ecap,hE,cap⟩ := exists_reference_pulse_energy_cap k
  obtain ⟨Dmax,hprice,buy⟩ := exists_bounded_four_part_debit (T.install «D») g hs R Ecap hR hE.le
  refine ⟨Dmax,hprice,?_⟩
  intro t τ ht hτ hτ₁ d recipe P v hv hφ hψ hP hiP hw hwv hweights hu hamp hpa ha hpa₀ energy data A
  have pref (i : Fin (m+1)) : |prefixRatio t i| ≤ 1 := by
    unfold prefixRatio
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (ht j).1.le)]
    exact Finset.prod_le_one₀ (fun j _ => (ht j).1.le) (fun j _ => (ht j).2)
  have tot : |totalRatio τ t| ≤ 1 := by
    unfold totalRatio
    rw [abs_of_nonneg (mul_nonneg hτ.le (Finset.prod_nonneg fun j _ => (ht j).1.le))]
    exact (mul_le_of_le_one_right hτ.le
      (Finset.prod_le_one₀ (fun j _ => (ht j).1.le) (fun j _ => (ht j).2))).trans hτ₁
  have energyBound (x : M) : |energy x| ≤ Ecap := by
    obtain ⟨hn,hb⟩ := cap recipe P v hv hweights hu x
    rw [abs_of_nonneg hn]
    exact hb
  have budget := buy recipe.amplitude recipe.pulseAmplitude energy
    (fun i => prefixRatio t i.castSucc) (prefixRatio t (Fin.last m)) (totalRatio τ t)
    (fun i _ => hamp i) hpa (referencePulseEnergy_contMDiff recipe P v hv hP hiP hw hwv)
    (fun i _ x => ha i x) hpa₀ energyBound (fun i _ => pref i.castSucc) (pref (Fin.last m)) tot A
  refine ⟨budget.1,budget.2,?_⟩
  intro r₀ r s sTerm hr hp hterm L μ up
  have convertWidth (w q : ℝ) (hq : w=(r₀:ℝ)*q) : L*w = A*q := by
    change (A/(r₀:ℝ))*w = A*q
    rw [hq, ← mul_assoc, div_mul_cancel₀ _ r₀.property.ne']
  have sc (i : Fin m) : μ i = A*prefixRatio t i.castSucc := convertWidth _ _ (hr i)
  have sp : up = A*prefixRatio t (Fin.last m) := convertWidth _ _ hp
  refine ⟨sc,sp,convertWidth _ _ hterm,?_⟩
  intro N bank F valid doors initial x z w
  have payment := history_prefix_and_pulse_value recipe bank F r μ s up A t energy
    sc sp valid doors initial x z w
  have sep' : T.RowSeparation data := ⟨sep.master,sep.masterOpp,sep.residual,sep.residualOpp⟩
  rw [T.family_apply_eq_meanValue data sep' A x z w, payment]
  simp only [TerminalFourierData.meanValue,data,full,← hφ,← hψ]
  ring

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

private theorem h2_terminal_relative_initial_error («D» θ total A : ℝ) (m : ℕ)
    (hD : 0 ≤ «D») (hθ : 0 < θ) (ht : 0 < total) (hA : 0 < A) (hA₁ : A ≤ 1)
    (hsmall : A ≤ (4*(«D»+1))⁻¹) :
    let μ := A*total
    let η₀ := min (1/4 : ℝ) (θ*μ^2/((m:ℝ)+2))
    0 < η₀ ∧ η₀ ≤ 1/4 ∧ «D»*A^2+η₀ ≤ 1/2 ∧
      η₀/μ^2 ≤ θ/((m:ℝ)+2) ∧ η₀ ≤ θ*μ^2/((m:ℝ)+2) := by
  intro μ η₀
  have hden : 0 < 4*(«D»+1) := by linarith only [hD]
  have small : A*(4*(«D»+1)) ≤ 1 :=
    (le_div_iff₀ hden).mp (by simpa only [one_div] using hsmall)
  have square : A^2 ≤ A := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hA₁ hA.le
  have debit : «D»*A^2 ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left square hD).trans (by nlinarith only [small,hA.le])
  have hμ : 0 < μ := mul_pos hA ht
  have hμ₂ : 0 < μ^2 := sq_pos_of_pos hμ
  have stages : 0 < (m:ℝ)+2 := by positivity
  have quarter : η₀ ≤ 1/4 := min_le_left _ _
  have terminal : η₀ ≤ θ*μ^2/((m:ℝ)+2) := min_le_right _ _
  refine ⟨lt_min (by norm_num) (div_pos (mul_pos hθ hμ₂) stages), quarter,
    by linarith only [debit,quarter], ?_, terminal⟩
  apply (div_le_iff₀ hμ₂).2
  calc
    η₀ ≤ θ*μ^2/((m:ℝ)+2) := terminal
    _ = θ/((m:ℝ)+2)*μ^2 := by ring

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set Topology GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open SlowDebit PolarGap NativeAccelerationJets NativeTangentialLeakageJets PulseStageMetricBudget FiniteStageMetricBudget

/-- One Fourier debit and one pair of preterminal prices apply to every tolerance and terminal ratio. -/
private theorem actual_debit_preterminal_early_prices.{uM, uMenu, uFiber, uReg, uRes, uAx, uMode, uSite}
    {n m k : ℕ} {M : Type uM} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (hdb : ∀x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) :
    ∃ refF : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ refF ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) refF x)) ∧
      (∀ x, ‖refF x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) refF x z -
        mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (1/12:ℝ)^2*g'.inner x z z) ∧
      ∀ («ι» : Type uMenu) [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (E n)),
      (∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) →
      ∀ (KInit ΩInit : «ι» → Set (E n)), (∀ i, IsCompact (KInit i)) → (∀ i, IsOpen (ΩInit i)) →
      (∀ i, KInit i ⊆ ΩInit i) → (∀ i, ΩInit i ⊆ (chart i).target) →
      ∀ (Reg : Type uReg) (Res : Type uRes) (Ax : Type uAx) (Mode : Type uMode) (Site : Type uSite)
        [Fintype Reg] (W : M → Type uFiber) [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
        (T : TerminalFourierData Reg Res Mode M W) («D» : FourPartData (Fin m) Res Ax Mode Site M),
        «D».ordinary = Finset.univ → T.RowSeparation «D» → (T.install «D»).Smooth (n:=n) →
      let φ := fun l i => «D».ordinaryPhase i ∘ ((chart l).symm : E n → M)
      let ψ := fun l => «D».pulsePhase ∘ ((chart l).symm : E n → M)
      ∀ (domain : «ι» → ℕ → Set (E n)) (K : «ι» → Fin m → Set (E n)),
        (∀ l j, IsOpen (domain l j)) → (∀ l i, IsCompact (K l i)) →
        (∀ l i, K l i ⊆ domain l i.val) → (∀ l i, domain l (i.val+1) ⊆ K l i) →
        (∀ l, domain l 0 ⊆ KInit l) → (∀ l i, ContDiffOn ℝ ∞ (φ l i) (ΩInit l)) →
      ∀ (Kp patch : «ι» → Set (E n)), (∀ l, IsCompact (Kp l)) →
        (∀ l, Kp l ⊆ domain l m) → (∀ l, ContDiffOn ℝ ∞ (ψ l) (domain l m)) →
        (∀ l, IsOpen (patch l)) → (∀ l, patch l ⊆ Kp l) →
        (∀ x : M, ∃ l : «ι», ∃ z ∈ patch l, (chart l).symm z = x) →
      ∀ strength : ℝ, 1 ≤ strength →
      ∃ R : ℝ, 1 ≤ R ∧ strength ≤ R ∧ ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∃ Dmax > (0:ℝ),
      ∃ C₀ > (0:ℝ), ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ α > (0:ℝ),
      ∀ η τ : ℝ, 0<η → 0<τ → τ≤1 →
      ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
      ∀ (recipe : Recipe M m k) (ell : Fin m → M → ℝ) (v : Fin k → M → E (2*n-1))
        (hv : ∀ j x, recipe.weight j x ≠ 0 → v j x ∈ normalSpace (I:=𝓘(ℝ,E n)) refF x),
        recipe.phase = «D».ordinaryPhase → recipe.pulsePhase = «D».pulsePhase →
        (∀ i x, ell i x ∈ Icc (0 : ℝ) 1) →
        (∀ i x, recipe.amplitude i x = (1-ell i x+ell i x/strength)⁻¹) →
        (∀ x, recipe.pulseAmplitude x=1) →
        (∀ l i, ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).amplitude i) (ΩInit l)) →
        (∀ l j, ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).weight j) (ΩInit l)) →
        (∀ l j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (fun x => recipe.weight j x • v j x)
          (((chart l).symm : E n → M) '' ΩInit l)) →
        (∀ j x, |recipe.weight j x| ≤ 1) →
        (∀ j x, recipe.weight j x ≠ 0 → inner ℝ (v j x) (v j x)=1) →
        (∀ l x, x∈patch l → ∑ j, recipe.weight j ((chart l).symm x) = 1) →
        let actualData : FourPartData (Fin m) Res Ax Mode Site M := { «D» with
          ordinaryWeight := recipe.amplitude
          pulseAmplitude := recipe.pulseAmplitude
          pulseEnergy := fun x => referencePulseEnergy recipe refF v hv x (2*Real.pi)
          ordinaryRatio := fun i => prefixRatio t i.castSucc
          pulseRatio := prefixRatio t (Fin.last m)
          terminalRatio := totalRatio τ t }
        let H := (T.install actualData).family (n:=n)
        ∀ A : ℝ, 0<A → A<α →
        let μStar := A*totalRatio τ t
        let η₀ := min (1/4:ℝ) (η*μStar^2/((m:ℝ)+2))
        0<η₀ ∧ η₀≤1/4 ∧ η₀≤η*μStar^2/((m:ℝ)+2) ∧ Dmax*A^2+η₀≤1/2 ∧
        Phase1.IsSmoothSymmetricTensor (H A) ∧ (∀ x z, |H A x z z|≤Dmax*A^2*g'.inner x z z) ∧
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
              (∀ x, ‖u x-f x‖ ≤ C₀*A) ∧
              (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x z -
                mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (C₀*A)^2*g'.inner x z z) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) refF x).starProjection‖ ≤ (1/2:ℝ),
              let initial : M → E (criticalDim n) := initialCriticalGraph hn δ u b
              let hs := (Reference.Phase1Check.reference_inventory n hn).1
              let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
              let hN := (congrArg ((2*n-1)+·) room).trans hs
              let door : ProjectionDoor (n:=n) refF u := fun x => (gap x).trans_lt (by norm_num)
              let bank : InitialColumns M (criticalDim n) m k :=
                actualHeightColumns hN recipe refF u (room.symm ▸ padHeight hr b) δ hi door v hv
              (∀ x z, z ≠ 0 →
                (originalResidual g initial x z z-H A x z z)/μStar^2 ≤
                  (η/((m:ℝ)+2))*g'.inner x z z) ∧
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial ∧ IsEmbedding initial ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) initial x)) ∧
              (∀ x z w, originalResidual g initial x z w =
                g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
              (∀ x z, z ≠ 0 → 0 < originalResidual g initial x z z - H A x z z ∧
                originalResidual g initial x z z - H A x z z < η₀*g'.inner x z z) ∧
              bank.Valid (n:=n) recipe initial ∧
              (∀ x τ, PulseCompanion.energy τ (fun θ => pulseK recipe bank (start initial) (x,θ)) =
                referencePulseEnergy recipe refF v hv x τ) ∧
              ∃ radius > (0:ℝ), radius≤1 ∧ ∀ r₀ : Scale, (r₀:ℝ)≤radius →
              ∃ (r : Fin m → Scale) (s sTerm : Scale),
                (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
                (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
                (sTerm:ℝ)=(s:ℝ)*τ ∧
                (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
                  (r i:ℝ)≤previousWidth r₀ r i.val) ∧
                (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
                (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
                let L := A/(r₀:ℝ)
                let μ := L*(s:ℝ)
                let μTerm := L*(sTerm:ℝ)
                let actual : ℕ → State M (criticalDim n) :=
                  realize (n:=n) (N:=criticalDim n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                μTerm=μStar ∧
                (∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
                  H A x z w -
                    (∑ j ∈ Finset.range (m+1), historyDebit (n:=n) recipe bank initial r
                      (fun i => L*(r i:ℝ)) s μ j x z w) =
                    formalTrigMean (T.residualGram actualData A x z w) +
                      ∑ i ∈ actualData.axes, formalTrigMean (T.masterGram actualData A i x z w)) ∧
                (∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
                  let maps := historyMap (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                  let hd := historyDebit (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                  let σ := historySlope (fun i => L*(r i:ℝ)) μ
                  originalResidual g (actual (m+1)).F x z w / μTerm^2 =
                    (originalResidual g initial x z w - H A x z w +
                      (formalTrigMean (T.residualGram actualData A x z w) +
                        ∑ i ∈ actualData.axes, formalTrigMean (T.masterGram actualData A i x z w))) /
                        μTerm^2 -
                      ∑ j ∈ Finset.range (m+1), (σ j/μTerm)^2 *
                        ActualMetricHistory.stageError maps hd σ j x z w) ∧
                (∀ j : ℕ, IsClosedEmbedding (actual j).F) ∧
                (∀ j : ℕ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (actual j).F ∧
                  ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (actual j).F x)) ∧
                (∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F) ∧
                (∀ j, Carries (n:=n) initial (actual j)) ∧
                ∀ l : «ι»,
                let U := patch l
                let e := chart l
                let Ω := domain l
                let data := recipe.inChart e
                let cols := bank.inChart e
                let F := initial ∘ (e.symm : E n → M)
                let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
                let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) m
                let next := realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
                let cap := C*(accumulated r₀ r L ε m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
                ((∀ j≤m, (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
                  (realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
                (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
                (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a ε P) ∧
                JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
                JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
                  (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
                  PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
                WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
                (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
                  fderiv ℝ next.F x∈FirstJetClass.firstJets
                    (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
                (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
                  WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
                  ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
                cap ≤ τ^2*η/((m:ℝ)+2) ∧
                JetBudget J s U U (fun x =>
                  nativeChartGramForm (fderiv ℝ ((realize (n:=n) recipe bank initial r
                    (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : E n → M)) x) -
                  nativeChartGramForm (fderiv ℝ F x) -
                  (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
                  μ^2 • PulseStageMetricBudget.debit
                    (fun q : E n × ℝ => pulseK recipe bank
                      (ordinaryPrefix (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) m)
                      (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
                  (η*μTerm^2) := by
  classical
  obtain ⟨refF,href,hiRef,nearRef,derRef,menu⟩ :=
    reference_preterminal_early_prices.{uM, uMenu} (k:=k)
      hn room J hδ b hb hbInj hdb g g' hbase f hf hH2
  refine ⟨refF,href,hiRef,nearRef,derRef,?_⟩
  intro «ι» finiteMenu chart he KInit ΩInit hKInit hΩInit hKΩInit hΩeInit
    Reg Res Ax Mode Site finiteReg W instGroup instInner T «D» full sep smoothD φ ψ domain K hO hK hKO inside startInside hφ
    Kp patch hKp hpK hψ hpatch hpatchK cover strength hstrength
  obtain ⟨R,hR,hCR,phasePrice,fitPrice⟩ := exists_fitted_recipe_material_price (k:=k)
    chart KInit ΩInit hKInit hΩInit hKΩInit φ hφ strength hstrength
  obtain ⟨B,hB,a,ha,install⟩ := menu «ι» chart he KInit ΩInit hKInit hΩInit hKΩInit hΩeInit R hR
  obtain ⟨Dmax,hD,debit⟩ :=
    exists_installed_four_part_debit k T «D» g' full sep smoothD R (zero_le_one.trans hR)
  refine ⟨R,hR,hCR,B,hB,a,ha,Dmax,hD,?_⟩
  obtain ⟨A₀,hA₀,C₀,hC₀,P,hP,C,hC,Amax,hAmax,buy⟩ :=
    install φ ψ domain K hO hK hKO inside startInside hφ phasePrice Kp patch hKp hpK hψ
      hpatch hpatchK cover Dmax hD.le
  let α := min (min A₀ (min 1 Amax)) (4*(Dmax+1))⁻¹
  have hα : 0<α := lt_min (lt_min hA₀ (lt_min zero_lt_one hAmax)) (inv_pos.mpr (by positivity))
  refine ⟨C₀,hC₀,P,hP,C,hC,α,hα,?_⟩
  intro η τ hη hτ hτ₁
  obtain ⟨t,ht,ε,hε,run⟩ := buy η τ hη hτ hτ₁
  refine ⟨t,ht,ε,hε,?_⟩
  intro recipe ell v hv samePhase samePulse hell fit pulse ampCharts weightCharts weakCharts weightAbs unit
    partition actualData H A hA small μStar η₀
  have hfit := fitPrice recipe ell hell fit pulse
  have hpaAbs (x : M) : |recipe.pulseAmplitude x|≤R := by rw [pulse x, abs_one]; exact hR
  have hpa : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ recipe.pulseAmplitude := by
    rw [show recipe.pulseAmplitude=(fun _ => (1:ℝ)) from funext pulse]
    exact contMDiff_const
  have hweights (i : Fin m) (x : M) : |recipe.amplitude i x|≤R := by
    obtain ⟨lo,hi⟩ := hfit.1 i x
    rw [abs_of_nonneg (zero_le_one.trans lo)]
    exact hi.trans hCR
  have inInitial (l : «ι») : patch l ⊆ ΩInit l := by
    have nest (j : ℕ) (hj : j≤m) : domain l j⊆domain l 0 := by
      induction j with
      | zero => exact Subset.rfl
      | succ j ih =>
        let i : Fin m := ⟨j,by omega⟩
        exact ((inside l i).trans (hKO l i)).trans (ih (by omega))
    exact (hpatchK l).trans ((hpK l).trans ((nest m le_rfl).trans
      ((startInside l).trans (hKΩInit l))))
  have glue (p : M → ℝ) (reg : ∀ l, ContDiffOn ℝ ∞
      (p ∘ ((chart l).symm : E n → M)) (ΩInit l)) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ p := by
    intro x
    obtain ⟨l,z,hz,rfl⟩ := cover x
    exact in_chart_smooth p _ (chart l) (he l) (ΩInit l) (hΩInit l) (hΩeInit l)
      (reg l) (fun _ _ => rfl) z (inInitial l hz)
  have hwv (j : Fin k) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞
      (fun x => recipe.weight j x • v j x) := by
    intro x
    obtain ⟨l,z,hz,rfl⟩ := cover x
    have hU := (chart l).isOpen_image_symm_of_subset_target (hΩInit l) (hΩeInit l)
    exact (weakCharts l j).contMDiffAt (hU.mem_nhds ⟨z,inInitial l hz,rfl⟩)
  have priced := debit t τ ht hτ hτ₁ recipe refF v hv samePhase samePulse href hiRef
    (fun j => glue _ (fun l => weightCharts l j)) hwv weightAbs unit
    (fun i => glue _ (fun l => ampCharts l i)) hpa hweights hpaAbs A
  have oldSmall : A<min A₀ (min 1 Amax) := small.trans_le (min_le_left _ _)
  have unitA : A≤1 := (oldSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have posRatio : 0<totalRatio τ t := mul_pos hτ (Finset.prod_pos fun i _ => (ht i).1)
  have posStar : 0<μStar := mul_pos hA posRatio
  obtain ⟨hη₀,quarter,half,_,amount⟩ := h2_terminal_relative_initial_error
    Dmax η (totalRatio τ t) A m hD.le hη posRatio hA unitA (small.le.trans (min_le_right _ _))
  have pulseCharts (l : «ι») : ContDiffOn ℝ ∞ (recipe.inChart (chart l)).pulseAmplitude (ΩInit l) := by
    change ContDiffOn ℝ ∞ (recipe.pulseAmplitude ∘ ((chart l).symm : E n → M)) (ΩInit l)
    rw [show recipe.pulseAmplitude=(fun _ => (1:ℝ)) from funext pulse]
    exact contDiffOn_const
  have pEq (l : «ι») : (recipe.inChart (chart l)).phase=φ l :=
    funext fun i => funext fun x => congrFun (congrFun samePhase i) ((chart l).symm x)
  have sEq (l : «ι») : (recipe.inChart (chart l)).pulsePhase=ψ l :=
    funext fun x => congrFun samePulse ((chart l).symm x)
  obtain ⟨u,hu,hi,«near»,der,gap,out⟩ :=
    run recipe v hv weightAbs unit weakCharts ampCharts hfit.2.1 weightCharts
      pulseCharts hfit.2.2 pEq sEq partition H A η₀ ε hA oldSmall
      hη₀ hε le_rfl half priced.1 priced.2.1
  refine ⟨hη₀,quarter,amount,half,priced.1,priced.2.1,u,hu,hi,«near»,der,gap,?_⟩
  intro initial hs hr hN door bank
  obtain ⟨smooth,emb,inj,res,signed,valid,energy,radius,hradius,hone,windows⟩ := out
  refine ⟨?_,smooth,emb,inj,res,signed,valid,energy,radius,hradius,hone,?_⟩
  · intro x z hz
    obtain ⟨pos,upper⟩ := signed x z hz
    have posMetric : 0<g'.inner x z z := (mul_pos_iff_of_pos_left hη₀).mp (pos.trans upper)
    apply (div_le_iff₀ (sq_pos_of_pos posStar)).mpr
    calc
      _ ≤ η₀*g'.inner x z z := upper.le
      _ ≤ (η*μStar^2/((m:ℝ)+2))*g'.inner x z z :=
        mul_le_mul_of_nonneg_right amount posMetric.le
      _ = _ := by ring
  · intro r₀ smallRadius
    obtain ⟨r,s,sTerm,ordinary,pulseWidth,term,rel,steps,last,down,termDown,paid⟩ :=
      windows r₀ smallRadius
    refine ⟨r,s,sTerm,ordinary,pulseWidth,term,rel,steps,last,down,termDown,?_⟩
    intro L μ μTerm actual
    have settled := priced.2.2 r₀ r s sTerm ordinary pulseWidth term
    have payment := settled.2.2.2 bank initial valid paid.2.2.1 (fun x => energy x (2*Real.pi))
    refine ⟨settled.2.2.1,payment,?_,paid⟩
    intro x z w maps hd σ
    have hL : 0<L := div_pos hA r₀.property
    have hzero : maps 0=initial :=
      congrArg State.F (realize_zero recipe bank initial r (fun i => L*(r i:ℝ)) s μ)
    have balance := history_original_balance (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
      g μTerm (mul_pos hL sTerm.property) (fun i => mul_pos hL (r i).property)
      (mul_pos hL s.property) x z w
    change originalResidual g (actual (m+1)).F x z w / μTerm^2 =
      (originalResidual g (maps 0) x z w - ∑ j ∈ Finset.range (m+1), hd j x z w) / μTerm^2 -
      ∑ j ∈ Finset.range (m+1), (σ j/μTerm)^2 * ActualMetricHistory.stageError maps hd σ j x z w at balance
    rw [hzero] at balance
    rw [balance, ← payment x z w]
    ring

/-- For the fitted ordinary weights and the unit pulse amplitude, buy the H2
debit bound before the width ratios. The initial approximation uses the
terminal slope, and all chart estimates and debit identities use its same graph. -/
theorem exists_reference_first_h2_actual_four_part_preterminal.{uM, uMenu, uFiber, uReg, uRes, uAx, uMode, uSite}
    {n m k : ℕ} {M : Type uM} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (hdb : ∀x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) :
    ∃ refF : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ refF ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) refF x)) ∧
      (∀ x, ‖refF x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) refF x z -
        mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (1/12:ℝ)^2*g'.inner x z z) ∧
      ∀ («ι» : Type uMenu) [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (E n)),
      (∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) →
      ∀ (KInit ΩInit : «ι» → Set (E n)), (∀ i, IsCompact (KInit i)) → (∀ i, IsOpen (ΩInit i)) →
      (∀ i, KInit i ⊆ ΩInit i) → (∀ i, ΩInit i ⊆ (chart i).target) →
      ∀ (Reg : Type uReg) (Res : Type uRes) (Ax : Type uAx) (Mode : Type uMode) (Site : Type uSite)
        [Fintype Reg] (W : M → Type uFiber) [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
        (T : TerminalFourierData Reg Res Mode M W) («D» : FourPartData (Fin m) Res Ax Mode Site M),
        «D».ordinary = Finset.univ → T.RowSeparation «D» → (T.install «D»).Smooth (n:=n) →
      let φ := fun l i => «D».ordinaryPhase i ∘ ((chart l).symm : E n → M)
      let ψ := fun l => «D».pulsePhase ∘ ((chart l).symm : E n → M)
      ∀ (domain : «ι» → ℕ → Set (E n)) (K : «ι» → Fin m → Set (E n)),
        (∀ l j, IsOpen (domain l j)) → (∀ l i, IsCompact (K l i)) →
        (∀ l i, K l i ⊆ domain l i.val) → (∀ l i, domain l (i.val+1) ⊆ K l i) →
        (∀ l, domain l 0 ⊆ KInit l) → (∀ l i, ContDiffOn ℝ ∞ (φ l i) (ΩInit l)) →
      ∀ (Kp patch : «ι» → Set (E n)), (∀ l, IsCompact (Kp l)) →
        (∀ l, Kp l ⊆ domain l m) → (∀ l, ContDiffOn ℝ ∞ (ψ l) (domain l m)) →
        (∀ l, IsOpen (patch l)) → (∀ l, patch l ⊆ Kp l) →
        (∀ x : M, ∃ l : «ι», ∃ z ∈ patch l, (chart l).symm z = x) →
      ∀ strength : ℝ, 1 ≤ strength →
      ∃ R : ℝ, 1 ≤ R ∧ strength ≤ R ∧ ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∃ Dmax > (0:ℝ),
      ∀ η τ : ℝ, 0<η → 0<τ → τ≤1 →
      ∃ C₀ > (0:ℝ), ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ α > (0:ℝ),
      ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
      ∀ (recipe : Recipe M m k) (ell : Fin m → M → ℝ) (v : Fin k → M → E (2*n-1))
        (hv : ∀ j x, recipe.weight j x ≠ 0 → v j x ∈ normalSpace (I:=𝓘(ℝ,E n)) refF x),
        recipe.phase = «D».ordinaryPhase → recipe.pulsePhase = «D».pulsePhase →
        (∀ i x, ell i x ∈ Icc (0 : ℝ) 1) →
        (∀ i x, recipe.amplitude i x = (1-ell i x+ell i x/strength)⁻¹) →
        (∀ x, recipe.pulseAmplitude x=1) →
        (∀ l i, ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).amplitude i) (ΩInit l)) →
        (∀ l j, ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).weight j) (ΩInit l)) →
        (∀ l j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (fun x => recipe.weight j x • v j x)
          (((chart l).symm : E n → M) '' ΩInit l)) →
        (∀ j x, |recipe.weight j x| ≤ 1) →
        (∀ j x, recipe.weight j x ≠ 0 → inner ℝ (v j x) (v j x)=1) →
        (∀ l x, x∈patch l → ∑ j, recipe.weight j ((chart l).symm x) = 1) →
        let actualData : FourPartData (Fin m) Res Ax Mode Site M := { «D» with
          ordinaryWeight := recipe.amplitude
          pulseAmplitude := recipe.pulseAmplitude
          pulseEnergy := fun x => referencePulseEnergy recipe refF v hv x (2*Real.pi)
          ordinaryRatio := fun i => prefixRatio t i.castSucc
          pulseRatio := prefixRatio t (Fin.last m)
          terminalRatio := totalRatio τ t }
        let H := (T.install actualData).family (n:=n)
        ∀ A : ℝ, 0<A → A<α →
        let μStar := A*totalRatio τ t
        let η₀ := min (1/4:ℝ) (η*μStar^2/((m:ℝ)+2))
        0<η₀ ∧ η₀≤1/4 ∧ η₀≤η*μStar^2/((m:ℝ)+2) ∧ Dmax*A^2+η₀≤1/2 ∧
        Phase1.IsSmoothSymmetricTensor (H A) ∧ (∀ x z, |H A x z z|≤Dmax*A^2*g'.inner x z z) ∧
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
              (∀ x, ‖u x-f x‖ ≤ C₀*A) ∧
              (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x z -
                mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (C₀*A)^2*g'.inner x z z) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) refF x).starProjection‖ ≤ (1/2:ℝ),
              let initial : M → E (criticalDim n) := initialCriticalGraph hn δ u b
              let hs := (Reference.Phase1Check.reference_inventory n hn).1
              let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
              let hN := (congrArg ((2*n-1)+·) room).trans hs
              let door : ProjectionDoor (n:=n) refF u := fun x => (gap x).trans_lt (by norm_num)
              let bank : InitialColumns M (criticalDim n) m k :=
                actualHeightColumns hN recipe refF u (room.symm ▸ padHeight hr b) δ hi door v hv
              (∀ x z, z ≠ 0 →
                (originalResidual g initial x z z-H A x z z)/μStar^2 ≤
                  (η/((m:ℝ)+2))*g'.inner x z z) ∧
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial ∧ IsEmbedding initial ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) initial x)) ∧
              (∀ x z w, originalResidual g initial x z w =
                g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
              (∀ x z, z ≠ 0 → 0 < originalResidual g initial x z z - H A x z z ∧
                originalResidual g initial x z z - H A x z z < η₀*g'.inner x z z) ∧
              bank.Valid (n:=n) recipe initial ∧
              (∀ x τ, PulseCompanion.energy τ (fun θ => pulseK recipe bank (start initial) (x,θ)) =
                referencePulseEnergy recipe refF v hv x τ) ∧
              ∃ radius > (0:ℝ), radius≤1 ∧ ∀ r₀ : Scale, (r₀:ℝ)≤radius →
              ∃ (r : Fin m → Scale) (s sTerm : Scale),
                (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
                (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
                (sTerm:ℝ)=(s:ℝ)*τ ∧
                (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
                  (r i:ℝ)≤previousWidth r₀ r i.val) ∧
                (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
                (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
                let L := A/(r₀:ℝ)
                let μ := L*(s:ℝ)
                let μTerm := L*(sTerm:ℝ)
                let actual : ℕ → State M (criticalDim n) :=
                  realize (n:=n) (N:=criticalDim n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                μTerm=μStar ∧
                (∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
                  H A x z w -
                    (∑ j ∈ Finset.range (m+1), historyDebit (n:=n) recipe bank initial r
                      (fun i => L*(r i:ℝ)) s μ j x z w) =
                    formalTrigMean (T.residualGram actualData A x z w) +
                      ∑ i ∈ actualData.axes, formalTrigMean (T.masterGram actualData A i x z w)) ∧
                (∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
                  let maps := historyMap (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                  let hd := historyDebit (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                  let σ := historySlope (fun i => L*(r i:ℝ)) μ
                  originalResidual g (actual (m+1)).F x z w / μTerm^2 =
                    (originalResidual g initial x z w - H A x z w +
                      (formalTrigMean (T.residualGram actualData A x z w) +
                        ∑ i ∈ actualData.axes, formalTrigMean (T.masterGram actualData A i x z w))) /
                        μTerm^2 -
                      ∑ j ∈ Finset.range (m+1), (σ j/μTerm)^2 *
                        ActualMetricHistory.stageError maps hd σ j x z w) ∧
                (∀ j : ℕ, IsClosedEmbedding (actual j).F) ∧
                (∀ j : ℕ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (actual j).F ∧
                  ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (actual j).F x)) ∧
                (∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F) ∧
                (∀ j, Carries (n:=n) initial (actual j)) ∧
                ∀ l : «ι»,
                let U := patch l
                let e := chart l
                let Ω := domain l
                let data := recipe.inChart e
                let cols := bank.inChart e
                let F := initial ∘ (e.symm : E n → M)
                let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
                let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) m
                let next := realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
                let cap := C*(accumulated r₀ r L ε m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
                ((∀ j≤m, (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
                  (realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
                (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
                (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a ε P) ∧
                JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
                JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
                  (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
                  PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
                WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
                (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
                  fderiv ℝ next.F x∈FirstJetClass.firstJets
                    (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
                (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
                  WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
                  ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
                cap ≤ τ^2*η/((m:ℝ)+2) ∧
                JetBudget J s U U (fun x =>
                  nativeChartGramForm (fderiv ℝ ((realize (n:=n) recipe bank initial r
                    (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : E n → M)) x) -
                  nativeChartGramForm (fderiv ℝ F x) -
                  (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
                  μ^2 • PulseStageMetricBudget.debit
                    (fun q : E n × ℝ => pulseK recipe bank
                      (ordinaryPrefix (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) m)
                      (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
                  (η*μTerm^2) := by
  obtain ⟨refF,hF,hi,«near»,der,menu⟩ :=
    actual_debit_preterminal_early_prices.{uM,uMenu,uFiber,uReg,uRes,uAx,uMode,uSite}
      (k:=k) hn room J hδ b hb hbInj hdb g g' hbase f hf hH2
  refine ⟨refF,hF,hi,«near»,der,?_⟩
  intro «ι» finiteMenu chart he KInit ΩInit hKInit hΩInit hKΩInit htarget
    Reg Res Ax Mode Site finiteReg W groupW innerW T «D» full sep smoothD φ ψ domain K hO hK hKO inside startInside hφ
    Kp patch hKp hpK hψ hPatch hPatchK covers strength hstr
  obtain ⟨R,hR,hCR,B,hB,a,ha,Dmax,hD,C₀,hC₀,P,hP,C,hC,α,hα,buy⟩ :=
    menu «ι» chart he KInit ΩInit hKInit hΩInit hKΩInit htarget Reg Res Ax Mode Site W T «D» full sep smoothD
      domain K hO hK hKO inside startInside hφ Kp patch hKp hpK hψ hPatch hPatchK covers strength hstr
  refine ⟨R,hR,hCR,B,hB,a,ha,Dmax,hD,?_⟩
  intro η τ hη hτ hτ₁
  exact ⟨C₀,hC₀,P,hP,C,hC,α,hα,buy η τ hη hτ hτ₁⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section

namespace CriticalEmbedding.Installation.FiniteInstallationFamily

open Manifold
open scoped BigOperators ContDiff Classical
open TerminalMetricBudget.InstalledPacket

section MainPosition
variable {Reg Res Ord Ax Mode Site M : Type*} {n N : ℕ} [Fintype Reg]
variable {W : M → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- Read the same integer rows and both original acceleration pairs in a chart. -/
def terminalFourierChartData
    (T : TerminalFourierData Reg Res Mode M W) (inv : E n → M) :
    TerminalFourierData Reg Res Mode (E n) (fun z : EuclideanSpace ℝ (Fin n) => W (inv z)) where
  slow z := T.slow (inv z)
  primaryU := T.primaryU
  primaryV := T.primaryV
  residualRow := T.residualRow
  cosAccel j z := T.cosAccel j (inv z)
  sinAccel j z := T.sinAccel j (inv z)

/-- Coordinate presentation of the complete installed debit, keeping the
finite labels, ratios, code and all the actual material fields. -/
def terminalDebitChartData
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M) (inv : E n → M) :
    SlowDebit.FourPartData Ord Res Ax Mode Site (E n) where
  ordinary := «D».ordinary
  residual := «D».residual
  axes := «D».axes
  modes := «D».modes
  sites := «D».sites
  ordinaryRatio := «D».ordinaryRatio
  pulseRatio := «D».pulseRatio
  terminalRatio := «D».terminalRatio
  masterAmplitude := «D».masterAmplitude
  ordinaryWeight i := «D».ordinaryWeight i ∘ inv
  ordinaryPhase i := «D».ordinaryPhase i ∘ inv
  pulseAmplitude := «D».pulseAmplitude ∘ inv
  pulseEnergy := «D».pulseEnergy ∘ inv
  pulsePhase := «D».pulsePhase ∘ inv
  residualMask j := «D».residualMask j ∘ inv
  residualEnergy j := «D».residualEnergy j ∘ inv
  residualPhase j := «D».residualPhase j ∘ inv
  cutoff i := «D».cutoff i ∘ inv
  code := «D».code
  primaryU i := «D».primaryU i ∘ inv
  primaryV i := «D».primaryV i ∘ inv

/-- Physical, uncentered main displacement. Masked residual slots live in
the fixed ambient space. Each master site and each of its three characters
contributes to the actual position with the same physical scale. -/
def terminalMainPhysical (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (Q : ∀ x : M, W x →ₗᵢ[ℝ] E N) (axis : Ax → M → E N) (s : Scale) (μ : ℝ) (x : M) : E N :=
  ((s : ℝ)*μ) •
    ((∑ j : ↥«D».residual, harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (fun h => «D».residualMask j x • Q x (T.cosAccel j x h))
      (fun h => «D».residualMask j x • Q x (T.sinAccel j x h))
      (T.read (T.residualRow j) x / (s : ℝ))) +
    ∑ a : (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3),
      Real.cos (T.read (T.masterRow (a.2.2.1,a.2.2.2)) x / (s : ℝ)) •
        ((«D».masterAmplitude * «D».code a.1 a.2.2.1) • («D».cutoff a.2.1 x • axis a.1 x)))

/-- Both charts of an overlap can use this identity with their own inverse
and center. The value on the left depends only on their common material point. -/
theorem terminalMainPhysical_native_read (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (Q : ∀ x : M, W x →ₗᵢ[ℝ] E N) (axis : Ax → M → E N)
    (inv : E n → M) (c : E n) (s : Scale) (μ : ℝ) (y : E n)
    (haxis : ∀ i ∈ «D».axes, ‖axis i (inv (c + (s:ℝ) • y))‖ = 1) :
    terminalMainPhysical T «D» Q axis s μ (inv (c + (s:ℝ) • y)) =
      ((s : ℝ)*μ) • (packet (terminalFourierChartData T inv) (terminalDebitChartData «D» inv)
        (fun z => Q (inv z)) (fun i z => axis i (inv z))).position c s y := by
  let x := inv (c + (s:ℝ) • y)
  have installed := position_eq (terminalFourierChartData T inv) (terminalDebitChartData «D» inv)
    (fun z => Q (inv z)) (fun i z => axis i (inv z)) c s y haxis
  rw [installed]
  unfold terminalMainPhysical
  apply congrArg (fun z : E N => ((s:ℝ)*μ) • z)
  apply congrArg₂ (fun a b : E N => a+b)
  · apply Finset.sum_congr rfl
    intro j _
    let L : W x →L[ℝ] E N := («D».residualMask j x) • (Q x).toContinuousLinearMap
    change harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (fun h => L (T.cosAccel j x h)) (fun h => L (T.sinAccel j x h))
      (T.read (T.residualRow j) x / (s:ℝ)) =
      L (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
        (T.cosAccel j x) (T.sinAccel j x) (T.read (T.residualRow j) x / (s:ℝ)))
    simp only [harmonicPrimitive, trigWave, map_sum, map_add, map_smul]
  · apply Finset.sum_congr rfl
    intro a _
    let θ := T.read (T.masterRow (a.2.2.1,a.2.2.2)) x / (s:ℝ)
    let h := «D».masterAmplitude * «D».code a.1 a.2.2.1
    let χ := «D».cutoff a.2.1 x
    change Real.cos θ • (h • (χ • axis a.1 x)) = χ • (Real.cos θ • (h • axis a.1 x))
    simp only [smul_smul]
    exact congrArg (fun z : ℝ => z • axis a.1 x) (by ring)

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Global regularity uses only the masked ambient acceleration slots and
the cutoff times the carried master axis. Inactive raw weak columns may be
arbitrary. No chart agreement, displacement bound or smooth final map is
a premise. -/
theorem terminalMainPhysical_contMDiff (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (Q : ∀ x : M, W x →ₗᵢ[ℝ] E N) (axis : Ax → M → E N) (s : Scale) (μ : ℝ)
    (slow : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow)
    (cosine : ∀ j ∈ «D».residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞
      (fun x => «D».residualMask j x • Q x (T.cosAccel j x h)))
    (sine : ∀ j ∈ «D».residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞
      (fun x => «D».residualMask j x • Q x (T.sinAccel j x h)))
    (master : ∀ i ∈ «D».axes, ∀ σ ∈ «D».sites i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞
      (fun x => «D».cutoff σ x • axis i x)) :
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (terminalMainPhysical T «D» Q axis s μ) := by
  have mulR {a b : M → ℝ} (ha : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ a)
      (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ b) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (fun x => a x*b x) := by
    simpa only [Pi.mul_def] using ha.mul hb
  have smulV {a : M → ℝ} {v : M → E N} (ha : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ a)
      (hv : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ v) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun x => a x • v x) := by
    simpa only [Pi.smul_def'] using ha.smul hv
  have addV {u v : M → E N} (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ u)
      (hv : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ v) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun x => u x+v x) := by
    simpa only [Pi.add_def] using hu.add hv
  have component (i : Reg) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (fun x => T.slow x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Reg => ℝ) i).contDiff.comp_contMDiff slow
  have angle (row : Reg → ℤ) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞
      (fun x => T.read row x / (s:ℝ)) := by
    have read : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (T.read row) :=
      ContMDiff.sum fun i _ => mulR (contMDiff_const (c := (row i:ℝ))) (component i)
    simpa only [div_eq_mul_inv] using mulR read (contMDiff_const (c := (s:ℝ)⁻¹))
  let residual (j : ↥«D».residual) (x : M) := harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
    (fun h => «D».residualMask j x • Q x (T.cosAccel j x h))
    (fun h => «D».residualMask j x • Q x (T.sinAccel j x h)) (T.read (T.residualRow j) x / (s:ℝ))
  have hr (j : ↥«D».residual) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (residual j) := by
    unfold residual harmonicPrimitive trigWave
    apply ContMDiff.sum
    intro h _
    let k : ℝ := (TerminalFourierData.harmonicOrder h : ℝ)
    have arg := mulR (contMDiff_const (c := k)) (angle (T.residualRow j))
    exact addV (smulV (Real.contDiff_cos.comp_contMDiff arg)
      (smulV (contMDiff_const (c := -(k⁻¹^2))) (cosine j j.property h)))
      (smulV (Real.contDiff_sin.comp_contMDiff arg)
        (smulV (contMDiff_const (c := -(k⁻¹^2))) (sine j j.property h)))
  let site (a : Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3) (x : M) :=
    Real.cos (T.read (T.masterRow (a.2.2.1,a.2.2.2)) x / (s:ℝ)) •
      ((«D».masterAmplitude * «D».code a.1 a.2.2.1) • («D».cutoff a.2.1 x • axis a.1 x))
  have hs (a) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (site a) :=
    smulV (Real.contDiff_cos.comp_contMDiff (angle (T.masterRow (a.2.2.1,a.2.2.2))))
      (smulV (contMDiff_const (c := «D».masterAmplitude * «D».code a.1 a.2.2.1))
        (master a.1 a.1.property a.2.1 a.2.1.property))
  have resSum : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun x => ∑ j, residual j x) :=
    ContMDiff.sum fun j _ => hr j
  have siteSum : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun x => ∑ a, site a x) :=
    ContMDiff.sum fun a _ => hs a
  exact smulV (contMDiff_const (c := (s:ℝ)*μ)) (addV resSum siteSum)

end MainPosition
end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Filter Manifold Bundle GlobalEmbedding.Paper
open scoped ContDiff Topology InnerProductSpace BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open TerminalMetricBudget Convergence.Smoothing
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram

variable {n d N : ℕ} {Reg «ι» κ G M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- Physical occurrence data. The covectors precede the tangent lift and both
test slots. A single partition is shared by every paying name of a copy. -/
structure TerminalReceiverMaterials («ι» κ G M : Type*) (n d N : ℕ)
    [TopologicalSpace M] [ChartedSpace (E n) M] where
  scheme : MainPacket.Event «ι» d → G → Funding κ
  partition : MainPacket.Event «ι» d → G → M → ℝ
  amplitude : MainPacket.Event «ι» d → M → ℝ
  phase : MainPacket.Event «ι» d → M → ℝ
  leftFirst : MainPacket.Event «ι» d → (x : M) → TangentSpace 𝓘(ℝ,E n) x →L[ℝ] ℝ
  rightFirst : MainPacket.Event «ι» d → (x : M) → TangentSpace 𝓘(ℝ,E n) x →L[ℝ] ℝ
  shiftFirst : MainPacket.Event «ι» d → G → (x : M) → TangentSpace 𝓘(ℝ,E n) x →L[ℝ] ℝ
  stepFirst : MainPacket.Event «ι» d → G → (x : M) → TangentSpace 𝓘(ℝ,E n) x →L[ℝ] ℝ
  column : κ → M → E N

private def terminalCarrier (tag : Bool) (angle : ℝ) : ℝ :=
  if tag then Real.sin angle else Real.cos angle

private def terminalPrimitiveFactor (tag : Bool) (angle : ℝ) : ℝ :=
  if tag then (2:ℝ)⁻¹*Real.cos angle else -(2:ℝ)⁻¹*Real.sin angle

private def terminalNamedCharge {Ev : Type*} [Fintype Ev] [Fintype G]
    (scheme : Ev → G → Funding κ) (partition : Ev → G → ℝ) (a wave : Ev → ℝ) (j : κ) : ℝ := by
  classical
  exact ∑ o : Ev, ∑ g : G, ∑ i : Fin (scheme o g).count,
    if (scheme o g).name i = j then ((partition o g*a o)*(scheme o g).weight i)*wave o else 0

variable [Fintype «ι»] [Fintype κ] [Fintype G]

/-- The physical strong displacement sums the signed occurrences at their
actual paying names before multiplying each installed column. -/
def terminalStrongPosition (mat : TerminalReceiverMaterials «ι» κ G M n d N)
    (s : Scale) (μ C : ℝ) (x : M) : E N :=
  ((s:ℝ)*μ/(2*C)) • ∑ j : κ,
    terminalNamedCharge mat.scheme (fun o g => mat.partition o g x) (fun o => mat.amplitude o x)
      (fun o => terminalCarrier (MainPacket.eventSine o) ((s:ℝ)⁻¹*mat.phase o x)) j • mat.column j x

private def receiverFundedCovector (mat : TerminalReceiverMaterials «ι» κ G M n d N)
    (o : MainPacket.Event «ι» d) (x : M) (Dₓ : E n →L[ℝ] TangentSpace 𝓘(ℝ,E n) x) :
    StrongDual ℝ (E n) :=
  ∑ g : G, (mat.partition o g x*mat.amplitude o x) • (mat.scheme o g).remainder
    ((mat.leftFirst o x).comp Dₓ) ((mat.rightFirst o x).comp Dₓ)
    ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp Dₓ)
    ((mat.shiftFirst o g x).comp Dₓ) ((mat.stepFirst o g x).comp Dₓ)

/-- The auxiliary coordinates at one tangent space are removed by simultaneous
reparametrization of the actual old first derivative and its funded covector. -/
def terminalTangentPosition (mat : TerminalReceiverMaterials «ι» κ G M n d N)
    (F : M → E N) (s : Scale) (μ : ℝ) (x : M) : E N :=
  let Dₓ := (tangentSpaceCastModel 𝓘(ℝ,E n) x).symm.toContinuousLinearMap
  ((s:ℝ)*μ^2) • ∑ o : MainPacket.Event «ι» d,
    terminalPrimitiveFactor (MainPacket.eventSine o) ((s:ℝ)⁻¹*mat.phase o x) •
      dualTangentLift ((mvfderiv 𝓘(ℝ,E n) F x).comp Dₓ) (receiverFundedCovector mat o x Dₓ)

private theorem remainder_precomp (fund : Funding κ) (u v k e h : StrongDual ℝ (E n))
    (T : E n →L[ℝ] E n) :
    (fund.remainder u v k e h).comp T =
      fund.remainder (u.comp T) (v.comp T) (k.comp T) (e.comp T) (h.comp T) := by
  cases fund <;> ext z <;> simp [Funding.remainder]

private theorem receiver_covector_precomp (mat : TerminalReceiverMaterials «ι» κ G M n d N)
    (o : MainPacket.Event «ι» d) (x : M) (Dₓ : E n →L[ℝ] TangentSpace 𝓘(ℝ,E n) x)
    (T : E n →L[ℝ] E n) :
    (receiverFundedCovector mat o x Dₓ).comp T = receiverFundedCovector mat o x (Dₓ.comp T) := by
  unfold receiverFundedCovector
  ext z
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro g _
  have h := DFunLike.congr_fun (remainder_precomp (mat.scheme o g)
    ((mat.leftFirst o x).comp Dₓ) ((mat.rightFirst o x).comp Dₓ)
    ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp Dₓ)
    ((mat.shiftFirst o g x).comp Dₓ) ((mat.stepFirst o g x).comp Dₓ) T) z
  exact congrArg ((mat.partition o g x * mat.amplitude o x) * ·) h

private theorem terminal_signed_primitive (tag : Bool) (ξ : E n) (θ : ℝ) :
    let slots : (Fin 2 → E n) × (Fin 2 → E n) :=
      if tag then (![-(2:ℝ)⁻¹ • ξ,0],![0,0]) else (![0,0],![(2:ℝ)⁻¹ • ξ,0])
    harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder slots.1 slots.2 θ =
      terminalPrimitiveFactor tag θ • ξ := by
  cases tag <;>
    norm_num [terminalPrimitiveFactor, harmonicPrimitive, trigWave, Fin.sum_univ_two,
      TerminalFourierData.harmonicOrder, smul_smul] <;> module

private theorem terminal_charge_at_window (w : Window Reg «ι» κ G n d N) (j : κ) (y : E n) :
    w.b j y = terminalNamedCharge w.plan.scheme (fun o g => w.plan.partition o g (w.point y))
      (fun o => w.main.amplitude w.receiverSize o (w.point y))
      (fun o => w.main.carrier o w.center w.scale y) j := by
  classical
  simp only [Window.b, MainPacket.donors, CopyPlan.donor, Incidence.siteAmplitude,
    CopyPlan.payName, CopyPlan.slowCharge, CopyPlan.Entry, terminalNamedCharge, Fintype.sum_sigma, Window.point]
  rfl

private theorem terminal_tangent_at_window (w : Window Reg «ι» κ G n d N) (y : E n) :
    w.tangent.position w.center w.scale y =
      ∑ o : MainPacket.Event «ι» d,
        terminalPrimitiveFactor (MainPacket.eventSine o)
          ((w.scale:ℝ)⁻¹*w.main.eventPhase o (w.point y)) •
          w.lift (w.point y) ((InnerProductSpace.toDual ℝ (E n)).symm
            (w.main.paidCovector w.plan w.receiverSize w.receiverFirst o (w.point y))) := by
  classical
  unfold MainPacket.position
  apply Finset.sum_congr rfl
  intro o _
  let ξ := (InnerProductSpace.toDual ℝ (E n)).symm
    (w.main.paidCovector w.plan w.receiverSize w.receiverFirst o (w.point y))
  let θ := (w.scale:ℝ)⁻¹*w.main.eventPhase o (w.point y)
  let slots : (Fin 2 → E n) × (Fin 2 → E n) :=
    if MainPacket.eventSine o then (![-(2:ℝ)⁻¹ • ξ,0],![0,0]) else (![0,0],![(2:ℝ)⁻¹ • ξ,0])
  change (1:ℝ) • w.lift (w.point y)
    (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder slots.1 slots.2 θ) =
    terminalPrimitiveFactor _ θ • w.lift (w.point y) ξ
  rw [one_smul,terminal_signed_primitive (MainPacket.eventSine o) ξ θ,map_smul]

variable [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- Each first and scalar here is read before the donor and tangent sums.
The chart phase identity on the open material set also identifies its
differential, even where the character vanishes. -/
structure TerminalReceiverMaterials.Reads (mat : TerminalReceiverMaterials «ι» κ G M n d N)
    (w : Window Reg «ι» κ G n d N) (e : OpenPartialHomeomorph M (E n)) (Ω : Set (E n)) : Prop where
  scheme : w.plan.scheme = mat.scheme
  partition : ∀ o g z, z∈Ω → w.plan.partition o g z = mat.partition o g (e.symm z)
  amplitude : ∀ o z, z∈Ω → w.main.amplitude w.receiverSize o z = mat.amplitude o (e.symm z)
  phase : ∀ o, EqOn (w.main.eventPhase o) (mat.phase o ∘ (e.symm : E n → M)) Ω
  leftFirst : ∀ o z, z∈Ω → w.main.firstLeft w.receiverFirst o z =
    (mat.leftFirst o (e.symm z)).comp (inverseChartDifferential e z)
  rightFirst : ∀ o z, z∈Ω → w.main.firstRight w.receiverFirst o z =
    (mat.rightFirst o (e.symm z)).comp (inverseChartDifferential e z)
  shiftFirst : ∀ o g z, z∈Ω → w.plan.shiftFirst o g z =
    (mat.shiftFirst o g (e.symm z)).comp (inverseChartDifferential e z)
  stepFirst : ∀ o g z, z∈Ω → w.plan.stepFirst o g z =
    (mat.stepFirst o g (e.symm z)).comp (inverseChartDifferential e z)
  column : ∀ j y, y∈w.domain → w.donorColumn j y = mat.column j (e.symm (w.point y))

/-- The two actual physical receiver displacements agree with the native
window separately, with the material width present exactly once. -/
theorem terminalReceiverPositions_native_read (mat : TerminalReceiverMaterials «ι» κ G M n d N)
    (F : M → E N) (w : Window Reg «ι» κ G n d N) (e : OpenPartialHomeomorph M (E n))
    (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (hΩe : Ω⊆e.target)
    (hO : IsOpen w.domain) (hmap : MapsTo w.point w.domain Ω)
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) F x))
    (hphase : ∀ o, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (mat.phase o))
    (hold : EqOn w.old (nativePosition (F ∘ (e.symm : E n → M)) w.center w.scale) w.domain)
    (hlift : ∀ y∈w.domain, ∀ ξ : StrongDual ℝ (E n),
      w.lift (w.point y) ((InnerProductSpace.toDual ℝ (E n)).symm ξ) =
        dualTangentLift (fderiv ℝ w.old y) ξ)
    (hr : mat.Reads w e Ω) :
    EqOn (fun y => terminalStrongPosition mat w.scale w.μ w.C (e.symm (w.point y)))
      (((w.scale:ℝ)*w.μ/(2*w.C)) • packetPosition Finset.univ w.b w.donorColumn) w.domain ∧
    EqOn (fun y => terminalTangentPosition mat F w.scale w.μ (e.symm (w.point y)))
      (((w.scale:ℝ)*w.μ^2) • w.tangent.position w.center w.scale) w.domain := by
  classical
  constructor
  · intro y hy
    have hz := hmap hy
    let x := e.symm (w.point y)
    have phase (o : MainPacket.Event «ι» d) :
        w.main.carrier o w.center w.scale y =
          terminalCarrier (MainPacket.eventSine o) ((w.scale:ℝ)⁻¹*mat.phase o x) := by
      change terminalCarrier (MainPacket.eventSine o) ((w.scale:ℝ)⁻¹*w.main.eventPhase o (w.point y)) = _
      exact congrArg (fun t : ℝ => terminalCarrier (MainPacket.eventSine o) ((w.scale:ℝ)⁻¹*t))
        (hr.phase o hz)
    have coeff (j : κ) : w.b j y = terminalNamedCharge mat.scheme
        (fun o g => mat.partition o g x) (fun o => mat.amplitude o x)
        (fun o => terminalCarrier (MainPacket.eventSine o) ((w.scale:ℝ)⁻¹*mat.phase o x)) j := by
      rw [terminal_charge_at_window,hr.scheme]
      have hp : (fun o g => w.plan.partition o g (w.point y)) =
          (fun o g => mat.partition o g x) := funext fun o => funext fun g => hr.partition o g _ hz
      have ha : (fun o => w.main.amplitude w.receiverSize o (w.point y)) =
          (fun o => mat.amplitude o x) := funext fun o => hr.amplitude o _ hz
      rw [hp,ha,funext phase]
    unfold terminalStrongPosition
    change ((w.scale:ℝ)*w.μ/(2*w.C)) • _ =
      ((w.scale:ℝ)*w.μ/(2*w.C)) • (∑ j : κ, w.b j y • w.donorColumn j y)
    apply congrArg (fun v : E N => ((w.scale:ℝ)*w.μ/(2*w.C)) • v)
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff j,hr.column j y hy]
  · intro y hy
    let z := w.point y
    let x := e.symm z
    have hz : z∈Ω := hmap hy
    have hze := hΩe hz
    let Dₓ := (tangentSpaceCastModel 𝓘(ℝ,E n) x).symm.toContinuousLinearMap
    let B := inverseChartDifferential e z
    let T := (tangentSpaceCastModel 𝓘(ℝ,E n) x).toContinuousLinearMap.comp B
    have back : Dₓ.comp T = B := by ext v; exact (tangentSpaceCastModel 𝓘(ℝ,E n) x).symm_apply_apply _
    have bij : Function.Bijective T :=
      (tangentSpaceCastModel 𝓘(ℝ,E n) x).bijective.comp
        (((maximalChart_mdifferentiable he).symm.mfderiv_bijective hze).comp
          (NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm.bijective)
    have diff : DifferentiableAt ℝ (F ∘ (e.symm : E n → M)) z :=
      mdifferentiableAt_iff_differentiableAt.mp (((hF x).mdifferentiableAt (by simp)).comp z
        ((contMDiffAt_symm_of_mem_maximalAtlas he hze).mdifferentiableAt (by simp)))
    have old : fderiv ℝ w.old y = (mvfderiv 𝓘(ℝ,E n) F x).comp B := by
      rw [(hold.eventuallyEq_of_mem (hO.mem_nhds hy)).fderiv_eq,
        fderiv_nativePosition _ _ _ _ diff]
      apply ContinuousLinearMap.ext
      intro v
      exact fderiv_chart_repr_apply F e he hze ((hF x).mdifferentiableAt (by simp)) v
    have angle (o : MainPacket.Event «ι» d) :
        w.main.angularFirst o z = (mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp B := by
      unfold MainPacket.angularFirst
      rw [((hr.phase o).eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq]
      apply ContinuousLinearMap.ext
      intro v
      exact (chartPhase_apply (mat.phase o) (hphase o) e he z hze v).symm
    have hcov (o : MainPacket.Event «ι» d) :
        w.main.paidCovector w.plan w.receiverSize w.receiverFirst o z =
          receiverFundedCovector mat o x B := by
      unfold MainPacket.paidCovector CopyPlan.tangentCovector receiverFundedCovector
      apply Finset.sum_congr rfl
      intro g _
      rw [hr.partition o g z hz,hr.amplitude o z hz,hr.scheme,
        hr.leftFirst o z hz,hr.rightFirst o z hz,angle o,hr.shiftFirst o g z hz,hr.stepFirst o g z hz]
    unfold terminalTangentPosition
    change ((w.scale:ℝ)*w.μ^2) • _ = ((w.scale:ℝ)*w.μ^2) • w.tangent.position w.center w.scale y
    rw [terminal_tangent_at_window]
    apply congrArg (fun v : E N => ((w.scale:ℝ)*w.μ^2) • v)
    apply Finset.sum_congr rfl
    intro o _
    rw [hr.phase o hz,hlift y hy,hcov o,old]
    congr 1
    symm
    have commute := PulseChartConsistency.dual_lift_reparametrize
      ((mvfderiv 𝓘(ℝ,E n) F x).comp Dₓ) T (receiverFundedCovector mat o x Dₓ)
      (((tangentSpaceCastModel 𝓘(ℝ,E N) (F x)).injective.comp (hi x)).comp
        (tangentSpaceCastModel 𝓘(ℝ,E n) x).symm.injective) bij
    rw [receiver_covector_precomp,ContinuousLinearMap.comp_assoc,back] at commute
    exact commute

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Filter Manifold Bundle GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open TerminalMetricBudget Convergence.Smoothing

variable {n d N : ℕ} {«ι» κ G M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [Fintype κ] [Fintype G]

/-- Raise the original funded covector through the old immersion. Its
components need to be smooth in just one actual chart at each point.
Switching tangent coordinates acts simultaneously on the covector and
the first jet. Individual pointwise identifications of tangent spaces
with the model need no spatial regularity. -/
private theorem terminalReceiverLift_contMDiff (mat : TerminalReceiverMaterials «ι» κ G M n d N)
    (F : M → E N) (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) F x))
    (o : MainPacket.Event «ι» d)
    (charts : ∀ p : M, ∃ e : OpenPartialHomeomorph M (E n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M ∧ p ∈ e.source ∧
      ContDiffAt ℝ ∞ (fun z => receiverFundedCovector mat o (e.symm z)
        (inverseChartDifferential e z)) (e p)) :
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun x =>
      let Dₓ := (tangentSpaceCastModel 𝓘(ℝ,E n) x).symm.toContinuousLinearMap
      dualTangentLift ((mvfderiv 𝓘(ℝ,E n) F x).comp Dₓ) (receiverFundedCovector mat o x Dₓ)) := by
  intro p
  obtain ⟨e,he,hp,regular⟩ := charts p
  let a := fun z : E n => fderiv ℝ (F ∘ (e.symm : E n → M)) z
  let b := fun z : E n => receiverFundedCovector mat o (e.symm z) (inverseChartDifferential e z)
  have first (z : E n) (hz : z ∈ e.target) :
      a z = (mvfderiv 𝓘(ℝ,E n) F (e.symm z)).comp (inverseChartDifferential e z) := by
    apply ContinuousLinearMap.ext
    intro v
    exact fderiv_chart_repr_apply F e he hz ((hF _).mdifferentiableAt (by simp)) v
  have target := e.map_source hp
  have full : ContDiffAt ℝ ∞ (F ∘ (e.symm : E n → M)) (e p) :=
    ((hF _).comp (e p) (contMDiffAt_symm_of_mem_maximalAtlas he target)).contDiffAt
  have da : ContDiffAt ℝ ∞ a (e p) := full.fderiv_right (m := ∞) (by simp)
  have injA : Function.Injective (a (e p)) := by
    rw [first _ target]
    exact ((tangentSpaceCastModel 𝓘(ℝ,E N) (F (e.symm (e p)))).injective.comp (hi _)).comp
      (inverseChartDifferential_injective e he _ target)
  let U : Set ((E n →L[ℝ] E N) × StrongDual ℝ (E n)) := {v | Function.Injective v.1}
  have openU : IsOpen U := ContinuousLinearMap.isOpen_injective.preimage continuous_fst
  have response : ContDiffOn ℝ ∞ (fun q : (E n →L[ℝ] E N) × StrongDual ℝ (E n) =>
      dualTangentLift q.1 q.2) U := contDiffOn_dualTangentLift
  have memU : (a (e p), b (e p)) ∈ U := injA
  let joint : (E n →L[ℝ] E N) × StrongDual ℝ (E n) → E N := fun q => dualTangentLift q.1 q.2
  have atJoint : ContDiffAt ℝ ∞ joint (a (e p), b (e p)) :=
    response.contDiffAt (openU.mem_nhds memU)
  have pair : ContDiffAt ℝ ∞ (fun z => (a z,b z)) (e p) := da.prodMk regular
  have loc : ContDiffAt ℝ ∞ (fun z => dualTangentLift (a z) (b z)) (e p) :=
    by
      change ContDiffAt ℝ ∞ (joint ∘ fun z => (a z,b z)) (e p)
      exact atJoint.comp (e p) pair
  have same (z : E n) (hz : z ∈ e.target) :
      (let x := e.symm z
       let Dₓ := (tangentSpaceCastModel 𝓘(ℝ,E n) x).symm.toContinuousLinearMap
       dualTangentLift ((mvfderiv 𝓘(ℝ,E n) F x).comp Dₓ) (receiverFundedCovector mat o x Dₓ)) =
        dualTangentLift (a z) (b z) := by
    let x := e.symm z
    let Dₓ := (tangentSpaceCastModel 𝓘(ℝ,E n) x).symm.toContinuousLinearMap
    let B := inverseChartDifferential e z
    let T := (tangentSpaceCastModel 𝓘(ℝ,E n) x).toContinuousLinearMap.comp B
    have back : Dₓ.comp T = B := by
      apply ContinuousLinearMap.ext
      intro v
      exact (tangentSpaceCastModel 𝓘(ℝ,E n) x).symm_apply_apply _
    have bij : Function.Bijective T :=
      (tangentSpaceCastModel 𝓘(ℝ,E n) x).bijective.comp
        (((maximalChart_mdifferentiable he).symm.mfderiv_bijective hz).comp
          (NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm.bijective)
    have matrix : (((mvfderiv 𝓘(ℝ,E n) F x).comp Dₓ).comp T) = a z := calc
      _ = (mvfderiv 𝓘(ℝ,E n) F x).comp (Dₓ.comp T) := rfl
      _ = (mvfderiv 𝓘(ℝ,E n) F x).comp B := congrArg (fun L => (mvfderiv 𝓘(ℝ,E n) F x).comp L) back
      _ = a z := (first z hz).symm
    have cov : (receiverFundedCovector mat o x Dₓ).comp T = b z := by
      rw [receiver_covector_precomp,back]
    have idn := PulseChartConsistency.dual_lift_reparametrize
      ((mvfderiv 𝓘(ℝ,E n) F x).comp Dₓ) T (receiverFundedCovector mat o x Dₓ)
      (((tangentSpaceCastModel 𝓘(ℝ,E N) (F x)).injective.comp (hi x)).comp
        (tangentSpaceCastModel 𝓘(ℝ,E n) x).symm.injective) bij
    rw [matrix,cov] at idn
    exact idn.symm
  apply (loc.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas he hp)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with x hx
  let lift (q : M) :=
    let Dq := (tangentSpaceCastModel 𝓘(ℝ,E n) q).symm.toContinuousLinearMap
    dualTangentLift ((mvfderiv 𝓘(ℝ,E n) F q).comp Dq) (receiverFundedCovector mat o q Dq)
  change lift x = dualTangentLift (a (e x)) (b (e x))
  exact (congrArg lift (e.left_inv hx)).symm.trans (same (e x) (e.map_source hx))

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Filter Manifold Bundle GlobalEmbedding.Paper
open scoped ContDiff Topology InnerProductSpace BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open TerminalMetricBudget Convergence.Smoothing

variable {n d N : ℕ} {«ι» κ G M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»] [Fintype κ] [Fintype G]

/-- Smoothness of the two physical displacements from the installed material at
each funding occurrence. Only the masked column and the masked unlifted copy
remainder are differentiated. All copies at a point use the same chart. -/
theorem terminalReceiverPositions_contMDiff (mat : TerminalReceiverMaterials «ι» κ G M n d N)
    (F : M → E N) (s : Scale) (μ C : ℝ)
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) F x))
    (hphase : ∀ o, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (mat.phase o))
    (hcolumn : ∀ o g (i : Fin (mat.scheme o g).count),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun x =>
        ((mat.partition o g x * mat.amplitude o x) * (mat.scheme o g).weight i) •
          mat.column ((mat.scheme o g).name i) x))
    (hcopy : ∀ p : M, ∃ e : OpenPartialHomeomorph M (E n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M ∧ p ∈ e.source ∧ ∀ o g,
      ContDiffAt ℝ ∞ (fun z =>
        let x := e.symm z
        let Iₓ := inverseChartDifferential e z
        (mat.partition o g x * mat.amplitude o x) • (mat.scheme o g).remainder
          ((mat.leftFirst o x).comp Iₓ) ((mat.rightFirst o x).comp Iₓ)
          ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp Iₓ)
          ((mat.shiftFirst o g x).comp Iₓ) ((mat.stepFirst o g x).comp Iₓ)) (e p)) :
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (terminalStrongPosition mat s μ C) ∧
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (terminalTangentPosition mat F s μ) := by
  classical
  let arg (o : MainPacket.Event «ι» d) (x : M) := (s:ℝ)⁻¹ * mat.phase o x
  have harg (o : MainPacket.Event «ι» d) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (arg o) := contMDiff_const.mul (hphase o)
  have wave (o : MainPacket.Event «ι» d) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (fun x => terminalCarrier (MainPacket.eventSine o) (arg o x)) := by
    cases h : MainPacket.eventSine o
    · exact Real.contDiff_cos.comp_contMDiff (harg o)
    · exact Real.contDiff_sin.comp_contMDiff (harg o)
  have factor (o : MainPacket.Event «ι» d) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (fun x => terminalPrimitiveFactor (MainPacket.eventSine o) (arg o x)) := by
    cases h : MainPacket.eventSine o
    · exact (contMDiff_const (c := -(2:ℝ)⁻¹)).mul (Real.contDiff_sin.comp_contMDiff (harg o))
    · exact (contMDiff_const (c := (2:ℝ)⁻¹)).mul (Real.contDiff_cos.comp_contMDiff (harg o))
  have pointwise (c : M → ℝ) (f : M → E N)
      (hc : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ c) (hf : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ f) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun x => c x • f x) := by
    simpa only [Pi.smul_def'] using hc.smul hf
  constructor
  · let charged (j : κ) (x : M) :=
      terminalNamedCharge mat.scheme (fun o g => mat.partition o g x) (fun o => mat.amplitude o x)
        (fun o => terminalCarrier (MainPacket.eventSine o) (arg o x)) j • mat.column j x
    have hj (j : κ) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (charged j) := by
      unfold charged
      simp only [terminalNamedCharge, Finset.sum_smul]
      apply ContMDiff.sum
      intro o _
      apply ContMDiff.sum
      intro g _
      apply ContMDiff.sum
      intro i _
      by_cases hname : (mat.scheme o g).name i = j
      · subst j
        simp only [if_pos rfl]
        let masked := fun x => ((mat.partition o g x * mat.amplitude o x) * (mat.scheme o g).weight i) •
          mat.column ((mat.scheme o g).name i) x
        let wv := fun x => terminalCarrier (MainPacket.eventSine o) (arg o x)
        have heq :
            (fun x => ((mat.partition o g x * mat.amplitude o x * (mat.scheme o g).weight i) * wv x) •
              mat.column ((mat.scheme o g).name i) x) =
            (fun x => wv x • masked x) := by
          funext x
          dsimp only [masked]
          rw [smul_smul]
          exact congrArg (fun t : ℝ => t • mat.column ((mat.scheme o g).name i) x) (mul_comm _ _)
        change ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞
          (fun x => ((mat.partition o g x * mat.amplitude o x * (mat.scheme o g).weight i) * wv x) •
            mat.column ((mat.scheme o g).name i) x)
        rw [heq]
        exact pointwise wv masked (wave o) (hcolumn o g i)
      · have hz : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun _ : M => (0:E N)) := contMDiff_const
        simpa only [if_neg hname,zero_smul] using hz
    exact pointwise (fun _ => (s:ℝ)*μ/(2*C)) (fun x => ∑ j : κ, charged j x)
      contMDiff_const (ContMDiff.sum fun j _ => hj j)
  · let lifted (o : MainPacket.Event «ι» d) (x : M) :=
      let Dₓ := (tangentSpaceCastModel 𝓘(ℝ,E n) x).symm.toContinuousLinearMap
      dualTangentLift ((mvfderiv 𝓘(ℝ,E n) F x).comp Dₓ) (receiverFundedCovector mat o x Dₓ)
    have hl (o : MainPacket.Event «ι» d) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (lifted o) := by
      apply terminalReceiverLift_contMDiff mat F hF hi o
      intro x
      obtain ⟨e, he, hx, hs⟩ := hcopy x
      refine ⟨e, he, hx, ?_⟩
      exact ContDiffAt.sum fun g _ => hs o g
    let term := fun (o : MainPacket.Event «ι» d) x =>
      terminalPrimitiveFactor (MainPacket.eventSine o) (arg o x) • lifted o x
    have ht (o : MainPacket.Event «ι» d) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (term o) :=
      pointwise _ (lifted o) (factor o) (hl o)
    exact pointwise (fun _ => (s:ℝ)*μ^2) (fun x => ∑ o : MainPacket.Event «ι» d, term o x)
      contMDiff_const (ContMDiff.sum fun o _ => ht o)

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open TerminalMetricBudget
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram (packetPosition)

/-- The three physical contributions determine a single global update. Its centered
map and its uncentered, slope-normalized displacement use the same update, including
its value at the chart center even when zero does not belong to the window. -/
theorem terminal_update_of_three_physical_reads
    {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] {Patch : Type*}
    (Fpre main strong tangent : M → E N)
    (hpre : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Fpre)
    (patch : Patch → Set M) (hopen : ∀ i, IsOpen (patch i))
    (cover : ∀ x, ∃ i, x ∈ patch i)
    (hmain : ∀ i, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ main (patch i))
    (hstrong : ∀ i, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ strong (patch i))
    (htangent : ∀ i, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ tangent (patch i)) :
    let U := main + strong + tangent
    let Fnew := Fpre + U
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ U ∧
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Fnew ∧ Fnew - Fpre = U ∧
    ∀ {Reg Label Donor Copy : Type*} [Fintype Label] [Fintype Donor] [Fintype Copy]
      {d : ℕ} (w : Window Reg Label Donor Copy n d N)
      (e : OpenPartialHomeomorph M (E n)),
      EqOn (nativePosition (Fpre ∘ (e.symm : E n → M)) w.center w.scale) w.old w.domain →
      (∀ y ∈ w.domain, main (e.symm (w.point y)) =
        ((w.scale : ℝ) * w.μ) • w.main.position w.center w.scale y) →
      (∀ y ∈ w.domain, strong (e.symm (w.point y)) =
        ((w.scale : ℝ) * w.μ / (2*w.C)) • packetPosition Finset.univ w.b w.donorColumn y) →
      (∀ y ∈ w.domain, tangent (e.symm (w.point y)) =
        ((w.scale : ℝ) * w.μ^2) • w.tangent.position w.center w.scale y) →
      (∀ y ∈ w.domain, U (e.symm (w.point y)) = (w.scale : ℝ) • w.Z y) ∧
      EqOn (nativePosition (Fnew ∘ (e.symm : E n → M)) w.center w.scale)
        (fun y => (w.old + w.Z) y - (w.scale : ℝ)⁻¹ • U (e.symm w.center)) w.domain ∧
      EqOn (fun y => ((w.scale : ℝ)*w.μ)⁻¹ • (Fnew-Fpre) (e.symm (w.point y)))
        (fun y => w.μ⁻¹ • w.Z y) w.domain := by
  intro U Fnew
  have hU : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ U := by
    intro x
    obtain ⟨i, hx⟩ := cover x
    exact (((hmain i).add (hstrong i)).add (htangent i)).contMDiffAt ((hopen i).mem_nhds hx)
  have subF : Fnew - Fpre = U := by
    change Fpre + U - Fpre = U
    abel
  refine ⟨hU, hpre.add hU, subF, ?_⟩
  intro Reg Label Donor Copy _ _ _ d w e old hm hs ht
  have atPoint (y : E n) (hy : y ∈ w.domain) :
      U (e.symm (w.point y)) = (w.scale : ℝ) • w.Z y := by
    change main _ + strong _ + tangent _ =
      (w.scale : ℝ) • (w.μ • w.main.position w.center w.scale y +
        (w.μ/(2*w.C)) • packetPosition Finset.univ w.b w.donorColumn y +
        w.μ^2 • w.tangent.position w.center w.scale y)
    rw [hm y hy, hs y hy, ht y hy]
    simp only [smul_add, smul_smul, mul_div_assoc]
  refine ⟨atPoint, ?_, ?_⟩
  · intro y hy
    have horig := old hy
    change (w.scale : ℝ)⁻¹ • (Fpre (e.symm (w.point y)) - Fpre (e.symm w.center)) =
      w.old y at horig
    change (w.scale : ℝ)⁻¹ •
      ((Fpre (e.symm (w.point y)) + U (e.symm (w.point y))) -
       (Fpre (e.symm w.center) + U (e.symm w.center))) =
      (w.old y + w.Z y) - (w.scale : ℝ)⁻¹ • U (e.symm w.center)
    rw [atPoint y hy, ← horig]
    simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ w.scale.property.ne', one_smul]
    abel
  · intro y hy
    rw [subF]
    change ((w.scale : ℝ)*w.μ)⁻¹ • U (e.symm (w.point y)) = w.μ⁻¹ • w.Z y
    rw [atPoint y hy]
    simp only [mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ w.scale.property.ne', mul_one]

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper
open scoped ContDiff BigOperators Classical
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open TerminalMetricBudget Convergence.Smoothing

variable {n N : ℕ} {Reg Res Ord Ax Mode Site Donor Copy M : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- The terminal map on the manifold, using the three displacements at their
actual physical scales and the same preterminal map for the dual lift. -/
def terminalInstalledMap (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (Q : ∀ x : M, W x →ₗᵢ[ℝ] E N) (axis : Ax → M → E N)
    (mat : TerminalReceiverMaterials (↥«D».residual ⊕
      (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3)) Donor Copy M n N N)
    (Fpre : M → E N) (s : Scale) (μ C : ℝ) : M → E N :=
  Fpre + (terminalMainPhysical T «D» Q axis s μ + terminalStrongPosition mat s μ C +
    terminalTangentPosition mat Fpre s μ)

/-- The installed map is smooth from the masked acceleration slots, the
charged columns and the funded covectors. Every compatible native window
reads this one map with its material center offset. -/
theorem terminal_installation_of_physical_materials
    (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (Q : ∀ x : M, W x →ₗᵢ[ℝ] E N) (axis : Ax → M → E N)
    (mat : TerminalReceiverMaterials (↥«D».residual ⊕
      (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3)) Donor Copy M n N N)
    (Fpre : M → E N) (s : Scale) (μ C : ℝ)
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Fpre)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) Fpre x))
    (hslow : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow)
    (hcos : ∀ j ∈ «D».residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞
      (fun x => «D».residualMask j x • Q x (T.cosAccel j x h)))
    (hsin : ∀ j ∈ «D».residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞
      (fun x => «D».residualMask j x • Q x (T.sinAccel j x h)))
    (hmaster : ∀ i ∈ «D».axes, ∀ σ ∈ «D».sites i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞
      (fun x => «D».cutoff σ x • axis i x))
    (hphase : ∀ o, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (mat.phase o))
    (hcolumn : ∀ o g (i : Fin (mat.scheme o g).count),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun x =>
        ((mat.partition o g x * mat.amplitude o x) * (mat.scheme o g).weight i) •
          mat.column ((mat.scheme o g).name i) x))
    (hcopy : ∀ p : M, ∃ e : OpenPartialHomeomorph M (E n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M ∧ p ∈ e.source ∧ ∀ o g,
      ContDiffAt ℝ ∞ (fun z =>
        let x := e.symm z
        let Iₓ := inverseChartDifferential e z
        (mat.partition o g x * mat.amplitude o x) • (mat.scheme o g).remainder
          ((mat.leftFirst o x).comp Iₓ) ((mat.rightFirst o x).comp Iₓ)
          ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp Iₓ)
          ((mat.shiftFirst o g x).comp Iₓ) ((mat.stepFirst o g x).comp Iₓ)) (e p)) :
    let U := terminalMainPhysical T «D» Q axis s μ + terminalStrongPosition mat s μ C +
      terminalTangentPosition mat Fpre s μ
    let Fnew := terminalInstalledMap T «D» Q axis mat Fpre s μ C
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ U ∧ ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Fnew ∧
    Fnew - Fpre = U ∧
    ∀ (w : Window Reg (↥«D».residual ⊕
        (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3)) Donor Copy n N N)
      (e : OpenPartialHomeomorph M (E n)) (Ω : Set (E n)),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M → IsOpen Ω → Ω ⊆ e.target →
      IsOpen w.domain → MapsTo w.point w.domain Ω →
      w.scale = s → w.μ = μ → w.C = C →
      w.main = InstalledPacket.packet
        (terminalFourierChartData T (e.symm : E n → M))
        (terminalDebitChartData «D» (e.symm : E n → M))
        (fun z => Q (e.symm z)) (fun i z => axis i (e.symm z)) →
      (∀ y ∈ w.domain, ∀ i ∈ «D».axes, ‖axis i (e.symm (w.point y))‖ = 1) →
      EqOn w.old (nativePosition (Fpre ∘ (e.symm : E n → M)) w.center w.scale) w.domain →
      (∀ y ∈ w.domain, ∀ ξ : StrongDual ℝ (E n),
        w.lift (w.point y) ((InnerProductSpace.toDual ℝ (E n)).symm ξ) =
          dualTangentLift (fderiv ℝ w.old y) ξ) →
      mat.Reads w e Ω →
      (∀ y ∈ w.domain, U (e.symm (w.point y)) = (w.scale : ℝ) • w.Z y) ∧
      EqOn (nativePosition (Fnew ∘ (e.symm : E n → M)) w.center w.scale)
        (fun y => (w.old + w.Z) y - (w.scale : ℝ)⁻¹ • U (e.symm w.center)) w.domain ∧
      EqOn (fun y => ((w.scale : ℝ)*w.μ)⁻¹ • (Fnew-Fpre) (e.symm (w.point y)))
        (fun y => w.μ⁻¹ • w.Z y) w.domain := by
  intro U Fnew
  have hm := terminalMainPhysical_contMDiff T «D» Q axis s μ hslow hcos hsin hmaster
  obtain ⟨hs, ht⟩ :=
    terminalReceiverPositions_contMDiff mat Fpre s μ C hF hi hphase hcolumn hcopy
  have hU : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ U := (hm.add hs).add ht
  have hsub : Fnew - Fpre = U := by
    change Fpre + U - Fpre = U
    abel
  refine ⟨hU, hF.add hU, hsub, ?_⟩
  intro w e Ω he hΩ hΩe ho hmap hscale hμ hC hpacket haxis hold hlift hr
  obtain ⟨strong, tangent⟩ :=
    terminalReceiverPositions_native_read mat Fpre w e he Ω hΩ hΩe ho hmap hF hi
      hphase hold hlift hr
  apply (terminal_update_of_three_physical_reads Fpre
    (terminalMainPhysical T «D» Q axis s μ) (terminalStrongPosition mat s μ C)
    (terminalTangentPosition mat Fpre s μ) hF (fun _ : Unit => (univ : Set M))
    (fun _ => isOpen_univ) (fun x => ⟨(), mem_univ x⟩)
    (fun _ => hm.contMDiffOn) (fun _ => hs.contMDiffOn) (fun _ => ht.contMDiffOn)).2.2.2
    w e hold.symm
  · intro y hy
    rw [← hscale, ← hμ, hpacket]
    exact terminalMainPhysical_native_read T «D» Q axis (e.symm : E n → M)
      w.center w.scale w.μ y (haxis y hy)
  · intro y hy
    rw [← hscale, ← hμ, ← hC]
    exact strong hy
  · intro y hy
    rw [← hscale, ← hμ]
    exact tangent hy

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open NativeAccelerationJets DonorGramJets TerminalMetricBudget
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram (packetPosition)

/-- The three actual position prices are fixed before the terminal amplitude
and width. The width occurs in the uncentered physical value and cancels
from its coordinate differential. -/
theorem terminalDisplacement_low_order
    {n d N : ℕ} {Reg Label Donor Copy M : Type*}
    [Fintype Label] [Fintype Donor] [Fintype Copy]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (mainPrice strongPrice tangentPrice : ℝ) (U : M → E N)
    (w : Window Reg Label Donor Copy n d N) (e : OpenPartialHomeomorph M (E n))
    (hO : IsOpen w.domain) (hS : w.observations ⊆ w.domain)
    (strength : 1 ≤ w.C) (positive : 0 ≤ w.μ) (small : w.μ ≤ 1)
    (main : JetBudget 1 nativeScale w.domain w.observations
      (w.main.position w.center w.scale) mainPrice)
    (strong : JetBudget 1 nativeScale w.domain w.observations
      (packetPosition Finset.univ w.b w.donorColumn) strongPrice)
    (tangent : JetBudget 1 nativeScale w.domain w.observations
      (w.tangent.position w.center w.scale) tangentPrice)
    (read : ∀ y ∈ w.domain, U (e.symm (w.point y)) = (w.scale:ℝ) • w.Z y) :
    let K := mainPrice + strongPrice + tangentPrice
    JetBudget 1 nativeScale w.domain w.observations w.Z (w.μ*K) ∧
      ∀ y ∈ w.observations,
        ‖U (e.symm (w.point y))‖ ≤ (w.scale:ℝ)*(w.μ*K) ∧
        ‖fderiv ℝ (U ∘ (e.symm : E n → M)) (w.point y)‖ ≤ w.μ*K := by
  intro K
  have denom : 0 < 2*w.C := by linarith only [strength]
  have strongFactor : w.μ/(2*w.C) ≤ w.μ := (div_le_iff₀ denom).2 (by
    have extra := mul_nonneg positive (show 0 ≤ 2*w.C-1 by linarith only [strength])
    linarith only [extra])
  have tangentFactor : w.μ^2 ≤ w.μ := by
    nlinarith only [mul_nonneg positive (sub_nonneg.mpr small)]
  have all := JetBudget.add hO hS
    (JetBudget.add hO hS (JetBudget.const_smul hO hS w.μ main)
      (JetBudget.const_smul hO hS (w.μ/(2*w.C)) strong))
    (JetBudget.const_smul hO hS (w.μ^2) tangent)
  have price :
      |w.μ| * mainPrice + |w.μ/(2*w.C)| * strongPrice + |w.μ^2| * tangentPrice ≤ w.μ*K := by
    rw [abs_of_nonneg positive, abs_of_nonneg (div_nonneg positive denom.le), abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ w.μ*mainPrice + w.μ*strongPrice + w.μ*tangentPrice :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right strongFactor strong.2.1))
          (mul_le_mul_of_nonneg_right tangentFactor tangent.2.1)
      _ = _ := by dsimp only [K]; ring
  have budget : JetBudget 1 nativeScale w.domain w.observations w.Z (w.μ*K) := all.le price
  refine ⟨budget,?_⟩
  let f := U ∘ (e.symm : E n → M)
  have eq : EqOn (fun z => f (w.center + (w.scale:ℝ) • z)) ((w.scale:ℝ) • w.Z) w.domain :=
    fun y hy => read y hy
  have scaled := JetBudget.const_smul hO hS (w.scale:ℝ) budget
  intro y hy
  have at0 : ‖w.Z y‖ ≤ w.μ*K := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using budget.2.2 0 (by omega) y hy
  constructor
  · rw [read y (hS hy), norm_smul, Real.norm_of_nonneg w.scale.property.le]
    exact mul_le_mul_of_nonneg_left at0 w.scale.property.le
  · have at1 : ‖iteratedFDeriv ℝ 1 ((w.scale:ℝ) • w.Z) y‖ ≤ (w.scale:ℝ)*(w.μ*K) := by
      simpa only [nativeScale, pow_one, one_mul, abs_of_pos w.scale.property] using scaled.2.2 1 le_rfl y hy
    have same := ((eq.eventuallyEq_of_mem (hO.mem_nhds (hS hy))).iteratedFDeriv ℝ 1).eq_of_nhds
    have pull := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
      f w.center (inv_ne_zero w.scale.property.ne') 1 y
    simp only [inv_inv, pow_one] at pull
    rw [← same, pull, norm_smul, Real.norm_of_nonneg w.scale.property.le, norm_iteratedFDeriv_one] at at1
    exact le_of_not_gt (fun bigger => (not_lt_of_ge at1) (mul_lt_mul_of_pos_left bigger w.scale.property))

/-- Cover the manifold by observed material points of the actual windows.
The common ceiling remains uniform if the chart, its center, and the finite
label types vary. The derivative is in each original physical chart. -/
theorem terminalDisplacement_low_order_on_cover
    {n N : ℕ} {Patch M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {Reg Label Donor Copy : Patch → Type*}
    [∀ l, Fintype (Label l)] [∀ l, Fintype (Donor l)] [∀ l, Fintype (Copy l)]
    {d : Patch → ℕ} (mainPrice strongPrice tangentPrice : ℝ)
    (U : M → E N) (s : Scale) (μ : ℝ) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (w : ∀ l, Window (Reg l) (Label l) (Donor l) (Copy l) n (d l) N)
    (e : Patch → OpenPartialHomeomorph M (E n))
    (width : ∀ l, (w l).scale = s) (slope : ∀ l, (w l).μ = μ)
    (strength : ∀ l, 1 ≤ (w l).C) (buffer : ∀ l, IsOpen (w l).domain)
    (inside : ∀ l, (w l).observations ⊆ (w l).domain)
    (main : ∀ l, JetBudget 1 nativeScale (w l).domain (w l).observations
      ((w l).main.position (w l).center (w l).scale) mainPrice)
    (strong : ∀ l, JetBudget 1 nativeScale (w l).domain (w l).observations
      (packetPosition Finset.univ (w l).b (w l).donorColumn) strongPrice)
    (tangent : ∀ l, JetBudget 1 nativeScale (w l).domain (w l).observations
      ((w l).tangent.position (w l).center (w l).scale) tangentPrice)
    (read : ∀ l y, y ∈ (w l).domain →
      U ((e l).symm ((w l).point y)) = ((w l).scale:ℝ) • (w l).Z y)
    (cover : ∀ p : M, ∃ l y, y ∈ (w l).observations ∧ (e l).symm ((w l).point y) = p) :
    let K := mainPrice + strongPrice + tangentPrice
    (∀ p, ‖U p‖ ≤ (s:ℝ)*(μ*K)) ∧
      ∀ l y, y ∈ (w l).observations → ‖fderiv ℝ (U ∘ ((e l).symm : E n → M)) ((w l).point y)‖ ≤ μ*K := by
  intro K
  have localBounds (l : Patch) :=
    terminalDisplacement_low_order mainPrice strongPrice tangentPrice U (w l) (e l)
      (buffer l) (inside l) (strength l) ((slope l).symm ▸ hμ) ((slope l).symm ▸ hμ₁)
      (main l) (strong l) (tangent l) (read l)
  constructor
  · intro p
    obtain ⟨l,y,hy,rfl⟩ := cover p
    simpa only [width l, slope l] using ((localBounds l).2 y hy).1
  · intro l y hy
    simpa only [slope l] using ((localBounds l).2 y hy).2

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Topology Set
open scoped Bundle Manifold ContDiff NNReal

namespace CriticalEmbedding.Installation.FiniteInstallationFamily

/-- A single height-margin payment from the initial H2 graph to the actual
last pulse followed by the physical terminal displacement. The two profile
prices and the initial chart floor determine the amplitude threshold before
the choice of horizontal graph, material, scales and terminal displacement. -/
theorem exists_uniform_global_terminal_embedding
    {n m k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (hn : 7≤n) (g : Reference.Draft.Metric n M) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hib : Function.Injective b)
    (hdb : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (δ : ℝ) (hδ : 0<δ) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distG := fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal
    ∃ cb > (0:ℝ), ∃ db > (0:ℝ), ∀ a Kpre Kterm : ℝ, 0<a → 0≤Kpre → 0≤Kterm →
    ∃ AEmb > (0:ℝ), ∀ {«ι» : Type*} (chart : «ι» → OpenPartialHomeomorph M (E n))
      (patch : «ι» → Set (E n)), (∀ l, chart l ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) →
      (∀ l, patch l ⊆ (chart l).target) → (∀ x : M, ∃ l, ∃ z ∈ patch l, (chart l).symm z=x) →
    ∀ (u : M → E (2*n-1)) (data : Recipe M m k) (cols : InitialColumns M (criticalDim n) m k)
      (r : Fin m → Scale) (slope : Fin m → ℝ) (rp : Scale) (up : ℝ)
      (U : M → E (criticalDim n)) (A : ℝ) (r₀ s : Scale) (μ : ℝ),
      0<A → A<AEmb → (r₀:ℝ)≤1 → (s:ℝ)≤r₀ → 0≤μ → μ≤A →
      let initial := initialCriticalGraph hn δ u b
      let pre := (realize (n:=n) data cols initial r slope rp up (m+1)).F
      let next := pre+U
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial →
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ pre →
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ U →
      (∀ x v, |originalResidual g initial x v v| ≤ (1/2:ℝ)*g.inner x v v) →
      (∀ l z, z ∈ patch l → ∀ v : E n,
        a*‖v‖ ≤ ‖fderiv ℝ (initial ∘ ((chart l).symm : E n → M)) z v‖) →
      (∀ x, ‖pre x-initial x‖ ≤ Kpre*A*(r₀:ℝ)) →
      (∀ l z, z ∈ patch l → ‖fderiv ℝ (pre ∘ ((chart l).symm : E n → M)) z -
        fderiv ℝ (initial ∘ ((chart l).symm : E n → M)) z‖ ≤ Kpre*A) →
      (∀ x, ‖U x‖ ≤ (s:ℝ)*μ*Kterm) →
      (∀ l z, z ∈ patch l → ‖fderiv ℝ (U ∘ ((chart l).symm : E n → M)) z‖ ≤ μ*Kterm) →
      (∀ x, ‖next x-initial x‖ ≤ (Kpre+Kterm)*A*(r₀:ℝ)) ∧
      (∀ x, ‖mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (next-initial) x‖ ≤
        (2/a)*(Kpre+Kterm)*A) ∧
      Reference.Draft.heightMargins next distG (cb/2) (db/2) ∧ IsClosedEmbedding next := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distG
  obtain ⟨ch,dh,height⟩ := Reference.exists_heightMargins_of_injective_immersion g b
    (hb.of_le (by simp)) hib hdb
  let cb := δ*ch
  let db := δ*dh
  have hcb : 0<cb := mul_pos hδ height.1
  have hdb' : 0<db := mul_pos hδ height.2.1
  refine ⟨cb,hcb,db,hdb',?_⟩
  intro a Kpre Kterm ha hpre hterm
  let Vcost := Kpre+Kterm
  let Dcost := (2/a)*Vcost
  have hV : 0≤Vcost := add_nonneg hpre hterm
  have hD : 0≤Dcost := mul_nonneg (div_nonneg (by norm_num) ha.le) hV
  have dv : 0<1+Vcost := by linarith
  have dd : 0<1+Dcost := by linarith
  let AEmb := min ((cb/2)/(1+Dcost)) ((db/4)/(1+Vcost))
  refine ⟨AEmb,lt_min (div_pos (half_pos hcb) dd) (div_pos (div_pos hdb' (by norm_num)) dv),?_⟩
  intro «ι» chart patch he htarget cover u data cols r slope rp up U A r₀ s μ
    hA hsmall hr₀ hs hμ hμA initial pre next hi hp hU half lower pval pder uval uder
  have hnext : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ next := hp.add hU
  have value (x : M) : ‖next x-initial x‖ ≤ Vcost*A*(r₀:ℝ) := by
    have hμr : (s:ℝ)*μ ≤ (r₀:ℝ)*A := mul_le_mul hs hμA hμ r₀.property.le
    have hu := (uval x).trans (mul_le_mul_of_nonneg_right hμr hterm)
    have sum : next x-initial x = (pre x-initial x)+U x := by
      change (pre x + U x) - initial x = (pre x - initial x) + U x
      abel
    calc
      ‖next x-initial x‖ = ‖(pre x-initial x)+U x‖ := congrArg norm sum
      _ ≤ ‖pre x-initial x‖+‖U x‖ := norm_add_le _ _
      _ ≤ Kpre*A*(r₀:ℝ) + ((r₀:ℝ)*A)*Kterm := add_le_add (pval x) hu
      _ = Vcost*A*(r₀:ℝ) := by dsimp only [Vcost]; ring
  have dchart (l : «ι») (z : E n) (hz : z ∈ patch l) :
      ‖fderiv ℝ (next ∘ ((chart l).symm : E n → M)) z -
        fderiv ℝ (initial ∘ ((chart l).symm : E n → M)) z‖ ≤ Vcost*A := by
    let inv := ((chart l).symm : E n → M)
    have regular (f : M → E (criticalDim n)) (hf : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ f) :
        DifferentiableAt ℝ (f ∘ inv) z :=
      ((hf _).comp z (contMDiffAt_symm_of_mem_maximalAtlas (he l) (htarget l hz))).contDiffAt.differentiableAt (by simp)
    have sum : fderiv ℝ (next ∘ inv) z - fderiv ℝ (initial ∘ inv) z =
        (fderiv ℝ (pre ∘ inv) z - fderiv ℝ (initial ∘ inv) z) + fderiv ℝ (U ∘ inv) z := by
      change fderiv ℝ ((pre ∘ inv)+(U ∘ inv)) z - _ = _
      rw [fderiv_add (regular pre hp) (regular U hU)]
      abel
    change ‖fderiv ℝ (next ∘ inv) z - fderiv ℝ (initial ∘ inv) z‖ ≤ Vcost*A
    rw [sum]
    apply (norm_add_le _ _).trans
    exact (add_le_add (pder l z hz) ((uder l z hz).trans (mul_le_mul_of_nonneg_right hμA hterm))).trans_eq
      (by dsimp only [Vcost]; ring)
  have deriv := intrinsic_increment_bound_of_initial_chart_lower g chart he patch htarget cover
    a Vcost A ha hV hA.le initial next (hi.of_le (by simp)) (hnext.of_le (by simp)) lower
    (initial_derivative_sq_of_half_residual g initial half) dchart
  refine ⟨value,deriv,?_⟩
  have startMargin : Reference.Draft.heightMargins initial distG cb db :=
    initialCriticalGraph_heightMargins hn hδ u height
  let c : ℝ≥0 := ⟨cb/2,(half_pos hcb).le⟩
  have hc : (c:ℝ)<cb := half_lt_self hcb
  have hd : 2*(db/4)<db := by linarith only [hdb']
  have dmul := (lt_div_iff₀ dd).mp (hsmall.trans_le (min_le_left _ _))
  have vmul := (lt_div_iff₀ dv).mp (hsmall.trans_le (min_le_right _ _))
  have dcap : Dcost*A ≤ (c:ℝ) := by change Dcost*A ≤ cb/2; nlinarith only [dmul,hA]
  have vcap : Vcost*A*(r₀:ℝ) ≤ db/4 := calc
    _ ≤ Vcost*A := mul_le_of_le_one_right (mul_nonneg hV hA.le) hr₀
    _ ≤ db/4 := by nlinarith only [vmul,hA]
  let e := next-initial
  have hreg : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) 1 e := (hnext.sub hi).of_le (by simp)
  have kept := Reference.heightMargins_add_of_mfderiv_bound g hreg c hc hd
    (fun x => (value x).trans vcap) (fun x => (deriv x).trans dcap) startMargin
  have restore : (fun x => initial x + e x) = next := by
    funext x
    change initial x+(next x-initial x)=next x
    abel
  have cprice : cb-(c:ℝ)=cb/2 := by change cb-cb/2=cb/2; ring
  have dprice : db-2*(db/4)=db/2 := by ring
  have paid : Reference.Draft.heightMargins next distG (cb/2) (db/2) := by
    simpa only [restore,cprice,dprice] using kept
  exact ⟨paid,hnext.continuous.isClosedEmbedding (Reference.injective_of_heightMargins paid)⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

variable {M : Type*} {n d m k N : ℕ}
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The horizontal normal of the prescribed reference immersion enters the
critical target through the horizontal polar of this H2 witness and graphLeft. -/
def actualHeightWeakReader (hN : d+(m+1)=N) (P u : M → E d)
    (door : ProjectionDoor (n:=n) P u) (x : M) :
    normalSpace (I:=𝓘(ℝ,E n)) P x →ₗᵢ[ℝ] E N :=
  hN ▸ graphHorizontalReader (m+1) (horizontalPolarReader P u door x)

private theorem actualHeightWeakReader_mem (hN : d+(m+1)=N) (P u : M → E d)
    (b : M → E (m+1)) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (door : ProjectionDoor (n:=n) P u) (x : M) (z : normalSpace (I:=𝓘(ℝ,E n)) P x) :
    actualHeightWeakReader hN P u door x z ∈
      normalSpace (I:=𝓘(ℝ,E n)) (initialHeightGraph hN δ u b) x := by
  subst N
  rw [initialHeightGraph_eq_reference rfl δ u b]
  change graphHorizontalReader (m+1) (horizontalPolarReader P u door x) z ∈
    normalSpace (I:=𝓘(ℝ,E n)) (Reference.referenceGraph u b δ) x
  rw [actualGraphNormal_eq u b δ hu hb hi x]
  exact (graphHorizontalReader_range (actualGraphSlope u b δ hi x) (horizontalPolarReader P u door x) z).1

private theorem actualHeightWeakReader_slots (hN : d+(m+1)=N) (data : Recipe M m k)
    (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x) :
    let cols := actualHeightColumns hN data P u b δ hi door v hv
    let seed := actualHeightWeakReader hN P u door
    (∀ i x, seed x (activeWeak data P v hv i x) = cols.weak i x) ∧
    ∀ x z, (∀ i, inner ℝ (cols.measured i x) (seed x z) = 0) ∧
      inner ℝ (cols.spare x) (seed x z) = 0 := by
  subst N
  intro cols seed
  refine ⟨fun _ _ => rfl,?_⟩
  intro x z
  have orth := (graphHorizontalReader_range (actualGraphSlope u b δ hi x)
    (horizontalPolarReader P u door x) z).2
  exact ⟨fun i => orth _ (principalGraphAxis_in_range _ i.castSucc),
    orth _ (principalGraphAxis_in_range _ (Fin.last m))⟩

/-- The global weak reader for the actual last state. At each point only the
normal to the initial graph is passed to its accumulated operator. -/
def sameHistoryTerminalWeakIsometry
    (hN : d+(m+1)=N) (data : Recipe M m k)
    (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (hvUnit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x)=1)
    (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ)
    (doors : let cols := actualHeightColumns hN data P u b δ hi door v hv
      let st := realize (n:=n) data cols (initialHeightGraph hN δ u b) r μ rp up
      ∀ j ≤ m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F) (x : M) :
    normalSpace (I:=𝓘(ℝ,E n)) P x →ₗᵢ[ℝ] E N :=
  let cols := actualHeightColumns hN data P u b δ hi door v hv
  let F := initialHeightGraph hN δ u b
  let seed := actualHeightWeakReader hN P u door x
  let into := seed.toLinearMap.codRestrict (normalSpace (I:=𝓘(ℝ,E n)) F x)
    (actualHeightWeakReader_mem hN P u b δ hu hb hi door x)
  let valid := actualHeightColumns_valid hN data P u b δ hu hb hi door v hv hw hvUnit
  let carry := realize_carries data cols F r μ rp up valid doors (m+1)
  (carry.normalIsometry x).comp (into.isometryOfInner (fun z w => seed.inner_map_map z w))

/-- All four Fourier slots use this same post-pulse reader. The actual
measured axes and spare remain perpendicular to its whole image, including
reference directions outside the finite list of registered weak columns. -/
theorem sameHistoryTerminalWeakIsometry_spec
    (hN : d+(m+1)=N) (data : Recipe M m k)
    (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → E d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (hvUnit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x)=1)
    (r : Fin m → Scale) (μ : Fin m → ℝ) (rp : Scale) (up : ℝ)
    (doors : let cols := actualHeightColumns hN data P u b δ hi door v hv
      let st := realize (n:=n) data cols (initialHeightGraph hN δ u b) r μ rp up
      ∀ j ≤ m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F) :
    let cols := actualHeightColumns hN data P u b δ hi door v hv
    let post := realize (n:=n) data cols (initialHeightGraph hN δ u b) r μ rp up (m+1)
    let Q := sameHistoryTerminalWeakIsometry hN data P u b δ hu hb hi door v hv
      hw hvUnit r μ rp up doors
    (∀ x z, Q x z = post.G x (actualHeightWeakReader hN P u door x z)) ∧
    (∀ x z, Q x z ∈ normalSpace (I:=𝓘(ℝ,E n)) post.F x) ∧
    (∀ i x, Q x (activeWeak data P v hv i x) = post.read (cols.weak i) x) ∧
    (∀ i x z, inner ℝ (post.read (cols.measured i) x) (Q x z) = 0) ∧
    (∀ x z, inner ℝ (post.read cols.spare x) (Q x z) = 0) := by
  intro cols post Q
  let F := initialHeightGraph hN δ u b
  let seed := actualHeightWeakReader hN P u door
  have valid := actualHeightColumns_valid hN data P u b δ hu hb hi door v hv hw hvUnit
  have carry : Carries (n:=n) F post := realize_carries data cols F r μ rp up valid doors (m+1)
  have mem (x : M) (z : normalSpace (I:=𝓘(ℝ,E n)) P x) :
      seed x z ∈ normalSpace (I:=𝓘(ℝ,E n)) F x :=
    actualHeightWeakReader_mem hN P u b δ hu hb hi door x z
  have readQ (x : M) (z : normalSpace (I:=𝓘(ℝ,E n)) P x) :
      Q x z = post.G x (seed x z) := rfl
  obtain ⟨oldWeak,oldAxes⟩ := actualHeightWeakReader_slots hN data P u b δ hi door v hv
  refine ⟨readQ,fun x z => carry.mem x (seed x z) (mem x z),?_,?_,?_⟩
  · intro i x
    exact (readQ x _).trans (congrArg (post.G x) (oldWeak i x))
  · intro i x z
    rw [readQ]
    exact (carry.inner_eq x (cols.measured i x) (seed x z) (valid.measured_mem i x)
      (mem x z)).trans ((oldAxes x z).1 i)
  · intro x z
    rw [readQ]
    exact (carry.inner_eq x (cols.spare x) (seed x z) (valid.spare_mem x)
      (mem x z)).trans (oldAxes x z).2

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

variable {M : Type*} {n m k : ℕ}
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The weak reader for the critical graph in the preterminal H2 history.
It is determined on every reference normal by the last operator of that
history, including the pulse. -/
theorem exists_same_history_critical_terminal_weak_isometry
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (data : Recipe M m k)
    (P u : M → E (2*n-1)) (b : M → E (2*n+1)) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u)
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x))
    (gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
      (normalSpace (I:=𝓘(ℝ,E n)) P x).starProjection‖ ≤ (1/2:ℝ))
    (v : Fin k → M → E (2*n-1))
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=𝓘(ℝ,E n)) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (hunit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x)=1)
    (r : Fin m → Scale) (s : Scale) (L : ℝ) :
    let initial : M → E (criticalDim n) := initialCriticalGraph hn δ u b
    let hs := (Reference.Phase1Check.reference_inventory n hn).1
    let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
    let hN := (congrArg ((2*n-1)+·) room).trans hs
    let door : ProjectionDoor (n:=n) P u := fun x => (gap x).trans_lt (by norm_num)
    let bank : InitialColumns M (criticalDim n) m k :=
      actualHeightColumns hN data P u (room.symm ▸ padHeight hr b) δ hi door v hv
    let actual : ℕ → State M (criticalDim n) :=
      realize (n:=n) (N:=criticalDim n) data bank initial r (fun i => L*(r i:ℝ)) s (L*(s:ℝ))
    (∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F) →
    ∃ Q : ∀ x : M, normalSpace (I:=𝓘(ℝ,E n)) P x →ₗᵢ[ℝ] E (criticalDim n),
      (∀ x z, Q x z = (actual (m+1)).G x (actualHeightWeakReader hN P u door x z)) ∧
      (∀ x z, Q x z ∈ normalSpace (I:=𝓘(ℝ,E n)) (actual (m+1)).F x) ∧
      (∀ i x, Q x (activeWeak data P v hv i x) = (actual (m+1)).read (bank.weak i) x) ∧
      (∀ i x z, inner ℝ ((actual (m+1)).read (bank.measured i) x) (Q x z) = 0) ∧
      (∀ x z, inner ℝ ((actual (m+1)).read bank.spare x) (Q x z) = 0) := by
  intro initial hs hr hN door bank actual doors
  let b' : M → E (m+1) := room.symm ▸ padHeight hr b
  have h0 : initialHeightGraph hN δ u b' = initial := recast_height room hs δ u (padHeight hr b)
  have pad : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E ((n-2)*(n-1)/2)) ∞ (padHeight hr b) := by
    unfold padHeight
    exact ContinuousLinearMap.contMDiff _ |>.comp hb
  have castSmooth {a q : ℕ} (e : a=q) (y : M → E q)
      (reg : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E q) ∞ y) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E a) ∞ (e.symm ▸ y) := by subst q; exact reg
  have hheight : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b' := castSmooth room _ pad
  let μ := fun i : Fin m => L*(r i:ℝ)
  let post := realize (n:=n) data bank (initialHeightGraph hN δ u b') r μ s (L*(s:ℝ))
  have same : post = actual :=
    congrArg (fun f : M → E (criticalDim n) => realize (n:=n) data bank f r μ s (L*(s:ℝ))) h0
  have dw : ∀ j≤m, ProjectionDoor (n:=n) (post j).F (post (j+1)).F := same.symm ▸ doors
  let Q := sameHistoryTerminalWeakIsometry hN data P u b' δ hu hheight hi door v hv
    hw hunit r μ s (L*(s:ℝ)) dw
  refine ⟨Q,?_⟩
  rw [← same]
  exact sameHistoryTerminalWeakIsometry_spec hN data P u b' δ hu hheight hi door v hv
    hw hunit r μ s (L*(s:ℝ)) dw

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open PolarGap NativeAccelerationJets

variable {n N m k : ℕ}
local notation "Xₑ" => EuclideanSpace ℝ (Fin n)
local notation "Vₑ" => EuclideanSpace ℝ (Fin N)

/-- Transport one more normal field along the *given* ordinary states.
The ordinary construction's own first jets, raw estimates and adjacent
gaps suffice; the passive field never changes a displacement or a width. -/
private theorem exists_extra_ordinary_price (J : ℕ) (φ : Fin m → Xₑ → ℝ)
    (Ω : ℕ → Set Xₑ) (K : Fin m → Set Xₑ) (ho : ∀ j, IsOpen (Ω j))
    (hc : ∀ i, IsCompact (K i)) (ins : ∀ i, K i ⊆ Ω i.val)
    (nest : ∀ i, Ω (i.val+1) ⊆ K i) (phase : ∀ i, ContDiffOn ℝ ∞ (φ i) (Ω 0))
    (B a P H : ℝ) (ha : 0<a) (hP : 0≤P) (hH : 0≤H) :
    ∀ j≤m, ∃ C>0, ∀ (data : Recipe Xₑ m k), data.phase=φ →
      ∀ (cols : InitialColumns Xₑ N m k) (F X : Xₑ → Vₑ)
        (r₀ : Scale) (r : Fin m → Scale) (L e₀ : ℝ),
      (r₀:ℝ)≤1 → (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) →
      let weak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) j
      (∀ p≤m, OrdinaryPrefixBound J p data cols weak F Ω r₀ r L B a e₀ P) →
      ContDiffOn ℝ ∞ X (Ω 0) → WeightedJetBound (J+1) r₀ (Ω 0) X H →
      (∀ x∈Ω 0, X x∈firstJetNormal (fderiv ℝ F x)) →
      ContDiffOn ℝ ∞ (st.read X) (Ω j) ∧
        WeightedJetBound (J+1) (previousWidth r₀ r j) (Ω j) (st.read X) C ∧
        ∀ x∈Ω j, st.read X x∈firstJetNormal (fderiv ℝ st.F x) := by
  classical
  have nested (j : ℕ) (hj : j≤m) : Ω j ⊆ Ω 0 := by
    induction j with
    | zero => exact Subset.rfl
    | succ j ih =>
      let i : Fin m := ⟨j,by omega⟩
      exact ((nest i).trans (ins i)).trans (ih (by omega))
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨H+1,by positivity,?_⟩
    intro data _ cols F X r₀ r L e₀ _ _ weak st stages smooth raw normal
    exact ⟨smooth,fold_weighted le_rfl le_rfl Subset.rfl (by linarith : H≤H+1) raw,normal⟩
  | succ j ih =>
    intro hj
    let i : Fin m := ⟨j,by omega⟩
    obtain ⟨V,hV,prior⟩ := ih (by omega)
    let W := max P V
    have pW : P≤W := le_max_left _ _
    have vW : V≤W := le_max_right _ _
    obtain ⟨Z,hZ,turn⟩ := exists_circle_working_material_prices (rv:=N)
      (J+1) (φ i) (K i) (Ω j) (hc i) (ho _) (ins i)
      ((phase i).mono (nested j i.isLt.le)) W (hP.trans pW)
    let «D» := max P Z
    have pD : P≤«D» := le_max_left _ _
    have zD : Z≤«D» := le_max_right _ _
    have ha' := floor_pos B a ha j
    obtain ⟨C,hC,polar⟩ := exists_adjacent_normal_material_prices (n:=n) (N:=N)
      (J+1) (ordinaryReserves B a j).1 (ordinaryReserves B a j).2 «D» ha' (hP.trans pD)
    refine ⟨C,hC,?_⟩
    intro data hφ cols F X r₀ r L e₀ one down weak post stages smooth raw normal
    have carried := prior data hφ cols F X r₀ r L e₀ one down stages smooth raw normal
    subst φ
    let slopes := fun i : Fin m => L*(r i:ℝ)
    let st := ordinaryPrefix (n:=n) data cols F r slopes j
    have old := stages j i.isLt.le
    have new := stages (j+1) hj
    have eqpost : post = ordinaryStep (n:=n) data cols st i (r i) (slopes i) := by
      change ordinaryPrefix (n:=n) data cols F r slopes (j+1) = _
      have hjm : j<m := i.isLt
      simp only [ordinaryPrefix,dite_eq_left hjm] <;> rfl
    have width : previousWidth r₀ r (j+1)=r i := previousWidth_succ r₀ r i
    have sub : Ω (j+1) ⊆ Ω j := (nest i).trans (ins i)
    have small := (down i).trans ((prefix_width_le r₀ r down j i.isLt.le).trans one)
    have g₀ : J+1≤ordinaryGrade J m j := by unfold ordinaryGrade; omega
    have g₁ : J+1≤ordinaryGrade J m (j+1) := by unfold ordinaryGrade; omega
    have e := old.materials (.inl i)
    have p := old.materials (.inr (.inl ()))
    let rotated := fun x => circleRotation (st.read (cols.measured i) x) (st.read cols.spare x)
      ((r i:ℝ)⁻¹*data.phase i x) (st.read X x)
    have turnPaid := turn (r i) small (Ω (j+1)) (nest i) (st.read (cols.measured i))
      (st.read cols.spare) (st.read X) e.1 p.1 carried.1
      (fold_weighted g₀ (down i) sub pW e.2.1)
      (fold_weighted g₀ (down i) sub pW p.2.1)
      (fold_weighted le_rfl (down i) sub vW carried.2.1)
    have rn (x : Xₑ) (hx : x∈Ω (j+1)) : rotated x∈firstJetNormal (fderiv ℝ st.F x) :=
      circleRotation_mem _ _ _ _ _ (e.2.2 x (sub hx)) (p.2.2 x (sub hx)) (carried.2.2 x (sub hx))
    have eqRead : post.read X = fun x => actualPolarOperator (firstJetNormal (fderiv ℝ post.F x)).starProjection
        (firstJetNormal (fderiv ℝ st.F x)).starProjection (rotated x) := by
      rw [eqpost]
      exact funext (fold_step_read data cols st i (r i) (slopes i) X)
    have newRaw : WeightedJetBound (J+1) (r i) (Ω (j+1)) (fderiv ℝ post.F) «D» := by
      rw [← width]
      exact fold_weighted g₁ le_rfl Subset.rfl pD new.raw
    have gap (x : Xₑ) (hx : x∈Ω (j+1)) :
        ‖fderiv ℝ post.F x - fderiv ℝ st.F x‖≤(ordinaryReserves B a j).2/6 :=
      (new.gap i rfl x hx).le
    have paid := polar (r i) (Ω (j+1)) (Ω (j+1)) (ho _) Subset.rfl
      (fderiv ℝ st.F) (fderiv ℝ post.F) rotated
      ((old.smooth.mono sub).fderiv_of_isOpen (m:=∞) (ho _) (by simp))
      (new.smooth.fderiv_of_isOpen (m:=∞) (ho _) (by simp))
      (turnPaid.1.mono sub) (fun x hx => old.first x (sub hx)) gap rn
      (fold_weighted g₀ (down i) sub pD old.raw) newRaw
      (fold_weighted le_rfl le_rfl Subset.rfl zD turnPaid.2)
    rw [eqRead,width]
    exact ⟨paid.1,paid.2,fun x hx => step_material_mem _ _ _ ha' (old.first x (sub hx)) (gap x hx)⟩

/-- A finite menu of further normal fields is observed on the same pulse
state as the original weak inventory. The cost is fixed before the recipe,
radii, slope, initial graph, and the fields themselves. The prefix and final
raw/gap inputs are the ordinary outputs of that very installation. -/
theorem exists_preterminal_extra_carried_columns (J : ℕ) (φ : Fin m → Xₑ → ℝ)
    (ψ : Xₑ → ℝ) (Ω : ℕ → Set Xₑ) (K : Fin m → Set Xₑ)
    (ho : ∀ j, IsOpen (Ω j)) (hc : ∀ i, IsCompact (K i))
    (ins : ∀ i, K i⊆Ω i.val) (nest : ∀ i, Ω (i.val+1)⊆K i)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (Ω 0))
    (Kp : Set Xₑ) (hKp : IsCompact Kp) (hpK : Kp ⊆ Ω m) (hψ : ContDiffOn ℝ ∞ ψ (Ω m))
    (B a P C H R : ℝ) (ha : 0<a) (hP : 0≤P) (hC : 0≤C) (hH : 0≤H) (hR : 0≤R) :
    ∃ bill > (0:ℝ), ∀ (data : Recipe Xₑ m k), data.phase=φ → data.pulsePhase=ψ →
      ∀ (cols : InitialColumns Xₑ N m k) (F : Xₑ → Vₑ) (r₀ : Scale)
        (r : Fin m → Scale) (s : Scale) (L e₀ : ℝ),
      (r₀:ℝ)≤1 → (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) → (s:ℝ)≤previousWidth r₀ r m →
      ∀ U : Set Xₑ, IsOpen U → U⊆Kp →
      let weak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) m
      let post := realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s (L*(s:ℝ)) (m+1)
      (∀ j≤m, OrdinaryPrefixBound J j data cols weak F Ω r₀ r L B a e₀ P) →
      ContDiffOn ℝ ∞ post.F U → WeightedJetBound (J+2) s U (fderiv ℝ post.F) C →
      (∀ x∈U, ‖fderiv ℝ post.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6) →
      (∀ i, ContDiffOn ℝ ∞ (data.weight i) (Ω m) ∧
        WeightedJetBound (J+1) (previousWidth r₀ r m) U (data.weight i) R) →
      (∀ x∈Ω m, inner ℝ (cols.spare x) (cols.spare x)=1 ∧ (∀ i, |data.weight i x|≤1) ∧
        ∀ i, data.weight i x≠0 →
          inner ℝ (cols.spare x) (cols.weak i x)=0 ∧ inner ℝ (cols.weak i x) (cols.weak i x)=1) →
      ∀ {«ι» : Type*} (v : «ι» → Xₑ → Vₑ),
      (∀ i, ContDiffOn ℝ ∞ (v i) (Ω 0) ∧ WeightedJetBound (J+1) r₀ (Ω 0) (v i) H ∧
        ∀ x∈Ω 0, v i x∈firstJetNormal (fderiv ℝ F x)) →
      ∀ i, ContDiffOn ℝ ∞ (post.read (v i)) U ∧ WeightedJetBound (J+1) s U (post.read (v i)) bill ∧
        ∀ x∈U, post.read (v i) x∈firstJetNormal (fderiv ℝ post.F x) := by
  classical
  obtain ⟨V,hV,ordinary⟩ := exists_extra_ordinary_price (N:=N) (k:=k)
    J φ Ω K ho hc ins nest hφ B a P H ha hP hH m le_rfl
  let M := max R (max P V)
  have rm : R≤M := le_max_left _ _
  have pm : P≤M := (le_max_left _ _).trans (le_max_right _ _)
  have vm : V≤M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0≤M := hR.trans rm
  obtain ⟨Z,hZ,turn⟩ := exists_pulse_working_material_prices (rv:=N)
    (J+1) k ψ Kp (Ω m) hKp (ho m) hpK hψ M hM
  let «D» := max P (max C Z)
  have pD : P≤«D» := le_max_left _ _
  have cD : C≤«D» := (le_max_left _ _).trans (le_max_right _ _)
  have zD : Z≤«D» := (le_max_right _ _).trans (le_max_right _ _)
  have ha' := floor_pos B a ha m
  obtain ⟨bill,hbill,polar⟩ := exists_adjacent_normal_material_prices (n:=n) (N:=N) (J+1)
    (ordinaryReserves B a m).1 (ordinaryReserves B a m).2 «D» ha' (hP.trans pD)
  refine ⟨bill,hbill,?_⟩
  intro data heq peq cols F r₀ r s L e₀ one down last U hU hUK weak st post stages postReg postRaw gap
    weights geom «ι» v hv idx
  subst ψ
  have carriedOrd := ordinary data heq cols F (v idx) r₀ r L e₀ one down stages
    (hv idx).1 (hv idx).2.1 (hv idx).2.2
  have endBound := stages m le_rfl
  have sub := hUK.trans hpK
  have grade : J+1 ≤ ordinaryGrade J m m := by unfold ordinaryGrade; omega
  let sp := (.inr (.inl ()) : Fin m ⊕ (Unit ⊕ Fin k))
  let wi := fun i : Fin k => (.inr (.inr i) : Fin m ⊕ (Unit ⊕ Fin k))
  have spare := endBound.materials sp
  have wread (i : Fin k) :
      (fun x => data.weight i x • st.read (cols.weak i) x) = st.read (weak i) :=
    funext fun x => (map_smul (st.G x) _ _).symm
  have bank := bank_finite_columns (ho m) sub hM data.weight
    (fun i => (weights i).1) (fun i => fold_weighted le_rfl last Subset.rfl rm (weights i).2)
  have weakBank := bank_finite_columns (ho m) sub hM (fun i x => data.weight i x • st.read (cols.weak i) x)
    (fun i => by rw [wread i]; exact (endBound.materials (wi i)).1)
    (fun i => by rw [wread i]; exact fold_weighted grade last sub pm (endBound.materials (wi i)).2.1)
  have active (x : Xₑ) (hx : x∈Ω m) :
      inner ℝ (st.read cols.spare x) (st.read cols.spare x)=1 ∧ (∀ i, |data.weight i x|≤1) ∧
      ∀ i, data.weight i x≠0 → inner ℝ (st.read cols.spare x) (st.read (cols.weak i) x)=0 ∧
        inner ℝ (st.read (cols.weak i) x) (st.read (cols.weak i) x)=1 := by
    refine ⟨(endBound.inner sp sp x hx).trans (geom x hx).1,(geom x hx).2.1,?_⟩
    intro i nz
    have sw := endBound.inner sp (wi i) x hx
    have ww := endBound.inner (wi i) (wi i) x hx
    change inner ℝ (st.read cols.spare x) (st.read (weak i) x) =
      inner ℝ (cols.spare x) (data.weight i x • cols.weak i x) at sw
    change inner ℝ (st.read (weak i) x) (st.read (weak i) x) =
      inner ℝ (data.weight i x • cols.weak i x) (data.weight i x • cols.weak i x) at ww
    rw [← wread i] at sw ww
    simp only [real_inner_smul_left,real_inner_smul_right] at sw ww
    exact ⟨(mul_left_cancel₀ nz sw).trans ((geom x hx).2.2 i nz).1,
      (mul_left_cancel₀ nz (mul_left_cancel₀ nz ww)).trans ((geom x hx).2.2 i nz).2⟩
  let rot := fun x => PulseRotation.rotation (st.read cols.spare x) (pulseUnit data cols st s x) (st.read (v idx) x)
  have small := last.trans ((prefix_width_le r₀ r down m le_rfl).trans one)
  have turnPaid := turn s small U hUK (st.read cols.spare) data.weight (fun i => st.read (cols.weak i))
    (st.read (v idx)) spare.1 bank.1 weakBank.1 carriedOrd.1 active
    (fold_weighted grade last sub pm spare.2.1) bank.2 weakBank.2 (fold_weighted le_rfl last sub vm carriedOrd.2.1)
  have rn (x : Xₑ) (hx : x∈U) : rot x∈firstJetNormal (fderiv ℝ st.F x) := by
    let N₀ := firstJetNormal (fderiv ℝ st.F x)
    have oldSp := spare.2.2 x (sub hx)
    have weakMem (i : Fin k) (nz : data.weight i x≠0) : st.read (cols.weak i) x∈N₀ := by
      have h : st.read (weak i) x ∈ N₀ := (endBound.materials (wi i)).2.2 x (sub hx)
      rw [← wread i] at h
      simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using (N₀.smul_mem (data.weight i x)⁻¹ h)
    have acc := weightedAcceleration_mem N₀ (st.read cols.spare x) (fun i => data.weight i x)
      (fun i => st.read (cols.weak i) x) ((s:ℝ)⁻¹*data.pulsePhase x) oldSp weakMem
    exact pulseRotation_mem N₀ _ _ _ oldSp (N₀.smul_mem _ acc) (carriedOrd.2.2 x (sub hx))
  have nextEq : post=pulseStep (n:=n) data cols st s (L*(s:ℝ)) := by
    simpa only [post, st, realize, ite_eq_right (Nat.not_succ_le_self m),
      ite_eq_left (Nat.le_refl m)] using
      (realize_pulse (n:=n) data cols F r (fun i => L*(r i:ℝ)) s (L*(s:ℝ)))
  have readPost : post.read (v idx) = fun x =>
      actualPolarOperator (firstJetNormal (fderiv ℝ post.F x)).starProjection
        (firstJetNormal (fderiv ℝ st.F x)).starProjection (rot x) := by
    funext x
    rw [nextEq]
    dsimp only [State.read,pulseStep,normalTransport,ContinuousLinearMap.comp_apply]
    simp only [normal_eq_physical] <;> rfl
  have paid := polar s U U hU Subset.rfl (fderiv ℝ st.F) (fderiv ℝ post.F) rot
    ((endBound.smooth.mono sub).fderiv_of_isOpen (m:=∞) hU (by simp))
    (postReg.fderiv_of_isOpen (m:=∞) hU (by simp)) (turnPaid.1.mono sub)
    (fun x hx => endBound.first x (sub hx)) (fun x hx => (gap x hx).le) rn
    (fold_weighted grade last sub pD endBound.raw)
    (fold_weighted (by omega) le_rfl Subset.rfl cD postRaw)
    (fold_weighted le_rfl le_rfl Subset.rfl zD turnPaid.2)
  rw [readPost]
  exact ⟨paid.1,paid.2,fun x hx => step_material_mem _ _ _ ha' (endBound.first x (sub hx)) (gap x hx).le⟩

section PhysicalResidualColumns
open Bundle
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] {Reg Res Mode : Type*}

/-- The extra menu consists of the two actual cosine and two sine vectors
at each residual label, with the horizontal polar and the graph inclusion
of the same initial H2 graph. -/
def initialResidualColumn (hN : d+(m+1)=N) (P u : M → E d) (door : ProjectionDoor (n:=n) P u)
    (e : OpenPartialHomeomorph M (E n)) (residual : Finset Res)
    (T : TerminalFourierData Reg Res Mode (E n)
      (fun z : EuclideanSpace ℝ (Fin n) => normalSpace (I:=𝓘(ℝ,E n)) P (e.symm z)))
    (i : ↥residual × Fin 2 × Bool) (z : E n) : E N :=
  actualHeightWeakReader hN P u door (e.symm z)
    (if i.2.2 then T.cosAccel i.1 z i.2.1 else T.sinAccel i.1 z i.2.1)

/-- A fixed reference table on a finite atlas is given before the first
width is selected. One radius purchases every original cosine/sine column
on the compact buffers of the chosen graph. The zero-order ceiling stays
the early value H because both maps on the reference normal are isometric. -/
theorem exists_initial_residual_column_width {Atlas : Type*} [Finite Atlas]
    (J : ℕ) (hN : d+(m+1)=N) (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ P)
    (iP : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) P x))
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
    (iu : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b)
    (door : ProjectionDoor (n:=n) P u)
    (hgraph : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (initialHeightGraph hN δ u b))
    (e : Atlas → OpenPartialHomeomorph M (E n))
    (he : ∀ l, e l ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (K Ω : Atlas → Set (E n)) (hK : ∀ l, IsCompact (K l)) (hΩ : ∀ l, IsOpen (Ω l))
    (hKO : ∀ l, K l⊆Ω l) (hΩe : ∀ l, Ω l⊆(e l).target)
    (residual : Finset Res)
    (T : ∀ l, TerminalFourierData Reg Res Mode (E n)
      (fun z : EuclideanSpace ℝ (Fin n) => normalSpace (I:=𝓘(ℝ,E n)) P ((e l).symm z)))
    (H : ℝ) (hH : 0≤H) :
    let slot := fun (l : Atlas) (i : ↥residual × Fin 2 × Bool) (z : E n) =>
      if i.2.2 then (T l).cosAccel i.1 z i.2.1 else (T l).sinAccel i.1 z i.2.1
    (∀ l i, ContDiffOn ℝ ∞ (fun z => (slot l i z : E d)) (Ω l)) →
    (∀ l i z, z∈K l → ‖slot l i z‖≤H) →
    ∃ cutoff>0, cutoff≤1 ∧ ∀ r₀ : Scale, (r₀:ℝ)≤cutoff →
      ∀ l (U : Set (E n)), U⊆K l → ∀ i,
      let v := initialResidualColumn hN P u door (e l) residual (T l) i
      ContDiffOn ℝ ∞ v U ∧ WeightedJetBound (J+1) r₀ U v (H+1) ∧
      ∀ x∈U, v x∈firstJetNormal (fderiv ℝ (initialHeightGraph hN δ u b ∘ ((e l).symm : E n → M)) x) := by
  classical
  subst N
  intro slot regular amplitude
  let polar := fun x => actualPolarOperator (normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection
    (normalSpace (I:=𝓘(ℝ,E n)) P x).starProjection
  have hp : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d →L[ℝ] E d) ∞ polar := contMDiffOn_univ.mp
    (contMDiffOn_actualPolarOperator 𝓘(ℝ,E n) _ _ univ
      (smooth_immersion_normal_projection (I:=𝓘(ℝ,E n)) u hu iu).contMDiffOn
      (smooth_immersion_normal_projection (I:=𝓘(ℝ,E n)) P hP iP).contMDiffOn (fun x _ => door x))
  let field := fun (l : Atlas) (i : ↥residual × Fin 2 × Bool) =>
    initialResidualColumn (m:=m) rfl P u door (e l) residual (T l) i
  have sm (l : Atlas) (i : ↥residual × Fin 2 × Bool) : ContDiffOn ℝ ∞ (field l i) (Ω l) := by
    have chart : ContDiffOn ℝ ∞ (fun z => polar ((e l).symm z)) (Ω l) := fun z hz =>
      (((hp _).comp z (contMDiffAt_symm_of_mem_maximalAtlas (he l) (hΩe l hz))).contDiffAt).contDiffWithinAt
    let inc := (Reference.graphLeft d (m+1)).toContinuousLinearMap
    apply (inc.contDiff.comp_contDiffOn (chart.clm_apply (regular l i))).congr
    intro z _
    change inc (horizontalPolarReader P u door ((e l).symm z) (slot l i z) : E d) =
      inc (polar ((e l).symm z) (slot l i z : E d))
    apply congrArg (fun a : E d => inc a)
    change (actualNormalPolarEquiv (normalSpace (I:=𝓘(ℝ,E n)) u ((e l).symm z))
      (normalSpace (I:=𝓘(ℝ,E n)) P ((e l).symm z)) (door _) (slot l i z) : E d) =
      polar ((e l).symm z) (slot l i z : E d)
    unfold polar
    rw [← actualNormalPolarEquiv_operator _ _ (door _)]
    simp [ContinuousLinearMap.comp_apply]
  have val (l : Atlas) (i : ↥residual × Fin 2 × Bool) (z : E n) (hz : z∈K l) :
      ‖field l i z‖ ≤ H := ((actualHeightWeakReader (m:=m) rfl P u door ((e l).symm z)).norm_map
        (slot l i z)).le.trans (amplitude l i z hz)
  let Id := Atlas × (↥residual × Fin 2 × Bool)
  obtain ⟨ρ,hρ,hρ₁,buy⟩ := exists_initial_material_width (J+1) H 1 hH zero_lt_one
    (fun p : Id => K p.1) (fun p => Ω p.1) (fun p => hK p.1) (fun p => hΩ p.1)
    (fun p => hKO p.1) (fun p => field p.1 p.2) (fun p => sm p.1 p.2) (fun p => val p.1 p.2)
  refine ⟨ρ,hρ,hρ₁,?_⟩
  intro r₀ hr l U sub i v
  refine ⟨(sm l i).mono (sub.trans (hKO l)),
    fold_weighted le_rfl le_rfl sub le_rfl (buy r₀ hr (l,i)).1.2,?_⟩
  intro x hx
  rw [chart_firstJetNormal_eq _ (e l) (he l) x (hΩe l (hKO l (sub hx))) ((hgraph _).mdifferentiableAt (by simp))]
  exact actualHeightWeakReader_mem (m:=m) rfl P u b δ hu hb iu door _ (slot l i x)

end PhysicalResidualColumns
end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open PolarGap NativeAccelerationJets

variable {M : Type*} {n d m N : ℕ}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The ambient coordinate vectors projected to the reference normal fiber.
The list can be redundant and can contain zero vectors. -/
def referenceProjectedColumn (P : M → E d) (i : Fin d) (x : M) :
    normalSpace (I:=𝓘(ℝ,E n)) P x :=
  (normalSpace (I:=𝓘(ℝ,E n)) P x).orthogonalProjectionOnto
    ((EuclideanSpace.basisFun (Fin d) ℝ) i)

theorem referenceProjectedColumn_spec (P : M → E d)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ P)
    (iP : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) P x)) :
    (∀ i : Fin d, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞
      (fun x : M => (referenceProjectedColumn (n:=n) P i x : E d))) ∧
    (∀ (i : Fin d) (x : M), ‖referenceProjectedColumn (n:=n) P i x‖≤1) ∧
    ∀ (x : M) (z : normalSpace (I:=𝓘(ℝ,E n)) P x),
      z = ∑ i : Fin d, (z : E d) i • referenceProjectedColumn (n:=n) P i x := by
  classical
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  refine ⟨?_,?_,?_⟩
  · intro i
    change ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ (fun x =>
      (normalSpace (I:=𝓘(ℝ,E n)) P x).starProjection (e i))
    exact (smooth_immersion_normal_projection (I:=𝓘(ℝ,E n)) P hP iP).clm_apply contMDiff_const
  · intro i x
    exact ((normalSpace (I:=𝓘(ℝ,E n)) P x).norm_orthogonalProjectionOnto_apply_le (e i)).trans_eq
      (e.norm_eq_one i)
  · intro x z
    let K := normalSpace (I:=𝓘(ℝ,E n)) P x
    have expanded := congrArg (fun v : E d => K.orthogonalProjectionOnto v)
      (e.sum_repr (z : E d))
    change z = ∑ i : Fin d, (z : E d) i • K.orthogonalProjectionOnto (e i)
    simpa only [e,map_sum,map_smul,EuclideanSpace.basisFun_repr,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using expanded.symm

/-- After choosing the actual initial graph, all projected coordinate
columns enter it at the same price 2. The single cutoff works on every
chart for every smaller initial width. It has no terminal Fourier input. -/
theorem exists_projected_reference_column_width {Atlas : Type*} [Finite Atlas]
    (J : ℕ) (hN : d+(m+1)=N) (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ P)
    (iP : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) P x))
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
    (iu : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b)
    (door : ProjectionDoor (n:=n) P u)
    (hgraph : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (initialHeightGraph hN δ u b))
    (e : Atlas → OpenPartialHomeomorph M (E n))
    (he : ∀ l, e l ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (K Ω : Atlas → Set (E n)) (hK : ∀ l, IsCompact (K l)) (hΩ : ∀ l, IsOpen (Ω l))
    (hKO : ∀ l, K l⊆Ω l) (hΩe : ∀ l, Ω l⊆(e l).target) :
    let col := fun (i : Fin d) (x : M) => actualHeightWeakReader hN P u door x (referenceProjectedColumn (n:=n) P i x)
    (∀ i : Fin d, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (col i)) ∧
    (∀ (i : Fin d) (x : M), ‖col i x‖≤1 ∧ col i x∈normalSpace (I:=𝓘(ℝ,E n)) (initialHeightGraph hN δ u b) x) ∧
    ∃ cutoff>(0:ℝ), cutoff≤1 ∧ ∀ r₀ : Scale, (r₀:ℝ)≤cutoff →
      ∀ l (U : Set (E n)), U⊆K l → ∀ i,
        let v := col i ∘ ((e l).symm : E n → M)
        ContDiffOn ℝ ∞ v U ∧ WeightedJetBound (J+1) r₀ U v 2 ∧
        ∀ z∈U, v z∈firstJetNormal (fderiv ℝ (initialHeightGraph hN δ u b ∘ ((e l).symm : E n → M)) z) := by
  classical
  subst N
  intro col
  obtain ⟨projReg,projNorm,_⟩ := referenceProjectedColumn_spec (n:=n) P hP iP
  let polar := fun x => actualPolarOperator (normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection
    (normalSpace (I:=𝓘(ℝ,E n)) P x).starProjection
  have hp : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d →L[ℝ] E d) ∞ polar := contMDiffOn_univ.mp
    (contMDiffOn_actualPolarOperator 𝓘(ℝ,E n) _ _ univ
      (smooth_immersion_normal_projection (I:=𝓘(ℝ,E n)) u hu iu).contMDiffOn
      (smooth_immersion_normal_projection (I:=𝓘(ℝ,E n)) P hP iP).contMDiffOn (fun x _ => door x))
  let inc := (Reference.graphLeft d (m+1)).toContinuousLinearMap
  have same (i : Fin d) : col i = fun x => inc (polar x (referenceProjectedColumn (n:=n) P i x : E d)) := by
    funext x
    apply congrArg (fun a : E d => inc a)
    change (actualNormalPolarEquiv (normalSpace (I:=𝓘(ℝ,E n)) u x)
      (normalSpace (I:=𝓘(ℝ,E n)) P x) (door x) (referenceProjectedColumn (n:=n) P i x) : E d) =
      polar x (referenceProjectedColumn (n:=n) P i x : E d)
    unfold polar
    rw [← actualNormalPolarEquiv_operator _ _ (door x)]
    simp [ContinuousLinearMap.comp_apply]
  have reg (i : Fin d) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (d+(m+1))) ∞ (col i) := by
    rw [same i]
    exact inc.contMDiff.comp (hp.clm_apply (projReg i))
  have bounds (i : Fin d) (x : M) : ‖col i x‖≤1 ∧
      col i x∈normalSpace (I:=𝓘(ℝ,E n)) (initialHeightGraph rfl δ u b) x :=
    ⟨((actualHeightWeakReader (m:=m) rfl P u door x).norm_map (referenceProjectedColumn (n:=n) P i x)).le.trans
      (projNorm i x),actualHeightWeakReader_mem (m:=m) rfl P u b δ hu hb iu door x _⟩
  refine ⟨reg,bounds,?_⟩
  let f := fun (l : Atlas) (i : Fin d) => col i ∘ ((e l).symm : E n → M)
  have chart (l : Atlas) (i : Fin d) : ContDiffOn ℝ ∞ (f l i) (Ω l) := by
    intro z hz
    exact ((((reg i) _).comp z (contMDiffAt_symm_of_mem_maximalAtlas (he l)
      (hΩe l hz))).contDiffAt).contDiffWithinAt
  obtain ⟨cut,hcut,hcut₁,price⟩ := initial_table_width (J+1) 1 zero_le_one
    K Ω hK hΩ hKO f chart (fun l i z _ => (bounds i ((e l).symm z)).1)
  refine ⟨cut,hcut,hcut₁,?_⟩
  intro r₀ hr l U sub i v
  refine ⟨(chart l i).mono (sub.trans (hKO l)),?_,?_⟩
  · exact fold_weighted le_rfl le_rfl sub (by norm_num : (1:ℝ)+1≤2) (price r₀ hr l i)
  · intro z hz
    rw [chart_firstJetNormal_eq _ (e l) (he l) z (hΩe l (hKO l (sub hz)))
      ((hgraph _).mdifferentiableAt (by simp))]
    exact (bounds i ((e l).symm z)).2

/-- Any late reference-normal vector, including an elected Fourier value
at a fast angle, is read by the actual state using the fixed carried
columns. Only its scalar coordinates remain to be priced at the final width. -/
theorem post_read_projected_reference_expansion {X : Type*} (P u : M → E d)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ P)
    (iP : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) P x))
    (hN : d+(m+1)=N) (door : ProjectionDoor (n:=n) P u)
    (post : State X N) (inv : X → M) (y : X)
    (z : normalSpace (I:=𝓘(ℝ,E n)) P (inv y)) :
    post.G y (actualHeightWeakReader hN P u door (inv y) z) =
      ∑ i : Fin d, (z : E d) i • post.read
        (fun a => actualHeightWeakReader hN P u door (inv a) (referenceProjectedColumn (n:=n) P i (inv a))) y := by
  classical
  let lift := actualHeightWeakReader hN P u door (inv y)
  have same := congrArg (fun v => post.G y (lift v)) ((referenceProjectedColumn_spec (n:=n) P hP iP).2.2 (inv y) z)
  simpa only [map_sum,map_smul,State.read,lift] using same

/-- At the already selected pulse width the vector from a late table is
priced by its actual scalar coordinates and the carried reference columns.
The latter are the fields to which the passive transport estimate applies
with the initial width certificate above. -/
theorem projected_reference_slot_budget (J : ℕ) (P u : M → E d)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ P)
    (iP : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) P x))
    (hN : d+(m+1)=N) (door : ProjectionDoor (n:=n) P u)
    (post : State (E n) N) (inv : E n → M) (s : Scale) (U : Set (E n)) (hU : IsOpen U)
    (z : (y : E n) → normalSpace (I:=𝓘(ℝ,E n)) P (inv y))
    (price : Fin d → ℝ) (bill : ℝ) :
    let bank := fun (i : Fin d) (y : E n) => post.read
      (fun a => actualHeightWeakReader hN P u door (inv a) (referenceProjectedColumn (n:=n) P i (inv a))) y
    (∀ i : Fin d, JetBudget (J+1) s U U (fun y => (z y : E d) i) (price i)) →
    (∀ i, ContDiffOn ℝ ∞ (bank i) U ∧ WeightedJetBound (J+1) s U (bank i) bill) →
    JetBudget (J+1) s U U (fun y => post.G y (actualHeightWeakReader hN P u door (inv y) (z y)))
      (∑ i : Fin d, (2:ℝ)^(J+1)*price i*bill) := by
  classical
  intro bank scalar columns
  let term := fun (i : Fin d) y => (z y : E d) i • bank i y
  have paid (i : Fin d) : JetBudget (J+1) s U U (term i) ((2:ℝ)^(J+1)*price i*bill) :=
    JetBudget.smul hU Subset.rfl (scalar i) ⟨(columns i).1.of_le (by simp),(columns i).2⟩
  have expand : (fun y => post.G y (actualHeightWeakReader hN P u door (inv y) (z y))) =
      fun y => ∑ i : Fin d, term i y :=
    funext (fun y => post_read_projected_reference_expansion P u hP iP hN door post inv y (z y))
  rw [expand]
  exact sum_chart_budgets hU term _ paid

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open PolarGap NativeAccelerationJets

variable {M Reg Res Ord Ax Mode Site Chart : Type*} {n N m k : ℕ}
variable [Fintype Reg] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
variable {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]

/-- The masked acceleration columns in the physical main displacement are
smooth on the whole manifold. Their initial graph representatives are paid on
the original chart domains. Each final read uses the same sequence of maps
and is recovered on an open patch from its actual accumulated operator. -/
theorem terminal_masked_accelerations_contMDiff
    (T : TerminalFourierData Reg Res Mode M W) («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (J : ℕ) (recipe : Recipe M m k) (bank : InitialColumns M N m k) (initial : M → E N)
    (r₀ : Scale) (r : Fin m → Scale) (s : Scale) (L eps B a P C H R : ℝ)
    (ha : 0<a) (hP : 0≤P) (hC : 0≤C) (hH : 0≤H) (hR : 0≤R)
    (one : (r₀:ℝ)≤1) (down : ∀ i, (r i:ℝ)≤previousWidth r₀ r i.val)
    (last : (s:ℝ)≤previousWidth r₀ r m)
    (seed Q : ∀ x : M, W x →ₗᵢ[ℝ] E N)
    (chart : Chart → OpenPartialHomeomorph M (E n))
    (he : ∀ l, chart l∈IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (Ω : Chart → ℕ → Set (E n)) (K : Chart → Fin m → Set (E n))
    (Kp U : Chart → Set (E n))
    (ho : ∀ l j, IsOpen (Ω l j)) (hc : ∀ l i, IsCompact (K l i))
    (ins : ∀ l i, K l i⊆Ω l i.val) (nest : ∀ l i, Ω l (i.val+1)⊆K l i)
    (hp : ∀ l, IsCompact (Kp l)) (pin : ∀ l, Kp l⊆Ω l m)
    (hU : ∀ l, IsOpen (U l)) (up : ∀ l, U l⊆Kp l) (ue : ∀ l, U l⊆(chart l).target)
    (cover : ∀ x : M, ∃ l : Chart, ∃ z∈U l, (chart l).symm z=x) :
    let μ := fun i : Fin m => L*(r i:ℝ)
    let post := realize (n:=n) recipe bank initial r μ s (L*(s:ℝ)) (m+1)
    (∀ x z, Q x z=post.G x (seed x z)) →
    (∀ l, let e := chart l
      let data := recipe.inChart e
      let cols := bank.inChart e
      let f := initial ∘ (e.symm : E n → M)
      let weak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let pre := ordinaryPrefix (n:=n) data cols f r μ m
      let next := realize (n:=n) data cols f r μ s (L*(s:ℝ)) (m+1)
      (∀ i, ContDiffOn ℝ ∞ (data.phase i) (Ω l 0)) ∧ ContDiffOn ℝ ∞ data.pulsePhase (Ω l m) ∧
      (∀ j≤m, OrdinaryPrefixBound J j data cols weak f (Ω l) r₀ r L B a eps P) ∧
      ContDiffOn ℝ ∞ next.F (U l) ∧ WeightedJetBound (J+2) s (U l) (fderiv ℝ next.F) C ∧
      (∀ x∈U l, ‖fderiv ℝ next.F x-fderiv ℝ pre.F x‖ < (ordinaryReserves B a m).2/6) ∧
      (∀ i, ContDiffOn ℝ ∞ (data.weight i) (Ω l m) ∧
        WeightedJetBound (J+1) (previousWidth r₀ r m) (U l) (data.weight i) R) ∧
      (∀ x∈Ω l m, inner ℝ (cols.spare x) (cols.spare x)=1 ∧ (∀ i, |data.weight i x|≤1) ∧
        ∀ i, data.weight i x≠0 →
          inner ℝ (cols.spare x) (cols.weak i x)=0 ∧ inner ℝ (cols.weak i x) (cols.weak i x)=1) ∧
      post.InChart next e (U l)) →
    let slot := fun (i : ↥«D».residual × Fin 2 × Bool) (x : M) =>
      if i.2.2 then T.cosAccel i.1 x i.2.1 else T.sinAccel i.1 x i.2.1
    let field := fun (i : ↥«D».residual × Fin 2 × Bool) (x : M) =>
      «D».residualMask i.1 x • seed x (slot i x)
    (∀ l i, let e := chart l
      let f := initial ∘ (e.symm : E n → M)
      let v := field i ∘ (e.symm : E n → M)
      ContDiffOn ℝ ∞ v (Ω l 0) ∧ WeightedJetBound (J+1) r₀ (Ω l 0) v H ∧
        ∀ x∈Ω l 0, v x∈firstJetNormal (fderiv ℝ f x)) →
    (∀ j ∈ «D».residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞
      (fun x => «D».residualMask j x • Q x (T.cosAccel j x h))) ∧
    (∀ j ∈ «D».residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞
      (fun x => «D».residualMask j x • Q x (T.sinAccel j x h))) := by
  intro μ post readQ history slot field original
  have smooth (i : ↥«D».residual × Fin 2 × Bool) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun x => «D».residualMask i.1 x • Q x (slot i x)) := by
    intro x
    obtain ⟨l,z,hz,rfl⟩ := cover x
    let e := chart l
    let data := recipe.inChart e
    let cols := bank.inChart e
    let f := initial ∘ (e.symm : E n → M)
    let next := realize (n:=n) data cols f r μ s (L*(s:ℝ)) (m+1)
    let v := field i ∘ (e.symm : E n → M)
    obtain ⟨ph,ps,stages,reg,raw,gap,weights,active,matchOp⟩ := history l
    obtain ⟨bill,hbill,buy⟩ := exists_preterminal_extra_carried_columns (n:=n) (N:=N) (k:=k)
      J data.phase data.pulsePhase (Ω l) (K l) (ho l) (hc l) (ins l) (nest l)
      ph (Kp l) (hp l) (pin l) ps B a P C H R ha hP hC hH hR
    have paid := buy data rfl rfl cols f r₀ r s L eps one down last (U l) (hU l) (up l)
      stages reg raw gap weights active (fun _ : Unit => v) (fun _ => original l i) ()
    apply in_chart_smooth _ (next.read v) e (he l) (U l) (hU l) (ue l) paid.1 ?_ z hz
    intro y hy
    let x := e.symm y
    change «D».residualMask i.1 x • Q x (slot i x) = next.G y (field i x)
    calc
      _ = «D».residualMask i.1 x • post.G x (seed x (slot i x)) :=
        congrArg (fun t : E N => «D».residualMask i.1 x • t) (readQ x (slot i x))
      _ = post.G x (field i x) := (map_smul (post.G x) _ _).symm
      _ = next.G y (field i x) := congrArg (fun A : E N →L[ℝ] E N => A (field i x))
        (matchOp.operator_eq hy)
  exact ⟨fun j hj h => smooth (⟨j,hj⟩,h,true),fun j hj h => smooth (⟨j,hj⟩,h,false)⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

variable {M Chart : Type*} {n N m k : ℕ}
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The first m vertical names are the measured graph columns, and the last
is the spare. Their terminal representatives are the reads of the original
columns by the actual state after the pulse. A site or a paying occurrence
may identify its column with one of these axes only where its scalar is nonzero. -/
theorem terminal_carried_axes_contMDiff
    (recipe : Recipe M m k) (bank : InitialColumns M N m k) (initial : M → E N)
    (r : Fin m → Scale) (s : Scale) (L : ℝ)
    (chart : Chart → OpenPartialHomeomorph M (E n)) (U : Chart → Set (E n))
    (he : ∀ l, chart l∈IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (ho : ∀ l, IsOpen (U l)) (ht : ∀ l, U l⊆(chart l).target)
    (cover : ∀ p : M, ∃ l : Chart, ∃ z∈U l, (chart l).symm z=p) :
    let μ := fun i : Fin m => L*(r i:ℝ)
    let post := realize (n:=n) recipe bank initial r μ s (L*(s:ℝ)) (m+1)
    let next := fun l => realize (n:=n) (recipe.inChart (chart l)) (bank.inChart (chart l))
      (initial ∘ ((chart l).symm : E n → M)) r μ s (L*(s:ℝ)) (m+1)
    (∀ l, post.InChart (next l) (chart l) (U l)) →
    (∀ l, let data := recipe.inChart (chart l)
      let cols := bank.inChart (chart l)
      let weak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      ∀ a : Fin m ⊕ (Unit ⊕ Fin k),
        ContDiffOn ℝ ∞ ((next l).read (ordinaryInventory cols weak a)) (U l)) →
    (∀ i : Fin m, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (post.read (bank.measured i))) ∧
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (post.read bank.spare) ∧
    ∀ (j : Fin (m+1)) (a : M → ℝ) (axis : M → E N),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ a →
      (∀ x, a x ≠ 0 → axis x = post.read (Fin.lastCases (motive:=fun _ : Fin (m+1) => M → E N) bank.spare bank.measured j) x) →
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun x => a x • axis x) := by
  intro μ post next same localReg
  have liftRead (col : M → E N)
      (reg : ∀ l, ContDiffOn ℝ ∞ ((next l).read (col ∘ ((chart l).symm : E n → M))) (U l)) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (post.read col) := by
    intro p
    obtain ⟨l,z,hz,rfl⟩ := cover p
    apply in_chart_smooth (post.read col) _ (chart l) (he l) (U l) (ho l) (ht l) (reg l) ?_ z hz
    intro y hy
    exact congrArg (fun A : E N →L[ℝ] E N => A (col ((chart l).symm y))) ((same l).operator_eq hy)
  have measured (i : Fin m) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (post.read (bank.measured i)) :=
    liftRead (bank.measured i) (fun l => localReg l (.inl i))
  have spare : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (post.read bank.spare) :=
    liftRead bank.spare (fun l => localReg l (.inr (.inl ())))
  refine ⟨measured,spare,?_⟩
  intro j a axis ha name
  have hj (i : Fin (m+1)) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (post.read (Fin.lastCases (motive:=fun _ : Fin (m+1) => M → E N) bank.spare bank.measured i)) := by
    refine Fin.lastCases ?_ (fun t => ?_) i
    · simpa only [Fin.lastCases_last] using spare
    · simpa only [Fin.lastCases_castSucc] using measured t
  have eq : (fun x => a x • axis x) =
      (fun x => a x • post.read (Fin.lastCases (motive:=fun _ : Fin (m+1) => M → E N) bank.spare bank.measured j) x) := by
    funext x
    by_cases h : a x=0
    · simp only [h,zero_smul]
    · exact congrArg (fun v : E N => a x • v) (name x h)
  rw [eq]
  exact ha.smul (hj j)

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open PolarGap NativeAccelerationJets

variable {n d N m k : ℕ} {M Atlas Reg Res Mode : Type*} [Finite Atlas]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- Buy the fixed carried coordinate columns before the Fourier table or
radii are supplied. At the already chosen pulse width, price the two sine
and the two cosine columns of each actual residual on the observation set.
The two outputs read the same column in native coordinates and through
the global weak isometry. The Boolean convention is true for sine. -/
theorem exists_same_history_residual_slot_prices (J : ℕ)
    (hN : d+(m+1)=N) (chart : Atlas → OpenPartialHomeomorph M (E n))
    (he : ∀ l, chart l∈IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (Kinit Oinit : Atlas → Set (E n)) (compactInit : ∀ l, IsCompact (Kinit l))
    (openInit : ∀ l, IsOpen (Oinit l)) (inInit : ∀ l, Kinit l⊆Oinit l)
    (inTarget : ∀ l, Oinit l⊆(chart l).target)
    (φ : Atlas → Fin m → E n → ℝ) (ψ : Atlas → E n → ℝ)
    (Ω : Atlas → ℕ → Set (E n)) (K : Atlas → Fin m → Set (E n))
    (openStage : ∀ l j, IsOpen (Ω l j)) (compactStage : ∀ l i, IsCompact (K l i))
    (inside : ∀ l i, K l i⊆Ω l i.val) (nest : ∀ l i, Ω l (i.val+1)⊆K l i)
    (firstPatch : ∀ l, Ω l 0 ⊆ Kinit l) (phase : ∀ l i, ContDiffOn ℝ ∞ (φ l i) (Ω l 0))
    (Kp U : Atlas → Set (E n)) (hKp : ∀ l, IsCompact (Kp l)) (pin : ∀ l, Kp l⊆Ω l m)
    (hψ : ∀ l, ContDiffOn ℝ ∞ (ψ l) (Ω l m)) (hU : ∀ l, IsOpen (U l)) (hUK : ∀ l, U l⊆Kp l)
    (B a P C R : ℝ) (ha : 0<a) (hP : 0≤P) (hC : 0≤C) (hR : 0≤R) :
    ∃ bill : Atlas → ℝ, (∀ l, 0<bill l) ∧
      ∀ (refF u : M → E d) (b : M → E (m+1)) (δ : ℝ)
        (href : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ refF)
        (iref : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) refF x))
        (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
        (iu : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
        (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b)
        (door : ProjectionDoor (n:=n) refF u),
      let initial := initialHeightGraph hN δ u b
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ initial →
      ∃ cutoff>(0:ℝ), cutoff≤1 ∧ ∀ (r₀ : Scale), (r₀:ℝ)≤cutoff →
      ∀ (recipe : Recipe M m k) (v : Fin k → M → E d)
        (hv : ∀ i x, recipe.weight i x≠0 → v i x∈normalSpace (I:=𝓘(ℝ,E n)) refF x)
        (hw : ∀ i x, |recipe.weight i x|≤1)
        (hvUnit : ∀ i x, recipe.weight i x≠0 → inner ℝ (v i x) (v i x)=1)
        (r : Fin m → Scale) (s : Scale) (L eps : ℝ),
      (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) → (s:ℝ)≤previousWidth r₀ r m →
      let μ := fun i : Fin m => L*(r i:ℝ)
      let bank := actualHeightColumns hN recipe refF u b δ iu door v hv
      let actual := realize (n:=n) recipe bank initial r μ s (L*(s:ℝ))
      ∀ doors : ∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F,
      let Q := sameHistoryTerminalWeakIsometry hN recipe refF u b δ hu hb iu door v hv hw hvUnit
        r μ s (L*(s:ℝ)) doors
      let seed := actualHeightWeakReader hN refF u door
      let data := fun l => recipe.inChart (chart l)
      let cols := fun l => bank.inChart (chart l)
      let F := fun l => initial ∘ ((chart l).symm : E n → M)
      let pre := fun l => ordinaryPrefix (n:=n) (data l) (cols l) (F l) r μ m
      let loc := fun l => realize (n:=n) (data l) (cols l) (F l) r μ s (L*(s:ℝ)) (m+1)
      (∀ l, (data l).phase=φ l ∧ (data l).pulsePhase=ψ l ∧
        (∀ j≤m, OrdinaryPrefixBound J j (data l) (cols l)
          (fun (i : Fin k) y => (data l).weight i y • (cols l).weak i y) (F l) (Ω l) r₀ r L B a eps P) ∧
        ContDiffOn ℝ ∞ (loc l).F (U l) ∧ WeightedJetBound (J+2) s (U l) (fderiv ℝ (loc l).F) C ∧
        (∀ y∈U l, ‖fderiv ℝ (loc l).F y - fderiv ℝ (pre l).F y‖ < (ordinaryReserves B a m).2/6) ∧
        (∀ i, ContDiffOn ℝ ∞ ((data l).weight i) (Ω l m) ∧
          WeightedJetBound (J+1) (previousWidth r₀ r m) (U l) ((data l).weight i) R) ∧
        (actual (m+1)).InChart (loc l) (chart l) (U l)) →
      ∀ (l : Atlas) (residual : Finset Res)
        (T : TerminalFourierData Reg Res Mode (E n)
          (fun y : EuclideanSpace ℝ (Fin n) => normalSpace (I:=𝓘(ℝ,E n)) refF ((chart l).symm y)))
        (S : Set (E n)), S⊆U l →
      ∀ price : ↥residual → Bool × Fin 2 → Fin d → ℝ,
      let slot := fun (j : ↥residual) (c : Bool × Fin 2) (y : E n) =>
        if c.1 then T.sinAccel j y c.2 else T.cosAccel j y c.2
      let cap := fun j c => ∑ i : Fin d, (2:ℝ)^(J+1)*price j c i*bill l
      (∀ j c i, JetBudget (J+1) s (U l) S (fun y => (slot j c y : E d) i) (price j c i)) →
      ∀ (j : ↥residual) (c : Bool × Fin 2),
        JetBudget (J+1) s (U l) S ((loc l).read
          (fun y => seed ((chart l).symm y) (slot j c y))) (cap j c) ∧
        JetBudget (J+1) s (U l) S (fun y => Q ((chart l).symm y) (slot j c y)) (cap j c) := by
  classical
  have prices (l : Atlas) := exists_preterminal_extra_carried_columns (N:=N) (k:=k)
    J (φ l) (ψ l) (Ω l) (K l) (openStage l) (compactStage l) (inside l) (nest l)
    (phase l) (Kp l) (hKp l) (pin l) (hψ l) B a P C 2 R ha hP hC (by norm_num) hR
  choose bill hbill carry using prices
  refine ⟨bill,hbill,?_⟩
  intro refF u b δ href iref hu iu hb door initial hinit
  obtain ⟨_,_,cutoff,hcut,hcut₁,bought⟩ := exists_projected_reference_column_width
    J hN refF u b δ href iref hu iu hb door hinit chart he Kinit Oinit compactInit openInit inInit inTarget
  refine ⟨cutoff,hcut,hcut₁,?_⟩
  intro r₀ hr recipe v hv hw hvUnit r s L eps down last μ bank actual doors Q seed data cols F pre loc history
    l residual T S hS price slot cap coords j c
  obtain ⟨ph,ps,ordinaryBounds,reg,raw,gap,weights,inChart⟩ := history l
  have valid := actualHeightColumns_valid hN recipe refF u b δ hu hb iu door v hv hw hvUnit
  have geom (x : E n) (_ : x∈Ω l m) :
      inner ℝ ((cols l).spare x) ((cols l).spare x)=1 ∧ (∀ i, |(data l).weight i x|≤1) ∧
      ∀ i, (data l).weight i x≠0 → inner ℝ ((cols l).spare x) ((cols l).weak i x)=0 ∧
        inner ℝ ((cols l).weak i x) ((cols l).weak i x)=1 := by
    let p := (chart l).symm x
    exact ⟨valid.spare_inner p,fun i => hw i p,fun i nz => ⟨valid.spare_weak i p nz,valid.weak_inner i p nz⟩⟩
  let vproj := fun (i : Fin d) (y : E n) =>
    seed ((chart l).symm y) (referenceProjectedColumn (n:=n) refF i ((chart l).symm y))
  have carried := carry l (data l) ph ps (cols l) (F l) r₀ r s L eps (hr.trans hcut₁) down last
    (U l) (hU l) (hUK l) ordinaryBounds reg raw gap weights geom vproj
    (bought r₀ hr l (Ω l 0) (firstPatch l))
  let coordinate := fun (i : Fin d) (y : E n) => (slot j c y : E d) i
  let term := fun (i : Fin d) (y : E n) => coordinate i y • (loc l).read (vproj i) y
  let fee := fun i : Fin d => (2:ℝ)^(J+1)*price j c i*bill l
  have termPaid (i : Fin d) : JetBudget (J+1) s (U l) S (term i) (fee i) :=
    JetBudget.smul (hU l) hS (coords j c i) ⟨(carried i).1.of_le (by simp),
      fold_weighted le_rfl le_rfl hS le_rfl (carried i).2.1⟩
  have sumPaid : JetBudget (J+1) s (U l) S (fun y => ∑ i : Fin d, term i y) (cap j c) := by
    refine ⟨ContDiffOn.sum (fun i _ => (termPaid i).1),Finset.sum_nonneg (fun i _ => (termPaid i).2.1),?_⟩
    intro a' ha' x hx
    have order : (a':ℕ∞ω) ≤ ((J+1:ℕ):ℕ∞ω) := by exact_mod_cast ha'
    rw [iteratedFDeriv_fun_sum_apply (u:=Finset.univ) (f:=term)
      (fun i _ => ((termPaid i).1.contDiffAt ((hU l).mem_nhds (hS hx))).of_le order)]
    calc
      (s:ℝ)^a' * ‖∑ i : Fin d, iteratedFDeriv ℝ a' (term i) x‖ ≤
          (s:ℝ)^a' * ∑ i : Fin d, ‖iteratedFDeriv ℝ a' (term i) x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg s.property.le _)
      _ = ∑ i : Fin d, (s:ℝ)^a' * ‖iteratedFDeriv ℝ a' (term i) x‖ := Finset.mul_sum ..
      _ ≤ ∑ i : Fin d, fee i := Finset.sum_le_sum fun i _ => (termPaid i).2.2 a' ha' x hx
  let native := (loc l).read (fun y => seed ((chart l).symm y) (slot j c y))
  have expand : native = fun y => ∑ i : Fin d, term i y := funext fun y =>
    post_read_projected_reference_expansion refF u href iref hN door (loc l)
      ((chart l).symm : E n → M) y (slot j c y)
  have localPaid : JetBudget (J+1) s (U l) S native (cap j c) := by
    rw [expand]
    exact sumPaid
  have globalRead := (sameHistoryTerminalWeakIsometry_spec hN recipe refF u b δ hu hb iu door
    v hv hw hvUnit r μ s (L*(s:ℝ)) doors).1
  have same : EqOn (fun y => Q ((chart l).symm y) (slot j c y)) native (U l) := by
    intro y hy
    exact (globalRead ((chart l).symm y) (slot j c y)).trans
      (congrArg (fun op : E N →L[ℝ] E N => op (seed ((chart l).symm y) (slot j c y))) (inChart.operator_eq hy))
  refine ⟨localPaid,localPaid.1.congr (fun _ hy => same hy),localPaid.2.1,?_⟩
  intro a' ha' x hx
  rw [((same.eventuallyEq_of_mem ((hU l).mem_nhds (hS hx))).iteratedFDeriv ℝ a').eq_of_nhds]
  exact localPaid.2.2 a' ha' x hx

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Filter Manifold Bundle Topology GlobalEmbedding.Paper
open scoped ContDiff BigOperators Classical NNReal
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open TerminalMetricBudget Convergence.Smoothing NativeAccelerationJets DonorGramJets
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram (packetPosition)

universe uInstalledBase uInstalledPatch
variable {n m k : ℕ} {M : Type uInstalledBase} {Patch : Type uInstalledPatch}
  {Reg Res Ord Ax Mode Site Donor Copy : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, CompleteSpace (W x)]

/-- The bounds purchased for the three native positions and the preterminal
prefix determine a common amplitude threshold. At any later material choice
satisfying those budgets, the map obtained by physically installing those
same three positions retains both initial height margins up to a factor two. -/
theorem exists_uniform_installed_terminal_map_embedding
    (hn : 7 ≤ n) (g : Reference.Draft.Metric n M) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hib : Function.Injective b)
    (hdb : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (δ : ℝ) (hδ : 0 < δ) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distG := fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal
    ∃ cb > (0:ℝ), ∃ db > (0:ℝ), ∀ a Kpre Hmain Hdonor Htan : ℝ,
    0 < a → 0 ≤ Kpre → 0 ≤ Hmain → 0 ≤ Hdonor → 0 ≤ Htan →
    ∃ AEmb > (0:ℝ), ∀ (u : M → E (2*n-1)) (recipe : Recipe M m k)
      (bank : InitialColumns M (criticalDim n) m k) (r : Fin m → Scale) (slope : Fin m → ℝ)
      (rp : Scale) (up : ℝ) (T : TerminalFourierData Reg Res Mode M W)
      («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
      (Q : ∀ x, W x →ₗᵢ[ℝ] E (criticalDim n)) (axis : Ax → M → E (criticalDim n))
      (mat : TerminalReceiverMaterials (↥«D».residual ⊕
        (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3)) Donor Copy M n (criticalDim n) (criticalDim n))
      (s r₀ : Scale) (μ C A : ℝ),
      0 < A → A < AEmb → (r₀:ℝ) ≤ 1 → (s:ℝ) ≤ r₀ → 0 ≤ μ → μ ≤ A → μ ≤ 1 → 1 ≤ C →
      let initial := initialCriticalGraph hn δ u b
      let pre := (realize (n:=n) recipe bank initial r slope rp up (m+1)).F
      let Fnew := terminalInstalledMap T «D» Q axis mat pre s μ C
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial →
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ pre →
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) pre x)) →
      (∀ x v, |originalResidual g initial x v v| ≤ (1/2:ℝ)*g.inner x v v) →
      (∀ x, ‖pre x - initial x‖ ≤ Kpre*A*(r₀:ℝ)) →
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow →
      (∀ j ∈ «D».residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
        (fun x => «D».residualMask j x • Q x (T.cosAccel j x h))) →
      (∀ j ∈ «D».residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
        (fun x => «D».residualMask j x • Q x (T.sinAccel j x h))) →
      (∀ i ∈ «D».axes, ∀ σ ∈ «D».sites i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
        (fun x => «D».cutoff σ x • axis i x)) →
      (∀ o, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (mat.phase o)) →
      (∀ o g' (i : Fin (mat.scheme o g').count), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
        (fun x => ((mat.partition o g' x * mat.amplitude o x) * (mat.scheme o g').weight i) •
          mat.column ((mat.scheme o g').name i) x)) →
      (∀ p : M, ∃ e : OpenPartialHomeomorph M (E n),
        e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M ∧ p ∈ e.source ∧ ∀ o g',
        ContDiffAt ℝ ∞ (fun z =>
          let x := e.symm z
          let Iₓ := inverseChartDifferential e z
          (mat.partition o g' x * mat.amplitude o x) • (mat.scheme o g').remainder
            ((mat.leftFirst o x).comp Iₓ) ((mat.rightFirst o x).comp Iₓ)
            ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp Iₓ)
            ((mat.shiftFirst o g' x).comp Iₓ) ((mat.stepFirst o g' x).comp Iₓ)) (e p)) →
      ∀ (w : Patch → Window Reg (↥«D».residual ⊕
          (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3)) Donor Copy n (criticalDim n) (criticalDim n))
        (chart : Patch → OpenPartialHomeomorph M (E n)) (Ω : Patch → Set (E n)),
      (∀ l, chart l ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) →
      (∀ l, IsOpen (Ω l)) → (∀ l, Ω l ⊆ (chart l).target) → (∀ l, IsOpen (w l).domain) →
      (∀ l, (w l).observations ⊆ (w l).domain) → (∀ l, MapsTo (w l).point (w l).domain (Ω l)) →
      (∀ x : M, ∃ l y, y ∈ (w l).observations ∧ (chart l).symm ((w l).point y)=x) →
      (∀ l, (w l).scale=s) → (∀ l, (w l).μ=μ) → (∀ l, (w l).C=C) →
      (∀ l, (w l).main = InstalledPacket.packet
        (terminalFourierChartData T ((chart l).symm : E n → M))
        (terminalDebitChartData «D» ((chart l).symm : E n → M))
        (fun z => Q ((chart l).symm z)) (fun i z => axis i ((chart l).symm z))) →
      (∀ l y, y ∈ (w l).domain → ∀ i ∈ «D».axes, ‖axis i ((chart l).symm ((w l).point y))‖ = 1) →
      (∀ l, EqOn (w l).old (nativePosition (pre ∘ ((chart l).symm : E n → M)) (w l).center
        (w l).scale) (w l).domain) →
      (∀ l y, y ∈ (w l).domain → ∀ ξ : StrongDual ℝ (E n),
        (w l).lift ((w l).point y) ((InnerProductSpace.toDual ℝ (E n)).symm ξ) =
          dualTangentLift (fderiv ℝ (w l).old y) ξ) →
      (∀ l, mat.Reads (w l) (chart l) (Ω l)) →
      (∀ l, JetBudget 1 nativeScale (w l).domain (w l).observations
        ((w l).main.position (w l).center (w l).scale) Hmain) →
      (∀ l, JetBudget 1 nativeScale (w l).domain (w l).observations
        (packetPosition Finset.univ (w l).b (w l).donorColumn) Hdonor) →
      (∀ l, JetBudget 1 nativeScale (w l).domain (w l).observations
        ((w l).tangent.position (w l).center (w l).scale) Htan) →
      (∀ l y, y ∈ (w l).observations → ∀ v : E n,
        a*‖v‖ ≤ ‖fderiv ℝ (initial ∘ ((chart l).symm : E n → M)) ((w l).point y) v‖) →
      (∀ l y, y ∈ (w l).observations →
        ‖fderiv ℝ (pre ∘ ((chart l).symm : E n → M)) ((w l).point y) -
          fderiv ℝ (initial ∘ ((chart l).symm : E n → M)) ((w l).point y)‖ ≤ Kpre*A) →
      let K := Kpre+(Hmain+Hdonor+Htan)
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fnew ∧
      (∀ x, ‖Fnew x-initial x‖ ≤ K*A*(r₀:ℝ)) ∧
      (∀ x, ‖mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (Fnew-initial) x‖ ≤ (2/a)*K*A) ∧
      Reference.Draft.heightMargins Fnew distG (cb/2) (db/2) ∧ IsClosedEmbedding Fnew := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distG
  obtain ⟨cb,hcb,db,hdb',buy⟩ :=
    exists_uniform_global_terminal_embedding.{uInstalledBase,uInstalledPatch} (m:=m) (k:=k) hn g b hb hib hdb δ hδ
  refine ⟨cb,hcb,db,hdb',?_⟩
  intro a Kpre Hmain Hdonor Htan ha hpre hm hd ht
  let Kterm := Hmain+Hdonor+Htan
  have hK : 0 ≤ Kterm := add_nonneg (add_nonneg hm hd) ht
  obtain ⟨AEmb,hEmb,keep⟩ := buy a Kpre Kterm ha hpre hK
  refine ⟨AEmb,hEmb,?_⟩
  intro u recipe bank r slope rp up T «D» Q axis mat s r₀ μ C A hA small hr₀ hs hμ μA μ1 hC
    initial pre Fnew hInit hPre iPre half pval hslow hcos hsin hmaster hphase hcolumn hcopy
    w chart Ω he hΩ htarget buffer inside hmap cover width amp strength packet unit old lift
    material bmain bdonor btan lower pder K
  let U := terminalMainPhysical T «D» Q axis s μ + terminalStrongPosition mat s μ C +
    terminalTangentPosition mat pre s μ
  obtain ⟨rU,rNew,_,reads⟩ := terminal_installation_of_physical_materials T «D» Q axis mat
    pre s μ C hPre iPre hslow hcos hsin hmaster hphase hcolumn hcopy
  have read (l : Patch) (y : E n) (hy : y ∈ (w l).domain) :
      U ((chart l).symm ((w l).point y)) = ((w l).scale:ℝ) • (w l).Z y :=
    (reads (w l) (chart l) (Ω l) (he l) (hΩ l) (htarget l) (buffer l) (hmap l)
      (width l) (amp l) (strength l) (packet l) (unit l) (old l) (lift l) (material l)).1 y hy
  obtain ⟨uval,uder⟩ := terminalDisplacement_low_order_on_cover (Patch:=Patch)
    (Reg:=fun _ => Reg) (Label:=fun _ => ↥«D».residual ⊕
      (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3))
    (Donor:=fun _ => Donor) (Copy:=fun _ => Copy) (d:=fun _ => criticalDim n)
    Hmain Hdonor Htan U s μ hμ μ1 w chart width amp (fun l => (strength l).symm ▸ hC) buffer inside bmain bdonor btan read cover
  let patch := fun l : Patch => (w l).point '' (w l).observations
  have inChart (l : Patch) : patch l ⊆ (chart l).target := by
    rintro _ ⟨y,hy,rfl⟩
    exact htarget l (hmap l (inside l hy))
  have cover' (x : M) : ∃ l, ∃ z ∈ patch l, (chart l).symm z=x := by
    obtain ⟨l,y,hy,eq⟩ := cover x
    exact ⟨l,(w l).point y,⟨y,hy,rfl⟩,eq⟩
  refine ⟨rNew,?_⟩
  apply keep chart patch he inChart cover' u recipe bank r slope rp up U A r₀ s μ
    hA small hr₀ hs hμ μA hInit hPre rU half
  · rintro l _ ⟨y,hy,rfl⟩
    exact lower l y hy
  · exact pval
  · rintro l _ ⟨y,hy,rfl⟩
    exact pder l y hy
  · intro x
    simpa only [mul_assoc] using uval x
  · rintro l _ ⟨y,hy,rfl⟩
    exact uder l y hy

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set
open scoped ContDiff BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open NativeAccelerationJets DonorGramJets TerminalMetricBudget
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram (packetPosition)

variable {n d N q : ℕ} {Patch Reg Label Donor Copy : Type*}
  [Finite Patch] [Fintype Label] [Fintype Donor] [Fintype Copy]

/-- Choose the occurrence caps for the fixed phase menus first. Once each
chart has its history-wide shape prices, the three sums give a single set of
positive position prices for every later compatible family of windows. -/
theorem exists_finite_terminal_position_prices (J : ℕ)
    (φ : Patch → Label → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : Patch → MainPacket.Event Label d → EuclideanSpace ℝ (Fin n) → ℝ)
    (initial : Patch → MainPacket.Event Label d → ℝ)
    (K Ω : Patch → Set (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ l, IsCompact (K l)) (hΩ : ∀ l, IsOpen (Ω l))
    (hKΩ : ∀ l, K l ⊆ Ω l)
    (hφ : ∀ l i, ContDiffOn ℝ ∞ (φ l i) (Ω l))
    (hψ : ∀ l o, ContDiffOn ℝ ∞ (ψ l o) (Ω l))
    (hi : ∀ l o, 0 ≤ initial l o) :
    letI : Fintype Patch := Fintype.ofFinite Patch
    ∃ cap : Patch → ℝ, (∀ l, 0 ≤ cap l) ∧ ∀ p : Patch → TerminalShapeBudget.ShapePrices,
    ∃ main tang : Patch → ℝ, (∀ l, 0 < main l) ∧ (∀ l, 0 < tang l) ∧
      let Hmain := 1 + ∑ l, main l
      let Hdonor := 1 + ∑ l, 2*cap l*(1+((p l).column:ℝ))
      let Htan := 1 + ∑ l, tang l
      0 < Hmain ∧ 0 < Hdonor ∧ 0 < Htan ∧
      ∀ (w : Patch → Window Reg Label Donor Copy n d N)
        (frame : Patch → TerminalShapeBudget.OldFrame n N q),
        (∀ l, (w l).main.phase = φ l) → (∀ l, (w l).main.eventPhase = ψ l) →
        (∀ l, TerminalShapeBudget.ShapeInputs J (K l) (Ω l) (initial l) (p l) (w l) (frame l)) →
        (∀ l, JetBudget 1 nativeScale (w l).domain (w l).observations
          ((w l).main.position (w l).center (w l).scale) Hmain) ∧
        (∀ l, JetBudget 1 nativeScale (w l).domain (w l).observations
          (packetPosition Finset.univ (w l).b (w l).donorColumn) Hdonor) ∧
        (∀ l, JetBudget 1 nativeScale (w l).domain (w l).observations
          ((w l).tangent.position (w l).center (w l).scale) Htan) := by
  classical
  letI := Fintype.ofFinite Patch
  have single (l : Patch) :=
    TerminalShapeBudget.exists_window_low_order_position_prices
      (Reg:=Reg) («ι»:=Label) (κ:=Donor) (G:=Copy) (N:=N) (q:=q)
      J (φ l) (ψ l) (initial l) (K l) (Ω l) (hK l) (hΩ l) (hKΩ l) (hφ l) (hψ l) (hi l)
  choose cap cap_nonneg history using single
  refine ⟨cap,cap_nonneg,?_⟩
  intro p
  have buy (l : Patch) := history l (p l)
  choose main main_pos tang tang_pos atWindow using buy
  let donor := fun l : Patch => 2*cap l*(1+((p l).column:ℝ))
  have donor_nonneg (l : Patch) : 0 ≤ donor l :=
    mul_nonneg (mul_nonneg (by norm_num) (cap_nonneg l)) (add_nonneg zero_le_one (p l).column.coe_nonneg)
  have sum_pos (v : Patch → ℝ) (h : ∀ l, 0 ≤ v l) : 0 < 1 + ∑ l, v l :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun l _ => h l)
  have member (v : Patch → ℝ) (h : ∀ l, 0 ≤ v l) (l : Patch) : v l ≤ 1 + ∑ i, v i :=
    (Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ l)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨main,tang,main_pos,tang_pos,?_⟩
  refine ⟨sum_pos main (fun l => (main_pos l).le),sum_pos donor donor_nonneg,
    sum_pos tang (fun l => (tang_pos l).le),?_⟩
  intro w frame ph pe inputs
  have paid (l : Patch) := atWindow l (w l) (frame l) (ph l) (pe l) (inputs l)
  exact ⟨fun l => (paid l).1.le (member main (fun i => (main_pos i).le) l),
    fun l => (paid l).2.1.le (member donor donor_nonneg l),
    fun l => (paid l).2.2.le (member tang (fun i => (tang_pos i).le) l)⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper TerminalMetricBudget.InstalledPacket
open scoped Classical

variable {n : ℕ} {Reg Res Ord Ax Mode Site M : Type*} [Fintype Reg]
variable {W : M → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- The seed fixes the phases of every label and every signed Fourier
occurrence. The six later debit fields and the two installed acceleration
pairs use these same phase functions after pullback to a chart. -/
theorem terminal_packet_chart_phases_eq_seed
    (T : TerminalFourierData Reg Res Mode M W)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (inv : EuclideanSpace ℝ (Fin n) → M)
    (cosSlots sinSlots : Res → (x : M) → Fin 2 → W x)
    (weight : Ord → M → ℝ) (pulseAmp pulseE : M → ℝ)
    (rOrd : Ord → ℝ) (rPulse rTerm : ℝ)
    (Q : (x : M) → W x →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (criticalDim n)))
    (axis : Ax → M → EuclideanSpace ℝ (Fin (criticalDim n))) :
    let Tact : TerminalFourierData Reg Res Mode M W :=
      {T with cosAccel := cosSlots, sinAccel := sinSlots}
    let data : SlowDebit.FourPartData Ord Res Ax Mode Site M :=
      {base with
        ordinaryWeight := weight
        pulseAmplitude := pulseAmp
        pulseEnergy := pulseE
        ordinaryRatio := rOrd
        pulseRatio := rPulse
        terminalRatio := rTerm}
    let actual := packet (terminalFourierChartData Tact inv) (terminalDebitChartData data inv)
      (fun z => Q (inv z)) (fun i z => axis i (inv z))
    actual.phase = materialPhase (terminalFourierChartData T inv) (terminalDebitChartData base inv) ∧
    actual.eventPhase = materialEventPhase (terminalFourierChartData T inv) (terminalDebitChartData base inv) := by
  intro Tact data actual
  constructor
  · funext i x
    cases i <;> rfl
  · have events : actual.eventPhase =
        materialEventPhase (terminalFourierChartData Tact inv) (terminalDebitChartData data inv) := by
      funext o x
      cases o <;> rfl
    have rows : baseRow (terminalFourierChartData Tact inv) (terminalDebitChartData data inv) =
        baseRow (terminalFourierChartData T inv) (terminalDebitChartData base inv) := by
      funext i
      cases i <;> rfl
    rw [events]
    funext o x
    cases o <;> simp only [materialEventPhase, rows] <;> rfl

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Filter Manifold Bundle Topology GlobalEmbedding.Paper
open scoped ContDiff BigOperators Classical NNReal
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open TerminalMetricBudget Convergence.Smoothing NativeAccelerationJets DonorGramJets

universe uSeedBase uSeedPatch
variable {n m k q : ℕ} {M : Type uSeedBase} {Patch : Type uSeedPatch}
  {Reg Res Ord Ax Mode Site Donor Copy : Type*}
  [Finite Patch] [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, CompleteSpace (W x)]

/-- With the chart atlas, the character rows and the occurrence ceilings fixed,
the strength and its common history prices determine an embedding threshold
for all six later debit fields and both actual acceleration pairs. -/
theorem exists_prepaid_installed_terminal_map_embedding
    (hn : 7 ≤ n) (g : Reference.Draft.Metric n M) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hib : Function.Injective b)
    (hdb : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (δ : ℝ) (hδ : 0 < δ) (J : ℕ) (T : TerminalFourierData Reg Res Mode M W)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (chart : Patch → OpenPartialHomeomorph M (E n)) (K Ω : Patch → Set (E n))
    (eventBound : Patch → MainPacket.Event (↥base.residual ⊕
      (Σ i : ↥base.axes, ↥(base.sites i.1) × ↥base.modes × Fin 3)) (criticalDim n) → ℝ)
    (he : ∀ l, chart l ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (hK : ∀ l, IsCompact (K l)) (hΩ : ∀ l, IsOpen (Ω l))
    (hKΩ : ∀ l, K l ⊆ Ω l) (htarget : ∀ l, Ω l ⊆ (chart l).target)
    (hφ : ∀ l i, ContDiffOn ℝ ∞ (InstalledPacket.materialPhase
      (terminalFourierChartData T ((chart l).symm : E n → M))
      (terminalDebitChartData base ((chart l).symm : E n → M)) i) (Ω l))
    (hψ : ∀ l o, ContDiffOn ℝ ∞ (InstalledPacket.materialEventPhase
      (terminalFourierChartData T ((chart l).symm : E n → M))
      (terminalDebitChartData base ((chart l).symm : E n → M)) o) (Ω l))
    (hinitial : ∀ l o, 0 ≤ eventBound l o) :
    letI : Fintype Patch := Fintype.ofFinite Patch
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distG := fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal
    ∃ cb > (0:ℝ), ∃ db > (0:ℝ), ∃ cap : Patch → ℝ, (∀ l, 0 ≤ cap l) ∧
    ∀ C ≥ (1:ℝ), ∀ p : Patch → TerminalShapeBudget.ShapePrices, ∀ a Kpre : ℝ,
    0 < a → 0 ≤ Kpre → ∃ Hmain > (0:ℝ), ∃ Htan > (0:ℝ),
    let Hdonor := 1 + ∑ l, 2*cap l*(1+((p l).column:ℝ))
    ∃ AEmb > (0:ℝ), ∀ (cosSlots sinSlots : Res → (x : M) → Fin 2 → W x)
      (weight : Ord → M → ℝ) (pulseAmp pulseE : M → ℝ) (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
    let Tact : TerminalFourierData Reg Res Mode M W := {T with cosAccel := cosSlots, sinAccel := sinSlots}
    let «D» : SlowDebit.FourPartData Ord Res Ax Mode Site M :=
      {base with
        ordinaryWeight := weight
        pulseAmplitude := pulseAmp
        pulseEnergy := pulseE
        ordinaryRatio := rOrd
        pulseRatio := rPulse
        terminalRatio := rTerm}
    ∀ (u : M → E (2*n-1)) (recipe : Recipe M m k)
      (bank : InitialColumns M (criticalDim n) m k) (r : Fin m → Scale) (slope : Fin m → ℝ)
      (rp : Scale) (up : ℝ)
      (Q : ∀ x, W x →ₗᵢ[ℝ] E (criticalDim n)) (axis : Ax → M → E (criticalDim n))
      (mat : TerminalReceiverMaterials (↥«D».residual ⊕
        (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3)) Donor Copy M n (criticalDim n) (criticalDim n))
      (s r₀ : Scale) (μ A : ℝ),
      0 < A → A < AEmb → (r₀:ℝ) ≤ 1 → (s:ℝ) ≤ r₀ → 0 ≤ μ → μ ≤ A → μ ≤ 1 →
      let initial := initialCriticalGraph hn δ u b
      let pre := (realize (n:=n) recipe bank initial r slope rp up (m+1)).F
      let Fnew := terminalInstalledMap Tact «D» Q axis mat pre s μ C
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial →
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ pre →
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) pre x)) →
      (∀ x v, |originalResidual g initial x v v| ≤ (1/2:ℝ)*g.inner x v v) →
      (∀ x, ‖pre x - initial x‖ ≤ Kpre*A*(r₀:ℝ)) →
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow →
      (∀ j ∈ «D».residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
        (fun x => «D».residualMask j x • Q x (Tact.cosAccel j x h))) →
      (∀ j ∈ «D».residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
        (fun x => «D».residualMask j x • Q x (Tact.sinAccel j x h))) →
      (∀ i ∈ «D».axes, ∀ σ ∈ «D».sites i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
        (fun x => «D».cutoff σ x • axis i x)) →
      (∀ o, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (mat.phase o)) →
      (∀ o g' (i : Fin (mat.scheme o g').count), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
        (fun x => ((mat.partition o g' x * mat.amplitude o x) * (mat.scheme o g').weight i) •
          mat.column ((mat.scheme o g').name i) x)) →
      (∀ p : M, ∃ e : OpenPartialHomeomorph M (E n),
        e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M ∧ p ∈ e.source ∧ ∀ o g',
        ContDiffAt ℝ ∞ (fun z =>
          let x := e.symm z
          let Iₓ := inverseChartDifferential e z
          (mat.partition o g' x * mat.amplitude o x) • (mat.scheme o g').remainder
            ((mat.leftFirst o x).comp Iₓ) ((mat.rightFirst o x).comp Iₓ)
            ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp Iₓ)
            ((mat.shiftFirst o g' x).comp Iₓ) ((mat.stepFirst o g' x).comp Iₓ)) (e p)) →
      ∀ (w : Patch → Window Reg (↥«D».residual ⊕
          (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3)) Donor Copy n (criticalDim n) (criticalDim n))
        (frame : Patch → TerminalShapeBudget.OldFrame n (criticalDim n) q),
      (∀ l, TerminalShapeBudget.ShapeInputs J (K l) (Ω l) (eventBound l) (p l) (w l) (frame l)) →
      (∀ x : M, ∃ l y, y ∈ (w l).observations ∧ (chart l).symm ((w l).point y)=x) →
      (∀ l, (w l).scale=s) → (∀ l, (w l).μ=μ) → (∀ l, (w l).C=C) →
      (∀ l, (w l).main = InstalledPacket.packet
        (terminalFourierChartData Tact ((chart l).symm : E n → M))
        (terminalDebitChartData «D» ((chart l).symm : E n → M))
        (fun z => Q ((chart l).symm z)) (fun i z => axis i ((chart l).symm z))) →
      (∀ l y, y ∈ (w l).domain → ∀ i ∈ «D».axes, ‖axis i ((chart l).symm ((w l).point y))‖ = 1) →
      (∀ l, EqOn (w l).old (nativePosition (pre ∘ ((chart l).symm : E n → M)) (w l).center
        (w l).scale) (w l).domain) →
      (∀ l, mat.Reads (w l) (chart l) (Ω l)) →
      (∀ l y, y ∈ (w l).observations → ∀ v : E n,
        a*‖v‖ ≤ ‖fderiv ℝ (initial ∘ ((chart l).symm : E n → M)) ((w l).point y) v‖) →
      (∀ l y, y ∈ (w l).observations →
        ‖fderiv ℝ (pre ∘ ((chart l).symm : E n → M)) ((w l).point y) -
          fderiv ℝ (initial ∘ ((chart l).symm : E n → M)) ((w l).point y)‖ ≤ Kpre*A) →
      let K := Kpre+(Hmain+Hdonor+Htan)
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fnew ∧
      (∀ x, ‖Fnew x-initial x‖ ≤ K*A*(r₀:ℝ)) ∧
      (∀ x, ‖mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (Fnew-initial) x‖ ≤ (2/a)*K*A) ∧
      Reference.Draft.heightMargins Fnew distG (cb/2) (db/2) ∧ IsClosedEmbedding Fnew := by
  classical
  letI : Fintype Patch := Fintype.ofFinite Patch
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let Labels := ↥base.residual ⊕ (Σ i : ↥base.axes, ↥(base.sites i.1) × ↥base.modes × Fin 3)
  let φ (l : Patch) : Labels → E n → ℝ := InstalledPacket.materialPhase
    (terminalFourierChartData T ((chart l).symm : E n → M)) (terminalDebitChartData base ((chart l).symm : E n → M))
  let ψ (l : Patch) : MainPacket.Event Labels (criticalDim n) → E n → ℝ := InstalledPacket.materialEventPhase
    (terminalFourierChartData T ((chart l).symm : E n → M)) (terminalDebitChartData base ((chart l).symm : E n → M))
  obtain ⟨cap,hcap,positionPrices⟩ := exists_finite_terminal_position_prices
    (Patch:=Patch) (Reg:=Reg) (Label:=Labels) (Donor:=Donor) (Copy:=Copy)
    (n:=n) (d:=criticalDim n) (N:=criticalDim n) (q:=q)
    J φ ψ eventBound K Ω hK hΩ hKΩ hφ hψ hinitial
  obtain ⟨cb,hcb,db,hdb',embeddingPrices⟩ := exists_uniform_installed_terminal_map_embedding
    (Patch:=Patch) (m:=m) (k:=k) (Reg:=Reg) (Res:=Res) (Ord:=Ord) (Ax:=Ax) (Mode:=Mode)
    (Site:=Site) (Donor:=Donor) (Copy:=Copy) (W:=W) hn g b hb hib hdb δ hδ
  refine ⟨cb,hcb,db,hdb',cap,hcap,?_⟩
  intro C hC p a Kpre ha hpre
  obtain ⟨main,tang,_,_,hm,hd,ht,windows⟩ := positionPrices p
  let Hmain := 1 + ∑ l, main l
  let Hdonor := 1 + ∑ l, 2*cap l*(1+((p l).column:ℝ))
  let Htan := 1 + ∑ l, tang l
  obtain ⟨AEmb,hEmb,applyEmbedding⟩ := embeddingPrices a Kpre Hmain Hdonor Htan
    ha hpre hm.le hd.le ht.le
  refine ⟨Hmain,hm,Htan,ht,AEmb,hEmb,?_⟩
  intro cosSlots sinSlots weight pulseAmp pulseE rOrd rPulse rTerm Tact «D» u recipe bank r slope rp up
    Q axis mat s r₀ μ A hA small hr₀ hs hμ μA μ1 initial pre Fnew hInit hPre iPre half pval
    hslow hcos hsin hmaster hphase hcolumn hcopy w frame inputs cover width amp strength packet
    unit old material lower pder
  have phases (l : Patch) := terminal_packet_chart_phases_eq_seed T base ((chart l).symm : E n → M)
    cosSlots sinSlots weight pulseAmp pulseE rOrd rPulse rTerm Q axis
  have ph (l : Patch) : (w l).main.phase = φ l := by
    rw [packet l] <;> exact (phases l).1
  have pe (l : Patch) : (w l).main.eventPhase = ψ l := by
    rw [packet l] <;> exact (phases l).2
  obtain ⟨bmain,bdonor,btan⟩ := windows w frame ph pe inputs
  exact applyEmbedding u recipe bank r slope rp up Tact «D» Q axis mat s r₀ μ C A
    hA small hr₀ hs hμ μA μ1 hC hInit hPre iPre half pval hslow hcos hsin hmaster hphase hcolumn hcopy
    w chart Ω he hΩ htarget (fun l => (inputs l).valid.openDomain) (fun l => (inputs l).valid.observed)
    (fun l => (inputs l).valid.material) cover width amp strength packet unit old
    (fun l => (inputs l).valid.actualLift) material bmain bdonor btan lower pder

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open TerminalMetricBudget Convergence.Smoothing

variable {n d N : ℕ} {Reg «ι» κ G M : Type*} [Fintype Reg] [Fintype «ι»] [Fintype κ] [Fintype G]
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

private theorem copy_weight_through_remainder (f : Funding κ) (t : ℝ)
    (u v angle shift step : StrongDual ℝ (E n)) :
    t • f.remainder u v angle shift step =
      f.remainder (t • u) (t • v) (t • angle) (t • shift) (t • step) := by
  let A : StrongDual ℝ (E n) →ₗ[ℝ] StrongDual ℝ (E n) := t • LinearMap.id
  change A (f.remainder u v angle shift step) = f.remainder (A u) (A v) (A angle) (A shift) (A step)
  cases f <;> simp only [Funding.remainder,map_zero,map_smul,map_add,map_sub]

/-- A funded copy is regular in the coordinates of its actual physical
window. Only the covectors used by its elected branch are paid, with
the common copy partition and the signed occurrence amplitude already
applied. The resulting covector is the one in the global tangent lift. -/
theorem terminal_funded_copy_contDiffAt (mat : TerminalReceiverMaterials «ι» κ G M n d N)
    (w : Window Reg «ι» κ G n d N) (e : OpenPartialHomeomorph M (E n))
    (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) (Ω : Set (E n)) (hΩ : IsOpen Ω)
    (inside : Ω⊆e.target) (reads : mat.Reads w e Ω)
    (phase : ∀ o, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (mat.phase o)) :
    (∀ o g, let t := fun z => w.plan.partition o g z * w.main.amplitude w.receiverSize o z
      let regular := fun v : E n → StrongDual ℝ (E n) => ContDiffOn ℝ ∞ (fun z => t z • v z) Ω
      let u := w.main.firstLeft w.receiverFirst o
      let v := w.main.firstRight w.receiverFirst o
      match w.plan.scheme o g with
      | .unused => True
      | .diagonal _ => regular u
      | .ordinary _ _ _ _ _ => regular u ∧ regular v ∧ regular (w.plan.shiftFirst o g)
      | .measuring _ _ => regular (w.plan.stepFirst o g) ∧ regular u ∧ regular (w.main.angularFirst o)) →
    ∀ o g y, y∈Ω →
      ContDiffAt ℝ ∞ (fun z =>
        let x := e.symm z
        let Iₓ := inverseChartDifferential e z
        (mat.partition o g x * mat.amplitude o x) • (mat.scheme o g).remainder
          ((mat.leftFirst o x).comp Iₓ) ((mat.rightFirst o x).comp Iₓ)
          ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp Iₓ)
          ((mat.shiftFirst o g x).comp Iₓ) ((mat.stepFirst o g x).comp Iₓ)) y := by
  intro fields o g y hy
  let t := fun z => w.plan.partition o g z * w.main.amplitude w.receiverSize o z
  let u := w.main.firstLeft w.receiverFirst o
  let v := w.main.firstRight w.receiverFirst o
  let ang := w.main.angularFirst o
  let shift := w.plan.shiftFirst o g
  let step := w.plan.stepFirst o g
  let reg := fun cov : E n → StrongDual ℝ (E n) => ContDiffOn ℝ ∞ (fun z => t z • cov z) Ω
  have close (fund : Funding κ) (pay : match fund with
      | .unused => True
      | .diagonal _ => reg u
      | .ordinary _ _ _ _ _ => reg u ∧ reg v ∧ reg shift
      | .measuring _ _ => reg step ∧ reg u ∧ reg ang) :
      ContDiffOn ℝ ∞ (fun z => fund.remainder (t z • u z) (t z • v z)
        (t z • ang z) (t z • shift z) (t z • step z)) Ω := by
    cases fund with
    | unused => exact contDiffOn_const
    | diagonal a =>
      change ContDiffOn ℝ ∞ (fun z => t z • u z) Ω at pay
      exact pay.const_smul (a⁻¹)
    | ordinary a b c d names =>
      rcases pay with ⟨left,right,privateShift⟩
      change ContDiffOn ℝ ∞ (fun z => t z • u z) Ω at left
      change ContDiffOn ℝ ∞ (fun z => t z • v z) Ω at right
      change ContDiffOn ℝ ∞ (fun z => t z • shift z) Ω at privateShift
      exact (((left.const_smul d).add (right.const_smul c)).sub
        (privateShift.const_smul (2*c*d))).const_smul (a*c+b*d)⁻¹
    | measuring eps names =>
      rcases pay with ⟨privateStep,left,angle⟩
      change ContDiffOn ℝ ∞ (fun z => t z • step z) Ω at privateStep
      change ContDiffOn ℝ ∞ (fun z => t z • u z) Ω at left
      change ContDiffOn ℝ ∞ (fun z => t z • ang z) Ω at angle
      exact (((privateStep.const_smul (2:ℝ)).add (left.const_smul (20*eps))).add
        (angle.const_smul (65:ℝ))).const_smul (-(eps^2)⁻¹)
  have localReg := close (w.plan.scheme o g) (fields o g)
  let phys (z : E n) : StrongDual ℝ (E n) :=
    let x := e.symm z
    let B := inverseChartDifferential e z
    (mat.partition o g x * mat.amplitude o x) • (mat.scheme o g).remainder
      ((mat.leftFirst o x).comp B) ((mat.rightFirst o x).comp B)
      ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp B)
      ((mat.shiftFirst o g x).comp B) ((mat.stepFirst o g x).comp B)
  change ContDiffAt ℝ ∞ phys y
  suffices same : EqOn phys (fun z => (w.plan.scheme o g).remainder
      (t z • u z) (t z • v z) (t z • ang z) (t z • shift z) (t z • step z)) Ω from
    (localReg.congr same).contDiffAt (hΩ.mem_nhds hy)
  intro z hz
  let x := e.symm z
  let B := inverseChartDifferential e z
  have dphase : w.main.angularFirst o z = (mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp B := by
    unfold MainPacket.angularFirst
    rw [((reads.phase o).eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq]
    apply ContinuousLinearMap.ext
    intro dir
    exact (chartPhase_apply (mat.phase o) (phase o) e he z (inside hz) dir).symm
  have read :
      t z • (w.plan.scheme o g).remainder (u z) (v z) (ang z) (shift z) (step z) =
      (mat.partition o g x*mat.amplitude o x) • (mat.scheme o g).remainder
        ((mat.leftFirst o x).comp B) ((mat.rightFirst o x).comp B)
        ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp B)
        ((mat.shiftFirst o g x).comp B) ((mat.stepFirst o g x).comp B) := by
    dsimp only [t,u,v,ang,shift,step]
    rw [reads.partition o g z hz,reads.amplitude o z hz,reads.scheme,
      reads.leftFirst o z hz,reads.rightFirst o z hz,dphase,reads.shiftFirst o g z hz,
      reads.stepFirst o g z hz]
  exact read.symm.trans (copy_weight_through_remainder _ _ _ _ _ _ _)

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open TerminalMetricBudget Convergence.Smoothing

variable {n d N : ℕ} {Reg «ι» κ G M Patch : Type*}
variable [Fintype Reg] [Fintype «ι»] [Fintype κ] [Fintype G]
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

private theorem matching_funding_entry {f h : Funding κ} (same : f = h) (i : Fin h.count) :
    ∃ k : Fin f.count, f.weight k = h.weight i ∧ f.name k = h.name i := by
  subst h
  exact ⟨i,rfl,rfl⟩

/-- The same open windows give both regularity inputs of the physical receiver.
The charge in each named column is its individual signed slow charge before the
carrier, including the weight of that entry. The native donor is evaluated in
its own affine coordinates. -/
theorem terminal_receiver_regularity_from_windows
    (mat : TerminalReceiverMaterials «ι» κ G M n d N)
    (w : Patch → Window Reg «ι» κ G n d N) (e : Patch → OpenPartialHomeomorph M (E n))
    (Ω : Patch → Set (E n)) (he : ∀ l, e l ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (openΩ : ∀ l, IsOpen (Ω l)) (inside : ∀ l, Ω l ⊆ (e l).target)
    (buffer : ∀ l, IsOpen (w l).domain)
    (material : ∀ l, MapsTo (w l).point (w l).domain (Ω l))
    (reads : ∀ l, mat.Reads (w l) (e l) (Ω l))
    (cover : ∀ p : M, ∃ l y, y ∈ (w l).domain ∧ (e l).symm ((w l).point y) = p)
    (phase : ∀ o, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (mat.phase o))
    (charges : ∀ l (a : (w l).plan.Entry), ContDiffOn ℝ ∞
      ((w l).plan.slowCharge ((w l).main.amplitude (w l).receiverSize) a) (Ω l))
    (donors : ∀ l (a : (w l).plan.Entry), ContDiffOn ℝ ∞
      ((w l).donorColumn ((w l).plan.payName a)) (w l).domain)
    (fields : ∀ l o g,
      let t := fun z => (w l).plan.partition o g z * (w l).main.amplitude (w l).receiverSize o z
      let regular := fun v : E n → StrongDual ℝ (E n) => ContDiffOn ℝ ∞ (fun z => t z • v z) (Ω l)
      let u := (w l).main.firstLeft (w l).receiverFirst o
      let v := (w l).main.firstRight (w l).receiverFirst o
      match (w l).plan.scheme o g with
      | .unused => True
      | .diagonal _ => regular u
      | .ordinary _ _ _ _ _ => regular u ∧ regular v ∧ regular ((w l).plan.shiftFirst o g)
      | .measuring _ _ => regular ((w l).plan.stepFirst o g) ∧ regular u ∧ regular ((w l).main.angularFirst o)) :
    (∀ o g (i : Fin (mat.scheme o g).count), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun x =>
      ((mat.partition o g x * mat.amplitude o x) * (mat.scheme o g).weight i) •
        mat.column ((mat.scheme o g).name i) x)) ∧
    ∀ p : M, ∃ chart : OpenPartialHomeomorph M (E n),
      chart ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M ∧ p ∈ chart.source ∧ ∀ o g,
      ContDiffAt ℝ ∞ (fun z =>
        let x := chart.symm z
        let Iₓ := inverseChartDifferential chart z
        (mat.partition o g x * mat.amplitude o x) • (mat.scheme o g).remainder
          ((mat.leftFirst o x).comp Iₓ) ((mat.rightFirst o x).comp Iₓ)
          ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp Iₓ)
          ((mat.shiftFirst o g x).comp Iₓ) ((mat.stepFirst o g x).comp Iₓ)) (chart p) := by
  constructor
  · intro o g i p
    obtain ⟨l,y,hy,rfl⟩ := cover p
    obtain ⟨k,weight,name⟩ := matching_funding_entry
      (congrFun (congrFun (reads l).scheme o) g) i
    let a : (w l).plan.Entry := ⟨o,g,k⟩
    let back (z : E n) := ((w l).scale:ℝ)⁻¹ • (z - (w l).center)
    have difference : ContDiff ℝ ∞ (fun z : E n => z - (w l).center) :=
      contDiff_id.sub contDiff_const
    have backReg : ContDiff ℝ ∞ back := difference.const_smul ((w l).scale:ℝ)⁻¹
    have forward_back (z : E n) : (w l).point (back z) = z := by
      change (w l).center + ((w l).scale:ℝ) • (((w l).scale:ℝ)⁻¹ • (z-(w l).center)) = z
      simp only [smul_smul,mul_inv_cancel₀ (w l).scale.property.ne',one_smul] <;> abel
    have back_forward : back ((w l).point y) = y := by
      change ((w l).scale:ℝ)⁻¹ • ((w l).center + ((w l).scale:ℝ) • y - (w l).center) = y
      rw [show (w l).center + ((w l).scale:ℝ) • y - (w l).center = ((w l).scale:ℝ) • y by abel,
        smul_smul,inv_mul_cancel₀ (w l).scale.property.ne',one_smul]
    let U := Ω l ∩ back ⁻¹' (w l).domain
    have openU : IsOpen U := (openΩ l).inter ((buffer l).preimage backReg.continuous)
    have mapped : MapsTo back U (w l).domain := fun _ hz => hz.2
    have backMem : back ((w l).point y) ∈ (w l).domain := back_forward.symm ▸ hy
    have atY : (w l).point y ∈ U := ⟨material l hy,backMem⟩
    let q := (w l).plan.slowCharge ((w l).main.amplitude (w l).receiverSize) a
    let col := (w l).donorColumn ((w l).plan.payName a)
    have sq : ContDiffOn ℝ ∞ q U := (charges l a).mono (fun _ hz => hz.1)
    have sc : ContDiffOn ℝ ∞ (col ∘ back) U :=
      (donors l a).comp backReg.contDiffOn mapped
    have pair : ContDiffOn ℝ ∞ (fun z => q z • col (back z)) U := by
      simpa only [Pi.smul_def',Function.comp_apply] using sq.smul sc
    apply in_chart_smooth _ _ (e l) (he l) U openU (fun _ hz => inside l hz.1) pair ?_ _ atY
    intro z hz
    have scalar : q z =
        (mat.partition o g ((e l).symm z)*mat.amplitude o ((e l).symm z))*(mat.scheme o g).weight i := by
      change ((w l).plan.partition o g z * (w l).main.amplitude (w l).receiverSize o z) *
        ((w l).plan.scheme o g).weight k = _
      rw [(reads l).partition o g z hz.1,(reads l).amplitude o z hz.1,weight]
    have vector : col (back z) = mat.column ((mat.scheme o g).name i) ((e l).symm z) := by
      change (w l).donorColumn (((w l).plan.scheme o g).name k) (back z) = _
      rw [(reads l).column _ (back z) (mapped hz),forward_back,name]
    exact (congrArg₂ (fun (b : ℝ) (v : E N) => b • v) scalar vector).symm
  · intro p
    obtain ⟨l,y,hy,rfl⟩ := cover p
    have hz := material l hy
    have ht := inside l hz
    refine ⟨e l,he l,(e l).map_target ht,?_⟩
    intro o g
    rw [(e l).right_inv ht]
    exact terminal_funded_copy_contDiffAt mat (w l) (e l) (he l) (Ω l) (openΩ l)
      (inside l) (reads l) phase (fields l) o g ((w l).point y) hz

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Metric Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace Topology
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open NativeAccelerationJets CriticalEmbedding.Stress
open CriticalEmbedding.Coefficients.Continuation

variable {sn sd sk sv : ℕ} {Man Res : Type*}
  [TopologicalSpace Man] [ChartedSpace (EuclideanSpace ℝ (Fin sn)) Man]
  [IsManifold 𝓘(ℝ,E sn) ∞ Man]
local notation "Colₛ" => (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin sd))

private theorem coordinate_budget_pair {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : ℕ} {s : Scale} {U S : Set (E sn)}
    (hU : IsOpen U) (hS : S⊆U) {C : ℝ} {f : E sn → Y} {h : E sn → Z}
    (bf : JetBudget g s U S f C) (bh : JetBudget g s U S h C) :
    JetBudget g s U S (fun x => (f x,h x)) C := by
  refine ⟨bf.1.prodMk bh.1,bf.2.1,?_⟩
  intro j hj x hx
  have nh := hU.mem_nhds (hS hx)
  rw [iteratedFDeriv_prodMk (bf.1.contDiffAt nh) (bh.1.contDiffAt nh) (by exact_mod_cast hj),
    ContinuousMultilinearMap.opNorm_prod,mul_max_of_nonneg _ _ (pow_nonneg s.property.le j)]
  exact max_le (bf.2.2 j hj x hx) (bh.2.2 j hj x hx)

/-- Price the ambient coordinates of the two sine and two cosine coefficients of the
reference normal spray. The raw election lies in a fixed ball; the spray inputs, chart
foot and pulse phase precede the price. The later scalar reading uses the actual
pulse length. Only the amplitude and the weights need older-width material jets.
The pulse and packet widths may differ; the displayed budget uses the pulse width. -/
theorem exists_residual_fourier_coordinate_prices (J : ℕ) (active : Finset Res)
    (P : Man → E sd) (foot : E sn → Man)
    (R χ : Res → Man × ℝ → ℝ) (A : Res → Man × ℝ → Colₛ)
    (hP : ContMDiff 𝓘(ℝ,E sn) 𝓘(ℝ,E sd) ∞ P)
    (inj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E sn) 𝓘(ℝ,E sd) P x))
    (hR : ∀ j∈active, ∀ z, 0<R j z)
    (hRs : ∀ j∈active, ContMDiff ((𝓘(ℝ,E sn)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (R j))
    (hχ : ∀ j∈active, ContMDiff ((𝓘(ℝ,E sn)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (χ j))
    (hA : ∀ j∈active, ContMDiff ((𝓘(ℝ,E sn)).prod 𝓘(ℝ)) 𝓘(ℝ,Colₛ) ∞ (A j))
    (K Ω : Set (E sn)) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K⊆Ω)
    (hf : ContMDiffOn 𝓘(ℝ,E sn) 𝓘(ℝ,E sn) ∞ foot Ω)
    (ψ : E sn → ℝ) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (Qraw M : ℝ) (hM : 0≤M) :
    ∃ H>(0:ℝ), ∀ (ρ : Res → Colₛ), (∀ j∈active, ‖ρ j‖≤Qraw) →
    ∀ (s r : Scale), (s:ℝ)≤r → (r:ℝ)≤1 →
    ∀ (U S : Set (E sn)), IsOpen U → U⊆Ω → S⊆U → S⊆K →
    ∀ (b : E sn → ℝ) (w : E sn → Fin sk → ℝ) (p : E sn → E sv) (v : Fin sk → E sn → E sv),
    JetBudget (J+1) r U S b M → JetBudget (J+1) r U S w M →
    (∀ y∈U, inner ℝ (p y) (p y)=1) → (∀ y∈U, ∀ l, |w y l|≤1) →
    (∀ y∈U, ∀ l, w y l≠0 → inner ℝ (p y) (v l y)=0 ∧ inner ℝ (v l y) (v l y)=1) →
    let pulse := fun y => b y * ‖PulseWindowAcceleration.acceleration
      (p y) (w y) (fun l => v l y) (ψ y/(s:ℝ))‖
    let spray := referenceNormalSprayGlobalFamily (I:=𝓘(ℝ,E sn)) P (Prod.fst : Man × ℝ → Man) R χ A
    ∀ (j : ↥active) (c : Bool × Fin 2) (i : Fin sd), JetBudget (J+1) s U S (fun y =>
      (((Real.sqrt 2 * (TerminalFourierData.harmonicOrder c.2 : ℝ)) •
        spray ρ (foot y,pulse y) j
          (EuclideanSpace.single (if c.1 then ![1,3] c.2 else ![0,2] c.2) 1) : E sd) i)) H := by
  classical
  let g := J+1
  obtain ⟨phaseCap,hphase,phaseBound⟩ := compactChartFiniteOrders (I:=Unit) g
    (fun _ => ψ) (fun _ => K) (fun _ => Ω) (fun _ => hK) (fun _ => hΩ)
    (fun _ => hKΩ) (fun _ => hψ.of_le (by simp))
  obtain ⟨idCap,hid,idBound⟩ := compactChartFiniteOrders (I:=Unit) g
    (fun _ => (id : E sn → E sn)) (fun _ => K) (fun _ => Ω) (fun _ => hK)
    (fun _ => hΩ) (fun _ => hKΩ) (fun _ => contDiff_id.contDiffOn)
  obtain ⟨lengthPrice,hpos,buyLength⟩ :=
    CriticalEmbedding.ThirdBatch07.PulseReceiverLength.exists_pulse_length_older_width_budget
      sk g (max M phaseCap) (hM.trans (le_max_left _ _))
  let L := (2:ℝ)^g*M*lengthPrice
  have hL : 0≤L := by dsimp [L]; positivity
  let Y := Colₛ × (E sn × ℝ)
  let I := ↥active × (Bool × Fin 2) × Fin sd
  let O : Set Y := univ ×ˢ (Ω ×ˢ univ)
  let K₁ : Set Y := closedBall 0 Qraw ×ˢ (K ×ˢ closedBall 0 L)
  have ho : IsOpen O := isOpen_univ.prod (hΩ.prod isOpen_univ)
  have hk : IsCompact K₁ := (isCompact_closedBall _ _).prod (hK.prod (isCompact_closedBall _ _))
  have inside : K₁⊆O := fun z hz => ⟨mem_univ _,hKΩ hz.2.1,mem_univ _⟩
  let field := fun (a : I) (z : Y) =>
    let j : Res := a.1
    let c := a.2.1
    let op := (referenceNormalSphereSpray (I:=𝓘(ℝ,E sn)) P
      (Prod.fst : Man × ℝ → Man) (R j) (χ j) (A j) z.1 1 (foot z.2.1,z.2.2)).toContinuousLinearMap
    (((Real.sqrt 2 * (TerminalFourierData.harmonicOrder c.2 : ℝ)) •
      op (EuclideanSpace.single (if c.1 then ![1,3] c.2 else ![0,2] c.2) 1) : E sd) a.2.2)
  have smooth (a : I) : ContDiffOn ℝ ∞ (field a) O := by
    let j := a.1
    let c := a.2.1
    let basisVec : E 4 := EuclideanSpace.single (if c.1 then ![1,3] c.2 else ![0,2] c.2) 1
    have foot' : ContMDiffOn 𝓘(ℝ,Y) 𝓘(ℝ,E sn) ∞ (fun z : Y => foot z.2.1) O :=
      hf.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn (fun _ hz => hz.2.1)
    have args : ContMDiffOn 𝓘(ℝ,Y) ((𝓘(ℝ).prod 𝓘(ℝ,Colₛ)).prod ((𝓘(ℝ,E sn)).prod 𝓘(ℝ))) ∞
        (fun z : Y => (((1:ℝ),z.1),(foot z.2.1,z.2.2))) O :=
      (contMDiffOn_const.prodMk contDiff_fst.contMDiff.contMDiffOn).prodMk
        (foot'.prodMk (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn)
    have op := ((referenceNormalSphereSpray_contMDiff_operator (I:=𝓘(ℝ,E sn))
      (IY:=((𝓘(ℝ,E sn)).prod 𝓘(ℝ))) P Prod.fst (R j) (χ j) (A j)
      hP inj contMDiff_fst (hR j j.property) (hRs j j.property) (hχ j j.property) (hA j j.property)
      ).comp_contMDiffOn args).contDiffOn
    have value := op.clm_apply (contDiffOn_const (c:=basisVec))
    let read : E sd →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin sd => ℝ) a.2.2
    exact read.contDiff.comp_contDiffOn (value.const_smul
      (Real.sqrt 2 * (TerminalFourierData.harmonicOrder c.2 : ℝ)))
  obtain ⟨C,hC,bound⟩ := compactChartFiniteOrders g field (fun _ => K₁) (fun _ => O)
    (fun _ => hk) (fun _ => ho) (fun _ => inside) (fun a => (smooth a).of_le (by simp))
  let «D» := max 1 (max Qraw (max idCap L))
  have hD : 1≤«D» := le_max_left _ _
  have hDpos : 0<«D» := zero_lt_one.trans_le hD
  have hD₀ : 0≤«D» := hDpos.le
  refine ⟨(g.factorial:ℝ)*C*«D»^g,by positivity,?_⟩
  intro ρ hρ s r hsr hr U S hU hUΩ hSU hSK b w p v bb bw hp hw hv pulse spray j c i
  have hs := hsr.trans hr
  have wref := fold_weighted (s:=s) le_rfl hsr Subset.rfl le_rfl bw.2
  have bref : JetBudget g s U S b M := ⟨bb.1,fold_weighted le_rfl hsr Subset.rfl le_rfl bb.2⟩
  have length := buyLength (E sn) (E sv) U S hU hSU s 0 p w v ψ bw.1
    ((hψ.mono hUΩ).of_le (by simp)) hp hw hv
    (fun k _ hkg y hy => (wref.2 k hkg y hy).trans (le_max_left _ _))
    (fun k _ hkg y hy =>
      ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.property.le hs)).trans
        (phaseBound () k hkg y (hSK hy))).trans (le_max_right _ _))
  have bpulse : JetBudget g s U S pulse L := by
    simpa only [pulse,L,zero_add,smul_eq_mul] using JetBudget.smul hU hSU bref length
  let innerMap := fun y : E sn => (ρ j,(y,pulse y))
  have b₁ : JetBudget g s U S (fun _ : E sn => ρ j) «D» := by
    refine ⟨contDiffOn_const,hD₀,?_⟩
    intro k _ y _
    cases k with
    | zero => simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        (hρ j j.property).trans ((le_max_left _ _).trans (le_max_right 1 _))
    | succ k => simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k),Pi.zero_apply,
                            norm_zero,mul_zero]; exact hD₀
  have b₂ : JetBudget g s U S (id : E sn → E sn) «D» := by
    refine ⟨contDiff_id.contDiffOn,hD₀,?_⟩
    intro k hkg y hy
    exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.property.le hs)).trans
      (idBound () k hkg y (hSK hy))).trans <|
        (le_max_left idCap L).trans ((le_max_right Qraw _).trans (le_max_right 1 _))
  have innerPaid : JetBudget g s U S innerMap «D» := coordinate_budget_pair hU hSU b₁
    (coordinate_budget_pair hU hSU b₂ (bpulse.le <|
        (le_max_right idCap L).trans ((le_max_right Qraw _).trans (le_max_right 1 _))))
  have mapU : MapsTo innerMap U O := fun y hy => ⟨mem_univ _,hUΩ hy,mem_univ _⟩
  have mapS : MapsTo innerMap S K₁ := by
    intro y hy
    have hvalue := bpulse.2.2 0 (Nat.zero_le _) y hy
    refine ⟨?_,hSK hy,?_⟩
    · simpa only [mem_closedBall,dist_zero_right] using hρ j j.property
    · simpa only [mem_closedBall,dist_zero_right,pow_zero,one_mul,norm_iteratedFDeriv_zero] using hvalue
  let a : I := ⟨j,c,i⟩
  change JetBudget g s U S ((field a) ∘ innerMap) _
  refine ⟨((smooth a).of_le (by simp)).comp innerPaid.1 mapU,by positivity,?_⟩
  intro k hkg y hy
  let pt := fun z : E sn => y+(s:ℝ) • z
  have hpt : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul _)
  have pt0 : pt 0=y := by simp [pt]
  have atInner : ContDiffAt ℝ g innerMap (pt 0) := by
    rw [pt0]
    exact innerPaid.1.contDiffAt (hU.mem_nhds (hSU hy))
  have localReg := atInner.comp 0
    (show ContDiffAt ℝ g pt 0 from hpt.contDiffAt.of_le (by simp))
  have here : innerMap (pt 0)∈K₁ := by rw [pt0]; exact mapS hy
  have pay := NativeJointFrameJets.local_comp_bound k (field a) (innerMap ∘ pt) 0 C «D»
    (((smooth a).contDiffAt (ho.mem_nhds (inside here))).of_le (by simp))
    (localReg.of_le (by exact_mod_cast hkg))
    (fun l hl => bound a l (hl.trans hkg) _ here)
    (fun l hpos hl => (working_scale_norm innerMap y s l).le.trans
      ((innerPaid.2.2 l (hl.trans hkg) y hy).trans (le_self_pow₀ hD (by omega))))
  have hfac : (k.factorial:ℝ)≤g.factorial := by exact_mod_cast Nat.factorial_le hkg
  exact (working_scale_norm ((field a) ∘ innerMap) y s k).symm.le.trans <|
    pay.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC.le)
      (pow_le_pow_right₀ hD hkg) (pow_nonneg hD₀ _) (by positivity))

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set Topology GlobalEmbedding.Paper
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Convergence.Smoothing
open scoped ContDiff InnerProductSpace BigOperators Classical
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open SlowDebit PolarGap NativeAccelerationJets NativeTangentialLeakageJets PulseStageMetricBudget FiniteStageMetricBudget

/-- The history and terminal shape orders are independent. Choose the reference,
ordinary and pulse history prices at `Jhistory` first. Terminal material prices
at `Jshape` then determine the position and amplitude bounds, before the tolerance
and terminal ratio. Both parts use the same horizontal approximation and history. -/
theorem exists_same_h2_terminal_entry_early_prices_at_orders.{uM, uMenu, uFiber, uReg, uRes, uAx, uMode, uSite, uDonor, uCopy}
    {n m k : ℕ} {M : Type uM} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (Jhistory Jshape : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (hdb : ∀x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) :
    ∃ refF : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ refF ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) refF x)) ∧
      (∀ x, ‖refF x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) refF x z -
        mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (1/12:ℝ)^2*g'.inner x z z) ∧
      ∀ («ι» : Type uMenu) [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (E n)),
      (∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) →
      ∀ (KInit ΩInit : «ι» → Set (E n)), (∀ i, IsCompact (KInit i)) → (∀ i, IsOpen (ΩInit i)) →
      (∀ i, KInit i ⊆ ΩInit i) → (∀ i, ΩInit i ⊆ (chart i).target) →
      ∀ (Reg : Type uReg) (Res : Type uRes) (Ax : Type uAx) (Mode : Type uMode) (Site : Type uSite)
        [Fintype Reg] (W : M → Type uFiber) [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
        [∀ x, CompleteSpace (W x)] (T : TerminalFourierData Reg Res Mode M W)
        («D» : FourPartData (Fin m) Res Ax Mode Site M),
        «D».ordinary = Finset.univ → T.RowSeparation «D» → (T.install «D»).Smooth (n:=n) →
      let φ := fun l i => «D».ordinaryPhase i ∘ ((chart l).symm : E n → M)
      let ψ := fun l => «D».pulsePhase ∘ ((chart l).symm : E n → M)
      ∀ (domain : «ι» → ℕ → Set (E n)) (K : «ι» → Fin m → Set (E n)),
        (∀ l j, IsOpen (domain l j)) → (∀ l i, IsCompact (K l i)) →
        (∀ l i, K l i ⊆ domain l i.val) → (∀ l i, domain l (i.val+1) ⊆ K l i) →
        (∀ l, domain l 0 ⊆ KInit l) → (∀ l i, ContDiffOn ℝ ∞ (φ l i) (ΩInit l)) →
      ∀ (Kp patch : «ι» → Set (E n)), (∀ l, IsCompact (Kp l)) →
        (∀ l, Kp l ⊆ domain l m) → (∀ l, ContDiffOn ℝ ∞ (ψ l) (domain l m)) →
        (∀ l, IsOpen (patch l)) → (∀ l, patch l ⊆ Kp l) →
        (∀ x : M, ∃ l : «ι», ∃ z ∈ patch l, (chart l).symm z = x) →
      ∀ (Donor : Type uDonor) (Copy : Type uCopy) [Fintype Donor] [Fintype Copy] (q : ℕ)
        (Kterm Ωterm : «ι» → Set (E n)) (eventBound : «ι» → MainPacket.Event (↥«D».residual ⊕
          (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3)) (criticalDim n) → ℝ),
      (∀ l, IsCompact (Kterm l)) → (∀ l, IsOpen (Ωterm l)) →
      (∀ l, Kterm l ⊆ Ωterm l) → (∀ l, Ωterm l ⊆ (chart l).target) →
      (∀ l i, ContDiffOn ℝ ∞ (InstalledPacket.materialPhase (terminalFourierChartData T ((chart l).symm : E n → M))
        (terminalDebitChartData «D» ((chart l).symm : E n → M)) i) (Ωterm l)) →
      (∀ l o, ContDiffOn ℝ ∞ (InstalledPacket.materialEventPhase (terminalFourierChartData T ((chart l).symm : E n → M))
        (terminalDebitChartData «D» ((chart l).symm : E n → M)) o) (Ωterm l)) → (∀ l o, 0≤eventBound l o) →
      letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
      ∃ cb > (0:ℝ), ∃ db > (0:ℝ), ∀ strength : ℝ, 1 ≤ strength →
      ∃ R : ℝ, 1 ≤ R ∧ strength ≤ R ∧ ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∃ Dmax > (0:ℝ),
      ∃ C₀ > (0:ℝ), ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Kpre > (0:ℝ),
      ∀ prices : «ι» → TerminalShapeBudget.ShapePrices,
      ∃ price > (0:ℝ), Kpre≤price ∧ ∃ α > (0:ℝ),
      ∀ η τ : ℝ, 0<η → 0<τ → τ≤1 →
      ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
      ∀ (recipe : Recipe M m k) (ell : Fin m → M → ℝ) (v : Fin k → M → E (2*n-1))
        (hv : ∀ j x, recipe.weight j x ≠ 0 → v j x ∈ normalSpace (I:=𝓘(ℝ,E n)) refF x),
        recipe.phase = «D».ordinaryPhase → recipe.pulsePhase = «D».pulsePhase →
        (∀ i x, ell i x ∈ Icc (0 : ℝ) 1) →
        (∀ i x, recipe.amplitude i x = (1-ell i x+ell i x/strength)⁻¹) →
        (∀ x, recipe.pulseAmplitude x=1) →
        (∀ l i, ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).amplitude i) (ΩInit l)) →
        (∀ l j, ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).weight j) (ΩInit l)) →
        (∀ l j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (fun x => recipe.weight j x • v j x)
          (((chart l).symm : E n → M) '' ΩInit l)) →
        (∀ j x, |recipe.weight j x| ≤ 1) →
        (∀ j x, recipe.weight j x ≠ 0 → inner ℝ (v j x) (v j x)=1) →
        (∀ l x, x∈patch l → ∑ j, recipe.weight j ((chart l).symm x) = 1) →
        let actualData : FourPartData (Fin m) Res Ax Mode Site M := { «D» with
          ordinaryWeight := recipe.amplitude
          pulseAmplitude := recipe.pulseAmplitude
          pulseEnergy := fun x => referencePulseEnergy recipe refF v hv x (2*Real.pi)
          ordinaryRatio := fun i => prefixRatio t i.castSucc
          pulseRatio := prefixRatio t (Fin.last m)
          terminalRatio := totalRatio τ t }
        let H := (T.install actualData).family (n:=n)
        ∀ A : ℝ, 0<A → A<α →
        let μStar := A*totalRatio τ t
        let η₀ := min (1/4:ℝ) (η*μStar^2/((m:ℝ)+2))
        0<η₀ ∧ η₀≤1/4 ∧ η₀≤η*μStar^2/((m:ℝ)+2) ∧ Dmax*A^2+η₀≤1/2 ∧
        Phase1.IsSmoothSymmetricTensor (H A) ∧ (∀ x z, |H A x z z|≤Dmax*A^2*g'.inner x z z) ∧
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
              (∀ x, ‖u x-f x‖ ≤ C₀*A) ∧
              (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x z -
                mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (C₀*A)^2*g'.inner x z z) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) refF x).starProjection‖ ≤ (1/2:ℝ),
              let initial : M → E (criticalDim n) := initialCriticalGraph hn δ u b
              let hs := (Reference.Phase1Check.reference_inventory n hn).1
              let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
              let hN := (congrArg ((2*n-1)+·) room).trans hs
              let door : ProjectionDoor (n:=n) refF u := fun x => (gap x).trans_lt (by norm_num)
              let bank : InitialColumns M (criticalDim n) m k :=
                actualHeightColumns hN recipe refF u (room.symm ▸ padHeight hr b) δ hi door v hv
              (∀ x z, z ≠ 0 →
                (originalResidual g initial x z z-H A x z z)/μStar^2 ≤
                  (η/((m:ℝ)+2))*g'.inner x z z) ∧
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial ∧ IsEmbedding initial ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) initial x)) ∧
              (∀ x z w, originalResidual g initial x z w =
                g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
              (∀ x z, z ≠ 0 → 0 < originalResidual g initial x z z - H A x z z ∧
                originalResidual g initial x z z - H A x z z < η₀*g'.inner x z z) ∧
              bank.Valid (n:=n) recipe initial ∧
              (∀ x τ, PulseCompanion.energy τ (fun θ => pulseK recipe bank (start initial) (x,θ)) =
                referencePulseEnergy recipe refF v hv x τ) ∧
              ∃ radius > (0:ℝ), radius≤1 ∧ ∀ r₀ : Scale, (r₀:ℝ)≤radius →
              ∃ (r : Fin m → Scale) (s sTerm : Scale),
                (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
                (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
                (sTerm:ℝ)=(s:ℝ)*τ ∧
                (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
                  (r i:ℝ)≤previousWidth r₀ r i.val) ∧
                (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
                (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
                let L := A/(r₀:ℝ)
                let μ := L*(s:ℝ)
                let μTerm := L*(sTerm:ℝ)
                let actual : ℕ → State M (criticalDim n) :=
                  realize (n:=n) (N:=criticalDim n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                (∀ (cosSlots sinSlots : Res → (x : M) → Fin 2 → W x)
                  (Q : (x : M) → W x →ₗᵢ[ℝ] E (criticalDim n)) (axis : Ax → M → E (criticalDim n))
                  (mat : TerminalReceiverMaterials (↥«D».residual ⊕ (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3))
                    Donor Copy M n (criticalDim n) (criticalDim n)),
                  let Tact : TerminalFourierData Reg Res Mode M W := {T with cosAccel := cosSlots, sinAccel := sinSlots}
                  let pre := (actual (m+1)).F
                  let Fnew := terminalInstalledMap Tact actualData Q axis mat pre sTerm μTerm strength
                  ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow →
                  (∀ j ∈ actualData.residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
                    (fun x => actualData.residualMask j x • Q x (Tact.cosAccel j x h))) →
                  (∀ j ∈ actualData.residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
                    (fun x => actualData.residualMask j x • Q x (Tact.sinAccel j x h))) →
                  (∀ i ∈ actualData.axes, ∀ σ ∈ actualData.sites i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
                    (fun x => actualData.cutoff σ x • axis i x)) →
                  (∀ o, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (mat.phase o)) →
                  (∀ o g' (i : Fin (mat.scheme o g').count), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
                    (fun x => ((mat.partition o g' x * mat.amplitude o x) * (mat.scheme o g').weight i) •
                      mat.column ((mat.scheme o g').name i) x)) →
                  (∀ p : M, ∃ e : OpenPartialHomeomorph M (E n),
                    e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M ∧ p ∈ e.source ∧ ∀ o g',
                    ContDiffAt ℝ ∞ (fun z =>
                      let x := e.symm z
                      let Iₓ := inverseChartDifferential e z
                      (mat.partition o g' x * mat.amplitude o x) • (mat.scheme o g').remainder
                        ((mat.leftFirst o x).comp Iₓ) ((mat.rightFirst o x).comp Iₓ)
                        ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp Iₓ)
                        ((mat.shiftFirst o g' x).comp Iₓ) ((mat.stepFirst o g' x).comp Iₓ)) (e p)) →
                  ∀ (w : «ι» → Window Reg (↥actualData.residual ⊕
                      (Σ i : ↥actualData.axes, ↥(actualData.sites i.1) × ↥actualData.modes × Fin 3)) Donor Copy n (criticalDim n) (criticalDim n))
                    (frame : «ι» → TerminalShapeBudget.OldFrame n (criticalDim n) q),
                  (∀ l, TerminalShapeBudget.ShapeInputs Jshape (Kterm l) (Ωterm l) (eventBound l) (prices l) (w l) (frame l)) →
                  (∀ l, MapsTo (w l).point (w l).observations (patch l)) →
                  (∀ x : M, ∃ l y, y ∈ (w l).observations ∧ (chart l).symm ((w l).point y)=x) →
                  (∀ l, (w l).scale=sTerm) → (∀ l, (w l).μ=μTerm) → (∀ l, (w l).C=strength) →
                  (∀ l, (w l).main = InstalledPacket.packet
                    (terminalFourierChartData Tact ((chart l).symm : E n → M))
                    (terminalDebitChartData actualData ((chart l).symm : E n → M))
                    (fun z => Q ((chart l).symm z)) (fun i z => axis i ((chart l).symm z))) →
                  (∀ l y, y ∈ (w l).domain → ∀ i ∈ actualData.axes, ‖axis i ((chart l).symm ((w l).point y))‖ = 1) →
                  (∀ l, EqOn (w l).old (nativePosition (pre ∘ ((chart l).symm : E n → M)) (w l).center
                    (w l).scale) (w l).domain) →
                  (∀ l, mat.Reads (w l) (chart l) (Ωterm l)) →
                  ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fnew ∧
                  (∀ x, ‖Fnew x-initial x‖ ≤ price*A*(r₀:ℝ)) ∧
                  (∀ x, ‖mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (Fnew-initial) x‖ ≤ (2/a)*price*A) ∧
                  Reference.Draft.heightMargins Fnew (fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal)
                    (cb/2) (db/2) ∧ IsClosedEmbedding Fnew) ∧
                μTerm=μStar ∧
                (∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
                  H A x z w -
                    (∑ j ∈ Finset.range (m+1), historyDebit (n:=n) recipe bank initial r
                      (fun i => L*(r i:ℝ)) s μ j x z w) =
                    formalTrigMean (T.residualGram actualData A x z w) +
                      ∑ i ∈ actualData.axes, formalTrigMean (T.masterGram actualData A i x z w)) ∧
                (∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
                  let maps := historyMap (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                  let hd := historyDebit (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                  let σ := historySlope (fun i => L*(r i:ℝ)) μ
                  originalResidual g (actual (m+1)).F x z w / μTerm^2 =
                    (originalResidual g initial x z w - H A x z w +
                      (formalTrigMean (T.residualGram actualData A x z w) +
                        ∑ i ∈ actualData.axes, formalTrigMean (T.masterGram actualData A i x z w))) /
                        μTerm^2 -
                      ∑ j ∈ Finset.range (m+1), (σ j/μTerm)^2 *
                        ActualMetricHistory.stageError maps hd σ j x z w) ∧
                (∀ j : ℕ, IsClosedEmbedding (actual j).F) ∧
                (∀ j : ℕ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (actual j).F ∧
                  ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (actual j).F x)) ∧
                (∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F) ∧
                (∀ j, Carries (n:=n) initial (actual j)) ∧
                ∀ l : «ι»,
                let U := patch l
                let e := chart l
                let Ω := domain l
                let data := recipe.inChart e
                let cols := bank.inChart e
                let F := initial ∘ (e.symm : E n → M)
                let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
                let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) m
                let next := realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
                let cap := C*(accumulated r₀ r L ε m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
                ((∀ j≤m, (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
                  (realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
                (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
                (∀ j≤m, OrdinaryPrefixBound Jhistory j data cols startWeak F Ω r₀ r L B a ε P) ∧
                JetBudget (Jhistory+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
                JetBudget (Jhistory+1) s U U (fun x => (μ^2)⁻¹ •
                  (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
                  PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
                WeightedJetBound (Jhistory+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
                (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
                  fderiv ℝ next.F x∈FirstJetClass.firstJets
                    (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
                (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
                  WeightedJetBound (Jhistory+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
                  ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
                cap ≤ τ^2*η/((m:ℝ)+2) ∧
                JetBudget Jhistory s U U (fun x =>
                  nativeChartGramForm (fderiv ℝ ((realize (n:=n) recipe bank initial r
                    (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : E n → M)) x) -
                  nativeChartGramForm (fderiv ℝ F x) -
                  (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
                  μ^2 • PulseStageMetricBudget.debit
                    (fun q : E n × ℝ => pulseK recipe bank
                      (ordinaryPrefix (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) m)
                      (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
                  (η*μTerm^2) := by
  classical
  obtain ⟨refF,href,hiRef,nearRef,derRef,historyMenu⟩ :=
    actual_debit_preterminal_early_prices.{uM,uMenu,uFiber,uReg,uRes,uAx,uMode,uSite}
      (k:=k) hn room Jhistory hδ b hb hbInj hdb g g' hbase f hf hH2
  refine ⟨refF,href,hiRef,nearRef,derRef,?_⟩
  intro «ι» finiteMenu chart he KInit ΩInit hKInit hΩInit hKΩInit htarget Reg Res Ax Mode Site
    finiteReg W normW innerW completeW T «D» full sep smoothD φ ψ domain K hO hK hKO inside startInside
    hφ Kp patch hKp hpK hψ hPatch hPatchK covers Donor Copy finDonor finCopy q Kterm Ωterm eventBound hKT hΩT hKΩT hTargetT hTφ hTψ hEvent
  letI : Fintype «ι» := Fintype.ofFinite «ι»
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨cb,hcb,db,hdb',termCap,termCapNN,terminalPrices⟩ :=
    exists_prepaid_installed_terminal_map_embedding (m:=m) (k:=k) (q:=q) (Donor:=Donor) (Copy:=Copy)
      hn g b hb hbInj hdb δ hδ Jshape T «D» chart Kterm Ωterm eventBound he hKT hΩT hKΩT hTargetT hTφ hTψ hEvent
  refine ⟨cb,hcb,db,hdb',?_⟩
  intro strength hstr
  obtain ⟨R,hR,strR,B,hB,a,ha,Dmax,hDmax,C₀,hC₀,P,hP,C,hC,α,hα,widthPrices⟩ :=
    historyMenu «ι» chart he KInit ΩInit hKInit hΩInit hKΩInit htarget Reg Res Ax Mode Site W T «D»
      full sep smoothD domain K hO hK hKO inside startInside hφ Kp patch hKp hpK hψ hPatch hPatchK covers
      strength hstr
  obtain ⟨_,_,_,_,fitted⟩ := exists_fitted_recipe_material_price (k:=k)
    chart KInit ΩInit hKInit hΩInit hKΩInit φ hφ strength hstr
  refine ⟨R,hR,strR,B,hB,a,ha,Dmax,hDmax,?_⟩
  have startΩ (l : «ι») : domain l 0 ⊆ ΩInit l := (startInside l).trans (hKΩInit l)
  have hR₀ : 0≤R := zero_le_one.trans hR
  obtain ⟨Kpre,hKpre,closeAt⟩ := exists_finite_history_c1_closeness (dv:=criticalDim n) (k:=k)
    φ ψ chart domain K hO hK hKO inside (fun l i => (hφ l i).mono (startΩ l))
    Kp hKp hpK hψ patch hPatch hPatchK covers B a (R+1) P ha (by linarith only [hR₀]) hP.le
  refine ⟨C₀,hC₀,P,hP,C,hC,Kpre,hKpre,?_⟩
  intro prices
  obtain ⟨Hm,hm,Ht,htan,AEmb,hEmb,keep⟩ := terminalPrices strength hstr prices a Kpre ha hKpre.le
  let Hd := 1 + ∑ l, 2*termCap l*(1+((prices l).column:ℝ))
  have hd : 0<Hd := by
    apply add_pos_of_pos_of_nonneg zero_lt_one
    exact Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (by norm_num) (termCapNN l))
      (add_nonneg zero_le_one (prices l).column.coe_nonneg)
  let price := Kpre+(Hm+Hd+Ht)
  have pricePos : 0<price := add_pos hKpre (add_pos (add_pos hm hd) htan)
  let amplitudeLimit := min α (min 1 AEmb)
  have prefix_le : Kpre ≤ price := by
    dsimp only [price]
    linarith only [hm,hd,htan]
  refine ⟨price,pricePos,prefix_le,amplitudeLimit,lt_min hα (lt_min zero_lt_one hEmb),?_⟩
  intro η τ hη hτ hτ₁
  obtain ⟨t,ht,ε,hε,run⟩ := widthPrices η τ hη hτ hτ₁
  refine ⟨t,ht,ε,hε,?_⟩
  intro recipe ell v hv samePhase samePulse hell fit pulse ampCharts weightCharts weakCharts weightAbs unit
    partition actualData H A hA hAmax μStar η₀
  have oldSmall : A<α := hAmax.trans_le (min_le_left _ _)
  have heightSmall : A<AEmb := hAmax.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have unitA : A≤1 := (hAmax.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  obtain ⟨hη₀,quarter,amount,smallH,regularH,boundH,u,hu,hi,«near»,der,gap,installed⟩ :=
    run recipe ell v hv samePhase samePulse hell fit pulse ampCharts weightCharts weakCharts weightAbs unit
      partition A hA oldSmall
  refine ⟨hη₀,quarter,amount,smallH,regularH,boundH,u,hu,hi,«near»,der,gap,?_⟩
  intro initial hs hr hN door bank
  obtain ⟨normalized,smooth,embed,inj,residual,strict,valid,energy,radius,posRadius,oneRadius,makeHistory⟩ := installed
  have inRange := (fitted recipe ell hell fit pulse).1
  have pulseOne (l : «ι») : (recipe.inChart (chart l)).pulseAmplitude = fun _ => (1:ℝ) :=
    funext fun x => pulse ((chart l).symm x)
  have pulseSmooth (l : «ι») : ContDiffOn ℝ ∞ (recipe.inChart (chart l)).pulseAmplitude (ΩInit l) := by
    rw [pulseOne l]
    exact contDiffOn_const
  let scalars (l : «ι») : Fin m ⊕ (Fin k ⊕ Unit) → E n → ℝ :=
    Sum.elim ((recipe.inChart (chart l)).amplitude) (Sum.elim ((recipe.inChart (chart l)).weight)
      (fun _ => (recipe.inChart (chart l)).pulseAmplitude))
  obtain ⟨scalarWidth,hWidth,_,scalarBound⟩ := initial_table_width 1 R hR₀ KInit ΩInit hKInit hΩInit hKΩInit scalars
    (by intro l e; rcases e with i | (j | h)
        · exact ampCharts l i
        · exact weightCharts l j
        · exact pulseSmooth l)
    (by intro l e z _; rcases e with i | (j | h)
        · change ‖recipe.amplitude i ((chart l).symm z)‖ ≤ R
          have val := inRange i ((chart l).symm z)
          rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans val.1)]
          exact val.2.trans strR
        · change ‖recipe.weight j ((chart l).symm z)‖ ≤ R
          rw [Real.norm_eq_abs]
          exact (weightAbs j _).trans hR
        · change ‖recipe.pulseAmplitude ((chart l).symm z)‖ ≤ R
          rw [pulse, norm_one]
          exact hR)
  refine ⟨normalized,smooth,embed,inj,residual,strict,valid,energy,min radius scalarWidth,
    lt_min posRadius hWidth,(min_le_left _ _).trans oneRadius,?_⟩
  intro r₀ hr₀
  have oldWidth : (r₀:ℝ)≤radius := hr₀.trans (min_le_left _ _)
  have lateWidth : (r₀:ℝ)≤scalarWidth := hr₀.trans (min_le_right _ _)
  obtain ⟨r,s,sTerm,ord,pulseWidth,termWidth,rel,steps,last,down,termDown,history⟩ := makeHistory r₀ oldWidth
  refine ⟨r,s,sTerm,ord,pulseWidth,termWidth,rel,steps,last,down,termDown,?_⟩
  intro L μ μTerm actual
  refine ⟨?_,history⟩
  obtain ⟨_,_,_,_,reg,_,_,chartBill⟩ := history
  have nested (l : «ι») (i j : ℕ) (hij : i≤j) (hj : j≤m) : domain l j⊆domain l i := by
    induction j with
    | zero =>
      have eq : i=0 := by omega
      subst i; exact Subset.rfl
    | succ j ih =>
      by_cases eq : i=j+1
      · subst i; exact Subset.rfl
      · let d : Fin m := ⟨j,by omega⟩
        exact ((inside l d).trans (hKO l d)).trans (ih (by omega) (by omega))
  have sub (l : «ι») (i : ℕ) (hi : i≤m) : patch l⊆domain l i :=
    (hPatchK l).trans ((hpK l).trans (nested l i m hi le_rfl))
  have phaseEq (l : «ι») : (recipe.inChart (chart l)).phase=φ l :=
    funext fun i => funext fun x => congrFun (congrFun samePhase i) ((chart l).symm x)
  have pulseEq (l : «ι») : (recipe.inChart (chart l)).pulsePhase=ψ l :=
    funext fun x => congrFun samePulse ((chart l).symm x)
  have close := closeAt Jhistory A ε hA unitA recipe phaseEq pulseEq bank initial r₀ r s
    (oldWidth.trans oneRadius) (fun i => (steps i).2) down
  have prefixClose := close (by
    intro l
    have bought (o : Fin m ⊕ (Fin k ⊕ Unit)) : WeightedJetBound 1 r₀ (domain l 0) (scalars l o) (R+1) :=
      fold_weighted le_rfl le_rfl (startInside l) le_rfl (scalarBound r₀ lateWidth l o)
    have bill := (chartBill l).1
    refine ⟨fun i => ⟨(ampCharts l i).mono (startΩ l),bought (.inl i)⟩,
      fun j => ⟨(weightCharts l j).mono (startΩ l),bought (.inr (.inl j))⟩,
      (pulseSmooth l).mono (startΩ l),bought (.inr (.inr ())),bill.2.2.1,?_⟩
    intro j hj
    by_cases early : j≤m
    · exact ((bill.1 j early).map_eq).mono (sub l j early)
    · have eq : j=m+1 := by omega
      subst j; exact bill.2.1.map_eq) (m+1)
  have comp (x : M) (z : TangentSpace 𝓘(ℝ,E n) x) : g'.inner x z z≤g.inner x z z := by
    rw [hbase]
    apply sub_le_self
    apply mul_nonneg (sq_nonneg δ)
    simp only [inducedMetric_apply,innerₗ_apply_apply]
    exact real_inner_self_nonneg
  have half := NativeEllipticity.original_residual_half_bound_of_debit
    g g' initial (H A) (Dmax*A^2) η₀ smallH comp boundH strict
  have lower (l : «ι») (z : E n) (hz : z∈patch l) (v : E n) :
      a*‖v‖≤‖fderiv ℝ (initial ∘ ((chart l).symm : E n → M)) z v‖ :=
    (((chartBill l).1.2.2.1 0 (Nat.zero_le m)).first z (sub l 0 (Nat.zero_le m) hz)).2 v
  have sr₀ : (sTerm:ℝ)≤r₀ := termDown.trans (down.trans
    (prefix_width_le r₀ r (fun i => (steps i).2) m le_rfl))
  have μA : μTerm≤A := (mul_le_mul_of_nonneg_left sr₀ (div_pos hA r₀.property).le).trans_eq
    (div_mul_cancel₀ A r₀.property.ne')
  intro cosSlots sinSlots Q axis mat Tact pre Fnew hslow hcos hsin hmaster hphase hcolumn hcopy
    w frame inputs intoPatch cover width amp strengthRead packet axes old materials
  exact keep cosSlots sinSlots recipe.amplitude recipe.pulseAmplitude
    (fun x => referencePulseEnergy recipe refF v hv x (2*Real.pi)) (fun i => prefixRatio t i.castSucc)
    (prefixRatio t (Fin.last m)) (totalRatio τ t) u recipe bank r (fun i => L*(r i:ℝ)) s μ
    Q axis mat sTerm r₀ μTerm A hA heightSmall (oldWidth.trans oneRadius) sr₀
    (mul_pos (div_pos hA r₀.property) sTerm.property).le μA (μA.trans unitA)
    smooth (reg (m+1)).1 (reg (m+1)).2 half prefixClose.1 hslow hcos hsin hmaster hphase hcolumn hcopy
    w frame inputs cover width amp strengthRead packet axes old materials
    (fun l y hy => lower l _ (intoPatch l hy)) (fun l y hy => prefixClose.2 l _ (intoPatch l hy))

/-- The equal-order entry point retains its original statement. -/
theorem exists_same_h2_terminal_entry_early_prices.{uM, uMenu, uFiber, uReg, uRes, uAx, uMode, uSite, uDonor, uCopy}
    {n m k : ℕ} {M : Type uM} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (hdb : ∀x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) :
    ∃ refF : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ refF ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) refF x)) ∧
      (∀ x, ‖refF x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) refF x z -
        mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (1/12:ℝ)^2*g'.inner x z z) ∧
      ∀ («ι» : Type uMenu) [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (E n)),
      (∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) →
      ∀ (KInit ΩInit : «ι» → Set (E n)), (∀ i, IsCompact (KInit i)) → (∀ i, IsOpen (ΩInit i)) →
      (∀ i, KInit i ⊆ ΩInit i) → (∀ i, ΩInit i ⊆ (chart i).target) →
      ∀ (Reg : Type uReg) (Res : Type uRes) (Ax : Type uAx) (Mode : Type uMode) (Site : Type uSite)
        [Fintype Reg] (W : M → Type uFiber) [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
        [∀ x, CompleteSpace (W x)] (T : TerminalFourierData Reg Res Mode M W)
        («D» : FourPartData (Fin m) Res Ax Mode Site M),
        «D».ordinary = Finset.univ → T.RowSeparation «D» → (T.install «D»).Smooth (n:=n) →
      let φ := fun l i => «D».ordinaryPhase i ∘ ((chart l).symm : E n → M)
      let ψ := fun l => «D».pulsePhase ∘ ((chart l).symm : E n → M)
      ∀ (domain : «ι» → ℕ → Set (E n)) (K : «ι» → Fin m → Set (E n)),
        (∀ l j, IsOpen (domain l j)) → (∀ l i, IsCompact (K l i)) →
        (∀ l i, K l i ⊆ domain l i.val) → (∀ l i, domain l (i.val+1) ⊆ K l i) →
        (∀ l, domain l 0 ⊆ KInit l) → (∀ l i, ContDiffOn ℝ ∞ (φ l i) (ΩInit l)) →
      ∀ (Kp patch : «ι» → Set (E n)), (∀ l, IsCompact (Kp l)) →
        (∀ l, Kp l ⊆ domain l m) → (∀ l, ContDiffOn ℝ ∞ (ψ l) (domain l m)) →
        (∀ l, IsOpen (patch l)) → (∀ l, patch l ⊆ Kp l) →
        (∀ x : M, ∃ l : «ι», ∃ z ∈ patch l, (chart l).symm z = x) →
      ∀ (Donor : Type uDonor) (Copy : Type uCopy) [Fintype Donor] [Fintype Copy] (q : ℕ)
        (Kterm Ωterm : «ι» → Set (E n)) (eventBound : «ι» → MainPacket.Event (↥«D».residual ⊕
          (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3)) (criticalDim n) → ℝ),
      (∀ l, IsCompact (Kterm l)) → (∀ l, IsOpen (Ωterm l)) →
      (∀ l, Kterm l ⊆ Ωterm l) → (∀ l, Ωterm l ⊆ (chart l).target) →
      (∀ l i, ContDiffOn ℝ ∞ (InstalledPacket.materialPhase (terminalFourierChartData T ((chart l).symm : E n → M))
        (terminalDebitChartData «D» ((chart l).symm : E n → M)) i) (Ωterm l)) →
      (∀ l o, ContDiffOn ℝ ∞ (InstalledPacket.materialEventPhase (terminalFourierChartData T ((chart l).symm : E n → M))
        (terminalDebitChartData «D» ((chart l).symm : E n → M)) o) (Ωterm l)) → (∀ l o, 0≤eventBound l o) →
      letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
      ∃ cb > (0:ℝ), ∃ db > (0:ℝ), ∀ strength : ℝ, 1 ≤ strength →
      ∃ R : ℝ, 1 ≤ R ∧ strength ≤ R ∧ ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∃ Dmax > (0:ℝ),
      ∃ C₀ > (0:ℝ), ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Kpre > (0:ℝ),
      ∀ prices : «ι» → TerminalShapeBudget.ShapePrices,
      ∃ price > (0:ℝ), Kpre≤price ∧ ∃ α > (0:ℝ),
      ∀ η τ : ℝ, 0<η → 0<τ → τ≤1 →
      ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
      ∀ (recipe : Recipe M m k) (ell : Fin m → M → ℝ) (v : Fin k → M → E (2*n-1))
        (hv : ∀ j x, recipe.weight j x ≠ 0 → v j x ∈ normalSpace (I:=𝓘(ℝ,E n)) refF x),
        recipe.phase = «D».ordinaryPhase → recipe.pulsePhase = «D».pulsePhase →
        (∀ i x, ell i x ∈ Icc (0 : ℝ) 1) →
        (∀ i x, recipe.amplitude i x = (1-ell i x+ell i x/strength)⁻¹) →
        (∀ x, recipe.pulseAmplitude x=1) →
        (∀ l i, ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).amplitude i) (ΩInit l)) →
        (∀ l j, ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).weight j) (ΩInit l)) →
        (∀ l j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (fun x => recipe.weight j x • v j x)
          (((chart l).symm : E n → M) '' ΩInit l)) →
        (∀ j x, |recipe.weight j x| ≤ 1) →
        (∀ j x, recipe.weight j x ≠ 0 → inner ℝ (v j x) (v j x)=1) →
        (∀ l x, x∈patch l → ∑ j, recipe.weight j ((chart l).symm x) = 1) →
        let actualData : FourPartData (Fin m) Res Ax Mode Site M := { «D» with
          ordinaryWeight := recipe.amplitude
          pulseAmplitude := recipe.pulseAmplitude
          pulseEnergy := fun x => referencePulseEnergy recipe refF v hv x (2*Real.pi)
          ordinaryRatio := fun i => prefixRatio t i.castSucc
          pulseRatio := prefixRatio t (Fin.last m)
          terminalRatio := totalRatio τ t }
        let H := (T.install actualData).family (n:=n)
        ∀ A : ℝ, 0<A → A<α →
        let μStar := A*totalRatio τ t
        let η₀ := min (1/4:ℝ) (η*μStar^2/((m:ℝ)+2))
        0<η₀ ∧ η₀≤1/4 ∧ η₀≤η*μStar^2/((m:ℝ)+2) ∧ Dmax*A^2+η₀≤1/2 ∧
        Phase1.IsSmoothSymmetricTensor (H A) ∧ (∀ x z, |H A x z z|≤Dmax*A^2*g'.inner x z z) ∧
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
              (∀ x, ‖u x-f x‖ ≤ C₀*A) ∧
              (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x z -
                mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (C₀*A)^2*g'.inner x z z) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) refF x).starProjection‖ ≤ (1/2:ℝ),
              let initial : M → E (criticalDim n) := initialCriticalGraph hn δ u b
              let hs := (Reference.Phase1Check.reference_inventory n hn).1
              let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
              let hN := (congrArg ((2*n-1)+·) room).trans hs
              let door : ProjectionDoor (n:=n) refF u := fun x => (gap x).trans_lt (by norm_num)
              let bank : InitialColumns M (criticalDim n) m k :=
                actualHeightColumns hN recipe refF u (room.symm ▸ padHeight hr b) δ hi door v hv
              (∀ x z, z ≠ 0 →
                (originalResidual g initial x z z-H A x z z)/μStar^2 ≤
                  (η/((m:ℝ)+2))*g'.inner x z z) ∧
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial ∧ IsEmbedding initial ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) initial x)) ∧
              (∀ x z w, originalResidual g initial x z w =
                g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
              (∀ x z, z ≠ 0 → 0 < originalResidual g initial x z z - H A x z z ∧
                originalResidual g initial x z z - H A x z z < η₀*g'.inner x z z) ∧
              bank.Valid (n:=n) recipe initial ∧
              (∀ x τ, PulseCompanion.energy τ (fun θ => pulseK recipe bank (start initial) (x,θ)) =
                referencePulseEnergy recipe refF v hv x τ) ∧
              ∃ radius > (0:ℝ), radius≤1 ∧ ∀ r₀ : Scale, (r₀:ℝ)≤radius →
              ∃ (r : Fin m → Scale) (s sTerm : Scale),
                (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
                (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
                (sTerm:ℝ)=(s:ℝ)*τ ∧
                (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
                  (r i:ℝ)≤previousWidth r₀ r i.val) ∧
                (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
                (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
                let L := A/(r₀:ℝ)
                let μ := L*(s:ℝ)
                let μTerm := L*(sTerm:ℝ)
                let actual : ℕ → State M (criticalDim n) :=
                  realize (n:=n) (N:=criticalDim n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                (∀ (cosSlots sinSlots : Res → (x : M) → Fin 2 → W x)
                  (Q : (x : M) → W x →ₗᵢ[ℝ] E (criticalDim n)) (axis : Ax → M → E (criticalDim n))
                  (mat : TerminalReceiverMaterials (↥«D».residual ⊕ (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3))
                    Donor Copy M n (criticalDim n) (criticalDim n)),
                  let Tact : TerminalFourierData Reg Res Mode M W := {T with cosAccel := cosSlots, sinAccel := sinSlots}
                  let pre := (actual (m+1)).F
                  let Fnew := terminalInstalledMap Tact actualData Q axis mat pre sTerm μTerm strength
                  ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow →
                  (∀ j ∈ actualData.residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
                    (fun x => actualData.residualMask j x • Q x (Tact.cosAccel j x h))) →
                  (∀ j ∈ actualData.residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
                    (fun x => actualData.residualMask j x • Q x (Tact.sinAccel j x h))) →
                  (∀ i ∈ actualData.axes, ∀ σ ∈ actualData.sites i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
                    (fun x => actualData.cutoff σ x • axis i x)) →
                  (∀ o, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (mat.phase o)) →
                  (∀ o g' (i : Fin (mat.scheme o g').count), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
                    (fun x => ((mat.partition o g' x * mat.amplitude o x) * (mat.scheme o g').weight i) •
                      mat.column ((mat.scheme o g').name i) x)) →
                  (∀ p : M, ∃ e : OpenPartialHomeomorph M (E n),
                    e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M ∧ p ∈ e.source ∧ ∀ o g',
                    ContDiffAt ℝ ∞ (fun z =>
                      let x := e.symm z
                      let Iₓ := inverseChartDifferential e z
                      (mat.partition o g' x * mat.amplitude o x) • (mat.scheme o g').remainder
                        ((mat.leftFirst o x).comp Iₓ) ((mat.rightFirst o x).comp Iₓ)
                        ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp Iₓ)
                        ((mat.shiftFirst o g' x).comp Iₓ) ((mat.stepFirst o g' x).comp Iₓ)) (e p)) →
                  ∀ (w : «ι» → Window Reg (↥actualData.residual ⊕
                      (Σ i : ↥actualData.axes, ↥(actualData.sites i.1) × ↥actualData.modes × Fin 3)) Donor Copy n (criticalDim n) (criticalDim n))
                    (frame : «ι» → TerminalShapeBudget.OldFrame n (criticalDim n) q),
                  (∀ l, TerminalShapeBudget.ShapeInputs J (Kterm l) (Ωterm l) (eventBound l) (prices l) (w l) (frame l)) →
                  (∀ l, MapsTo (w l).point (w l).observations (patch l)) →
                  (∀ x : M, ∃ l y, y ∈ (w l).observations ∧ (chart l).symm ((w l).point y)=x) →
                  (∀ l, (w l).scale=sTerm) → (∀ l, (w l).μ=μTerm) → (∀ l, (w l).C=strength) →
                  (∀ l, (w l).main = InstalledPacket.packet
                    (terminalFourierChartData Tact ((chart l).symm : E n → M))
                    (terminalDebitChartData actualData ((chart l).symm : E n → M))
                    (fun z => Q ((chart l).symm z)) (fun i z => axis i ((chart l).symm z))) →
                  (∀ l y, y ∈ (w l).domain → ∀ i ∈ actualData.axes, ‖axis i ((chart l).symm ((w l).point y))‖ = 1) →
                  (∀ l, EqOn (w l).old (nativePosition (pre ∘ ((chart l).symm : E n → M)) (w l).center
                    (w l).scale) (w l).domain) →
                  (∀ l, mat.Reads (w l) (chart l) (Ωterm l)) →
                  ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fnew ∧
                  (∀ x, ‖Fnew x-initial x‖ ≤ price*A*(r₀:ℝ)) ∧
                  (∀ x, ‖mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (Fnew-initial) x‖ ≤ (2/a)*price*A) ∧
                  Reference.Draft.heightMargins Fnew (fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal)
                    (cb/2) (db/2) ∧ IsClosedEmbedding Fnew) ∧
                μTerm=μStar ∧
                (∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
                  H A x z w -
                    (∑ j ∈ Finset.range (m+1), historyDebit (n:=n) recipe bank initial r
                      (fun i => L*(r i:ℝ)) s μ j x z w) =
                    formalTrigMean (T.residualGram actualData A x z w) +
                      ∑ i ∈ actualData.axes, formalTrigMean (T.masterGram actualData A i x z w)) ∧
                (∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
                  let maps := historyMap (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                  let hd := historyDebit (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                  let σ := historySlope (fun i => L*(r i:ℝ)) μ
                  originalResidual g (actual (m+1)).F x z w / μTerm^2 =
                    (originalResidual g initial x z w - H A x z w +
                      (formalTrigMean (T.residualGram actualData A x z w) +
                        ∑ i ∈ actualData.axes, formalTrigMean (T.masterGram actualData A i x z w))) /
                        μTerm^2 -
                      ∑ j ∈ Finset.range (m+1), (σ j/μTerm)^2 *
                        ActualMetricHistory.stageError maps hd σ j x z w) ∧
                (∀ j : ℕ, IsClosedEmbedding (actual j).F) ∧
                (∀ j : ℕ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (actual j).F ∧
                  ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (actual j).F x)) ∧
                (∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F) ∧
                (∀ j, Carries (n:=n) initial (actual j)) ∧
                ∀ l : «ι»,
                let U := patch l
                let e := chart l
                let Ω := domain l
                let data := recipe.inChart e
                let cols := bank.inChart e
                let F := initial ∘ (e.symm : E n → M)
                let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
                let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) m
                let next := realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
                let cap := C*(accumulated r₀ r L ε m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
                ((∀ j≤m, (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
                  (realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
                (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
                (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a ε P) ∧
                JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
                JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
                  (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
                  PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
                WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
                (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
                  fderiv ℝ next.F x∈FirstJetClass.firstJets
                    (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
                (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
                  WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
                  ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
                cap ≤ τ^2*η/((m:ℝ)+2) ∧
                JetBudget J s U U (fun x =>
                  nativeChartGramForm (fderiv ℝ ((realize (n:=n) recipe bank initial r
                    (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : E n → M)) x) -
                  nativeChartGramForm (fderiv ℝ F x) -
                  (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
                  μ^2 • PulseStageMetricBudget.debit
                    (fun q : E n × ℝ => pulseK recipe bank
                      (ordinaryPrefix (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) m)
                      (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
                  (η*μTerm^2) := by
  exact exists_same_h2_terminal_entry_early_prices_at_orders.{uM, uMenu, uFiber, uReg, uRes, uAx, uMode, uSite, uDonor, uCopy}
    (k:=k) hn room J J hδ b hb hbInj hdb g g' hbase f hf hH2

/-- One reference, horizontal graph and base width supply the preterminal history
and the terminal embedding. The terminal material provider supplies its fields
and their readings on this history after the common amplitude bound is fixed. -/
theorem exists_same_h2_terminal_entry.{uM, uMenu, uFiber, uReg, uRes, uAx, uMode, uSite, uDonor, uCopy}
    {n m k : ℕ} {M : Type uM} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (hdb : ∀x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) :
    ∃ refF : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ refF ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) refF x)) ∧
      (∀ x, ‖refF x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) refF x z -
        mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (1/12:ℝ)^2*g'.inner x z z) ∧
      ∀ («ι» : Type uMenu) [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (E n)),
      (∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) →
      ∀ (KInit ΩInit : «ι» → Set (E n)), (∀ i, IsCompact (KInit i)) → (∀ i, IsOpen (ΩInit i)) →
      (∀ i, KInit i ⊆ ΩInit i) → (∀ i, ΩInit i ⊆ (chart i).target) →
      ∀ (Reg : Type uReg) (Res : Type uRes) (Ax : Type uAx) (Mode : Type uMode) (Site : Type uSite)
        [Fintype Reg] (W : M → Type uFiber) [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
        [∀ x, CompleteSpace (W x)] (T : TerminalFourierData Reg Res Mode M W)
        («D» : FourPartData (Fin m) Res Ax Mode Site M),
        «D».ordinary = Finset.univ → T.RowSeparation «D» → (T.install «D»).Smooth (n:=n) →
      let φ := fun l i => «D».ordinaryPhase i ∘ ((chart l).symm : E n → M)
      let ψ := fun l => «D».pulsePhase ∘ ((chart l).symm : E n → M)
      ∀ (domain : «ι» → ℕ → Set (E n)) (K : «ι» → Fin m → Set (E n)),
        (∀ l j, IsOpen (domain l j)) → (∀ l i, IsCompact (K l i)) →
        (∀ l i, K l i ⊆ domain l i.val) → (∀ l i, domain l (i.val+1) ⊆ K l i) →
        (∀ l, domain l 0 ⊆ KInit l) → (∀ l i, ContDiffOn ℝ ∞ (φ l i) (ΩInit l)) →
      ∀ (Kp patch : «ι» → Set (E n)), (∀ l, IsCompact (Kp l)) →
        (∀ l, Kp l ⊆ domain l m) → (∀ l, ContDiffOn ℝ ∞ (ψ l) (domain l m)) →
        (∀ l, IsOpen (patch l)) → (∀ l, patch l ⊆ Kp l) →
        (∀ x : M, ∃ l : «ι», ∃ z ∈ patch l, (chart l).symm z = x) →
      ∀ (Donor : Type uDonor) (Copy : Type uCopy) [Fintype Donor] [Fintype Copy] (q : ℕ)
        (Kterm Ωterm : «ι» → Set (E n)) (eventBound : «ι» → MainPacket.Event (↥«D».residual ⊕
          (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3)) (criticalDim n) → ℝ),
      (∀ l, IsCompact (Kterm l)) → (∀ l, IsOpen (Ωterm l)) →
      (∀ l, Kterm l ⊆ Ωterm l) → (∀ l, Ωterm l ⊆ (chart l).target) →
      (∀ l i, ContDiffOn ℝ ∞ (InstalledPacket.materialPhase (terminalFourierChartData T ((chart l).symm : E n → M))
        (terminalDebitChartData «D» ((chart l).symm : E n → M)) i) (Ωterm l)) →
      (∀ l o, ContDiffOn ℝ ∞ (InstalledPacket.materialEventPhase (terminalFourierChartData T ((chart l).symm : E n → M))
        (terminalDebitChartData «D» ((chart l).symm : E n → M)) o) (Ωterm l)) → (∀ l o, 0≤eventBound l o) →
      letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
      ∃ cb > (0:ℝ), ∃ db > (0:ℝ), ∀ strength : ℝ, 1 ≤ strength →
      ∃ R : ℝ, 1 ≤ R ∧ strength ≤ R ∧ ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∃ Dmax > (0:ℝ),
      ∀ prices : «ι» → TerminalShapeBudget.ShapePrices, ∀ η τ : ℝ, 0<η → 0<τ → τ≤1 →
      ∃ C₀ > (0:ℝ), ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ price > (0:ℝ), ∃ α > (0:ℝ),
      ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
      ∀ (recipe : Recipe M m k) (ell : Fin m → M → ℝ) (v : Fin k → M → E (2*n-1))
        (hv : ∀ j x, recipe.weight j x ≠ 0 → v j x ∈ normalSpace (I:=𝓘(ℝ,E n)) refF x),
        recipe.phase = «D».ordinaryPhase → recipe.pulsePhase = «D».pulsePhase →
        (∀ i x, ell i x ∈ Icc (0 : ℝ) 1) →
        (∀ i x, recipe.amplitude i x = (1-ell i x+ell i x/strength)⁻¹) →
        (∀ x, recipe.pulseAmplitude x=1) →
        (∀ l i, ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).amplitude i) (ΩInit l)) →
        (∀ l j, ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).weight j) (ΩInit l)) →
        (∀ l j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (fun x => recipe.weight j x • v j x)
          (((chart l).symm : E n → M) '' ΩInit l)) →
        (∀ j x, |recipe.weight j x| ≤ 1) →
        (∀ j x, recipe.weight j x ≠ 0 → inner ℝ (v j x) (v j x)=1) →
        (∀ l x, x∈patch l → ∑ j, recipe.weight j ((chart l).symm x) = 1) →
        let actualData : FourPartData (Fin m) Res Ax Mode Site M := { «D» with
          ordinaryWeight := recipe.amplitude
          pulseAmplitude := recipe.pulseAmplitude
          pulseEnergy := fun x => referencePulseEnergy recipe refF v hv x (2*Real.pi)
          ordinaryRatio := fun i => prefixRatio t i.castSucc
          pulseRatio := prefixRatio t (Fin.last m)
          terminalRatio := totalRatio τ t }
        let H := (T.install actualData).family (n:=n)
        ∀ A : ℝ, 0<A → A<α →
        let μStar := A*totalRatio τ t
        let η₀ := min (1/4:ℝ) (η*μStar^2/((m:ℝ)+2))
        0<η₀ ∧ η₀≤1/4 ∧ η₀≤η*μStar^2/((m:ℝ)+2) ∧ Dmax*A^2+η₀≤1/2 ∧
        Phase1.IsSmoothSymmetricTensor (H A) ∧ (∀ x z, |H A x z z|≤Dmax*A^2*g'.inner x z z) ∧
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
              (∀ x, ‖u x-f x‖ ≤ C₀*A) ∧
              (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x z -
                mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (C₀*A)^2*g'.inner x z z) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) refF x).starProjection‖ ≤ (1/2:ℝ),
              let initial : M → E (criticalDim n) := initialCriticalGraph hn δ u b
              let hs := (Reference.Phase1Check.reference_inventory n hn).1
              let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
              let hN := (congrArg ((2*n-1)+·) room).trans hs
              let door : ProjectionDoor (n:=n) refF u := fun x => (gap x).trans_lt (by norm_num)
              let bank : InitialColumns M (criticalDim n) m k :=
                actualHeightColumns hN recipe refF u (room.symm ▸ padHeight hr b) δ hi door v hv
              (∀ x z, z ≠ 0 →
                (originalResidual g initial x z z-H A x z z)/μStar^2 ≤
                  (η/((m:ℝ)+2))*g'.inner x z z) ∧
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial ∧ IsEmbedding initial ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) initial x)) ∧
              (∀ x z w, originalResidual g initial x z w =
                g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
              (∀ x z, z ≠ 0 → 0 < originalResidual g initial x z z - H A x z z ∧
                originalResidual g initial x z z - H A x z z < η₀*g'.inner x z z) ∧
              bank.Valid (n:=n) recipe initial ∧
              (∀ x τ, PulseCompanion.energy τ (fun θ => pulseK recipe bank (start initial) (x,θ)) =
                referencePulseEnergy recipe refF v hv x τ) ∧
              ∃ radius > (0:ℝ), radius≤1 ∧ ∀ r₀ : Scale, (r₀:ℝ)≤radius →
              ∃ (r : Fin m → Scale) (s sTerm : Scale),
                (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
                (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
                (sTerm:ℝ)=(s:ℝ)*τ ∧
                (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
                  (r i:ℝ)≤previousWidth r₀ r i.val) ∧
                (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
                (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
                let L := A/(r₀:ℝ)
                let μ := L*(s:ℝ)
                let μTerm := L*(sTerm:ℝ)
                let actual : ℕ → State M (criticalDim n) :=
                  realize (n:=n) (N:=criticalDim n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                (∀ (cosSlots sinSlots : Res → (x : M) → Fin 2 → W x)
                  (Q : (x : M) → W x →ₗᵢ[ℝ] E (criticalDim n)) (axis : Ax → M → E (criticalDim n))
                  (mat : TerminalReceiverMaterials (↥«D».residual ⊕ (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3))
                    Donor Copy M n (criticalDim n) (criticalDim n)),
                  let Tact : TerminalFourierData Reg Res Mode M W := {T with cosAccel := cosSlots, sinAccel := sinSlots}
                  let pre := (actual (m+1)).F
                  let Fnew := terminalInstalledMap Tact actualData Q axis mat pre sTerm μTerm strength
                  ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow →
                  (∀ j ∈ actualData.residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
                    (fun x => actualData.residualMask j x • Q x (Tact.cosAccel j x h))) →
                  (∀ j ∈ actualData.residual, ∀ h : Fin 2, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
                    (fun x => actualData.residualMask j x • Q x (Tact.sinAccel j x h))) →
                  (∀ i ∈ actualData.axes, ∀ σ ∈ actualData.sites i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
                    (fun x => actualData.cutoff σ x • axis i x)) →
                  (∀ o, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (mat.phase o)) →
                  (∀ o g' (i : Fin (mat.scheme o g').count), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
                    (fun x => ((mat.partition o g' x * mat.amplitude o x) * (mat.scheme o g').weight i) •
                      mat.column ((mat.scheme o g').name i) x)) →
                  (∀ p : M, ∃ e : OpenPartialHomeomorph M (E n),
                    e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M ∧ p ∈ e.source ∧ ∀ o g',
                    ContDiffAt ℝ ∞ (fun z =>
                      let x := e.symm z
                      let Iₓ := inverseChartDifferential e z
                      (mat.partition o g' x * mat.amplitude o x) • (mat.scheme o g').remainder
                        ((mat.leftFirst o x).comp Iₓ) ((mat.rightFirst o x).comp Iₓ)
                        ((mvfderiv 𝓘(ℝ,E n) (mat.phase o) x).comp Iₓ)
                        ((mat.shiftFirst o g' x).comp Iₓ) ((mat.stepFirst o g' x).comp Iₓ)) (e p)) →
                  ∀ (w : «ι» → Window Reg (↥actualData.residual ⊕
                      (Σ i : ↥actualData.axes, ↥(actualData.sites i.1) × ↥actualData.modes × Fin 3)) Donor Copy n (criticalDim n) (criticalDim n))
                    (frame : «ι» → TerminalShapeBudget.OldFrame n (criticalDim n) q),
                  (∀ l, TerminalShapeBudget.ShapeInputs J (Kterm l) (Ωterm l) (eventBound l) (prices l) (w l) (frame l)) →
                  (∀ l, MapsTo (w l).point (w l).observations (patch l)) →
                  (∀ x : M, ∃ l y, y ∈ (w l).observations ∧ (chart l).symm ((w l).point y)=x) →
                  (∀ l, (w l).scale=sTerm) → (∀ l, (w l).μ=μTerm) → (∀ l, (w l).C=strength) →
                  (∀ l, (w l).main = InstalledPacket.packet
                    (terminalFourierChartData Tact ((chart l).symm : E n → M))
                    (terminalDebitChartData actualData ((chart l).symm : E n → M))
                    (fun z => Q ((chart l).symm z)) (fun i z => axis i ((chart l).symm z))) →
                  (∀ l y, y ∈ (w l).domain → ∀ i ∈ actualData.axes, ‖axis i ((chart l).symm ((w l).point y))‖ = 1) →
                  (∀ l, EqOn (w l).old (nativePosition (pre ∘ ((chart l).symm : E n → M)) (w l).center
                    (w l).scale) (w l).domain) →
                  (∀ l, mat.Reads (w l) (chart l) (Ωterm l)) →
                  ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fnew ∧
                  (∀ x, ‖Fnew x-initial x‖ ≤ price*A*(r₀:ℝ)) ∧
                  (∀ x, ‖mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (Fnew-initial) x‖ ≤ (2/a)*price*A) ∧
                  Reference.Draft.heightMargins Fnew (fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal)
                    (cb/2) (db/2) ∧ IsClosedEmbedding Fnew) ∧
                μTerm=μStar ∧
                (∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
                  H A x z w -
                    (∑ j ∈ Finset.range (m+1), historyDebit (n:=n) recipe bank initial r
                      (fun i => L*(r i:ℝ)) s μ j x z w) =
                    formalTrigMean (T.residualGram actualData A x z w) +
                      ∑ i ∈ actualData.axes, formalTrigMean (T.masterGram actualData A i x z w)) ∧
                (∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
                  let maps := historyMap (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                  let hd := historyDebit (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                  let σ := historySlope (fun i => L*(r i:ℝ)) μ
                  originalResidual g (actual (m+1)).F x z w / μTerm^2 =
                    (originalResidual g initial x z w - H A x z w +
                      (formalTrigMean (T.residualGram actualData A x z w) +
                        ∑ i ∈ actualData.axes, formalTrigMean (T.masterGram actualData A i x z w))) /
                        μTerm^2 -
                      ∑ j ∈ Finset.range (m+1), (σ j/μTerm)^2 *
                        ActualMetricHistory.stageError maps hd σ j x z w) ∧
                (∀ j : ℕ, IsClosedEmbedding (actual j).F) ∧
                (∀ j : ℕ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (actual j).F ∧
                  ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (actual j).F x)) ∧
                (∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F) ∧
                (∀ j, Carries (n:=n) initial (actual j)) ∧
                ∀ l : «ι»,
                let U := patch l
                let e := chart l
                let Ω := domain l
                let data := recipe.inChart e
                let cols := bank.inChart e
                let F := initial ∘ (e.symm : E n → M)
                let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
                let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) m
                let next := realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
                let cap := C*(accumulated r₀ r L ε m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
                ((∀ j≤m, (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
                  (realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
                (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
                (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a ε P) ∧
                JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
                JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
                  (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
                  PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
                WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
                (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
                  fderiv ℝ next.F x∈FirstJetClass.firstJets
                    (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
                (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
                  WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
                  ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
                cap ≤ τ^2*η/((m:ℝ)+2) ∧
                JetBudget J s U U (fun x =>
                  nativeChartGramForm (fderiv ℝ ((realize (n:=n) recipe bank initial r
                    (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : E n → M)) x) -
                  nativeChartGramForm (fderiv ℝ F x) -
                  (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
                  μ^2 • PulseStageMetricBudget.debit
                    (fun q : E n × ℝ => pulseK recipe bank
                      (ordinaryPrefix (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) m)
                      (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
                  (η*μTerm^2) := by
  obtain ⟨refF,hF,hi,«near»,der,menu⟩ :=
    exists_same_h2_terminal_entry_early_prices.{uM,uMenu,uFiber,uReg,uRes,uAx,uMode,uSite,uDonor,uCopy}
      (k:=k) hn room J hδ b hb hbInj hdb g g' hbase f hf hH2
  refine ⟨refF,hF,hi,«near»,der,?_⟩
  intro «ι» finiteMenu chart he KInit ΩInit hKInit hΩInit hKΩInit htarget Reg Res Ax Mode Site finiteReg
    W normW innerW completeW T «D» full sep smoothD φ ψ domain K hO hK hKO inside startInside hφ
    Kp patch hKp hpK hψ hPatch hPatchK covers Donor Copy finDonor finCopy q Kterm Ωterm eventBound
    hKT hΩT hKΩT hTargetT hTφ hTψ hEvent
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨cb,hcb,db,hdb',byStrength⟩ :=
    menu «ι» chart he KInit ΩInit hKInit hΩInit hKΩInit htarget Reg Res Ax Mode Site W T «D» full sep smoothD
      domain K hO hK hKO inside startInside hφ Kp patch hKp hpK hψ hPatch hPatchK covers
      Donor Copy q Kterm Ωterm eventBound hKT hΩT hKΩT hTargetT hTφ hTψ hEvent
  refine ⟨cb,hcb,db,hdb',?_⟩
  intro strength hstr
  obtain ⟨R,hR,hCR,B,hB,a,ha,Dmax,hD,C₀,hC₀,P,hP,C,hC,Kpre,hKpre,byPrices⟩ := byStrength strength hstr
  refine ⟨R,hR,hCR,B,hB,a,ha,Dmax,hD,?_⟩
  intro prices η τ hη hτ hτ₁
  obtain ⟨price,hprice,_,α,hα,buy⟩ := byPrices prices
  exact ⟨C₀,hC₀,P,hP,C,hC,price,hprice,α,hα,buy η τ hη hτ hτ₁⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end


noncomputable section
open Bundle Manifold Set GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open PolarGap NativeAccelerationJets CriticalEmbedding.Stress

variable {n d N m k : ℕ} {M Atlas Reg Res Mode : Type*} [Finite Atlas]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "Col₄" => (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin d))

private theorem actual_reference_spray_normal (P : M → E d)
    (rad χ : Res → M × ℝ → ℝ) (seed : Res → M × ℝ → Col₄)
    (hn : ∀ j z v, seed j z v ∈ normalSpace (I:=𝓘(ℝ,E n)) P z.1)
    (ρ : Res → Col₄) (z : M × ℝ) (j : Res) (v : E 4) :
    referenceNormalSprayGlobalFamily (I:=𝓘(ℝ,E n)) P Prod.fst rad χ seed ρ z j v ∈
      normalSpace (I:=𝓘(ℝ,E n)) P z.1 := by
  change (referenceNormalSphereSpray (I:=𝓘(ℝ,E n)) P Prod.fst
    (rad j) (χ j) (seed j) (ρ j) 1 z).toContinuousLinearMap v ∈ _
  rw [LinearMap.coe_toContinuousLinearMap']
  exact referenceNormalSphereSpray_normal (I:=𝓘(ℝ,E n)) P Prod.fst
    (rad j) (χ j) (seed j) (ρ j) 1 z (hn j z) v

/-- Four actual selected spray coefficients on one complete installation history.
The spray reads the incoming pulse of the last ordinary state; the reader is
the weak isometry of the state after that pulse. Both prices are at the physical
pulse width. The phase rows of the input table are retained. -/
theorem exists_same_history_actual_residual_spray_slot_prices (J : ℕ)
    (hN : d+(m+1)=N) (chart : Atlas → OpenPartialHomeomorph M (E n))
    (he : ∀ l, chart l∈IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (Kinit Oinit : Atlas → Set (E n)) (compactInit : ∀ l, IsCompact (Kinit l))
    (openInit : ∀ l, IsOpen (Oinit l)) (inInit : ∀ l, Kinit l⊆Oinit l)
    (inTarget : ∀ l, Oinit l⊆(chart l).target)
    (φ : Atlas → Fin m → E n → ℝ) (ψ : Atlas → E n → ℝ)
    (Ω : Atlas → ℕ → Set (E n)) (K : Atlas → Fin m → Set (E n))
    (openStage : ∀ l j, IsOpen (Ω l j)) (compactStage : ∀ l i, IsCompact (K l i))
    (inside : ∀ l i, K l i⊆Ω l i.val) (nest : ∀ l i, Ω l (i.val+1)⊆K l i)
    (firstPatch : ∀ l, Ω l 0 ⊆ Kinit l) (phase : ∀ l i, ContDiffOn ℝ ∞ (φ l i) (Ω l 0))
    (Kp U : Atlas → Set (E n)) (hKp : ∀ l, IsCompact (Kp l)) (pin : ∀ l, Kp l⊆Ω l m)
    (hψ : ∀ l, ContDiffOn ℝ ∞ (ψ l) (Ω l m)) (hU : ∀ l, IsOpen (U l)) (hUK : ∀ l, U l⊆Kp l)
    (refF : M → E d) (href : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ refF)
    (iref : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) refF x))
    (active : Finset Res) (rad χ : Res → M × ℝ → ℝ) (A₀ : Res → M × ℝ → Col₄)
    (hrPos : ∀ j∈active, ∀ z, 0<rad j z)
    (hrSm : ∀ j∈active, ContMDiff ((𝓘(ℝ,E n)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (rad j))
    (hχ : ∀ j∈active, ContMDiff ((𝓘(ℝ,E n)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (χ j))
    (hA : ∀ j∈active, ContMDiff ((𝓘(ℝ,E n)).prod 𝓘(ℝ)) 𝓘(ℝ,Col₄) ∞ (A₀ j))
    (hn : ∀ j z v, A₀ j z v ∈ normalSpace (I:=𝓘(ℝ,E n)) refF z.1)
    (B a P C R Qraw : ℝ) (ha : 0<a) (hP : 0≤P) (hC : 0≤C) (hR : 1≤R) :
    ∃ cap : Atlas → ℝ, (∀ l, 0<cap l) ∧
      ∀ (u : M → E d) (height : M → E (m+1)) (δ : ℝ)
        (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
        (iu : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
        (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ height)
        (door : ProjectionDoor (n:=n) refF u),
      let initial := initialHeightGraph hN δ u height
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ initial →
      ∀ (recipe : Recipe M m k) (v : Fin k → M → E d)
        (hv : ∀ i x, recipe.weight i x≠0 → v i x∈normalSpace (I:=𝓘(ℝ,E n)) refF x)
        (hw : ∀ i x, |recipe.weight i x|≤1)
        (hvUnit : ∀ i x, recipe.weight i x≠0 → inner ℝ (v i x) (v i x)=1),
      let bank := actualHeightColumns hN recipe refF u height δ iu door v hv
      let data := fun l => recipe.inChart (chart l)
      (∀ l i, ContDiffOn ℝ ∞ ((data l).weight i) (Oinit l)) →
      (∀ l, ContDiffOn ℝ ∞ (data l).pulseAmplitude (Oinit l)) →
      (∀ l x, x∈Kinit l → |(data l).pulseAmplitude x|≤R) →
      ∀ radius : ℝ, 0<radius → ∃ cutoff>(0:ℝ), cutoff≤radius ∧ cutoff≤1 ∧
      ∀ (r₀ : Scale), (r₀:ℝ)≤cutoff → ∀ (r : Fin m → Scale) (s : Scale) (L eps : ℝ),
      (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) → (s:ℝ)≤previousWidth r₀ r m →
      let μ := fun i : Fin m => L*(r i:ℝ)
      let actual := realize (n:=n) recipe bank initial r μ s (L*(s:ℝ))
      ∀ doors : ∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F,
      let Q := sameHistoryTerminalWeakIsometry hN recipe refF u height δ hu hb iu door v hv hw hvUnit
        r μ s (L*(s:ℝ)) doors
      let seed := actualHeightWeakReader hN refF u door
      let cols := fun l => bank.inChart (chart l)
      let F := fun l => initial ∘ ((chart l).symm : E n → M)
      let pre := fun l => ordinaryPrefix (n:=n) (data l) (cols l) (F l) r μ m
      let loc := fun l => realize (n:=n) (data l) (cols l) (F l) r μ s (L*(s:ℝ)) (m+1)
      (∀ l, (data l).phase=φ l ∧ (data l).pulsePhase=ψ l ∧
        (∀ j≤m, OrdinaryPrefixBound J j (data l) (cols l)
          (fun (i : Fin k) y => (data l).weight i y • (cols l).weak i y) (F l) (Ω l) r₀ r L B a eps P) ∧
        ContDiffOn ℝ ∞ (loc l).F (U l) ∧ WeightedJetBound (J+2) s (U l) (fderiv ℝ (loc l).F) C ∧
        (∀ y∈U l, ‖fderiv ℝ (loc l).F y - fderiv ℝ (pre l).F y‖ < (ordinaryReserves B a m).2/6) ∧
        (actual (m+1)).InChart (loc l) (chart l) (U l)) →
      ∀ (ρ : Res → Col₄), (∀ j∈active, ‖ρ j‖≤Qraw) →
      ∀ T : TerminalFourierData Reg Res Mode M
        (fun x => normalSpace (I:=𝓘(ℝ,E n)) refF x),
      let pulse := fun x => recipe.pulseAmplitude x *
        ‖pulseK recipe bank (actual m) (x,recipe.pulsePhase x/(s:ℝ))‖
      let spray := referenceNormalSprayGlobalFamily (I:=𝓘(ℝ,E n)) refF
        (Prod.fst : M × ℝ → M) rad χ A₀
      let op := fun (j : Res) (x : M) => (spray ρ (x,pulse x) j).codRestrict
        (normalSpace (I:=𝓘(ℝ,E n)) refF x)
        (actual_reference_spray_normal refF rad χ A₀ hn ρ (x,pulse x) j)
      let Tact : TerminalFourierData Reg Res Mode M
          (fun x => normalSpace (I:=𝓘(ℝ,E n)) refF x) := { T with
        cosAccel := fun j x h => (Real.sqrt 2 * (TerminalFourierData.harmonicOrder h : ℝ)) •
          op j x (EuclideanSpace.single (![0,2] h) 1)
        sinAccel := fun j x h => (Real.sqrt 2 * (TerminalFourierData.harmonicOrder h : ℝ)) •
          op j x (EuclideanSpace.single (![1,3] h) 1) }
      ∀ (l : Atlas) (S : Set (E n)), S⊆U l →
      ∀ (j : ↥active) (c : Bool × Fin 2),
      let slot := fun x => if c.1 then Tact.sinAccel j x c.2 else Tact.cosAccel j x c.2
      JetBudget (J+1) s (U l) S ((loc l).read
        (fun y => seed ((chart l).symm y) (slot ((chart l).symm y)))) (cap l) ∧
      JetBudget (J+1) s (U l) S (fun y => Q ((chart l).symm y) (slot ((chart l).symm y))) (cap l) := by
  classical
  let M₀ := max B R+1
  have hM : 0≤M₀ := by dsimp [M₀]; linarith [le_max_right B R]
  have oldIn (l : Atlas) (j : ℕ) (hj : j≤m) : Ω l j ⊆ Kinit l := by
    induction j with
    | zero => exact firstPatch l
    | succ j ih =>
      let i : Fin m := ⟨j,by omega⟩
      exact ((nest l i).trans (inside l i)).trans (ih (by omega))
  have foot (l : Atlas) : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ ((chart l).symm : E n → M) (Ω l m) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (he l)).mono
      (((oldIn l m le_rfl).trans (inInit l)).trans (inTarget l))
  have buy (l : Atlas) := exists_residual_fourier_coordinate_prices (sk:=k) (sv:=N)
    J active refF ((chart l).symm : E n → M) rad χ A₀ href iref hrPos hrSm hχ hA
    (Kp l) (Ω l m) (hKp l) (openStage l m) (pin l) (foot l) (ψ l) (hψ l) Qraw M₀ hM
  choose H Hpos buyCoords using buy
  obtain ⟨bill,hbill,carry⟩ := exists_same_history_residual_slot_prices (Reg:=Reg) (Res:=Res)
    (Mode:=Mode) (k:=k) J hN chart he Kinit Oinit compactInit openInit inInit inTarget φ ψ
    Ω K openStage compactStage inside nest firstPatch phase Kp U hKp pin hψ hU hUK B a P C M₀ ha hP hC hM
  let cost := fun l : Atlas => ∑ _i : Fin d, (2:ℝ)^(J+1)*H l*bill l
  refine ⟨fun l => 1+cost l,fun l => ?_,?_⟩
  · have hn₀ : 0≤cost l := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (by positivity) (Hpos l).le) (hbill l).le
    linarith
  intro u height δ hu iu hb door initial hinit recipe v hv hw hvUnit bank data weightReg ampReg ampBound radius prad
  have valid := actualHeightColumns_valid hN recipe refF u height δ hu hb iu door v hv hw hvUnit
  obtain ⟨width,wpos,_,use⟩ := carry refF u height δ href iref hu iu hb door hinit
  obtain ⟨cut,hcut,hmin,hcutOne,payMaterial⟩ := initial_pulse_scalar_width
    J B R hR (min radius width) (lt_min prad wpos) recipe initial bank valid
    chart Kinit Oinit compactInit openInit inInit weightReg ampReg ampBound
  refine ⟨cut,hcut,hmin.trans (min_le_left _ _),hcutOne,?_⟩
  intro r₀ hr₀ r s L eps down last μ actual doors Q seed cols F pre loc history ρ hρ T pulse spray op Tact l S hS j c slot
  let rOld := previousWidth r₀ r m
  have rOld₀ : (rOld:ℝ)≤r₀ := prefix_width_le r₀ r down m le_rfl
  have rOld₁ := rOld₀.trans (hr₀.trans hcutOne)
  have bought (a' : Atlas) := payMaterial r₀ hr₀ a' (Ω a' m) (oldIn a' m le_rfl)
  have weights (a' : Atlas) (i : Fin k) : ContDiffOn ℝ ∞ ((data a').weight i) (Ω a' m) ∧
      WeightedJetBound (J+1) rOld (U a') ((data a').weight i) M₀ :=
    ⟨((bought a').1 i).1,fold_weighted (by omega) rOld₀ ((hUK a').trans (pin a')) le_rfl
      ((bought a').1 i).2⟩
  have projected := use r₀ (hr₀.trans (hmin.trans (min_le_right _ _))) recipe v hv hw hvUnit
    r s L eps down last doors (fun a' => by
      obtain ⟨ph,ps,hist,reg,raw,gap,read⟩ := history a'
      exact ⟨ph,ps,hist,reg,raw,gap,weights a',read⟩)
  let footL : E n → M := (chart l).symm
  let w := fun (y : E n) (i : Fin k) => (data l).weight i y
  let p := fun y => (actual m).read bank.spare (footL y)
  let weak := fun (i : Fin k) y => (actual m).read (bank.weak i) (footL y)
  have carries := realize_carries recipe bank initial r μ s (L*(s:ℝ)) valid doors m
  have hp (y : E n) (_ : y ∈ U l) : inner ℝ (p y) (p y)=1 :=
    (carries.inner_eq (footL y) _ _ (valid.spare_mem _) (valid.spare_mem _)).trans (valid.spare_inner _)
  have activeGeometry (y : E n) (_ : y ∈ U l) (i : Fin k) (nz : w y i≠0) :
      inner ℝ (p y) (weak i y)=0 ∧ inner ℝ (weak i y) (weak i y)=1 :=
    ⟨(carries.inner_eq (footL y) _ _ (valid.spare_mem _) (valid.weak_mem i _ nz)).trans (valid.spare_weak i _ nz),
     (carries.inner_eq (footL y) _ _ (valid.weak_mem i _ nz) (valid.weak_mem i _ nz)).trans (valid.weak_inner i _ nz)⟩
  have hUΩ := (hUK l).trans (pin l)
  have wb := bank_finite_columns (hU l) hS hM ((data l).weight)
    (fun i => ((weights l i).1).mono hUΩ)
    (fun i => fold_weighted le_rfl le_rfl hS le_rfl (weights l i).2)
  have weightPrice : JetBudget (J+1) rOld (U l) S w M₀ := ⟨wb.1.of_le (by simp),wb.2⟩
  have ampPrice : JetBudget (J+1) rOld (U l) S (data l).pulseAmplitude M₀ :=
    ⟨((bought l).2.1.mono hUΩ).of_le (by simp),
      fold_weighted (by omega) rOld₀ (hS.trans hUΩ) le_rfl (bought l).2.2⟩
  have coord := buyCoords l ρ hρ s rOld last rOld₁ (U l) S (hU l) hUΩ hS (hS.trans (hUK l))
    (data l).pulseAmplitude w p weak ampPrice weightPrice hp (fun y _ i => hw i (footL y)) activeGeometry
  have phaseRead (y : E n) : recipe.pulsePhase (footL y) = ψ l y :=
    congrFun (history l).2.1 y
  let Tc := terminalFourierChartData Tact footL
  let fslot := fun (j' : ↥active) (c' : Bool × Fin 2) (y : E n) =>
    if c'.1 then Tc.sinAccel j' y c'.2 else Tc.cosAccel j' y c'.2
  have actualPrice (j' : ↥active) (c' : Bool × Fin 2) (i : Fin d) :
      JetBudget (J+1) s (U l) S (fun y => (fslot j' c' y : E d) i) (H l) := by
    rcases c' with ⟨tag,h⟩
    have identical (y : E n) : pulse (footL y) = (data l).pulseAmplitude y *
        ‖PulseWindowAcceleration.acceleration (p y) (w y) (fun a' => weak a' y) (ψ l y/(s:ℝ))‖ := by
      change (data l).pulseAmplitude y * ‖PulseWindowAcceleration.acceleration (p y) (w y)
        (fun a' => weak a' y) (recipe.pulsePhase (footL y)/(s:ℝ))‖ = _
      rw [phaseRead y]
    cases tag with
    | false =>
      change JetBudget (J+1) s (U l) S (fun y =>
        (((Real.sqrt 2 * (TerminalFourierData.harmonicOrder h : ℝ)) • spray ρ (footL y,pulse (footL y)) j'
          (EuclideanSpace.single (![0,2] h) 1) : E d) i)) (H l)
      simp_rw [identical]
      exact coord j' (false,h) i
    | true =>
      change JetBudget (J+1) s (U l) S (fun y =>
        (((Real.sqrt 2 * (TerminalFourierData.harmonicOrder h : ℝ)) • spray ρ (footL y,pulse (footL y)) j'
          (EuclideanSpace.single (![1,3] h) 1) : E d) i)) (H l)
      simp_rw [identical]
      exact coord j' (true,h) i
  have result := projected l active Tc S hS (fun _ _ _ => H l) actualPrice j c
  have more : cost l ≤ 1+cost l := by linarith
  exact ⟨result.1.le more,result.2.le more⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set Bundle Manifold GlobalEmbedding.Paper
open scoped BigOperators ContDiff
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open PolarGap NativeAccelerationJets

variable {M Atlas Reg Res Ord Ax Mode Site : Type*} {n d m N : ℕ} [Finite Atlas]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- After the actual radius and history have been chosen, a late masked Fourier
table has a finite initial price on the same compact chart buffers. The four
slots require only their masked ambient coordinates to be smooth. This price
is local to the smoothness argument and imposes no further radius restriction. -/
theorem exists_terminal_masked_initial_budget
    (J : ℕ) (hN : d+(m+1)=N) (P u : M → E d) (b : M → E (m+1)) (δ : ℝ)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ P)
    (iP : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) P x))
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E d) ∞ u)
    (iu : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E d) u x))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (m+1)) ∞ b)
    (door : ProjectionDoor (n:=n) P u)
    (initial : M → E N) (h₀ : initialHeightGraph hN δ u b = initial)
    (hgraph : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ initial)
    (chart : Atlas → OpenPartialHomeomorph M (E n))
    (he : ∀ l, chart l ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (K O U : Atlas → Set (E n)) (hk : ∀ l, IsCompact (K l)) (ho : ∀ l, IsOpen (O l))
    (hKO : ∀ l, K l ⊆ O l) (hU : ∀ l, U l ⊆ K l) (ht : ∀ l, O l ⊆ (chart l).target)
    (r₀ : Scale) (one : (r₀:ℝ)≤1)
    (T : TerminalFourierData Reg Res Mode M (fun x : M => normalSpace (I:=𝓘(ℝ,E n)) P x))
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M) :
    let slot := fun (a : ↥«D».residual × Fin 2 × Bool) (x : M) =>
      if a.2.2 then T.cosAccel a.1 x a.2.1 else T.sinAccel a.1 x a.2.1
    let seed := actualHeightWeakReader hN P u door
    let field := fun (a : ↥«D».residual × Fin 2 × Bool) (x : M) =>
      «D».residualMask a.1 x • seed x (slot a x)
    (∀ (l : Atlas) (a : ↥«D».residual × Fin 2 × Bool) (i : Fin d), ContDiffOn ℝ ∞ (fun z =>
      let x := (chart l).symm z
      «D».residualMask a.1 x * (slot a x : E d) i) (O l)) →
    ∃ H > (0:ℝ), ∀ (l : Atlas) (a : ↥«D».residual × Fin 2 × Bool),
      let f := field a ∘ ((chart l).symm : E n → M)
      ContDiffOn ℝ ∞ f (U l) ∧ WeightedJetBound (J+1) r₀ (U l) f H ∧
        ∀ z∈U l, f z∈firstJetNormal
          (fderiv ℝ (initial ∘ ((chart l).symm : E n → M)) z) := by
  classical
  subst initial
  intro slot seed field coordinates
  let col := fun (i : Fin d) (x : M) => seed x (referenceProjectedColumn (n:=n) P i x)
  have colReg : ∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (col i) :=
    (exists_projected_reference_column_width J hN P u b δ hP iP hu iu hb door hgraph
      chart he K O hk ho hKO ht).1
  have expand (a : ↥«D».residual × Fin 2 × Bool) (x : M) :
      field a x = ∑ i : Fin d, («D».residualMask a.1 x * (slot a x : E d) i) • col i x := by
    have eq := congrArg (fun v => «D».residualMask a.1 x • seed x v)
      ((referenceProjectedColumn_spec (n:=n) P hP iP).2.2 x (slot a x))
    simpa only [field,col,map_sum,map_smul,Finset.smul_sum,smul_smul] using eq
  have regular (l : Atlas) (a : ↥«D».residual × Fin 2 × Bool) :
      ContDiffOn ℝ ∞ (field a ∘ ((chart l).symm : E n → M)) (O l) := by
    have colChart (i : Fin d) : ContDiffOn ℝ ∞ (fun z => col i ((chart l).symm z)) (O l) :=
      fun z hz => ((((colReg i) _).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas (he l) (ht l hz))).contDiffAt).contDiffWithinAt
    have eq : field a ∘ ((chart l).symm : E n → M) = fun z =>
        ∑ i : Fin d, («D».residualMask a.1 ((chart l).symm z) * (slot a ((chart l).symm z) : E d) i) •
          col i ((chart l).symm z) := funext fun z => expand a ((chart l).symm z)
    rw [eq]
    exact ContDiffOn.sum fun i _ => (coordinates l a i).smul (colChart i)
  let Idx := Atlas × (↥«D».residual × Fin 2 × Bool)
  obtain ⟨H,hH,bound⟩ := CriticalEmbedding.Coefficients.Continuation.compactChartFiniteOrders
    (I:=Idx) (J+1) (fun p => field p.2 ∘ ((chart p.1).symm : E n → M))
    (fun p => K p.1) (fun p => O p.1) (fun p => hk p.1) (fun p => ho p.1)
    (fun p => hKO p.1) (fun p => (regular p.1 p.2).of_le (by simp))
  refine ⟨H,hH,?_⟩
  intro l a f
  refine ⟨(regular l a).mono ((hU l).trans (hKO l)), ⟨hH.le,?_⟩,?_⟩
  · intro j hj z hz
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r₀.property.le one)).trans
      (bound (l,a) j hj z (hU l hz))
  · intro z hz
    rw [chart_firstJetNormal_eq _ (chart l) (he l) z (ht l (hKO l (hU l hz)))
      ((hgraph _).mdifferentiableAt (by simp))]
    exact (normalSpace (I:=𝓘(ℝ,E n)) (initialHeightGraph hN δ u b) ((chart l).symm z)).smul_mem _
      (actualHeightWeakReader_mem hN P u b δ hu hb iu door ((chart l).symm z) (slot a ((chart l).symm z)))

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section

open Set Topology

namespace CriticalEmbedding.Installation.FiniteInstallationFamily

/-- Nested working domains for all installation stages in each original chart.
The terminal patch contains the prescribed compact observation set. -/
theorem exists_installation_chart_domains {M : Type*} [TopologicalSpace M] {n m : ℕ}
    {Atlas : Type*} (chart : Atlas → OpenPartialHomeomorph M (E n))
    (S : Atlas → Set (E n)) (compact : ∀ a, IsCompact (S a))
    (inside : ∀ a, S a ⊆ (chart a).target) :
    ∃ KInit patch Kp : Atlas → Set (E n), ∃ domain : Atlas → ℕ → Set (E n),
      ∃ K : Atlas → Fin m → Set (E n),
      (∀ a, IsCompact (KInit a)) ∧ (∀ a, KInit a ⊆ (chart a).target) ∧
      (∀ a, IsOpen (patch a)) ∧ (∀ a, S a ⊆ patch a) ∧ (∀ a, patch a ⊆ Kp a) ∧
      (∀ a, IsCompact (Kp a)) ∧ (∀ a, Kp a ⊆ domain a m) ∧
      (∀ a j, IsOpen (domain a j)) ∧ (∀ a j, domain a j ⊆ (chart a).target) ∧
      (∀ a i, IsCompact (K a i)) ∧ (∀ a (i : Fin m), K a i ⊆ domain a i.val) ∧
      (∀ a (i : Fin m), domain a (i.val+1) ⊆ K a i) ∧
      (∀ a, domain a 0 ⊆ KInit a) ∧ (∀ a, patch a ⊆ (chart a).target) := by
  classical
  let ex (a : Atlas) : CompactExhaustion (chart a).target := by
    letI : LocallyCompactSpace (chart a).target := (chart a).open_target.locallyCompactSpace
    exact CompactExhaustion.choice (chart a).target
  have seed (a : Atlas) :
      ∃ q : ℕ, (Subtype.val : (chart a).target → E n) ⁻¹' S a ⊆ ex a q := by
    apply (ex a).exists_superset_of_isCompact
    apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' (compact a)
    simpa only [Subtype.range_val] using inside a
  choose q hq using seed
  let P (a : Atlas) (j : ℕ) : Set (E n) := Subtype.val '' ex a (q a+j)
  let O (a : Atlas) (j : ℕ) : Set (E n) := Subtype.val '' interior (ex a (q a+j))
  have pCompact (a : Atlas) (j : ℕ) : IsCompact (P a j) :=
    ((ex a).isCompact _).image continuous_subtype_val
  have oOpen (a : Atlas) (j : ℕ) : IsOpen (O a j) :=
    (chart a).open_target.isOpenMap_subtype_val _ isOpen_interior
  have pTarget (a : Atlas) (j : ℕ) : P a j ⊆ (chart a).target := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have op (a : Atlas) {i j : ℕ} (h : i ≤ j) : O a i ⊆ P a j :=
    Set.image_mono (interior_subset.trans ((ex a).subset (by omega)))
  have po (a : Atlas) {i j : ℕ} (h : i < j) : P a i ⊆ O a j :=
    Set.image_mono ((ex a).subset_interior (by omega))
  refine ⟨(fun a => P a (m+2)), (fun a => O a 1), (fun a => P a 1),
    (fun a j => O a (m-j+2)), (fun a i => P a (m-i.val+1)),
    (fun a => pCompact a _), (fun a => pTarget a _), (fun a => oOpen a _), ?_,
    (fun a => op a le_rfl), (fun a => pCompact a _), (fun a => po a (by omega)),
    (fun a j => oOpen a _), (fun a j => (op a le_rfl).trans (pTarget a _)),
    (fun a i => pCompact a _), (fun a i => po a (by omega)), ?_,
    (fun a => op a (by omega)), (fun a => (op a le_rfl).trans (pTarget a _))⟩
  · intro a x hx
    let z : (chart a).target := ⟨x, inside a hx⟩
    have hz : z ∈ ex a (q a) := hq a (show z.val ∈ S a from hx)
    exact ⟨z, (ex a).subset_interior_succ _ hz, rfl⟩
  · intro a i
    have hi := i.isLt
    exact op a (by omega)

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Set GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace
namespace CriticalEmbedding.Installation.FiniteInstallationFamily
open NativeAccelerationJets
open CriticalEmbedding.Coefficients.Continuation

/-- Affine fields reconstructed from two vector-valued readings of the
same parameter on a compact set. The value bound precedes the price of
the weight derivatives. Both bounds precede the physical widths and the
choice of the carried spare and weak columns. -/
theorem exists_parametric_affine_pulse_field_prices {n : ℕ} {Entry Param Target : Type*}
    [Finite Entry] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (k g : ℕ) (Kpar : Set Param) (K Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hpar : IsCompact Kpar) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (A B : Entry → Param × EuclideanSpace ℝ (Fin n) → Target)
    (hA : ∀ e, ContDiffOn ℝ ∞ (A e) (univ ×ˢ Ω))
    (hB : ∀ e, ContDiffOn ℝ ∞ (B e) (univ ×ˢ Ω))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    ∃ value > (0:ℝ), ∀ M : ℝ, 0 ≤ M → ∃ Q > (0:ℝ),
      ∀ (a : Param), a ∈ Kpar → ∀ (s r : Scale), (s:ℝ) ≤ r → (r:ℝ) ≤ 1 →
      ∀ (U S : Set (E n)), IsOpen U → U ⊆ Ω → S ⊆ U → S ⊆ K →
      ∀ (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
        (w : E n → Fin k → ℝ) (p : E n → Y) (v : Fin k → E n → Y),
      JetBudget g r U S w M →
      (∀ x ∈ U, inner ℝ (p x) (p x) = 1) →
      (∀ x ∈ U, ∀ i, |w x i| ≤ 1) →
      (∀ x ∈ U, ∀ i, w x i ≠ 0 →
        inner ℝ (p x) (v i x) = 0 ∧ inner ℝ (v i x) (v i x) = 1) →
      ∀ e : Entry,
        let charge := fun x => A e (a,x) +
          ‖PulseWindowAcceleration.acceleration (p x) (w x) (fun i => v i x) (ψ x / (s:ℝ))‖ •
            (B e (a,x)-A e (a,x))
        JetBudget g s U S charge Q ∧ ∀ x ∈ S, ‖charge x‖ ≤ value := by
  classical
  let F : Entry ⊕ Entry → Param × E n → Target :=
    Sum.elim A (fun e z => B e z - A e z)
  have regular (i : Entry ⊕ Entry) : ContDiffOn ℝ ∞ (F i) (univ ×ˢ Ω) := by
    cases i with
    | inl e => exact hA e
    | inr e => exact (hB e).sub (hA e)
  have readings (j : ℕ) := compactSmoothParameterFiniteOrdersOn j F
    (fun _ => (univ : Set Param) ×ˢ Ω) (fun _ => isOpen_univ.prod hΩ)
    (fun i => (regular i).of_le (by simp)) Kpar K hpar hK
    (fun _ z hz => ⟨mem_univ _, hKΩ hz.2⟩)
  obtain ⟨C₀,hC₀,atZero⟩ := readings 0
  obtain ⟨L₀,hL₀,atLength⟩ :=
    CriticalEmbedding.ThirdBatch07.PulseReceiverLength.exists_pulse_length_older_width_budget
      k 0 0 le_rfl
  refine ⟨C₀+L₀*C₀, add_pos hC₀ (mul_pos hL₀ hC₀), ?_⟩
  intro M hM
  obtain ⟨C,hC,atGrade⟩ := readings g
  obtain ⟨phaseCap,_,phaseBound⟩ := compactChartFiniteOrders (I:=Unit) g
    (fun _ => ψ) (fun _ => K) (fun _ => Ω) (fun _ => hK) (fun _ => hΩ)
    (fun _ => hKΩ) (fun _ => hψ.of_le (by simp))
  obtain ⟨L,hL,buyLength⟩ :=
    CriticalEmbedding.ThirdBatch07.PulseReceiverLength.exists_pulse_length_older_width_budget
      k g (max M phaseCap) (hM.trans (le_max_left _ _))
  refine ⟨C+(2:ℝ)^g*L*C, by positivity, ?_⟩
  intro a ha s r hsr hr U S hU hUΩ hSU hSK Y _ _ w p v bw hp hw hv
  let length := fun x => ‖PulseWindowAcceleration.acceleration (p x) (w x)
    (fun i => v i x) (ψ x / (s:ℝ))‖
  have bzero : JetBudget 0 s U S length L₀ := by
    simpa only [length, zero_add] using atLength (E n) Y U S hU hSU s 0 p w v ψ
      (bw.1.of_le (by simp)) ((hψ.mono hUΩ).of_le (by simp)) hp hw hv
      (fun j hj hj₀ => by omega) (fun j hj hj₀ => by omega)
  have weight := fold_weighted (s:=s) le_rfl hsr Subset.rfl le_rfl bw.2
  have bLength : JetBudget g s U S length L := by
    simpa only [length, zero_add] using buyLength (E n) Y U S hU hSU s 0 p w v ψ
      bw.1 ((hψ.mono hUΩ).of_le (by simp)) hp hw hv
      (fun j _ hj x hx => (weight.2 j hj x hx).trans (le_max_left _ _))
      (fun j _ hj x hx =>
        ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.property.le (hsr.trans hr))).trans
          (phaseBound () j hj x (hSK hx))).trans (le_max_right _ _))
  have bRead (i : Entry ⊕ Entry) : JetBudget g s U S (fun x => F i (a,x)) C := by
    have slice : ContDiffOn ℝ ∞ (fun x : E n => (a,x)) U :=
      contDiffOn_const.prodMk contDiffOn_id
    refine ⟨(((regular i).comp slice (fun x hx => ⟨mem_univ _,hUΩ hx⟩)).of_le (by simp)),hC.le,?_⟩
    intro j hj x hx
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.property.le (hsr.trans hr))).trans
      (atGrade i j hj a ha x (hSK hx))
  intro e charge
  have bA : JetBudget g s U S (fun x => A e (a,x)) C := bRead (.inl e)
  have bDiff : JetBudget g s U S (fun x => B e (a,x)-A e (a,x)) C := bRead (.inr e)
  constructor
  · have sum_eq : ((fun x : E n => A e (a,x)) +
        (fun x : E n => length x • (B e (a,x)-A e (a,x)))) = charge := by
      funext x
      rfl
    rw [← sum_eq]
    exact JetBudget.add hU hSU bA (JetBudget.smul hU hSU bLength bDiff)
  · intro x hx
    have small (i : Entry ⊕ Entry) : ‖F i (a,x)‖ ≤ C₀ := by
      simpa only [norm_iteratedFDeriv_zero] using
        atZero i 0 le_rfl a ha x (hSK hx)
    have mark : |length x| ≤ L₀ := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        bzero.2.2 0 le_rfl x hx
    change ‖A e (a,x) + length x • (B e (a,x)-A e (a,x))‖ ≤ C₀+L₀*C₀
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add (small (.inl e))
      (mul_le_mul mark (small (.inr e)) (norm_nonneg _) hL₀.le)

/-- A finite family of signed charges reconstructed from its zero and unit
readings on a compact parameter set. The value bound precedes the price of
the weight derivatives. Both bounds precede the physical widths and the
choice of the carried spare and weak columns. -/
theorem exists_parametric_affine_pulse_charge_prices {n : ℕ} {Entry Param : Type*}
    [Finite Entry] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
    (k g : ℕ) (Kpar : Set Param) (K Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hpar : IsCompact Kpar) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (A B : Entry → Param × EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : ∀ e, ContDiffOn ℝ ∞ (A e) (univ ×ˢ Ω))
    (hB : ∀ e, ContDiffOn ℝ ∞ (B e) (univ ×ˢ Ω))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    ∃ value > (0:ℝ), ∀ M : ℝ, 0 ≤ M → ∃ Q > (0:ℝ),
      ∀ (a : Param), a ∈ Kpar → ∀ (s r : Scale), (s:ℝ) ≤ r → (r:ℝ) ≤ 1 →
      ∀ (U S : Set (E n)), IsOpen U → U ⊆ Ω → S ⊆ U → S ⊆ K →
      ∀ (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
        (w : E n → Fin k → ℝ) (p : E n → Y) (v : Fin k → E n → Y),
      JetBudget g r U S w M →
      (∀ x ∈ U, inner ℝ (p x) (p x) = 1) →
      (∀ x ∈ U, ∀ i, |w x i| ≤ 1) →
      (∀ x ∈ U, ∀ i, w x i ≠ 0 →
        inner ℝ (p x) (v i x) = 0 ∧ inner ℝ (v i x) (v i x) = 1) →
      ∀ e : Entry,
        let charge := fun x => A e (a,x) + (B e (a,x)-A e (a,x)) *
          ‖PulseWindowAcceleration.acceleration (p x) (w x) (fun i => v i x) (ψ x / (s:ℝ))‖
        JetBudget g s U S charge Q ∧ ∀ x ∈ S, |charge x| ≤ value := by
  obtain ⟨value,hvalue,prices⟩ := exists_parametric_affine_pulse_field_prices (Target:=ℝ)
    k g Kpar K Ω hpar hK hΩ hKΩ A B hA hB ψ hψ
  refine ⟨value,hvalue,?_⟩
  intro M hM
  obtain ⟨Q,hQ,pay⟩ := prices M hM
  refine ⟨Q,hQ,?_⟩
  intro a ha s r hsr hr U S hU hUΩ hSU hSK Y _ _ w p v bw hp hw hv e charge
  simpa only [charge, smul_eq_mul, Real.norm_eq_abs, mul_comm] using
    pay a ha s r hsr hr U S hU hUΩ hSU hSK Y w p v bw hp hw hv e

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section

open Set GlobalEmbedding.Paper
open scoped BigOperators ContDiff InnerProductSpace

namespace CriticalEmbedding.Installation.FiniteInstallationFamily

open NativeAccelerationJets

/-- One price for the affine pulse fields of every chart and every entry. The
weight fields determine a common initial radius after the price is fixed.
Each chart can then use its own smaller physical pulse width. -/
theorem exists_prepaid_parametric_pulse_price_bank {n : ℕ} {Atlas Entry Param Target : Type*}
    [Finite Atlas] [Finite Entry] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (k g : ℕ) (Kpar : Set Param) (K Ω : Atlas → Set (EuclideanSpace ℝ (Fin n)))
    (hpar : IsCompact Kpar) (hK : ∀ l, IsCompact (K l)) (hΩ : ∀ l, IsOpen (Ω l))
    (hKΩ : ∀ l, K l ⊆ Ω l)
    (A B : Atlas → Entry → Param × EuclideanSpace ℝ (Fin n) → Target)
    (hA : ∀ l e, ContDiffOn ℝ ∞ (A l e) (univ ×ˢ Ω l))
    (hB : ∀ l e, ContDiffOn ℝ ∞ (B l e) (univ ×ˢ Ω l))
    (ψ : Atlas → EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ∀ l, ContDiffOn ℝ ∞ (ψ l) (Ω l)) :
    ∃ Q > (0 : ℝ), ∀ w : Atlas → E n → Fin k → ℝ,
      (∀ l, ContDiffOn ℝ ∞ (w l) (Ω l)) →
      (∀ l, ∀ x ∈ Ω l, ∀ i, |w l x i| ≤ 1) →
      ∃ rmax > (0 : ℝ), rmax ≤ 1 ∧ ∀ (r₀ : Scale), (r₀ : ℝ) ≤ rmax →
      ∀ (s : Atlas → Scale), (∀ l, (s l : ℝ) ≤ r₀) →
      ∀ a ∈ Kpar, ∀ (l : Atlas) (U S : Set (E n)), IsOpen U → U ⊆ Ω l → S ⊆ U ∩ K l →
      ∀ (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
        (p : E n → Y) (v : Fin k → E n → Y),
      (∀ x ∈ U, inner ℝ (p x) (p x) = 1) →
      (∀ x ∈ U, ∀ i, w l x i ≠ 0 →
        inner ℝ (p x) (v i x) = 0 ∧ inner ℝ (v i x) (v i x) = 1) →
      ∀ e : Entry,
        let field := fun x => A l e (a,x) +
          ‖PulseWindowAcceleration.acceleration (p x) (w l x) (fun i => v i x) (ψ l x / (s l : ℝ))‖ •
          (B l e (a,x) - A l e (a,x))
        JetBudget g (s l) U S field Q ∧ ∀ x ∈ S, ‖field x‖ ≤ Q := by
  classical
  letI := Fintype.ofFinite Atlas
  have chartPrices (l : Atlas) := exists_parametric_affine_pulse_field_prices
    k g Kpar (K l) (Ω l) hpar (hK l) (hΩ l) (hKΩ l)
    (A l) (B l) (hA l) (hB l) (ψ l) (hψ l)
  choose value hvalue buy using chartPrices
  choose price hprice applyPrice using fun l => buy l 2 (by norm_num)
  let Q := 1 + ∑ l, price l
  have sumNN : 0 ≤ ∑ l, price l := Finset.sum_nonneg fun l _ => (hprice l).le
  have positive : 0 < Q := add_pos_of_pos_of_nonneg zero_lt_one sumNN
  have covered (l : Atlas) : price l ≤ Q :=
    (Finset.single_le_sum (fun i _ => (hprice i).le) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨Q, positive, ?_⟩
  intro w smooth weight
  have bounded (l : Atlas) (x : E n) (hx : x ∈ K l) : ‖w l x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    simpa only [Real.norm_eq_abs] using weight l x (hKΩ l hx) i
  obtain ⟨rmax, hrmax, hrmax₁, initial⟩ :=
    exists_initial_material_width g 1 1 zero_le_one zero_lt_one K Ω hK hΩ hKΩ w smooth bounded
  refine ⟨rmax, hrmax, hrmax₁, ?_⟩
  intro r₀ hr₀ s hs a ha l U S hU hUΩ hS Y _ _ p v hp hv e field
  have hSU : S ⊆ U := fun _ hx => (hS hx).1
  have hSK : S ⊆ K l := fun _ hx => (hS hx).2
  have old : JetBudget g r₀ (Ω l) (K l) (w l) 2 := by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using (initial r₀ hr₀ l).1
  have here : JetBudget g r₀ U S (w l) 2 :=
    ⟨old.1.mono hUΩ, old.2.1, fun j hj x hx => old.2.2 j hj x (hSK hx)⟩
  have actual : JetBudget g (s l) U S field (price l) :=
    (applyPrice l a ha (s l) r₀ (hs l) (hr₀.trans hrmax₁) U S hU hUΩ hSU hSK
      Y (w l) p v here hp (fun x hx i => weight l x (hUΩ hx) i) hv e).1
  have full : JetBudget g (s l) U S field Q :=
    ⟨actual.1, positive.le, fun j hj x hx => (actual.2.2 j hj x hx).trans (covered l)⟩
  refine ⟨full, ?_⟩
  intro x hx
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using full.2.2 0 (Nat.zero_le g) x hx

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section

open Set GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace CriticalEmbedding.Installation.FiniteInstallationFamily

open NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation

/-- A genuinely marked field is priced on its joint spatial and mark variables.
The zeroth-order price precedes the price of a later mark. The open domain may
be a neighborhood of the compact marked slab, and need not be a product or
contain a zero mark. No derivative of the parameter is part of the reading. -/
theorem exists_parametric_mark_field_prices {n : ℕ} {Entry Param Target : Type*}
    [Finite Entry] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (g : ℕ) (Kpar : Set Param) (K : Set (E n)) (Kmark : Set ℝ)
    (hpar : IsCompact Kpar) (hK : IsCompact K) (hmark : IsCompact Kmark)
    (field : Entry → Param × (E n × ℝ) → Target)
    (V : Entry → Set (Param × (E n × ℝ)))
    (hV : ∀ e, IsOpen (V e)) (hfield : ∀ e, ContDiffOn ℝ ∞ (field e) (V e))
    (inside : ∀ e, Kpar ×ˢ (K ×ˢ Kmark) ⊆ V e) :
    ∃ value > (0 : ℝ), ∀ M : ℝ, 0 ≤ M → ∃ Q > (0 : ℝ),
      ∀ a ∈ Kpar, ∀ s : Scale, (s : ℝ) ≤ 1 →
      ∀ U S : Set (E n), IsOpen U → S ⊆ U → S ⊆ K →
      ∀ mark : E n → ℝ, JetBudget g s U S mark M →
      (∀ e, MapsTo (fun x => (a,(x,mark x))) U (V e)) → MapsTo mark S Kmark →
      ∀ e, JetBudget g s U S (fun x => field e (a,(x,mark x))) Q ∧
        ∀ x ∈ S, ‖field e (a,(x,mark x))‖ ≤ value := by
  have readings (j : ℕ) := compactSmoothParameterFiniteOrdersOn j field V hV
    (fun e => (hfield e).of_le (by simp)) Kpar (K ×ˢ Kmark) hpar (hK.prod hmark) inside
  obtain ⟨value,hvalue,atZero⟩ := readings 0
  obtain ⟨C,hC,atGrade⟩ := readings g
  obtain ⟨idCap,hid,idBound⟩ := compactIteratedFDerivBound g (id : E n → E n) K hK contDiff_id
  refine ⟨value,hvalue,?_⟩
  intro M hM
  let «D» := max 1 (max idCap M)
  have hD : 1 ≤ «D» := le_max_left _ _
  have hDpos : 0 < «D» := zero_lt_one.trans_le hD
  have hidD : idCap ≤ «D» := (le_max_left _ _).trans (le_max_right _ _)
  have hMD : M ≤ «D» := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨(g.factorial : ℝ)*C*«D»^g,by positivity,?_⟩
  intro a ha s hs U S hU hSU hSK mark paid mapU markRange e
  let input := fun x : E n => (x,mark x)
  let outer := fun z : E n × ℝ => field e (a,z)
  have idPaid : JetBudget g s U S (id : E n → E n) «D» := by
    refine ⟨contDiff_id.contDiffOn,hDpos.le,?_⟩
    intro j hj x hx
    exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.property.le hs)).trans
      (idBound j hj x (hSK hx))).trans hidD
  have inputPaid : JetBudget g s U S input «D» :=
    coordinate_budget_pair hU hSU idPaid (paid.le hMD)
  have regular (x : E n) (hx : x ∈ U) : ContDiffAt ℝ g outer (input x) := by
    have whole := ((hfield e).contDiffAt ((hV e).mem_nhds (mapU e hx))).of_le
      (show (g : ℕ∞ω) ≤ ∞ by simp)
    exact whole.comp (input x) (contDiffAt_const.prodMk contDiffAt_id)
  have composed : ContDiffOn ℝ g (outer ∘ input) U :=
    fun x hx => (regular x hx).comp_contDiffWithinAt x (inputPaid.1 x hx)
  constructor
  · change JetBudget g s U S (outer ∘ input) _
    refine ⟨composed,by positivity,?_⟩
    intro j hj x hx
    have estimate := material_comp_at j s outer input x C «D»
      ((regular x (hSU hx)).of_le (by exact_mod_cast hj))
      ((inputPaid.1.contDiffAt (hU.mem_nhds (hSU hx))).of_le (by exact_mod_cast hj))
      (fun i hi => atGrade e i (hi.trans hj) a ha (input x) ⟨hSK hx,markRange hx⟩)
      (fun i hi hij => (inputPaid.2.2 i (hij.trans hj) x hx).trans
        (le_self_pow₀ hD (by omega)))
    have hfac : (j.factorial : ℝ) ≤ g.factorial := by exact_mod_cast Nat.factorial_le hj
    exact estimate.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC.le)
      (pow_le_pow_right₀ hD hj) (pow_nonneg hDpos.le _) (by positivity))
  · intro x hx
    simpa only [norm_iteratedFDeriv_zero] using
      atZero e 0 le_rfl a ha (input x) ⟨hSK hx,markRange hx⟩

/-- A finite atlas of fields may depend nonlinearly on the actual incoming
pulse length. Its common price is fixed before the later weights, graph,
carried columns and physical widths. The pulse is evaluated at its own
width; the compact marked slab and the open field domain are retained. -/
theorem exists_prepaid_marked_pulse_price_bank {n : ℕ} {Atlas Entry Param Target : Type*}
    [Finite Atlas] [Finite Entry] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (k g : ℕ) (Kpar : Set Param) (K Ω : Atlas → Set (E n)) (Kmark : Atlas → Set ℝ)
    (hpar : IsCompact Kpar) (hK : ∀ l, IsCompact (K l))
    (hΩ : ∀ l, IsOpen (Ω l)) (hKΩ : ∀ l, K l ⊆ Ω l) (hmark : ∀ l, IsCompact (Kmark l))
    (field : Atlas → Entry → Param × (E n × ℝ) → Target)
    (V : Atlas → Entry → Set (Param × (E n × ℝ)))
    (hV : ∀ l e, IsOpen (V l e)) (hfield : ∀ l e, ContDiffOn ℝ ∞ (field l e) (V l e))
    (inside : ∀ l e, Kpar ×ˢ (K l ×ˢ Kmark l) ⊆ V l e)
    (ψ : Atlas → E n → ℝ) (hψ : ∀ l, ContDiffOn ℝ ∞ (ψ l) (Ω l)) :
    ∃ Q > (0 : ℝ), ∀ w : Atlas → E n → Fin k → ℝ,
      (∀ l, ContDiffOn ℝ ∞ (w l) (Ω l)) →
      (∀ l, ∀ x ∈ Ω l, ∀ i, |w l x i| ≤ 1) →
      ∃ rmax > (0 : ℝ), rmax ≤ 1 ∧ ∀ r₀ : Scale, (r₀ : ℝ) ≤ rmax →
      ∀ s : Atlas → Scale, (∀ l, (s l : ℝ) ≤ r₀) →
      ∀ a ∈ Kpar, ∀ (l : Atlas) (U S : Set (E n)),
      IsOpen U → U ⊆ Ω l → S ⊆ U ∩ K l →
      ∀ (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
        (p : E n → Y) (v : Fin k → E n → Y),
      (∀ x ∈ U, inner ℝ (p x) (p x) = 1) →
      (∀ x ∈ U, ∀ i, w l x i ≠ 0 →
        inner ℝ (p x) (v i x) = 0 ∧ inner ℝ (v i x) (v i x) = 1) →
      let pulse := fun x => ‖PulseWindowAcceleration.acceleration
        (p x) (w l x) (fun i => v i x) (ψ l x/(s l : ℝ))‖
      (∀ e, MapsTo (fun x => (a,(x,pulse x))) U (V l e)) → MapsTo pulse S (Kmark l) →
      ∀ e, JetBudget g (s l) U S (fun x => field l e (a,(x,pulse x))) Q ∧
        ∀ x ∈ S, ‖field l e (a,(x,pulse x))‖ ≤ Q := by
  classical
  letI := Fintype.ofFinite Atlas
  have lengthPrices (l : Atlas) := exists_parametric_affine_pulse_field_prices
    (Entry:=Unit) (Param:=Param) (Target:=ℝ) k g Kpar (K l) (Ω l)
      hpar (hK l) (hΩ l) (hKΩ l) (fun _ _ => 0) (fun _ _ => 1)
      (fun _ => contDiffOn_const) (fun _ => contDiffOn_const) (ψ l) (hψ l)
  choose lengthValue lengthValuePos lengthBuy using lengthPrices
  choose L hL lengthAt using fun l => lengthBuy l 2 (by norm_num)
  have markedPrices (l : Atlas) := exists_parametric_mark_field_prices g Kpar (K l) (Kmark l)
    hpar (hK l) (hmark l) (field l) (V l) (hV l) (hfield l) (inside l)
  choose value hvalue buy using markedPrices
  choose price hprice fieldAt using fun l => buy l (L l) (hL l).le
  let Q := 1 + ∑ l, (price l + value l)
  have chartNN (l : Atlas) : 0 ≤ price l + value l := add_nonneg (hprice l).le (hvalue l).le
  have positive : 0 < Q := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun l _ => chartNN l)
  have covered (l : Atlas) : price l + value l ≤ Q :=
    (Finset.single_le_sum (fun i _ => chartNN i) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left zero_le_one)
  have priceCap (l : Atlas) : price l ≤ Q :=
    (le_add_of_nonneg_right (hvalue l).le).trans (covered l)
  have valueCap (l : Atlas) : value l ≤ Q :=
    (le_add_of_nonneg_left (hprice l).le).trans (covered l)
  refine ⟨Q,positive,?_⟩
  intro w smooth weight
  have bounded (l : Atlas) (x : E n) (hx : x ∈ K l) : ‖w l x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    simpa only [Real.norm_eq_abs] using weight l x (hKΩ l hx) i
  obtain ⟨rmax,hrmax,hrmax₁,initial⟩ := exists_initial_material_width g 1 1
    zero_le_one zero_lt_one K Ω hK hΩ hKΩ w smooth bounded
  refine ⟨rmax,hrmax,hrmax₁,?_⟩
  intro r₀ hr₀ s hs a ha l U S hU hUΩ hS Y _ _ p v hp hv pulse mapU slab e
  have hSU : S ⊆ U := fun _ hx => (hS hx).1
  have hSK : S ⊆ K l := fun _ hx => (hS hx).2
  have old : JetBudget g r₀ (Ω l) (K l) (w l) 2 := by
    simpa only [show (1 : ℝ)+1=2 by norm_num] using (initial r₀ hr₀ l).1
  have here : JetBudget g r₀ U S (w l) 2 :=
    ⟨old.1.mono hUΩ,old.2.1,fun j hj x hx => old.2.2 j hj x (hSK hx)⟩
  have paidPulse : JetBudget g (s l) U S pulse (L l) := by
    simpa only [zero_add,sub_zero,smul_eq_mul,mul_one] using
      (lengthAt l a ha (s l) r₀ (hs l) (hr₀.trans hrmax₁) U S
        hU hUΩ hSU hSK Y (w l) p v here hp
        (fun x hx i => weight l x (hUΩ hx) i) hv ()).1
  have result := fieldAt l a ha (s l) ((hs l).trans (hr₀.trans hrmax₁))
    U S hU hSU hSK pulse paidPulse mapU slab e
  exact ⟨result.1.le (priceCap l),fun x hx => (result.2 x hx).trans (valueCap l)⟩

end CriticalEmbedding.Installation.FiniteInstallationFamily
end

end FiniteInstallationMetricNorm
