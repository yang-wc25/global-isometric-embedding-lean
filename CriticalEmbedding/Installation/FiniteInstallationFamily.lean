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
import CriticalEmbedding.Installation.ActualMetricHistory
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates
import CriticalEmbedding.Installation.PulseTransport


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
    change inner ℝ (normalTransport (n:=n) _ _ x (circleRotation e p θ (h.G x v)))
      (normalTransport (n:=n) _ _ x (circleRotation e p θ (h.G x w))) = _
    rw [normalTransport_inner _ _ door x _ _ (circleRotation_mem _ e p _ θ he hp (hold.mem x v hv))
      (circleRotation_mem _ e p _ θ he hp (hold.mem x w hw)),circleRotation_inner _ _ _ hee hpp hep]
    exact hold.inner_eq x v w hv hw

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
    change inner ℝ (normalTransport (n:=n) _ _ x (rot (h.G x v))) (normalTransport (n:=n) _ _ x (rot (h.G x w))) = _
    rw [normalTransport_inner _ _ door x _ _ (closed _ (hold.mem x v hv)) (closed _ (hold.mem x w hw)),
      rp,rp,(PulseRotation.lineRotation p u).inner_map_map]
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
      have hstep := realize_ordinary data cols F r μ rp up i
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
  simp only [NativeShapePhysicalization.physicalUpdate,chartCircle,NativeCircleStage.circlePosition,
    nativePhase,Function.comp_apply,arg,smul_eq_mul,smul_smul,neg_one_mul,mul_neg] <;> congr 2 <;> ring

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
  let earlier := Finset.univ.filter (fun j : Fin m => j.val<i.val)
  have fresh : i∉earlier := by simp [earlier]
  have plus : Finset.univ.filter (fun j : Fin m => j.val<i.val+1) = insert i earlier := by
    ext j
    simp only [earlier,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]
    omega
  have carried : (∑ j ∈ earlier, ordinaryRow data j x z w • next.read (cols.measured j) x) =
      normalTransport (n:=n) h.F next.F x (∑ j ∈ earlier, ordinaryRow data j x z w • h.read (cols.measured j) x) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j.val<i.val := (Finset.mem_filter.mp hj).2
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
  unfold pulseHeldModel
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
    (hperp : ∀ i : Fin m, i.val<j → inner ℝ (cols.measured i x) z = 0) :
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
    (∀ i : Fin m, j≤i.val → inner ℝ (heldModel data cols h j x u w) (h.read (cols.measured i) x) = 0) ∧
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
theorem exists_initial_material_width {n : ℕ} {ι W : Type*} [Finite ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : ℕ) (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε)
    (K Ω : ι → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hΩ : ∀ i, IsOpen (Ω i)) (hKΩ : ∀ i, K i ⊆ Ω i)
    (f : ι → E n → W) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Ω i))
    (hval : ∀ i, ∀ x ∈ K i, ‖f i x‖ ≤ R) :
    ∃ rmax > (0 : ℝ), rmax ≤ 1 ∧ ∀ (r : Scale), (r : ℝ) ≤ rmax →
      ∀ i, JetBudget J r (Ω i) (K i) (f i) (R + ε) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x ∈ K i,
          (r : ℝ)^j * ‖iteratedFDeriv ℝ j (f i) x‖ ≤ ε := by
  classical
  letI := Fintype.ofFinite ι
  have prices (i : ι) :=
    GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
      (hK i) (hΩ i) (hKΩ i) (f i) (hf i)
  choose c hc hbound using prices
  let D := ∑ i : ι, ∑ j ∈ Finset.range (J + 1), c i j
  have hrow (i : ι) : 0 ≤ ∑ j ∈ Finset.range (J + 1), c i j :=
    Finset.sum_nonneg (fun j _ => hc i j)
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => hrow i)
  have ceiling (i : ι) (j : ℕ) (hj : j ≤ J) : c i j ≤ D := calc
    _ ≤ ∑ k ∈ Finset.range (J + 1), c i k :=
      Finset.single_le_sum (fun k _ => hc i k)
        (Finset.mem_range.mpr (by omega))
    _ ≤ D := Finset.single_le_sum (fun i _ => hrow i) (Finset.mem_univ i)
  have hd : 0 < D + 1 := by linarith
  refine ⟨min 1 (ε / (D + 1)), lt_min zero_lt_one (div_pos hε hd),
    min_le_left _ _, ?_⟩
  intro r hr i
  have hr1 : (r : ℝ) ≤ 1 := hr.trans (min_le_left _ _)
  have small : (r : ℝ) * D ≤ ε := calc
    _ ≤ (r : ℝ) * (D + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) r.property.le
    _ ≤ ε := (le_div_iff₀ hd).mp (hr.trans (min_le_right _ _))
  have positive (j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) (x : E n) (hx : x ∈ K i) :
      (r : ℝ)^j * ‖iteratedFDeriv ℝ j (f i) x‖ ≤ ε := by
    have hp : (r : ℝ)^j ≤ r := by
      simpa only [pow_one] using pow_le_pow_of_le_one r.property.le hr1 hj
    calc
      _ ≤ (r : ℝ) * c i j :=
        mul_le_mul hp (hbound i j x hx) (norm_nonneg _) r.property.le
      _ ≤ (r : ℝ) * D := mul_le_mul_of_nonneg_left (ceiling i j hjJ) r.property.le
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
open Bundle Manifold Set Filter GlobalEmbedding.Paper
open scoped Topology ContDiff InnerProductSpace BigOperators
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
    (g : E → V) (f : X → E) (x : X) (C D : ℝ)
    (hg : ContDiffAt ℝ j g (f x)) (hf : ContDiffAt ℝ j f x)
    (hc : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hb : ∀ i, 1 ≤ i → i ≤ j → (r:ℝ)^i * ‖iteratedFDeriv ℝ i f x‖ ≤ D^i) :
    (r:ℝ)^j * ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ (j.factorial:ℝ)*C*D^j := by
  have inside (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDeriv ℝ i f x‖ ≤ (D/(r:ℝ))^i := by
    rw [div_pow, le_div_iff₀ (pow_pos r.property _)]
    simpa only [mul_comm] using hb i hi hij
  have h := NativeJointFrameJets.local_comp_bound j g f x C (D/r) hg hf hc inside
  calc
    _ ≤ (r:ℝ)^j * ((j.factorial:ℝ)*C*(D/r)^j) :=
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
  let D := 1+2*R
  let H := (J.factorial:ℝ)*K*D^J
  have hK : 0≤K := Finset.sum_nonneg (fun i _ => (hc i).le)
  have hD : 1≤D := by dsimp [D]; linarith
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
    change (r:ℝ)^j * ‖iteratedFDeriv ℝ j (fun y => (A y,(A'-A) y)) x‖ ≤ _
    rw [iteratedFDeriv_prodMk (hA.contDiffAt nh) ((hA'.sub hA).contDiffAt nh) hj',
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
    have b := material_comp_at j r G F x K D
      ((hG x (hSO hx)).of_le (by simp)) ((hF.contDiffAt nh).of_le (by simp))
      (fun i hi => (price i _ inClass).trans
        (Finset.single_le_sum (fun l _ => (hc l).le)
          (Finset.mem_range.mpr (by omega : i<J+1))))
      (fun i hi hij => (bF i (hij.trans hj) x hx).trans
        ((show 2*R≤D by dsimp [D]; linarith).trans (le_self_pow₀ hD (by omega))))
    exact b.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hK)
      (pow_le_pow_right₀ hD hj) (pow_nonneg (zero_le_one.trans hD) _)
      (mul_nonneg (by positivity) hK))
  let error := fun x => G (F x) (X x)
  have same : EqOn moved (X+error) O := by
    intro x hx
    have fix := (firstJetNormal (A x)).starProjection_eq_self_iff.mpr (normal x hx)
    change actualPolarOperator _ _ (X x) = X x + UniformPolar.transportRemainder (A x,A' x-A x) (X x)
    unfold UniformPolar.transportRemainder
    rw [show A x + (A' x-A x) = A' x by abel, ContinuousLinearMap.sub_apply, fix]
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
  let D := (2:ℝ)^J
  let A := D*c*R + D*d*R + R
  let B := D*R*R
  refine ⟨1+(R+D*B*A+D*B*A),by dsimp [D,A,B]; positivity,?_⟩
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
  have shifted := out.le (show _ ≤ 1+(R+D*B*A+D*B*A) by dsimp [A,B,D]; ring_nf <;> linarith)
  simpa only [moved,circleRotation_apply,Reference.primitiveCircle,Reference.primitiveTangent,
    sub_eq_add_neg,Pi.add_apply,Pi.neg_apply] using shifted.2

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
  let D := max P R
  have hD : 1 ≤ D := hP.trans (le_max_left _ _)
  obtain ⟨H,hH,price⟩ := PulseRotationBudget.exists_actual_rotation_budget Vᵣ m J D hD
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
    have positive (i : ℕ) (hi : 1≤i) (hiJ : i≤J) :
        ‖iteratedFDeriv ℝ i raw' 0‖ ≤ D^i := by
      have hRD : R ≤ D^i := (le_max_right _ _).trans (le_self_pow₀ hD (by omega))
      have p₀ : ‖iteratedFDeriv ℝ i (fun y => p (pt y)) 0‖ ≤ D^i := by
        rw [working_scale_norm p x r i]; exact (bp.2 i hiJ x hx).trans hRD
      have w₀ : ‖iteratedFDeriv ℝ i (fun y => weights (pt y)) 0‖ ≤ D^i := by
        rw [working_scale_norm weights x r i]; exact (bw.2 i hiJ x hx).trans hRD
      have v₀ : ‖iteratedFDeriv ℝ i (fun y => weak (pt y)) 0‖ ≤ D^i := by
        rw [working_scale_norm weak x r i]; exact (bv.2 i hiJ x hx).trans hRD
      have θ₀ : ‖iteratedFDeriv ℝ i (fun y => θ (pt y)) 0‖ ≤ D^i :=
        (bψ x r hr 0 hit i hi hiJ).trans (pow_le_pow_left₀ (zero_le_one.trans hP) (le_max_left _ _) _)
      have nh := hΩ.mem_nhds hz
      exact working_prod_deriv_le (h₁.contDiffAt nh) ((h₂.prodMk (h₃.prodMk h₄)).contDiffAt nh)
        i _ p₀ (working_prod_deriv_le (h₂.contDiffAt nh) ((h₃.prodMk h₄).contDiffAt nh)
          i _ w₀ (working_prod_deriv_le (h₃.contDiffAt nh) (h₄.contDiffAt nh) i _ v₀ θ₀))
    have b := price Xᵣ Ω hΩ (p ∘ pt) (fun k => w k ∘ pt) (fun k => v k ∘ pt)
      (θ ∘ pt) (hraw.of_le (by simp)) (fun y hy => hval _ (mapPt hy)) 0 hz positive j hj
    rw [← working_scale_norm rot x r j]
    exact b
  have bz : JetBudget J r O S Z R := ⟨hZ.of_le (by simp), bZ⟩
  have product := JetBudget.bilinear hO hSO (ContinuousLinearMap.id ℝ (Vᵣ →L[ℝ] Vᵣ))
    (material_eval_le (N:=rv)) paid bz
  exact ⟨reg.clm_apply hZ,(product.le (by linarith)).2⟩

end WorkingMaterialRotation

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
      ∀ {ι : Type*} (X : ι → Xₛ → Vₛ),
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
  intro s r hsr hr S hSK A A' e p hA hA' cls gap bA bA' he hp be bp normal ι X hX moved i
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
      ∀ {ι : Type*} (X : ι → Xₛ → Vₛ),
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
    bp bw bv geom normal ι X hX moved i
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
  have rAngle : ContDiffOn ℝ ∞ (fun x => (s:ℝ)⁻¹*φ x) Ω := hφ.const_mul _
  have rn : ContDiffOn ℝ ∞ next Ω := hF.add
    (((hw.const_mul ((s:ℝ)*μ)).neg).smul ((rAngle.cos.smul he).add (rAngle.sin.smul hp)))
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
    ordinary_pull_budget c s r hsr mapsU (by simpa only [onto] using bM)
  have bError := ordinary_pull_budget (f:=oldError F L model) (O:=O) c s r hsr mapsU
    (by simpa only [onto] using bE)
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
    have idRow : row y = model (pt y)+(fderiv ℝ φ (pt y)).smulRight
        ((fderiv ℝ φ (pt y)).smulRight (w (pt y) • Reference.primitiveCircle
          ((s:ℝ)⁻¹*φ (pt y)) (e (pt y)) (p (pt y)))) := by
      change model (pt y) + (fderiv ℝ (nativePhase φ c s) y).smulRight _ = _
      rw [angle]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro z
    let Np := (firstJetNormal (fderiv ℝ next (pt y))).starProjection
    let Po := (firstJetNormal (fderiv ℝ F (pt y))).starProjection
    change L⁻¹ • Np (fderiv ℝ (fderiv ℝ next) (pt y) v z) -
        actualPolarOperator Np Po (_ v z) =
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

open Set Filter NativeAccelerationJets DonorGramJets NativeCircleStage NativeCircleJets NativeCircleRowJets
open NativeShapeJetIdentity NativeShapePhysicalization NativeTangentialLeakageJets PolarGap NativeCircleTensor
open PulseStageMetricBudget

variable {mn mv : ℕ}
local notation "Xₒ" => EuclideanSpace ℝ (Fin mn)
local notation "Vₒ" => EuclideanSpace ℝ (Fin mv)
local notation "Hₒ" => Xₒ →L[ℝ] Xₒ →L[ℝ] Vₒ
local notation "Gₒ" => Xₒ →L[ℝ] Xₒ →L[ℝ] ℝ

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
    (by simpa only [onto] using bOld)
  have hμ : 0<μ := mul_pos hL s.property
  have row (u : Xₒ → Vₒ) (hu : ContDiffOn ℝ ∞ u Ω) (bu : WeightedJetBound (J+1) r U u R)
      (hu0 : ∀ x∈U, ∀ v z, inner ℝ (model x v z) (u x)=0)
      (v z : Xₒ) (hv : ‖v‖≤1) (hz : ‖z‖≤1) :
      WeightedJetBound J nativeScale O (pairedRow P (u ∘ pt) v z) (|μ|*(H*Eold)) := by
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
      let Π := (firstJetNormal (fderiv ℝ F (pt y))).starProjection
      change inner ℝ (oldProjected P y v z) (u (pt y)) =
        μ*(inner ℝ (L⁻¹ • Π (fderiv ℝ (fderiv ℝ F) (pt y) v z)-model (pt y) v z) (u (pt y)))
      have pr : oldProjected P y v z = (s:ℝ) • Π (fderiv ℝ (fderiv ℝ F) (pt y) v z) := by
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
    (hp.of_le (by simp)) (by simpa only [onto] using bw) (by simpa only [onto] using be)
    (by simpa only [onto] using bp)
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
  have regθ : ContDiffOn ℝ ∞ (fun x => (s:ℝ)⁻¹*φ x) Ω := hφ.const_mul _
  have rn : ContDiffOn ℝ ∞ next Ω := hF.add
    (((hw.const_mul ((s:ℝ)*μ)).neg).smul ((regθ.cos.smul he).add (regθ.sin.smul hp)))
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
    change _ = (μ^2)⁻¹ * ((_ - _) - μ^2*(w (pt y))^2*fderiv ℝ φ (pt y) v*fderiv ℝ φ (pt y) z)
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
    simp only [historySlope,historyDebit,dif_neg (Nat.lt_irrefl m),if_pos rfl,h]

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
    let D := fun i => fderiv ℝ (nativePosition (maps i ∘ (e.symm : X → M)) c s) y
    chartTensorField e (ActualMetricHistory.stageError maps H σ j) z v w =
      ((σ j)^2)⁻¹ * (inner ℝ (D (j+1) v) (D (j+1) w) - inner ℝ (D j v) (D j w) -
        chartTensorField e (fun x => (H j x).toLinearMap₁₂) z v w) := by
  intro maps H σ z D
  change ((σ j)^2)⁻¹ *
    (inducedMetric (I:=𝓘(ℝ,E n)) (maps (j+1)) (e.symm z) (inverseChartTangent e z v) (inverseChartTangent e z w) -
     inducedMetric (I:=𝓘(ℝ,E n)) (maps j) (e.symm z) (inverseChartTangent e z v) (inverseChartTangent e z w) -
     H j (e.symm z) (inverseChartTangent e z v) (inverseChartTangent e z w)) = _
  have old := native_inducedMetric_apply (maps j) h0 e he c s y hy v w
  have next := native_inducedMetric_apply (maps (j+1)) h1 e he c s y hy v w
  change inner ℝ (D j v) (D j w) = inducedMetric (I:=𝓘(ℝ,E n)) (maps j) (e.symm z)
    (inverseChartTangent e z v) (inverseChartTangent e z w) at old
  change inner ℝ (D (j+1) v) (D (j+1) w) = inducedMetric (I:=𝓘(ℝ,E n)) (maps (j+1)) (e.symm z)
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
    simpa only [σ,historySlope,dif_neg h,if_pos rfl] using hp

end ActualHistory
end CriticalEmbedding.Installation.FiniteInstallationFamily
end

noncomputable section
open Bundle Manifold Set Filter GlobalEmbedding.Paper
open scoped Topology ContDiff InnerProductSpace BigOperators
namespace CriticalEmbedding.Installation.FiniteInstallationFamily

section HeldChartPrice
open Set Filter NativeAccelerationJets
open scoped ContDiff BigOperators

variable {hn hN : ℕ} {ι : Type*}
local notation "Xₕ" => EuclideanSpace ℝ (Fin hn)
local notation "Vₕ" => EuclideanSpace ℝ (Fin hN)
local notation "Hₕ" => Xₕ →L[ℝ] Xₕ →L[ℝ] Vₕ

/-- Finite physical representative of precisely the axes already purchased. -/
def heldChart (rows : Finset ι) (amp phase : ι → Xₕ → ℝ) (column : ι → Xₕ → Vₕ)
    (x : Xₕ) : Hₕ :=
  ∑ i ∈ rows, (fderiv ℝ (phase i) x).smulRight
    ((fderiv ℝ (phase i) x).smulRight (amp i x • column i x))

theorem heldChart_apply (rows : Finset ι) (amp phase : ι → Xₕ → ℝ)
    (column : ι → Xₕ → Vₕ) (x v z : Xₕ) :
    heldChart rows amp phase column x v z =
      ∑ i ∈ rows, (amp i x*fderiv ℝ (phase i) x v*fderiv ℝ (phase i) x z) • column i x := by
  classical
  simp only [heldChart,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1 <;> ring

/-- The prior model's bound is purchased from its finite coefficients and
transported axes. The estimate has no dependence on the already realized
slope or on the inverse of the product of preceding ratios. -/
theorem heldChart_budget (J : ℕ) (r : Scale) (Ω S : Set Xₕ) (hΩ : IsOpen Ω) (hS : S⊆Ω)
    (rows : Finset ι) (amp phase : ι → Xₕ → ℝ) (column : ι → Xₕ → Vₕ)
    (A Φ R : ι → ℝ)
    (ha : ∀ i∈rows, JetBudget J r Ω S (amp i) (A i))
    (hφ : ∀ i∈rows, JetBudget J r Ω S (fderiv ℝ (phase i)) (Φ i))
    (hc : ∀ i∈rows, JetBudget J r Ω S (column i) (R i)) :
    JetBudget J r Ω S (heldChart rows amp phase column)
      (∑ i∈rows, ((2:ℝ)^J)^3*(Φ i)^2*A i*R i) := by
  classical
  let row (i : ι) (x : Xₕ) := (fderiv ℝ (phase i) x).smulRight
    ((fderiv ℝ (phase i) x).smulRight (amp i x • column i x))
  have one (i : ι) (hi : i ∈ rows) : JetBudget J r Ω S (row i)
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
      heldModel data cols st j (e.symm x) (inverseChartTangent e x v) (inverseChartTangent e x z) := by
  classical
  intro active chart
  rw [heldChart_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (_*_*_) • _ =
    (data.amplitude i (e.symm x) * mvfderiv 𝓘(ℝ,E n) (data.phase i) (e.symm x)
      (inverseChartTangent e x v) * mvfderiv 𝓘(ℝ,E n) (data.phase i) (e.symm x)
        (inverseChartTangent e x z)) • _
  rw [chartPhase_apply (data.phase i) (hphase i) e he x hx v,
    chartPhase_apply (data.phase i) (hphase i) e he x hx z]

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
