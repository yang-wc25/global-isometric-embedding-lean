import CriticalEmbedding.Installation.PulseMetric
import CriticalEmbedding.Installation.NativePhaseJets
import CriticalEmbedding.Installation.NativeResidual

/-! # Physical radius and centering of the spare pulse

The old graph, potential, acceleration and material amplitude are shared.
The two physical position increments carry factors r*μ and r*μ². Native
rescaling around the old centre gives the stage map itself; recentering at
the updated value subtracts the generally nonzero displacement at zero.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace CriticalEmbedding.Installation.PulsePhysicalStage
open PulseMetric PulseStage ParameterizedTangent NormalStrain

variable {n N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- The uncentered physical pulse in one coordinate chart. Its tangent
lift uses the original potential ψ, while its true angular argument is ψ/r. -/
def physicalMap (F : E → V) (T : ℝ) (K : E × ℝ → V) (a ψ : E → ℝ)
    (r : {b : ℝ // 0<b}) (μ : ℝ) (x : E) : V :=
  F x + ((r:ℝ)*μ) • normalPosition T K a (fun z => (r:ℝ)⁻¹ • ψ z) x +
    ((r:ℝ)*μ^2) • ParameterizedTangent.position F (fderiv ℝ ψ) (companion T K a)
      (fun z => (r:ℝ)⁻¹ • ψ z) x

/-- The same physical data read on the native block. The slow and angular
inputs of the acceleration remain separate. -/
def localMap (F : E → V) (T : ℝ) (K : E × ℝ → V) (a ψ : E → ℝ)
    (c : E) (r : {b : ℝ // 0<b}) (μ : ℝ) : E → V :=
  stageMap (nativePosition F c r) T (fun z => K (c+(r:ℝ) • z.1,z.2))
    (fun y => a (c+(r:ℝ) • y)) (nativePhase ψ c r) μ

private theorem jet_under_dilation {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → W) (c : E) (r : {b : ℝ // 0<b}) (y : E) :
    fderiv ℝ (nativePosition f c r) y = fderiv ℝ f (c+(r:ℝ) • y) := by
  by_cases hf : DifferentiableAt ℝ f (c+(r:ℝ) • y)
  · exact fderiv_nativePosition f c r y hf
  have hn : ¬DifferentiableAt ℝ (nativePosition f c r) y := by
    intro h
    apply hf
    let q := fun x : E => (r:ℝ)⁻¹ • (x-c)
    have hy : q (c+(r:ℝ) • y) = y := by simp [q,smul_smul,r.property.ne']
    have hq : DifferentiableAt ℝ q (c+(r:ℝ) • y) := by
      unfold q
      fun_prop
    have hh : DifferentiableAt ℝ (nativePosition f c r ∘ q) (c+(r:ℝ) • y) :=
      (hy ▸ h).comp _ hq
    have he : (fun x => (r:ℝ) • ((nativePosition f c r ∘ q) x) + f c) = f := by
      funext x
      simp [q,nativePosition,smul_smul,r.property.ne']
    rw [← he]
    exact (hh.const_smul _).add_const _
  rw [fderiv_zero_of_not_differentiableAt hn,fderiv_zero_of_not_differentiableAt hf]

private theorem jet_under_phase (ψ : E → ℝ) (c : E) (r : {b : ℝ // 0<b}) (y : E) :
    fderiv ℝ (nativePhase ψ c r) y = fderiv ℝ ψ (c+(r:ℝ) • y) := by
  have he : nativePhase ψ c r = fun z => nativePosition ψ c r z+(r:ℝ)⁻¹ • ψ c := by
    funext z
    simp only [nativePhase,nativePosition,smul_eq_mul]
    ring
  rw [he,fderiv_add_const,jet_under_dilation]

/-- The dual tangent coefficient has no extra radius factor: both old first
derivatives in native units equal the two physical derivatives. -/
theorem dual_coefficient_matches (F : E → V) (ψ : E → ℝ)
    (c : E) (r : {b : ℝ // 0<b}) (y : E) :
    TangentPrimitive.coefficient (nativePosition F c r) (fderiv ℝ (nativePhase ψ c r)) y =
      TangentPrimitive.coefficient F (fderiv ℝ ψ) (c+(r:ℝ) • y) := by
  simp only [TangentPrimitive.coefficient,jet_under_dilation,jet_under_phase]

/-- The displayed native map uses the *old* centre, including both real
position increments with their physical factors. -/
theorem physical_from_old_center (F : E → V) (T : ℝ) (K : E × ℝ → V) (a ψ : E → ℝ)
    (c : E) (r : {b : ℝ // 0<b}) (μ : ℝ) (y : E) :
    physicalMap F T K a ψ r μ (c+(r:ℝ) • y) =
      F c + (r:ℝ) • localMap F T K a ψ c r μ y := by
  let x := c+(r:ℝ) • y
  let θ := fun z : E => (r:ℝ)⁻¹ • ψ z
  let Z := normalPosition T K a θ x
  let W := ParameterizedTangent.position F (fderiv ℝ ψ) (companion T K a) θ x
  have hw : tangentPosition (nativePosition F c r) T (fun z => K (c+(r:ℝ) • z.1,z.2))
      (fun z => a (c+(r:ℝ) • z)) (nativePhase ψ c r) y = W := by
    unfold tangentPosition ParameterizedTangent.position
    rw [dual_coefficient_matches]
    rfl
  change F x + ((r:ℝ)*μ) • Z + ((r:ℝ)*μ^2) • W =
    F c + (r:ℝ) • (nativePosition F c r y + μ • Z +
      μ^2 • tangentPosition (nativePosition F c r) T (fun z => K (c+(r:ℝ) • z.1,z.2))
        (fun z => a (c+(r:ℝ) • z)) (nativePhase ψ c r) y)
  rw [hw]
  simp only [nativePosition,smul_add,smul_smul,mul_inv_cancel₀ r.property.ne',one_smul]
  dsimp only [x]
  abel

/-- Actual native recentering subtracts the stage value at zero. -/
theorem native_new_center (F : E → V) (T : ℝ) (K : E × ℝ → V) (a ψ : E → ℝ)
    (c : E) (r : {b : ℝ // 0<b}) (μ : ℝ) :
    nativePosition (physicalMap F T K a ψ r μ) c r =
      fun y => localMap F T K a ψ c r μ y - localMap F T K a ψ c r μ 0 := by
  funext y
  have hzero := physical_from_old_center F T K a ψ c r μ 0
  simp only [smul_zero,add_zero] at hzero
  unfold nativePosition
  rw [physical_from_old_center F T K a ψ c r μ y,hzero,add_sub_add_left_eq_sub,← smul_sub,
    smul_smul,inv_mul_cancel₀ r.property.ne',one_smul]

/-- Equality of the full positive iterated tensors, without any choice of
tangent slots or regularity beyond the literal rescaling identity. -/
theorem native_positive_jets (F : E → V) (T : ℝ) (K : E × ℝ → V) (a ψ : E → ℝ)
    (c : E) (r : {b : ℝ // 0<b}) (μ : ℝ) (j : ℕ) (y : E) :
    iteratedFDeriv ℝ (j+1) (nativePosition (physicalMap F T K a ψ r μ) c r) y =
      iteratedFDeriv ℝ (j+1) (localMap F T K a ψ c r μ) y := by
  rw [native_new_center]
  ext v
  simp only [iteratedFDeriv_succ_apply_right,fderiv_sub_const]

/-- Both ordered slots of the same physical Gram increment are those of
the computed native stage on the old native graph. -/
theorem physical_gram_increment (F : E → V) (T : ℝ) (K : E × ℝ → V) (a ψ : E → ℝ)
    (c : E) (r : {b : ℝ // 0<b}) (μ : ℝ) (y v w : E) :
    coordinateGram (physicalMap F T K a ψ r μ) (c+(r:ℝ) • y) v w -
      coordinateGram F (c+(r:ℝ) • y) v w =
      coordinateGram (localMap F T K a ψ c r μ) y v w -
      coordinateGram (nativePosition F c r) y v w := by
  have h (G : E → V) (z : E) : coordinateGram G z v w = inner ℝ (fderiv ℝ G z v) (fderiv ℝ G z w) :=
    (DonorGramJets.gramOperator_pair G z v w).symm.trans ((fderiv ℝ G z).adjoint_inner_right _ _)
  simp only [h,← jet_under_dilation (physicalMap F T K a ψ r μ) c r y,
    native_new_center,fderiv_sub_const,jet_under_dilation F c r y]

/-- Two native centres for one chosen physical pulse agree exactly after
restoring their respective old translations. -/
theorem same_stage_on_overlap (F : E → V) (T : ℝ) (K : E × ℝ → V) (a ψ : E → ℝ)
    (r : {b : ℝ // 0<b}) (μ : ℝ) (c d y z : E) (h : c+(r:ℝ) • y = d+(r:ℝ) • z) :
    F c+(r:ℝ) • localMap F T K a ψ c r μ y =
      F d+(r:ℝ) • localMap F T K a ψ d r μ z := by
  rw [← physical_from_old_center,← physical_from_old_center,h]

#print axioms dual_coefficient_matches
#print axioms physical_from_old_center
#print axioms native_new_center
#print axioms native_positive_jets
#print axioms physical_gram_increment
#print axioms same_stage_on_overlap
end CriticalEmbedding.Installation.PulsePhysicalStage
