import CriticalEmbedding.NewBatch05.TwoStepBridge
import CriticalEmbedding.NewBatch05.PullbackInterval
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Independent consumers for the time subdivision and its geometric scope. -/

noncomputable section
open Bundle Set InnerProductSpace
open scoped Topology unitInterval

namespace CriticalEmbedding.NewBatch05.Checks

/-- Even the empty relation supplies a common finite subdivision when the base is empty. -/
theorem emptyBaseSubdivision : ∃ (m : ℕ) (t : ℕ → I),
    t 0 = 0 ∧ t m = 1 ∧ Monotone t ∧
    ∀ j, ∀ s ∈ Icc (t j) (t (j+1)), ∀ r ∈ Icc (t j) (t (j+1)),
      ∀ b : Empty, ((s,r),b) ∈ (∅ : Set ((I × I) × Empty)) :=
  exists_uniform_relation_subdivision ∅ isOpen_empty (fun _ b => nomatch b)

/-- Transport an ordinary continuous family of unit vectors. Both the forward and
inverse evaluations are continuous in the base point and the input vector. -/
theorem trivialBundleTransport {B V : Type*} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (H : I × B → V)
    (hH : Continuous H) (hunit : ∀ p, ‖H p‖ = 1) :
    ∃ Q : B → V ≃ₗᵢ[ℝ] V, (∀ b, Q b (H (0,b)) = H (1,b)) ∧
      Continuous (fun z : B × V => Q z.1 z.2) ∧
      Continuous (fun z : B × V => (Q z.1).symm z.2) := by
  let e := Trivial.homeomorphProd B V
  obtain ⟨Q, hend, hf, hi, _⟩ :=
    exists_unit_homotopy_transport (F := V) (E := Trivial B V) (fun t b => H (t,b))
      (e.symm.continuous.comp (continuous_snd.prodMk hH)) (fun t b => hunit (t,b))
  exact ⟨Q, hend, continuous_snd.comp (e.continuous.comp (hf.comp e.symm.continuous)),
    continuous_snd.comp (e.continuous.comp (hi.comp e.symm.continuous))⟩

/-- In the one-line cancellation argument the given stabilized isometry may start in a
different bundle. If its image of the distinguished source unit is homotopic to the
distinguished target unit, adjust that *same* isometry and restrict it to their
perpendicular spaces. The adjusted ambient maps in both directions are continuous. -/
theorem adjustStabilizedIsometry
    {B F G : Type*} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E S : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
    [∀ b, NormedAddCommGroup (S b)] [∀ b, InnerProductSpace ℝ (S b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] [TopologicalSpace (TotalSpace G S)]
    (J : (b : B) → S b ≃ₗᵢ[ℝ] E b)
    (hJ : Continuous (fun z : TotalSpace G S => TotalSpace.mk' F z.proj (J z.proj z.snd)))
    (hJi : Continuous (fun z : TotalSpace F E =>
      TotalSpace.mk' G z.proj ((J z.proj).symm z.snd)))
    (p : (b : B) → S b) (H : I → (b : B) → E b)
    (hH : Continuous (fun z : I × B => TotalSpace.mk' F z.2 (H z.1 z.2)))
    (hu : ∀ t b, ‖H t b‖ = 1) (hs : ∀ b, J b (p b) = H 0 b) :
    ∃ A : (b : B) → S b ≃ₗᵢ[ℝ] E b,
      (∀ b, A b (p b) = H 1 b) ∧
      Continuous (fun z : TotalSpace G S => TotalSpace.mk' F z.proj (A z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace F E => TotalSpace.mk' G z.proj ((A z.proj).symm z.snd)) ∧
      ∀ b, ∃ P : (ℝ ∙ p b)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ H 1 b)ᗮ, ∀ v, (P v : E b) = A b v := by
  obtain ⟨Q, he, hf, hi, _⟩ := exists_unit_homotopy_transport H hH hu
  let A (b : B) := (J b).trans (Q b)
  have ha (b : B) : A b (p b) = H 1 b := by
    change Q b (J b (p b)) = H 1 b
    rw [hs, he]
  exact ⟨A, ha, hf.comp hJ, hJi.comp hi, fun b =>
    ⟨perpendicularEquiv (A b) (ha b), fun _ => rfl⟩⟩

open Installation.PulseRotation

private abbrev AxisSpace := EuclideanSpace ℝ (Fin 3)
private def axis (i : Fin 3) : AxisSpace := EuclideanSpace.single i 1

private theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]

private theorem axis_inner (i j : Fin 3) :
    inner ℝ (axis i) (axis j) = if i = j then 1 else 0 := by
  simp [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]

private theorem rotate_second (i j : Fin 3) (hij : i ≠ j) :
    rotation (axis i) (axis j) (axis j) = -axis i := by
  have hji := Ne.symm hij
  have hKj : skew (axis i) (axis j) (axis j) = -axis i := by
    simp [skew, axis_inner, axis_norm, hij]
  have hKi : skew (axis i) (axis j) (axis i) = axis j := by
    simp [skew, axis_inner, axis_norm, hji]
  simp [rotation, axis_inner, hij, hKj, hKi]

/-- In the closed mesh e₀,e₁,e₂,e₀ of three unit directions in ℝ³, the time-ordered
transport sends e₁ to e₂. The equality of the first and last unit therefore cannot
supply an identity on the perpendicular space. -/
private theorem triangleRotations :
    rotation (axis 2) (axis 0)
      (rotation (axis 1) (axis 2) (rotation (axis 0) (axis 1) (axis 1))) = axis 2 ∧
      axis 2 ≠ axis 1 := by
  have hfix := rotation_fixes_common_orthogonal (axis 1) (axis 2) (axis 0)
    (by norm_num [axis_inner]) (by norm_num [axis_inner])
  constructor
  · rw [rotate_second 0 1 (by decide), map_neg, hfix, map_neg,
      rotate_second 2 0 (by decide), neg_neg]
  · intro heq
    have h := congrArg (fun x : AxisSpace => x 2) heq
    norm_num [axis, PiLp.single_apply] at h

private def triangle : ℕ → AxisSpace
  | 0 => axis 0
  | 1 => axis 1
  | 2 => axis 2
  | _ => axis 0

/-- The assembled time-ordered transport of a closed three-edge chain can act
nontrivially on its initial perpendicular space. -/
theorem triangleMovesPerpendicular : triangle 0 = triangle 3 ∧
    finiteTransport triangle 3 (axis 1) = axis 2 ∧ axis 2 ≠ axis 1 := by
  have hline (i j : Fin 3) (hij : i ≠ j) (x : AxisSpace) :
      lineRotation (axis i) (axis j) x = rotation (axis i) (axis j) x :=
    lineRotation_apply_eq_rotation _ _ (by simp [axis]) (by simp [axis])
      (by simp [axis_inner, hij]) x
  refine ⟨rfl, ?_, triangleRotations.2⟩
  change lineRotation (axis 2) (axis 0)
    (lineRotation (axis 1) (axis 2) (lineRotation (axis 0) (axis 1) (axis 1))) = axis 2
  simp only [hline 2 0 (by decide), hline 1 2 (by decide), hline 0 1 (by decide)]
  exact triangleRotations.1


/- UnitSubdivision -/
#print axioms exists_uniform_relation_subdivision
#print axioms exists_positive_inner_subdivision
#print axioms exists_unit_rotation_subdivision

/- FiniteTransport -/
#print axioms lineRotation_apply_eq_rotation
#print axioms lineRotation_natural
#print axioms lineRotation_symm_apply_eq_reverse_rotation
#print axioms finiteTransport
#print axioms finiteTransport_zero_apply
#print axioms finiteTransport_succ_apply
#print axioms finiteTransport_succ_symm_apply
#print axioms finiteTransport_sends
#print axioms finiteTransport_natural
#print axioms finiteTransport_eq_refl_of_constant
#print axioms finiteTransport_constant
#print axioms perpendicularEquiv
#print axioms perpendicularEquiv_apply
#print axioms perpendicularEquiv_symm_apply

/- BundleTransport -/
#print axioms continuous_bundle_add
#print axioms continuous_bundle_smul
#print axioms continuous_bundle_sub
#print axioms continuous_bundle_rotation
#print axioms continuous_finiteTransport_apply
#print axioms continuous_finiteTransport_symm_apply
#print axioms finiteBundleTransport
#print axioms finiteBundleTransport_proj
#print axioms exists_unit_homotopy_transport
#print axioms OrthogonalTotalSpace
#print axioms perpendicularBundleHomeomorph
#print axioms perpendicularBundleHomeomorph_proj
#print axioms exists_unit_homotopy_complement_homeomorph

/- TwoStepBridge -/
#print axioms exists_two_chord_homotopy
#print axioms exists_two_step_transport
#print axioms exists_pullback_interval_unit_homotopy

#print axioms emptyBaseSubdivision
#print axioms trivialBundleTransport
#print axioms adjustStabilizedIsometry
#print axioms triangleMovesPerpendicular

end CriticalEmbedding.NewBatch05.Checks
