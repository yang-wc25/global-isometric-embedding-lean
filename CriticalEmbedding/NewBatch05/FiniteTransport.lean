import CriticalEmbedding.Installation.PulseRotation

/-!
# Finite transport of the perpendicular spaces of a chain of units

For the last-line cancellation at TeX 1541–1546 we compose the existing
two-reflection rotations in time order. Each computation is internal to a
single real inner-product fiber. Naturality allows different fibers to be
described in independent orthonormal coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace CriticalEmbedding.NewBatch05

open CriticalEmbedding.Installation.PulseRotation

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem lineRotation_apply_eq_rotation (p k : V) (hp : ‖p‖ = 1) (hk : ‖k‖ = 1)
    (hq : 1 + inner ℝ p k ≠ 0) (x : V) :
    lineRotation p k x = rotation p k x :=
  (DFunLike.congr_fun (rotation_eq_lineRotation p k hp hk hq) x).symm

private theorem singletonReflection_natural (J : V →ₗᵢ[ℝ] F) (u x : V) :
    J ((ℝ ∙ u).reflection x) = (ℝ ∙ J u).reflection (J x) := by
  simp [Submodule.reflection_singleton_apply, J.inner_map_map]

/-- The two-reflection step commutes even with isometric inclusions. -/
theorem lineRotation_natural (J : V →ₗᵢ[ℝ] F) (p k x : V) :
    J (lineRotation p k x) = lineRotation (J p) (J k) (J x) := by
  change J ((ℝ ∙ (p + k)).reflection ((ℝ ∙ p).reflection x)) =
    (ℝ ∙ (J p + J k)).reflection ((ℝ ∙ J p).reflection (J x))
  rw [singletonReflection_natural, singletonReflection_natural, map_add]

/-- The inverse is the same nonsingular step with the two units exchanged. -/
theorem lineRotation_symm_apply_eq_reverse_rotation (p k : V)
    (hp : ‖p‖ = 1) (hk : ‖k‖ = 1) (hq : 1 + inner ℝ p k ≠ 0) (x : V) :
    (lineRotation p k).symm x = rotation k p x := by
  let R := (ℝ ∙ (p + k)).reflection
  have hR (v : V) : R (R v) = v := (ℝ ∙ (p + k)).reflection_reflection v
  have hRp : R p = k := by
    have h := (lineRotation_apply_eq_rotation p k hp hk hq p).trans
      (rotation_sends_held p k hp hk hq)
    change R ((ℝ ∙ p).reflection p) = k at h
    rwa [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self p)] at h
  calc
    (lineRotation p k).symm x = (ℝ ∙ p).reflection (R x) := rfl
    _ = R ((ℝ ∙ k).reflection x) := by
      have h := congrArg R (singletonReflection_natural R.toLinearIsometry p (R x))
      change R (R ((ℝ ∙ p).reflection (R x))) =
        R ((ℝ ∙ R p).reflection (R (R x))) at h
      simpa only [hR, hRp] using h
    _ = lineRotation k p x := by
      change (ℝ ∙ (p + k)).reflection ((ℝ ∙ k).reflection x) =
        (ℝ ∙ (k + p)).reflection ((ℝ ∙ k).reflection x)
      rw [add_comm p k]
    _ = rotation k p x := lineRotation_apply_eq_rotation k p hk hp
      (by rwa [real_inner_comm p k]) x

private theorem lineRotation_self (p : V) :
    lineRotation p p = LinearIsometryEquiv.refl ℝ V := by
  have hs : ℝ ∙ (p + p) = ℝ ∙ p := by
    rw [← two_smul ℝ p]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr two_ne_zero) _
  have hrefl {K L : Submodule ℝ V} [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
      (heq : K = L) : K.reflection = L.reflection := by
    subst L
    rfl
  unfold lineRotation
  rw [hrefl hs]
  exact Submodule.reflection_trans_reflection _

/-- Apply each edge rotation after the rotations on the preceding edges. -/
def finiteTransport (u : ℕ → V) : ℕ → V ≃ₗᵢ[ℝ] V
  | 0 => LinearIsometryEquiv.refl ℝ V
  | m + 1 => (finiteTransport u m).trans (lineRotation (u m) (u (m + 1)))

@[simp] theorem finiteTransport_zero_apply (u : ℕ → V) (x : V) :
    finiteTransport u 0 x = x := rfl

@[simp] theorem finiteTransport_succ_apply (u : ℕ → V) (m : ℕ) (x : V) :
    finiteTransport u (m + 1) x =
      lineRotation (u m) (u (m + 1)) (finiteTransport u m x) := rfl

@[simp] theorem finiteTransport_succ_symm_apply (u : ℕ → V) (m : ℕ) (x : V) :
    (finiteTransport u (m + 1)).symm x =
      (finiteTransport u m).symm ((lineRotation (u m) (u (m + 1))).symm x) := rfl

theorem finiteTransport_sends (u : ℕ → V) (m : ℕ)
    (hunit : ∀ j, j ≤ m → ‖u j‖ = 1)
    (hden : ∀ j, j < m → 1 + inner ℝ (u j) (u (j + 1)) ≠ 0) :
    finiteTransport u m (u 0) = u m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : m ≤ m + 1 := Nat.le_succ _
    have hs := ih (fun j hj => hunit j (hj.trans hm)) (fun j hj => hden j (hj.trans_le hm))
    rw [finiteTransport_succ_apply, hs, lineRotation_apply_eq_rotation _ _ (hunit m hm)
      (hunit _ le_rfl) (hden m (Nat.lt_succ_self _))]
    exact rotation_sends_held _ _ (hunit m hm) (hunit _ le_rfl) (hden m (Nat.lt_succ_self _))

theorem finiteTransport_natural (J : V →ₗᵢ[ℝ] F) (u : ℕ → V) (m : ℕ) (x : V) :
    J (finiteTransport u m x) = finiteTransport (fun j => J (u j)) m (J x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finiteTransport_succ_apply, lineRotation_natural, ih]

/-- The relative statement only uses constancy on the finite chosen chain. -/
theorem finiteTransport_eq_refl_of_constant (u : ℕ → V) (m : ℕ)
    (h : ∀ j, j ≤ m → u j = u 0) :
    finiteTransport u m = LinearIsometryEquiv.refl ℝ V := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : m ≤ m + 1 := Nat.le_succ _
    change (finiteTransport u m).trans (lineRotation (u m) (u (m+1))) = _
    rw [ih (fun j hj => h j (hj.trans hm)), h m hm, h _ le_rfl, lineRotation_self]
    rfl

theorem finiteTransport_constant (p : V) (m : ℕ) :
    finiteTransport (fun _ => p) m = LinearIsometryEquiv.refl ℝ V :=
  finiteTransport_eq_refl_of_constant _ _ (fun _ _ => rfl)

/-- Restrict the given endpoint isometry to the actual perpendicular subspaces. -/
def perpendicularEquiv (Q : V ≃ₗᵢ[ℝ] F) {p : V} {k : F} (h : Q p = k) :
    (ℝ ∙ p)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ k)ᗮ :=
  (LinearIsometryEquiv.submoduleMap (ℝ ∙ p)ᗮ Q).trans
    (LinearIsometryEquiv.ofEq _ _ (by
      change Submodule.map (Q.toLinearEquiv : V →ₗ[ℝ] F) (ℝ ∙ p)ᗮ = (ℝ ∙ k)ᗮ
      rw [Submodule.map_orthogonal_equiv, Submodule.map_span, Set.image_singleton]
      exact congrArg (fun v : F => (ℝ ∙ v)ᗮ) h))

@[simp] theorem perpendicularEquiv_apply (Q : V ≃ₗᵢ[ℝ] F) {p : V} {k : F} (h : Q p = k)
    (x : (ℝ ∙ p)ᗮ) : (perpendicularEquiv Q h x : F) = Q x := rfl

@[simp] theorem perpendicularEquiv_symm_apply (Q : V ≃ₗᵢ[ℝ] F) {p : V} {k : F} (h : Q p = k)
    (x : (ℝ ∙ k)ᗮ) : ((perpendicularEquiv Q h).symm x : V) = Q.symm x := rfl

end CriticalEmbedding.NewBatch05
