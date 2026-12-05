import CriticalEmbedding.NewBatch02.HyperplaneFrame

/-! Boundary and direction checks for the omitted-line construction. -/

noncomputable section

open Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch02.Checks

section EmptyBase

local instance : ChartedSpace (E 0) Empty := ChartedSpace.empty (E 0) Empty

/-- Instantiate the first admissible pair of dimensions on the actual empty manifold. -/
theorem emptyBaseOmission (k : Empty → E 2) :
    ∃ (p : E 2) (ε : ℝ), ‖p‖ = 1 ∧ 0 < ε ∧
      (∀ x, k x ≠ p ∧ k x ≠ -p) ∧ ∀ x, ε ≤ 1 + inner ℝ p (k x) :=
  exists_omitted_antipodes_with_gap (n := 0) (r := 1) k
    (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x) (by decide)

end EmptyBase

/-- The first admissible target dimension also allows a nonempty or disconnected compact base. -/
theorem zeroDimensionalOmission {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (E 0) M] [IsManifold 𝓘(ℝ, E 0) ∞ M] (k : M → E 2)
    (hs : ContMDiff 𝓘(ℝ, E 0) 𝓘(ℝ, E 2) ∞ k) (hu : ∀ x, ‖k x‖ = 1) :
    ∃ (p : E 2) (ε : ℝ), ‖p‖ = 1 ∧ 0 < ε ∧
      (∀ x, k x ≠ p ∧ k x ≠ -p) ∧ ∀ x, ε ≤ 1 + inner ℝ p (k x) :=
  exists_omitted_antipodes_with_gap (n := 0) (r := 1) k hs hu (by decide)

/-- At the excluded pair of dimensions n=r=0, even the single field value v
meets one of the two endpoints of every possible unit diameter. -/
theorem unitLineEndpoint (v p : E 1) (hv : ‖v‖ = 1) (hp : ‖p‖ = 1) : p = v ∨ p = -v := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hd : Module.finrank ℝ (E 1) = 1 := by simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).mp hd p
  have habs : |c| = 1 := by simpa [← hc, norm_smul, hv, Real.norm_eq_abs] using hp
  rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp habs with h | h
  · exact Or.inl (by simpa [h] using hc.symm)
  · exact Or.inr (by simpa [h] using hc.symm)

/-- Composing the actual forward formula and the actual adjoint inverse fixes
each admissible ambient vector, in its original fiber. -/
theorem rotationRoundTrip {r : ℕ} (p k : E (r + 1))
    (hp : ‖p‖ = 1) (hk : ‖k‖ = 1) (ha : k ≠ -p) (v : (ℝ ∙ p)ᗮ) :
    (Installation.PulseRotation.rotation p k).adjoint
      (Installation.PulseRotation.rotation p k v) = v := by
  let e := hyperplaneRotation p k hp hk ha
  have hf := hyperplaneRotation_apply p k hp hk ha v
  have hi := hyperplaneRotation_symm_apply p k hp hk ha (e v)
  rw [← hf, ← hi]
  exact congrArg Subtype.val (e.symm_apply_apply v)

/-- Every smooth section with values in the actual moving hyperplanes obtains
smooth coordinates by applying the adjoint of the same global synthesis family. -/
theorem existsSmoothSectionCoordinates {n r : ℕ} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (k u : M → E (r + 1))
    (hk : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (r + 1)) ∞ k)
    (hunit : ∀ x, ‖k x‖ = 1) (hdim : n < r)
    (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (r + 1)) ∞ u)
    (hu_mem : ∀ x, u x ∈ (ℝ ∙ k x)ᗮ) :
    ∃ (B : M → (E r →L[ℝ] E (r + 1))) (c : M → E r),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E r →L[ℝ] E (r + 1)) ∞ B ∧
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E r) ∞ c ∧
      (∀ x, B x (c x) = u x) ∧ ∀ x, (B x).range = (ℝ ∙ k x)ᗮ := by
  obtain ⟨B, hB, hBa, _, hrange, _, hproj⟩ :=
    exists_smooth_hyperplane_coordinates k hk hunit hdim
  refine ⟨B, fun x ↦ (B x).adjoint (u x), hB, hBa.clm_apply hu, ?_, hrange⟩
  intro x
  calc
    B x ((B x).adjoint (u x)) = ((B x).comp (B x).adjoint) (u x) := rfl
    _ = (ℝ ∙ k x)ᗮ.starProjection (u x) := DFunLike.congr_fun (hproj x) _
    _ = u x := (ℝ ∙ k x)ᗮ.starProjection_eq_self_iff.mpr (hu_mem x)

end CriticalEmbedding.NewBatch02.Checks
