import CriticalEmbedding.NewBatch01.Continuation.PencilSchurBlock

/-!
# Testing quadratics on the original angular space of a homogeneous pencil

Restriction to the affine tangent of a projective chart retains the full normal
image because its complementary radial line maps to the center pencil itself.
-/

noncomputable section

open Module GlobalEmbedding.Upgrade Set

namespace CriticalEmbedding.NewBatch01

variable {X P S W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Deleting the radial direction preserves the image of any onto map killing that line. -/
theorem surjective_affine_tangent_of_radial_zero (e : (ℝ × P) ≃L[ℝ] X)
    (T : X →L[ℝ] Y) (ht : Function.Surjective T) (h0 : T (e (1,0)) = 0) :
    Function.Surjective (fun p : P => T (e (0,p))) := by
  intro y
  obtain ⟨x,rfl⟩ := ht y
  obtain ⟨⟨a,p⟩,rfl⟩ := e.surjective x
  refine ⟨p,?_⟩
  have hd : (a,p) = a • ((1 : ℝ),(0 : P)) + (0,p) := by ext <;> simp
  rw [hd,map_add,map_smul,map_add,map_smul,h0,smul_zero,zero_add]

variable [FiniteDimensional ℝ P] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The ordinary double is a direction of the original homogeneous pencil, and the tested
form is a homogeneous quadratic on that same ambient angular vector space. -/
theorem ordinary_test_of_homogeneous_square_pencil {r : ℕ} (hr : 4 ≤ r)
    (L : X →L[ℝ] (S →L[ℝ] W)) (e : (ℝ × P) ≃L[ℝ] X)
    (hsquare : finrank ℝ S = finrank ℝ W)
    (hcorank : finrank ℝ (L (e (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (L (e (1,0)))).comp L)) :
    ∃ U : Set P, IsOpen U ∧ 0 ∈ U ∧
      ∀ O : Set P, IsOpen O → (∃ p ∈ O ∩ U, finrank ℝ (L (e (1,p))).ker = 2) →
        ∀ Q : QuadraticForm ℝ X, Q ≠ 0 →
          ∃ p ∈ O ∩ U, finrank ℝ (L (e (1,p))).ker = 2 ∧ Q (e (1,p)) ≠ 0 := by
  let B : S →L[ℝ] W := L (e (1,0))
  let D := (L.comp e.toContinuousLinearMap).comp (ContinuousLinearMap.inr ℝ ℝ P)
  let T : X →L[ℝ] (B.ker →L[ℝ] B.rangeᗮ) := (rankQNormalBlock B).comp L
  have hrad : T (e (1,0)) = 0 := rankQBlockD_self B
  have hT := surjective_affine_tangent_of_radial_zero (X := X) (P := P)
    (Y := B.ker →L[ℝ] B.rangeᗮ) e T hn hrad
  have hD : Function.Surjective ((rankQNormalBlock B).comp D) := by
    intro M
    obtain ⟨p,hp⟩ := hT M
    exact ⟨p,hp⟩
  have hparam (p : P) : L (e (1,p)) = B + D p := by
    have hd : ((1 : ℝ),p) = (1,0) + (0,p) := by simp
    calc
      L (e (1,p)) = L (e ((1,0) + (0,p))) := congrArg (fun z => L (e z)) hd
      _ = L (e (1,0)) + L (e (0,p)) := by rw [map_add,map_add]
      _ = B + D p := rfl
  obtain ⟨U,hU,hU0,h⟩ := ordinary_test_of_square_pencil hr B hsquare hcorank D hD
  refine ⟨U,hU,hU0,?_⟩
  intro O hO ho Q hQ
  obtain ⟨x,hx,hk⟩ := ho
  have hQ' : Q.comp e.toLinearMap ≠ 0 := by
    intro heq
    apply hQ
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    exact congrArg (fun q : QuadraticForm ℝ (ℝ × P) => q z) heq
  have hkparam (p : P) : finrank ℝ (L (e (1,p))).ker = finrank ℝ (B + D p).ker :=
    congrArg (fun A : S →L[ℝ] W => finrank ℝ A.ker) (hparam p)
  obtain ⟨p,hp,hpr,hpq⟩ := h O hO ⟨x,hx,(hkparam x).symm.trans hk⟩
    (Q.comp e.toLinearMap) hQ'
  exact ⟨p,hp,(hkparam p).trans hpr,hpq⟩

end CriticalEmbedding.NewBatch01
