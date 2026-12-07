import CriticalEmbedding.SignedPencils.P02.BundleClosedExtension
import CriticalEmbedding.SignedPencils.P02.FullRankGapClass
import CriticalEmbedding.SignedPencils.P02.GapExteriorSeries
import CriticalEmbedding.SignedPencils.P02.TestPlaneGapCover
import CriticalEmbedding.SignedPencils.P02.DeterminantPositivity

/-!
# An actual positive annihilator on every member of the test-plane cover

The cover and gap labels come from the matrix pencil under the no-drop
assumption on the prescribed plane. Each label produces the specified
positive integer and a stable isomorphism on that very closed piece.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Set Module FiniteProjectorBundle

universe u v w

theorem pullback_nsmul_kClass_eq {B : Type u} {X : Type w} [TopologicalSpace B]
    [TopologicalSpace X] (P Q : FiniteProjectorBundle.{u,v} B) (f : X → B) (hf : Continuous f)
    (N : ℕ) (h : N • kClass P = N • kClass Q) :
    N • kClass (P.pullback f hf) = N • kClass (Q.pullback f hf) := by
  have he : kClass (P.copies N) = kClass (Q.copies N) := by rwa [kClass_copies, kClass_copies]
  obtain ⟨T,⟨e⟩⟩ := (kClass_eq_iff_stableTrivial _ _).mp he
  rw [← kClass_copies, ← kClass_copies]
  exact (kClass_eq_iff_stableTrivial _ _).mpr ⟨T.pullback f hf, ⟨e.pullback f hf⟩⟩

section Gap

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A subordinate piece of any one gap, with both the zero-gap and
nonzero-gap conventions in the underlying closed-cover theorem. -/
theorem gapPiece_annihilator {n j : ℕ} (hj : j < n) (hE : finrank ℝ E = n)
    (A : V →L[ℝ] (E →L[ℝ] E)) (Y : Set (ProjectiveTestPlane V))
    (hY : Y ⊆ {x | singularGap n j (fun i => projectiveSingularValue A i x)}) :
    let N := (gapDeterminant n j).toNat
    let ell := kClass (complexSignLineOver (fun y : Y => y.val) continuous_subtype_val)
    N • (ell - 1) = 0 := by
  let N := (gapDeterminant n j).toNat
  let L := complexSignLineOver (fun y : Y => y.val) continuous_subtype_val
  let I := trivial (B := Y) ℂ
  suffices h : N • kClass L = N • kClass I by
    change N • (kClass L - 1) = 0
    rw [smul_sub, sub_eq_zero]
    simpa only [I, kClass_trivial_complex] using h
  by_cases hz : j = 0
  · subst j
    let U := projectiveFullRankSet A n
    let f (y : Y) : U := ⟨y.val, by
      have h : singularGap n 0 (fun i => projectiveSingularValue A i y.val) := hY y.property
      change 0 < projectiveSingularValue A (n-1) y.val
      simpa only [singularGap, if_true] using h⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    let L₀ := complexSignLineOver (fun x : U => x.val) continuous_subtype_val
    let I₀ := trivial (B := U) ℂ
    have h := fullRankGap_annihilator A hj hE
    change n • (kClass L₀ - kClass I₀) = 0 at h
    rw [smul_sub, sub_eq_zero] at h
    have hh := pullback_nsmul_kClass_eq L₀ I₀ f hf n h
    have hN : N = n := by simp [N]
    rw [hN]
    exact hh
  · let k : Fin n := ⟨n-j, by omega⟩
    let U := projectiveCut A k
    let f (y : Y) : U := ⟨y.val, by
      have h : singularGap n j (fun i => projectiveSingularValue A i y.val) := hY y.property
      change projectiveSingularValue A (n-j) y.val < projectiveSingularValue A (n-j-1) y.val
      simpa only [singularGap, if_neg hz] using h⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    let L₀ := complexSignLineOver (fun x : U => x.val) continuous_subtype_val
    let I₀ := trivial (B := U) ℂ
    have h := projectiveGap_determinant_annihilator hE hE A k
    have hk : n-k.val = j := by dsimp [k]; omega
    change (gapDeterminant n (n-k.val) : KZero U) * (kClass L₀ - 1) = 0 at h
    rw [hk] at h
    have hN : (N : ℤ) = gapDeterminant n j :=
      Int.toNat_of_nonneg (gapDeterminant_pos n j hj).le
    have hcast : (N : KZero U) = (gapDeterminant n j : KZero U) := by
      exact (Int.cast_natCast N).symm.trans (congrArg (fun z : ℤ => (z : KZero U)) hN)
    have hn : N • (kClass L₀ - kClass I₀) = 0 := by
      change N • (kClass L₀ - kClass (trivial (B := U) ℂ)) = 0
      rw [kClass_trivial_complex, nsmul_eq_mul, hcast]
      exact h
    rw [smul_sub, sub_eq_zero] at hn
    exact pullback_nsmul_kClass_eq L₀ I₀ f hf N hn

/-- The local predicate needed to extend the maps and form a tensor
complex on the projective parameter space. The isomorphism is over the
closed piece and the two global nontrivial summands are fixed. -/
theorem gapPiece_stableIso {n j : ℕ} (hj : j < n) (hE : finrank ℝ E = n)
    (A : V →L[ℝ] (E →L[ℝ] E)) (Y : Set (ProjectiveTestPlane V))
    (hY : Y ⊆ {x | singularGap n j (fun i => projectiveSingularValue A i x)}) :
    let N := (gapDeterminant n j).toNat
    let L := complexSignLineOver (id : ProjectiveTestPlane V → ProjectiveTestPlane V) continuous_id
    let I := trivial (B := ProjectiveTestPlane V) ℂ
    ∃ T : FiniteProjectorBundle.{_,0} Y,
      Nonempty (Iso (((L.copies N).restrictTo Y).directSum (trivial T.space))
        (((I.copies N).restrictTo Y).directSum (trivial T.space))) := by
  let N := (gapDeterminant n j).toNat
  let L := complexSignLineOver (id : ProjectiveTestPlane V → ProjectiveTestPlane V) continuous_id
  let I := trivial (B := ProjectiveTestPlane V) ℂ
  have h := gapPiece_annihilator hj hE A Y hY
  change N • (kClass (L.restrictTo Y) - 1) = 0 at h
  rw [smul_sub, sub_eq_zero] at h
  apply (kClass_eq_iff_stableTrivial ((L.copies N).restrictTo Y) ((I.copies N).restrictTo Y)).mp
  change kClass ((L.restrictTo Y).copies N) = kClass ((I.restrictTo Y).copies N)
  rw [kClass_copies, kClass_copies]
  change N • kClass (L.restrictTo Y) = N • kClass (trivial (B := Y) ℂ)
  rwa [kClass_trivial_complex]

end Gap

/-- The contradiction hypothesis on a prescribed test plane produces one
finite closed cover, with the genuine positive determinant annihilator
on every piece of that same cover. -/
theorem testPlane_local_annihilators {W : Type*} [AddCommGroup W] [Module ℝ W]
    {n c : ℕ} (hcn : c ≤ n) (A : W →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (D : Submodule ℝ W) (hD : finrank ℝ D = SignedPencilScratch.pencilTestDim c n + 1)
    (hNo : ¬ ∃ x : D, x ≠ 0 ∧ (A (x : W)).rank + c ≤ n) :
    let m := SignedPencilScratch.pencilTestDim c n + 1
    let X := ProjectiveTestPlane (PencilCoordinates m)
    ∃ (e : PencilCoordinates m ≃ₗ[ℝ] D) (Y : Fin c → Set X),
      (⋃ j, Y j = univ) ∧ (∀ j, IsClosed (Y j) ∧ IsCompact (Y j)) ∧
      ∀ j, Y j ⊆ {x | singularGap n j (fun i => projectiveSingularValue (coordinatePencil A D e) i x)} ∧
        0 < (gapDeterminant n j).toNat ∧
        (gapDeterminant n j).toNat •
          (kClass (complexSignLineOver (fun y : Y j => y.val) continuous_subtype_val) - 1) = 0 := by
  obtain ⟨e,Y,hcover,hclosed,hsub⟩ := testPlaneGapCover hcn A D hD hNo
  refine ⟨e,Y,hcover,hclosed,fun j => ⟨hsub j, ?_, ?_⟩⟩
  · have hpos := gapDeterminant_pos n j (j.isLt.trans_le hcn)
    omega
  · exact gapPiece_annihilator (j.isLt.trans_le hcn) finrank_euclideanSpace_fin
      (coordinatePencil A D e) (Y j) (hsub j)

#print axioms gapPiece_stableIso
#print axioms testPlane_local_annihilators

end CriticalEmbedding.SignedPencils.P02
